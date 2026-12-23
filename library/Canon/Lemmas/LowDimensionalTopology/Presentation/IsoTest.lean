/-
Searchable certificates of isomorphisms of groups of listed presentations.
-/
import Canon.Lemmas.LowDimensionalTopology.Presentation.Basic

/-!
# Certificates of isomorphisms of listed presentations

A certificate of an isomorphism lists the images of the generators in both directions, with
derivations that the relators go to trivial words and that both composites fix the generators.
The test is primitive recursive, so being isomorphic is recursively enumerable, and so are
statements about where an isomorphism takes a word, such as conjugacy.

## Main definitions

* `LowDimensionalTopology.isTrivialWord`, `LowDimensionalTopology.isoTest`, `LowDimensionalTopology.conjTest`.

## Main results

* `LowDimensionalTopology.exists_mulEquiv_of_isoTest`, `LowDimensionalTopology.exists_isoTest`.
* `LowDimensionalTopology.isConj_of_conjTest`, `LowDimensionalTopology.exists_conjTest`.
-/

open FreeGroup (mk invRev)
open NormalSurfaces.Conjugacy

namespace LowDimensionalTopology

/-- A derivation of a word: listed conjugates of relators. -/
abbrev Derivation : Type := List (GenWord × ℕ × Bool)

/-- The derivation shows that the word is trivial in the group of the presentation. -/
def isTrivialWord (P : Presentation) (w : GenWord) (d : Derivation) : Bool :=
  showsTrivial (P.2.map (trim P.1)) (trim P.1 w) d

/-- Images of generators with derivations for the relators. -/
abbrev HomCert : Type := List GenWord × List Derivation

/-- The images define a homomorphism. -/
def homTest (P Q : Presentation) (c : HomCert) : Bool :=
  decide (c.1.length ≤ P.1) &&
    (List.range P.2.length).all fun i =>
      isTrivialWord Q (substitute c.1 (P.2.getD i [])) (c.2.getD i [])

/-- Substituting twice fixes the generators. -/
def inverseTest (P : Presentation) (f g : List GenWord) (ds : List Derivation) : Bool :=
  (List.range P.1).all fun k =>
    isTrivialWord P (substitute g (f.getD k []) ++ [(k, false)]) (ds.getD k [])

/-- A certificate of an isomorphism. -/
abbrev IsoCert : Type := (HomCert × List Derivation) × (HomCert × List Derivation)

/-- **The test of a certificate of an isomorphism.** -/
def isoTest (P Q : Presentation) (c : IsoCert) : Bool :=
  homTest P Q c.1.1 && homTest Q P c.2.1 &&
    inverseTest P c.1.1.1 c.2.1.1 c.1.2 && inverseTest Q c.2.1.1 c.1.1.1 c.2.2

/-- The conjugator and the derivation show that the words are conjugate. -/
def conjTest (P : Presentation) (u v : GenWord) (c : GenWord × Derivation) : Bool :=
  isTrivialWord P (c.1 ++ u ++ invRev c.1 ++ invRev v) c.2

variable {P Q : Presentation}

/-- A derivation is sound. -/
theorem eq_one_of_isTrivialWord {w : GenWord} {d : Derivation}
    (h : isTrivialWord P w d = true) : listedVal P w = 1 :=
  eq_one_of_showsTrivial_trim h

/-- Trivial words have derivations. -/
theorem exists_isTrivialWord {w : GenWord} (h : listedVal P w = 1) :
    ∃ d, isTrivialWord P w d = true :=
  exists_showsTrivial_trim h

/-- A list of certificates, one for each number below a bound. -/
theorem exists_list_certificates {β : Type*} (d : β) {n : ℕ} {p : ℕ → β → Bool}
    (h : ∀ i < n, ∃ b, p i b = true) :
    ∃ l : List β, ((List.range n).all fun i => p i (l.getD i d)) = true := by
  choose b hb using fun i : Fin n => h i i.2
  refine ⟨List.ofFn b, List.all_eq_true.2 fun i hi => ?_⟩
  have hi : i < n := List.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  exact hb ⟨i, hi⟩

/-- A passing list of images gives a homomorphism. -/
theorem exists_hom_of_homTest {c : HomCert} (h : homTest P Q c = true) :
    ∃ φ : listedGroup P →* listedGroup Q,
      ∀ w, φ (listedVal P w) = listedVal Q (substitute c.1 w) := by
  simp only [homTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine exists_hom_of_images c.1 h.1 fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have := eq_one_of_isTrivialWord (h.2 i hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

/-- A homomorphism has passing images, however chosen. -/
theorem exists_homTest {φ : listedGroup P →* listedGroup Q} {h : List GenWord}
    (hlen : h.length ≤ P.1) (hφ : ∀ w, φ (listedVal P w) = listedVal Q (substitute h w)) :
    ∃ ds, homTest P Q (h, ds) = true := by
  have hr : ∀ i < P.2.length, ∃ d, isTrivialWord Q (substitute h (P.2.getD i [])) d = true :=
    fun i hi => exists_isTrivialWord (by
      rw [← hφ, List.getD_eq_getElem _ _ hi, listedVal_relator (List.getElem_mem hi), map_one])
  obtain ⟨ds, hds⟩ := exists_list_certificates [] hr
  exact ⟨ds, by simp only [homTest, hlen, decide_true, Bool.true_and]; exact hds⟩

/-- The negative letter is the inverse of the positive one. -/
theorem listedVal_neg (k : ℕ) : listedVal P [(k, false)] = (listedVal P [(k, true)])⁻¹ := by
  rw [← listedVal_invRev]
  rfl

/-- A single letter is replaced by its image. -/
theorem listedVal_substitute_single (f : List GenWord) (k : ℕ) :
    listedVal Q (substitute f [(k, true)]) = listedVal Q (f.getD k []) := by
  simp [substitute]

/-- Composites that fix the generators are the identity. -/
theorem comp_eq_id_of_inverseTest {f g : List GenWord} {ds : List Derivation}
    {φ : listedGroup P →* listedGroup Q} {ψ : listedGroup Q →* listedGroup P}
    (hφ : ∀ w, φ (listedVal P w) = listedVal Q (substitute f w))
    (hψ : ∀ w, ψ (listedVal Q w) = listedVal P (substitute g w))
    (h : inverseTest P f g ds = true) : ψ.comp φ = MonoidHom.id _ := by
  simp only [inverseTest, List.all_eq_true, List.mem_range] at h
  refine PresentedGroup.ext fun k => ?_
  show ψ (φ (listedVal P [(k, true)])) = listedVal P [(k, true)]
  rcases lt_or_ge k P.1 with hk | hk
  · have := eq_one_of_isTrivialWord (h k hk)
    rw [listedVal_append, listedVal_neg, mul_inv_eq_one] at this
    rw [hφ, listedVal_substitute_single, hψ, this]
  · rw [listedVal_of_le hk, map_one, map_one]

/-- **A passing certificate gives an isomorphism with the listed images.** -/
theorem exists_mulEquiv_of_isoTest {c : IsoCert} (h : isoTest P Q c = true) :
    ∃ e : listedGroup P ≃* listedGroup Q,
      ∀ w, e (listedVal P w) = listedVal Q (substitute c.1.1.1 w) := by
  simp only [isoTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hf, hg⟩, hfg⟩, hgf⟩ := h
  obtain ⟨φ, hφ⟩ := exists_hom_of_homTest hf
  obtain ⟨ψ, hψ⟩ := exists_hom_of_homTest hg
  exact ⟨φ.toMulEquiv ψ (comp_eq_id_of_inverseTest hφ hψ hfg)
    (comp_eq_id_of_inverseTest hψ hφ hgf), hφ⟩

/-- **An isomorphism has a passing certificate**, with images that represent it. -/
theorem exists_isoTest (e : listedGroup P ≃* listedGroup Q) :
    ∃ c : IsoCert, isoTest P Q c = true ∧
      ∀ w, e (listedVal P w) = listedVal Q (substitute c.1.1.1 w) := by
  obtain ⟨f, hflen, hf⟩ := exists_images e.toMonoidHom
  obtain ⟨g, hglen, hg⟩ := exists_images e.symm.toMonoidHom
  obtain ⟨df, hdf⟩ := exists_homTest hflen.le hf
  obtain ⟨dg, hdg⟩ := exists_homTest hglen.le hg
  have hfg : ∀ k < P.1, ∃ d,
      isTrivialWord P (substitute g (f.getD k []) ++ [(k, false)]) d = true := fun k _ =>
    exists_isTrivialWord (by
      rw [listedVal_append, listedVal_neg, ← hg, ← listedVal_substitute_single, ← hf]
      simp)
  have hgf : ∀ k < Q.1, ∃ d,
      isTrivialWord Q (substitute f (g.getD k []) ++ [(k, false)]) d = true := fun k _ =>
    exists_isTrivialWord (by
      rw [listedVal_append, listedVal_neg, ← hf, ← listedVal_substitute_single, ← hg]
      simp)
  obtain ⟨d₁, hd₁⟩ := exists_list_certificates [] hfg
  obtain ⟨d₂, hd₂⟩ := exists_list_certificates [] hgf
  exact ⟨(((f, df), d₁), ((g, dg), d₂)),
    by simp only [isoTest, hdf, hdg, inverseTest, hd₁, hd₂, Bool.and_self], hf⟩

/-- A passing conjugator is sound. -/
theorem isConj_of_conjTest {u v : GenWord} {c : GenWord × Derivation}
    (h : conjTest P u v c = true) : IsConj (listedVal P u) (listedVal P v) := by
  have := eq_one_of_isTrivialWord h
  simp only [listedVal_append, listedVal_invRev, mul_inv_eq_one] at this
  exact isConj_iff.2 ⟨listedVal P c.1, this⟩

/-- Conjugate words have passing conjugators. -/
theorem exists_conjTest {u v : GenWord} (h : IsConj (listedVal P u) (listedVal P v)) :
    ∃ c, conjTest P u v c = true := by
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  obtain ⟨w, rfl⟩ := exists_listedVal_eq x
  obtain ⟨d, hd⟩ := exists_isTrivialWord (P := P) (w := w ++ u ++ invRev w ++ invRev v) (by
    rw [listedVal_append, listedVal_append, listedVal_append, listedVal_invRev, listedVal_invRev,
      hx, mul_inv_cancel])
  exact ⟨(w, d), hd⟩

section Computability

open Primrec

/-- Derivations are checked primitive recursively. -/
theorem primrec_isTrivialWord :
    Primrec fun p : Presentation × GenWord × Derivation => isTrivialWord p.1 p.2.1 p.2.2 :=
  (Primrec.eq.comp
    (primrec_reduce.comp (primrec_conjugatesWord.comp
      (list_map (snd.comp fst) (primrec_trim.comp (fst.comp (fst.comp fst)) snd).to₂)
      (snd.comp snd)))
    (primrec_reduce.comp (primrec_trim.comp (fst.comp fst) (fst.comp snd)))).decide

/-- Images are checked primitive recursively. -/
theorem primrec_homTest :
    Primrec fun p : (Presentation × Presentation) × HomCert => homTest p.1.1 p.1.2 p.2 :=
  Primrec.and.comp
    (Primrec.nat_le.comp (list_length.comp (fst.comp snd)) (fst.comp (fst.comp fst))).decide
    (primrec_all_range (list_length.comp (snd.comp (fst.comp fst)))
      (primrec_isTrivialWord.comp (Primrec.pair (snd.comp (fst.comp fst))
        (Primrec.pair
          (primrec_substitute.comp (fst.comp (snd.comp fst))
            ((list_getD []).comp (snd.comp (fst.comp (fst.comp fst))) snd))
          ((list_getD []).comp (snd.comp (snd.comp fst)) snd)))).to₂)

/-- Composites are checked primitive recursively. -/
theorem primrec_inverseTest :
    Primrec fun p : Presentation × (List GenWord × List GenWord) × List Derivation =>
      inverseTest p.1 p.2.1.1 p.2.1.2 p.2.2 :=
  primrec_all_range (fst.comp fst)
    (primrec_isTrivialWord.comp (Primrec.pair (fst.comp fst)
      (Primrec.pair
        (list_append.comp
          (primrec_substitute.comp (snd.comp (fst.comp (snd.comp fst)))
            ((list_getD []).comp (fst.comp (fst.comp (snd.comp fst))) snd))
          (list_cons.comp (Primrec.pair snd (Primrec.const false)) (Primrec.const [])))
        ((list_getD []).comp (snd.comp (snd.comp fst)) snd)))).to₂

/-- **The test of a certificate of an isomorphism is primitive recursive.** -/
theorem primrec_isoTest :
    Primrec fun p : (Presentation × Presentation) × IsoCert => isoTest p.1.1 p.1.2 p.2 :=
  Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp (primrec_homTest.comp (Primrec.pair fst (fst.comp (fst.comp snd))))
        (primrec_homTest.comp (Primrec.pair (Primrec.pair (snd.comp fst) (fst.comp fst))
          (fst.comp (snd.comp snd)))))
      (primrec_inverseTest.comp (Primrec.pair (fst.comp fst)
        (Primrec.pair (Primrec.pair (fst.comp (fst.comp (fst.comp snd)))
          (fst.comp (fst.comp (snd.comp snd)))) (snd.comp (fst.comp snd))))))
    (primrec_inverseTest.comp (Primrec.pair (snd.comp fst)
      (Primrec.pair (Primrec.pair (fst.comp (fst.comp (snd.comp snd)))
        (fst.comp (fst.comp (fst.comp snd)))) (snd.comp (snd.comp snd)))))

/-- The test of conjugators is primitive recursive. -/
theorem primrec_conjTest : Primrec fun p : (Presentation × GenWord × GenWord) ×
    (GenWord × Derivation) => conjTest p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hu : Primrec fun p : (Presentation × GenWord × GenWord) × (GenWord × Derivation) =>
      p.2.1 ++ p.1.2.1 := list_append.comp (fst.comp snd) (fst.comp (snd.comp fst))
  have hc : Primrec fun p : (Presentation × GenWord × GenWord) × (GenWord × Derivation) =>
      invRev p.2.1 := primrec_invRev.comp (fst.comp snd)
  have hv : Primrec fun p : (Presentation × GenWord × GenWord) × (GenWord × Derivation) =>
      invRev p.1.2.2 := primrec_invRev.comp (snd.comp (snd.comp fst))
  have harg : Primrec fun p : (Presentation × GenWord × GenWord) × (GenWord × Derivation) =>
      (p.1.1, p.2.1 ++ p.1.2.1 ++ invRev p.2.1 ++ invRev p.1.2.2, p.2.2) :=
    Primrec.pair (fst.comp fst)
      (Primrec.pair (list_append.comp (list_append.comp hu hc) hv) (snd.comp snd))
  exact (primrec_isTrivialWord.comp harg).of_eq fun _ => rfl

end Computability

end LowDimensionalTopology
