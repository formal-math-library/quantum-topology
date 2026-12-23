/-
Searchable certificates of what homomorphisms of vertex groups do to marked ends.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.MarkedGlue
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.GluedEnds
import Canon.Lemmas.LowDimensionalTopology.Presentation.IsoTest

/-!
# Certificates of actions by word maps

A homomorphism given by the images of the generators is conjugate to another when the images
are, and it acts exactly by a matrix at a marked end when the images of the words of the end are
the conjugates of the words of the matrix.  Both are shown by a conjugator with derivations.

## Main definitions and results

* `LowDimensionalTopology.conjImagesTest`: listed words are conjugates of listed words.
* `LowDimensionalTopology.conjHomTest`: conjugate word maps.
* `LowDimensionalTopology.endTest`, `actsExactly_of_endTest`, `exists_endTest`: exact actions at ends.
-/

open NormalSurfaces.Conjugacy (GenWord)
open DihedralGroup LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

variable {P Q : Presentation}

/-- The second words are shown to be the conjugates of the first by the conjugator. -/
def conjImagesTest (Q : Presentation) (us vs : List GenWord) (q : GenWord × List Derivation) :
    Bool :=
  decide (us.length = vs.length) && (List.range us.length).all fun i =>
    conjTest Q (us.getD i []) (vs.getD i []) (q.1, q.2.getD i [])

/-- The conjugator of a passing test. -/
theorem listedVal_of_conjImagesTest {us vs : List GenWord} {q : GenWord × List Derivation}
    (h : conjImagesTest Q us vs q = true) {i : ℕ} (hi : i < us.length) :
    listedVal Q (vs.getD i []) =
      listedVal Q q.1 * listedVal Q (us.getD i []) * (listedVal Q q.1)⁻¹ := by
  simp only [conjImagesTest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := eq_one_of_isTrivialWord (h.2 i hi)
  simp only [listedVal_append, listedVal_invRev, mul_inv_eq_one] at this
  exact this.symm

/-- Conjugate listed words have derivations. -/
theorem exists_conjImagesTest {us vs : List GenWord} (g : GenWord) (hlen : us.length = vs.length)
    (h : ∀ i < us.length, listedVal Q (vs.getD i []) =
      listedVal Q g * listedVal Q (us.getD i []) * (listedVal Q g)⁻¹) :
    ∃ ds, conjImagesTest Q us vs (g, ds) = true := by
  have hd : ∀ i < us.length, ∃ d, conjTest Q (us.getD i []) (vs.getD i []) (g, d) = true :=
    fun i hi => exists_isTrivialWord (P := Q)
      (w := g ++ us.getD i [] ++ FreeGroup.invRev g ++ FreeGroup.invRev (vs.getD i []))
      (by simp only [listedVal_append, listedVal_invRev, h i hi, mul_inv_cancel])
  obtain ⟨ds, hds⟩ := exists_list_certificates [] hd
  exact ⟨ds, by simp only [conjImagesTest, hlen, decide_true, Bool.true_and]; rwa [← hlen]⟩

/-- The word map `f` is shown to be the word map `e` followed by a conjugation. -/
def conjHomTest (P Q : Presentation) (f e : List GenWord) (q : GenWord × List Derivation) :
    Bool :=
  conjImagesTest Q ((List.range P.1).map fun k => e.getD k [])
    ((List.range P.1).map fun k => f.getD k []) q

/-- The word map is shown to act exactly by the matrix at two ends with given words, the
conjugator being the first component. -/
def endTest (Q : Presentation) (f : List GenWord) (g : Constants) (w w' : EndWords)
    (q : GenWord × List Derivation) : Bool :=
  decide (w.1 = w'.1) && decide ((g.1.1 * g.2.2 - g.1.2 * g.2.1).natAbs = 1) &&
    (!w.1 || decide (g.1.2 = 0) && decide (g.2.1 = 0)) &&
    conjImagesTest Q (w'.images g) (w.gens.map (substitute f)) q

/-- A homomorphism on the model is conjugated by its values at generators. -/
theorem conj_apply_eq_of_closure {A G : Type*} [Group A] [Group G] {S : Set A}
    (hS : Subgroup.closure S = ⊤) (a b : A →* G) (c : G)
    (h : ∀ x ∈ S, c⁻¹ * a x * c = b x) : ∀ y, c⁻¹ * a y * c = b y := fun y => by
  have := DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hS
    (f := (MulAut.conj c⁻¹).toMonoidHom.comp a) (g := b) fun x hx => by simpa using h x hx) y
  simpa using this

variable {f : List GenWord} {g : Constants} {w w' : EndWords} {ψ : listedGroup P →* listedGroup Q}
  {m : MarkedEnd (listedGroup P)} {m' : MarkedEnd (listedGroup Q)}

/-- **A passing test shows an exact action.** -/
theorem actsExactly_of_endTest (hψ : ∀ u, ψ (listedVal P u) = listedVal Q (substitute f u))
    (hm : MarkedCode.IsMarkOf P w m) (hm' : MarkedCode.IsMarkOf Q w' m')
    {q : GenWord × List Derivation} (h : endTest Q f g w w' q = true) :
    MarkedEnd.ActsExactly ψ (listedVal Q q.1) m m' (const g) := by
  simp only [endTest, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    and_assoc] at h
  obtain ⟨hkind, hdet, hdiag, hconj⟩ := h
  have hunit : IsUnit (const g).det := by
    rwa [const, Matrix.det_fin_two_of, Int.isUnit_iff_natAbs_eq]
  have hval := fun i => listedVal_of_conjImagesTest hconj (i := i)
  rcases m with m | m <;> rcases m' with m' | m' <;> obtain ⟨hk, hm⟩ := hm <;>
    obtain ⟨hk', hm'⟩ := hm'
  · refine ⟨hunit, conj_apply_eq_of_closure closure_torusGen (ψ.comp m)
      (m'.comp (torusMap (const g))) _ fun x hx => ?_⟩
    have himg := listedVal_torusImages hm'.1 hm'.2 g
    simp only [EndWords.gens, EndWords.images, hk, hk', cond_false] at hval
    have h0 := hval 0 (by simp [torusImages])
    have h1 := hval 1 (by simp [torusImages])
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
    rcases hx with rfl | rfl <;> rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    · rw [hm.1, hψ, h0, show (const g) = !![g.1.1, g.1.2; g.2.1, g.2.2] from rfl, ← himg 0]
      group
      rfl
    · rw [hm.2, hψ, h1, show (const g) = !![g.1.1, g.1.2; g.2.1, g.2.2] from rfl, ← himg 1]
      group
      rfl
  · simp [hk, hk'] at hkind
  · simp [hk, hk'] at hkind
  · obtain ⟨s, t, hg, hM⟩ :=
      MarkedCode.exists_signMatrix hunit (hdiag.resolve_left (by simp [hk]))
    obtain ⟨e1, e2, e3⟩ := listedVal_annulusImages hm'.1 hm'.2.1 hm'.2.2 s t
    rw [← hg] at e1 e2 e3
    refine ⟨⟨s, t, hM⟩, conj_apply_eq_of_closure closure_annulusGen (ψ.comp m)
      (m'.comp (annulusMatrixMap (const g))) _ fun x hx => ?_⟩
    simp only [EndWords.gens, EndWords.images, hk, hk', cond_true] at hval
    have h0 := hval 0 (by simp [annulusImages])
    have h1 := hval 1 (by simp [annulusImages])
    have h2 := hval 2 (by simp [annulusImages])
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
    rw [hM, annulusMatrixMap_signMatrix]
    rcases hx with rfl | rfl | rfl <;> rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    · rw [hm.1, hψ, h0, ← e1]
      group
    · rw [hm.2.1, hψ, h1, ← e2]
      group
    · rw [hm.2.2, hψ, h2, ← e3]
      group

/-- **An exact action has a passing test.** -/
theorem exists_endTest (hψ : ∀ u, ψ (listedVal P u) = listedVal Q (substitute f u))
    (hm : MarkedCode.IsMarkOf P w m) (hm' : MarkedCode.IsMarkOf Q w' m') {c : GenWord}
    {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : MarkedEnd.ActsExactly ψ (listedVal Q c) m m' M) :
    ∃ ds, endTest Q f ((M 0 0, M 0 1), (M 1 0, M 1 1)) w w' (c, ds) = true := by
  have hM : const ((M 0 0, M 0 1), (M 1 0, M 1 1)) = M := (Matrix.etaExpand_eq M).symm ▸ by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hval : ∀ {a b : listedGroup Q}, (listedVal Q c)⁻¹ * a * listedVal Q c = b →
      a = listedVal Q c * b * (listedVal Q c)⁻¹ := fun hab => by rw [← hab]; group
  rcases m with m | m <;> rcases m' with m' | m' <;> obtain ⟨hk, hm⟩ := hm <;>
    obtain ⟨hk', hm'⟩ := hm'
  · obtain ⟨hdet, heq⟩ := h
    have himg := listedVal_torusImages hm'.1 hm'.2 ((M 0 0, M 0 1), (M 1 0, M 1 1))
    have hdet' : (M 0 0 * M 1 1 - M 0 1 * M 1 0).natAbs = 1 := by
      rwa [← Int.isUnit_iff_natAbs_eq, ← Matrix.det_fin_two]
    obtain ⟨ds, hds⟩ := exists_conjImagesTest (Q := Q)
      (us := w'.images ((M 0 0, M 0 1), (M 1 0, M 1 1))) (vs := w.gens.map (substitute f)) c
      (by simp [EndWords.gens, EndWords.images, hk, hk', torusImages]) fun i hi => by
        simp only [EndWords.gens, EndWords.images, hk, hk', cond_false, List.map_cons,
          List.map_nil] at hi ⊢
        have hi2 : i < 2 := by simpa [torusImages] using hi
        have e := himg ⟨i, hi2⟩
        rw [show (!![M 0 0, M 0 1; M 1 0, M 1 1] : Matrix _ _ ℤ) = M from hM] at e
        rw [e]
        interval_cases i
        · rw [List.getD_cons_zero, ← hψ, ← hm.1]
          exact hval (heq _)
        · rw [List.getD_cons_succ, List.getD_cons_zero, ← hψ, ← hm.2]
          exact hval (heq _)
    exact ⟨ds, by simp [endTest, hk, hk', hdet', hds]⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨⟨s, t, rfl⟩, heq⟩ := h
    obtain ⟨e1, e2, e3⟩ := listedVal_annulusImages hm'.1 hm'.2.1 hm'.2.2 s t
    rw [annulusMatrixMap_signMatrix] at heq
    have hg : (((signMatrix s t) 0 0, (signMatrix s t) 0 1),
        ((signMatrix s t) 1 0, (signMatrix s t) 1 1)) =
          ((((s : ℤ), 0), (0, (t : ℤ))) : Constants) := by
      simp [signMatrix]
    rw [hg]
    obtain ⟨ds, hds⟩ := exists_conjImagesTest (Q := Q)
      (us := w'.images (((s : ℤ), 0), (0, (t : ℤ)))) (vs := w.gens.map (substitute f)) c
      (by simp [EndWords.gens, EndWords.images, hk, hk', annulusImages]) fun i hi => by
        simp only [EndWords.gens, EndWords.images, hk, hk', cond_true, List.map_cons,
          List.map_nil] at hi ⊢
        have hi3 : i < 3 := by simpa [annulusImages] using hi
        interval_cases i
        · rw [e1, List.getD_cons_zero, ← hψ, ← hm.1]
          exact hval (heq _)
        · rw [e2, List.getD_cons_succ, List.getD_cons_zero, ← hψ, ← hm.2.1]
          exact hval (heq _)
        · rw [e3, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero, ← hψ, ← hm.2.2]
          exact hval (heq _)
    exact ⟨ds, by simp [endTest, hk, hk', hds]⟩

section Computability

open Primrec

/-- The words of the generators of an end are primitive recursive. -/
theorem primrec_endGens : Primrec EndWords.gens :=
  Primrec.cond fst
    (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd))
      (list_cons.comp (snd.comp (snd.comp snd)) (const []))))
    (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd)) (const [])))

/-- The words of the images of an end are primitive recursive. -/
theorem primrec_endImages : Primrec₂ EndWords.images := by
  have hg : Primrec fun p : Constants × EndWords => p.1 := fst
  have hw : Primrec fun p : Constants × EndWords => p.2.2 := snd.comp snd
  exact (Primrec.cond (fst.comp snd) (primrec_annulusImages.comp (hg.pair hw) :)
    (primrec_torusImages.comp (hg.pair ((fst.comp hw).pair (fst.comp (snd.comp hw)))) :)).to₂

/-- The test of listed conjugates is primitive recursive. -/
theorem primrec_conjImagesTest :
    Primrec fun p : (Presentation × List GenWord × List GenWord) × GenWord × List Derivation =>
      conjImagesTest p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  let α := (Presentation × List GenWord × List GenWord) × GenWord × List Derivation
  have hlen : Primrec fun p : α => p.1.2.1.length := list_length.comp (fst.comp (snd.comp fst))
  have hargs : Primrec fun q : α × ℕ => ((q.1.1.1, q.1.1.2.1.getD q.2 [],
      q.1.1.2.2.getD q.2 []), (q.1.2.1, q.1.2.2.getD q.2 [])) :=
    ((fst.comp (fst.comp fst)).pair
      (((list_getD []).comp (fst.comp (snd.comp (fst.comp fst))) snd).pair
        ((list_getD []).comp (snd.comp (snd.comp (fst.comp fst))) snd))).pair
      ((fst.comp (snd.comp fst)).pair ((list_getD []).comp (snd.comp (snd.comp fst)) snd))
  exact Primrec.and.comp
    (Primrec.eq.comp hlen (list_length.comp (snd.comp (snd.comp fst)))).decide
    (NormalSurfaces.Conjugacy.primrec_all_range hlen (primrec_conjTest.comp hargs :).to₂)

/-- The test of conjugate word maps is primitive recursive. -/
theorem primrec_conjHomTest :
    Primrec fun p : ((Presentation × Presentation) × List GenWord × List GenWord) ×
        GenWord × List Derivation => conjHomTest p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  let α := ((Presentation × Presentation) × List GenWord × List GenWord) ×
    GenWord × List Derivation
  have hmap : ∀ {l : α → List GenWord}, Primrec l →
      Primrec fun p : α => (List.range p.1.1.1.1).map fun k => (l p).getD k [] := fun hl =>
    list_map (list_range.comp (fst.comp (fst.comp (fst.comp fst))))
      ((list_getD []).comp (hl.comp fst) snd).to₂
  have hQ : Primrec fun p : α => p.1.1.2 := snd.comp (fst.comp fst)
  have he : Primrec fun p : α => p.1.2.2 := snd.comp (snd.comp fst)
  have hf : Primrec fun p : α => p.1.2.1 := fst.comp (snd.comp fst)
  have hq : Primrec fun p : α => p.2 := snd
  exact (primrec_conjImagesTest.comp ((hQ.pair ((hmap he).pair (hmap hf))).pair hq) :)

/-- The test of exact actions at ends is primitive recursive. -/
theorem primrec_endTest :
    Primrec fun p : ((Presentation × List GenWord) × Constants × EndWords × EndWords) ×
        GenWord × List Derivation =>
      endTest p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
  let α := ((Presentation × List GenWord) × Constants × EndWords × EndWords) ×
    GenWord × List Derivation
  have hg : Primrec fun p : α => p.1.2.1 := fst.comp (snd.comp fst)
  have hw : Primrec fun p : α => p.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hw' : Primrec fun p : α => p.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  have hvs : Primrec fun p : α => p.1.2.2.1.gens.map (substitute p.1.1.2) :=
    list_map (primrec_endGens.comp hw)
      (primrec_substitute.comp (snd.comp (fst.comp (fst.comp fst))) snd).to₂
  have hus : Primrec fun p : α => p.1.2.2.2.images p.1.2.1 :=
    (primrec_endImages.comp hg hw' :)
  have hconj : Primrec fun p : α => conjImagesTest p.1.1.1 (p.1.2.2.2.images p.1.2.1)
      (p.1.2.2.1.gens.map (substitute p.1.1.2)) p.2 :=
    (primrec_conjImagesTest.comp (((fst.comp (fst.comp fst)).pair (hus.pair hvs)).pair snd) :)
  refine Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (fst.comp hw) (fst.comp hw')).decide
    (Primrec.eq.comp (NormalSurfaces.Conjugacy.primrec_int_natAbs.comp (int_sub.comp
      (NormalSurfaces.Conjugacy.primrec_int_mul.comp (fst.comp (fst.comp hg))
        (snd.comp (snd.comp hg)))
      (NormalSurfaces.Conjugacy.primrec_int_mul.comp (snd.comp (fst.comp hg))
        (fst.comp (snd.comp hg))))) (const 1)).decide)
    (Primrec.or.comp (Primrec.not.comp (fst.comp hw)) (Primrec.and.comp
      (Primrec.eq.comp (snd.comp (fst.comp hg)) (const 0)).decide
      (Primrec.eq.comp (fst.comp (snd.comp hg)) (const 0)).decide))) hconj

end Computability

end LowDimensionalTopology
