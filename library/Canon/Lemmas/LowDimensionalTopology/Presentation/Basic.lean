/-
Groups of finite presentations given by lists.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.WordProblem

/-!
# Listed presentations

A listed presentation is a number of generators and a list of relators in numbered generators;
in its group the generators from that number on are trivial.  Words are substituted into words,
and homomorphisms between such groups are the substitutions that send relators to trivial words.

## Main definitions

* `LowDimensionalTopology.Presentation`, `LowDimensionalTopology.listedGroup`, `LowDimensionalTopology.listedVal`.
* `LowDimensionalTopology.substitute`: words with listed images put in for the generators.

## Main results

* `LowDimensionalTopology.exists_showsTrivial_trim`, `LowDimensionalTopology.eq_one_of_showsTrivial_trim`: being
  trivial has searchable derivations.
* `LowDimensionalTopology.exists_hom_of_images`, `LowDimensionalTopology.listedVal_substitute`.
-/

open FreeGroup (mk invRev)
open NormalSurfaces.Conjugacy

namespace LowDimensionalTopology

/-- A number of generators and a list of relators. -/
abbrev Presentation : Type := ℕ × List GenWord

/-- The relators, and the generators that are not used. -/
def relations (P : Presentation) : Set (FreeGroup ℕ) :=
  relatorSet P.2 ∪ {r | ∃ k, P.1 ≤ k ∧ r = FreeGroup.of k}

/-- The group of a listed presentation. -/
abbrev listedGroup (P : Presentation) : Type := PresentedGroup (relations P)

/-- The element of a word in that group. -/
def listedVal (P : Presentation) (w : GenWord) : listedGroup P :=
  PresentedGroup.mk _ (FreeGroup.mk w)

/-- A word with the listed images put in for the generators. -/
def substitute (h : List GenWord) (w : GenWord) : GenWord :=
  w.flatMap fun p => bif p.2 then h.getD p.1 [] else invRev (h.getD p.1 [])

/-- A word without the generators that are not used. -/
def trim (n : ℕ) (w : GenWord) : GenWord :=
  w.filter fun p => decide (p.1 < n)

variable {P Q : Presentation}

/-- The empty word is the identity. -/
@[simp] theorem listedVal_nil : listedVal P [] = 1 := map_one _

/-- The value of a product of words. -/
@[simp] theorem listedVal_append (u v : GenWord) :
    listedVal P (u ++ v) = listedVal P u * listedVal P v := by
  simp [listedVal, ← FreeGroup.mul_mk]

/-- The value of an inverse word. -/
@[simp] theorem listedVal_invRev (u : GenWord) : listedVal P (invRev u) = (listedVal P u)⁻¹ := by
  simp [listedVal, ← FreeGroup.inv_mk]

/-- Every element is the value of a word. -/
theorem exists_listedVal_eq (x : listedGroup P) : ∃ w, listedVal P w = x := by
  obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ x
  exact ⟨y.toWord, by rw [listedVal, FreeGroup.mk_toWord]⟩

/-- A generator that is not used is trivial. -/
theorem listedVal_of_le {k : ℕ} (h : P.1 ≤ k) : listedVal P [(k, true)] = 1 :=
  PresentedGroup.one_of_mem (Or.inr ⟨k, h, rfl⟩)

/-- A listed relator is trivial. -/
theorem listedVal_relator {r : GenWord} (h : r ∈ P.2) : listedVal P r = 1 :=
  PresentedGroup.one_of_mem (Or.inl (List.mem_map.2 ⟨r, h, rfl⟩))

/-- A word is the product of its letters, in any homomorphic image of the free group. -/
theorem map_mk_substitute {G : Type*} [Group G] (f : GenWord → G)
    (hnil : f [] = 1) (happ : ∀ u v, f (u ++ v) = f u * f v)
    (hinv : ∀ u, f (invRev u) = (f u)⁻¹) (h : List GenWord) (w : GenWord) :
    f (substitute h w) = FreeGroup.lift (fun k => f (h.getD k [])) (mk w) := by
  induction w with
  | nil => rw [show substitute h [] = [] from rfl, hnil, ← FreeGroup.one_eq_mk, map_one]
  | cons p t ih =>
    rw [show mk (p :: t) = mk [p] * mk t from (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm,
      map_mul, ← ih, show substitute h (p :: t) = (bif p.2 then h.getD p.1 [] else
        invRev (h.getD p.1 [])) ++ substitute h t from List.flatMap_cons, happ]
    obtain ⟨k, _ | _⟩ := p <;> simp [FreeGroup.lift_mk, hinv]

/-- The value of a substituted word. -/
theorem listedVal_substitute (h : List GenWord) (w : GenWord) :
    listedVal Q (substitute h w) = FreeGroup.lift (fun k => listedVal Q (h.getD k [])) (mk w) :=
  map_mk_substitute _ listedVal_nil listedVal_append listedVal_invRev h w

/-- **Images of the generators that kill the relators give a homomorphism.** -/
theorem exists_hom_of_images (h : List GenWord) (hlen : h.length ≤ P.1)
    (hrel : ∀ r ∈ P.2, listedVal Q (substitute h r) = 1) :
    ∃ φ : listedGroup P →* listedGroup Q, ∀ w,
        φ (listedVal P w) = listedVal Q (substitute h w) := by
  have hr : ∀ r ∈ relations P, FreeGroup.lift (fun k => listedVal Q (h.getD k [])) r = 1 := by
    rintro _ (hm | ⟨k, hk, rfl⟩)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      rw [← listedVal_substitute]
      exact hrel r hr
    · rw [FreeGroup.lift_apply_of, List.getD_eq_default _ _ (hlen.trans hk), listedVal_nil]
  exact ⟨PresentedGroup.toGroup hr, fun w => (listedVal_substitute h w).symm⟩

/-- The images of the generators under a homomorphism, as words. -/
theorem exists_images (φ : listedGroup P →* listedGroup Q) :
    ∃ h : List GenWord, h.length = P.1 ∧
      ∀ w, φ (listedVal P w) = listedVal Q (substitute h w) := by
  choose u hu using fun k => exists_listedVal_eq (φ (listedVal P [(k, true)]))
  refine ⟨(List.range P.1).map u, by simp, fun w => ?_⟩
  rw [listedVal_substitute]
  refine DFunLike.congr_fun
    (FreeGroup.ext_hom (φ.comp (PresentedGroup.mk (relations P))) _ fun k => ?_) (mk w)
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  rcases lt_or_ge k P.1 with hk | hk
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range, hu]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using hk), listedVal_nil]
    exact (congrArg φ (listedVal_of_le hk)).trans (map_one φ)

/-- Dropping unused generators does not change the value. -/
theorem listedVal_trim (w : GenWord) : listedVal P (trim P.1 w) = listedVal P w := by
  induction w with
  | nil => rfl
  | cons p t ih =>
    rw [show trim P.1 (p :: t) = trim P.1 [p] ++ trim P.1 t from List.filter_append [p] t,
      show p :: t = [p] ++ t from rfl, listedVal_append, listedVal_append, ih]
    congr 1
    rcases lt_or_ge p.1 P.1 with h | h
    · simp [trim, h]
    · have hk := listedVal_of_le (P := P) h
      obtain ⟨k, _ | _⟩ := p
      · rw [show [(k, false)] = invRev [(k, true)] from rfl, listedVal_invRev, hk]
        simp [trim, invRev, Nat.not_lt.2 h]
      · simp [trim, hk, Nat.not_lt.2 h]

/-- Dropping letters is multiplicative in the free group. -/
theorem mk_trim (n : ℕ) (w : GenWord) :
    mk (trim n w) = FreeGroup.lift (fun k => if k < n then FreeGroup.of k else 1) (mk w) := by
  induction w with
  | nil => rw [show trim n [] = [] from rfl, ← FreeGroup.one_eq_mk, map_one]
  | cons p t ih =>
    rw [show mk (p :: t) = mk [p] * mk t from (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm,
      map_mul, ← ih, show trim n (p :: t) = trim n [p] ++ trim n t from List.filter_append [p] t,
      ← FreeGroup.mul_mk]
    congr 1
    obtain ⟨k, _ | _⟩ := p <;> by_cases hk : k < n <;>
      simp [trim, hk, FreeGroup.lift_mk, ← FreeGroup.one_eq_mk, FreeGroup.of, FreeGroup.inv_mk,
        invRev]

/-- A derivation of a trimmed word from trimmed relators shows that the word is trivial. -/
theorem eq_one_of_showsTrivial_trim {w : GenWord} {cert : List (GenWord × ℕ × Bool)}
    (h : showsTrivial (P.2.map (trim P.1)) (trim P.1 w) cert = true) : listedVal P w = 1 := by
  have hh : wordVal (P.2.map (trim P.1)) (trim P.1 w) = 1 := eq_one_of_showsTrivial h
  rw [wordVal, PresentedGroup.mk_eq_one_iff] at hh
  rw [← listedVal_trim, listedVal, ← MonoidHom.mem_ker]
  refine (Subgroup.normalClosure_le_normal fun r hr => ?_) hh
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr'
  exact MonoidHom.mem_ker.2 ((listedVal_trim r₀).trans (listedVal_relator hr₀))

/-- A trivial word has a derivation after trimming. -/
theorem exists_showsTrivial_trim {w : GenWord} (h : listedVal P w = 1) :
    ∃ cert, showsTrivial (P.2.map (trim P.1)) (trim P.1 w) cert = true := by
  refine exists_showsTrivial ?_
  let f : FreeGroup ℕ →* wordGroup (P.2.map (trim P.1)) :=
    (PresentedGroup.mk _).comp (FreeGroup.lift fun k => if k < P.1 then FreeGroup.of k else 1)
  have hf : ∀ u, f (mk u) = wordVal _ (trim P.1 u) := fun u => by simp [f, wordVal, mk_trim]
  rw [← hf, ← MonoidHom.mem_ker]
  rw [listedVal, PresentedGroup.mk_eq_one_iff] at h
  refine (Subgroup.normalClosure_le_normal fun r hr => ?_) h
  rcases hr with hm | ⟨k, hk, rfl⟩
  · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hm
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hf]
    exact PresentedGroup.one_of_mem
      (List.mem_map.2 ⟨_, List.mem_map.2 ⟨r₀, hr₀, rfl⟩, rfl⟩)
  · simp [f, Nat.not_lt.2 hk]

section Computability

open Primrec

/-- Substitution is primitive recursive. -/
theorem primrec_substitute : Primrec₂ substitute := by
  have hr : Primrec fun s : (List GenWord × GenWord) × (ℕ × Bool) => s.1.1.getD s.2.1 [] :=
    (list_getD []).comp (fst.comp fst) (fst.comp snd)
  exact (list_flatMap snd
    (Primrec.cond (snd.comp snd) hr (primrec_invRev.comp hr)).to₂).to₂

/-- Trimming is primitive recursive. -/
theorem primrec_trim : Primrec₂ trim := by
  have h : Primrec fun s : (ℕ × GenWord) × (ℕ × Bool) =>
      bif decide (s.2.1 < s.1.1) then [s.2] else [] :=
    Primrec.cond (Primrec.nat_lt.comp (fst.comp snd) (fst.comp fst)).decide
      (list_cons.comp snd (Primrec.const [])) (Primrec.const [])
  have h' : Primrec fun p : ℕ × GenWord =>
      p.2.flatMap fun q => bif decide (q.1 < p.1) then [q] else [] := list_flatMap snd h.to₂
  refine (h'.of_eq (g := fun p : ℕ × GenWord => trim p.1 p.2) fun p => ?_).to₂
  induction p.2 with
  | nil => rfl
  | cons q t ih =>
    simp only [trim] at ih
    by_cases hq : q.1 < p.1 <;> simp [trim, hq, ih]

end Computability

end LowDimensionalTopology
