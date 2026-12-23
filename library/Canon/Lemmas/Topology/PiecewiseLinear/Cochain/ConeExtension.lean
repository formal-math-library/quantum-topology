/-
Extending a cocycle over cones on links.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Relative

/-!
# Extension over cones

A cocycle on the faces whose points lie in a set `V` extends over further points `a`, no two of
which share a face, when it is a coboundary on the link of each in `V`: the value on a face with
the point `a` in front is that of the primitive on the rest.

## Main results

* `SimplicialCochain.coneExtend`: the extension.
* `SimplicialCochain.coboundary_coneExtend`: it is closed.
* `SimplicialCochain.exists_coneExtension`: extension when the links allow it.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex Equiv

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) {n : ℕ}

/-- The tuple lists a face of the link of `a` whose points lie in `V`. -/
def IsLinkListing (V : Set E) (a : E) (w : Fin (n + 1) → E) : Prop :=
  K.IsOrderedFace (Fin.cons a w : Fin (n + 2) → E) ∧ ∀ i, w i ∈ V

open Classical in
/-- The primitives `g a`, for `a` in `P`, cut down to the link in `V`. -/
def coneTerm (V P : Set E) (g : E → (Fin (n + 1) → E) → ℝ) (a : E) (w : Fin (n + 1) → E) : ℝ :=
  if a ∈ P ∧ IsLinkListing K V a w then g a w else 0

/-- The extension of `φ` over the points of `P` by the primitives `g`. -/
def coneExtend (V P : Set E) (φ : (Fin (n + 2) → E) → ℝ) (g : E → (Fin (n + 1) → E) → ℝ)
    (v : Fin (n + 2) → E) : ℝ :=
  φ v + ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * coneTerm K V P g (v i) (v ∘ i.succAbove)

variable {K} {V P : Set E} {φ : (Fin (n + 2) → E) → ℝ} {g : E → (Fin (n + 1) → E) → ℝ}

/-- Being in a link does not depend on the order. -/
theorem isLinkListing_comp_perm (a : E) (w : Fin (n + 1) → E) (π : Perm (Fin (n + 1))) :
    IsLinkListing K V a (w ∘ π) ↔ IsLinkListing K V a w := by
  rw [IsLinkListing, IsLinkListing,
    show (Fin.cons a (w ∘ π) : Fin (n + 2) → E) =
        (Fin.cons a w : Fin (n + 2) → E) ∘ Perm.decomposeFin.symm (0, π) by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [Perm.decomposeFin_symm_apply_zero]
      · simp [Perm.decomposeFin_symm_apply_succ],
    isOrderedFace_comp_perm]
  exact and_congr Iff.rfl ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩

variable (hφ : IsAlternating φ) (hg : ∀ a, IsAlternating (g a))
include hg

theorem isAlternating_coneTerm (a : E) : IsAlternating (coneTerm K V P g a) := by
  classical
  exact (hg a).indicator fun w π => and_congr Iff.rfl (isLinkListing_comp_perm a w π)

include hφ

/-- The extension alternates. -/
theorem isAlternating_coneExtend : IsAlternating (coneExtend K V P φ g) := fun u π => by
  simp only [coneExtend, mul_add, hφ u π, mul_sum]
  congr 1
  refine Fintype.sum_equiv π _ _ fun i => ?_
  obtain ⟨ρ, hρ, hs⟩ := exists_perm_succAbove π i
  rw [Function.comp_assoc, hρ, ← Function.comp_assoc, isAlternating_coneTerm hg,
    Function.comp_apply, ← mul_assoc, ← mul_assoc, mul_comm ((-1 : ℝ) ^ (i : ℕ)), hs]

variable (hV : ∀ x ∈ V, x ∉ P)
include hV

omit hφ hg in
/-- On tuples of points of `V` nothing changes. -/
theorem coneExtend_of_mem {v : Fin (n + 2) → E} (hv : ∀ i, v i ∈ V) :
    coneExtend K V P φ g v = φ v := by
  simp [coneExtend, coneTerm, hV _ (hv _)]

variable (h0 : ∀ v, φ v ≠ 0 → K.IsOrderedFace v ∧ ∀ i, v i ∈ V)
include h0

omit hφ hg in
/-- With a point of `P` in front the extension is the primitive. -/
theorem coneExtend_cons {a : E} (ha : a ∈ P) {w : Fin (n + 1) → E}
    (hw : IsLinkListing K V a w) : coneExtend K V P φ g (Fin.cons a w) = g a w := by
  classical
  have e0 : φ (Fin.cons a w) = 0 := by_contra fun h => hV a (by simpa using (h0 _ h).2 0) ha
  have e1 : ∀ i : Fin (n + 1), w i ∉ P := fun i => hV _ (hw.2 i)
  rw [coneExtend, e0, Fin.sum_univ_succ]
  simp [e1, coneTerm, ha, hw, Fin.succAbove_zero, Function.comp_def]

omit hφ hg hV in
/-- The extension lives on the faces whose points lie in `V` or `P`. -/
theorem of_coneExtend_ne_zero {v : Fin (n + 2) → E} (hv : coneExtend K V P φ g v ≠ 0) :
    K.IsOrderedFace v ∧ ∀ i, v i ∈ V ∪ P := by
  classical
  by_cases h : φ v = 0
  · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (by simpa [coneExtend, h] using hv)
    obtain ⟨ha, hf, hw⟩ : v i ∈ P ∧ IsLinkListing K V (v i) (v ∘ i.succAbove) := by
      by_contra hn
      exact hi (by simp [coneTerm, hn])
    refine ⟨?_, fun j => ?_⟩
    · rw [← isOrderedFace_comp_perm v i.cycleRange.symm]
      convert hf using 1
      funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · simp [Fin.cycleRange_symm_zero]
      · simp [Fin.cycleRange_symm_succ]
    · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
      · exact Or.inr ha
      · exact Or.inl (hw k)
  · exact ⟨(h0 _ h).1, fun j => Or.inl ((h0 _ h).2 j)⟩

/-- **The extension is closed.** -/
theorem coboundary_coneExtend
    (hP : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, x ∈ P → y ∈ P → x = y)
    (hc : ∀ u, K.IsOrderedFace u → (∀ i, u i ∈ V) → coboundary E (n + 1) φ u = 0)
    (hδ : ∀ a ∈ P, ∀ h : Fin (n + 2) → E, IsLinkListing K V a h →
      coboundary E n (g a) h = φ h)
    {u : Fin (n + 3) → E} (hu : K.IsOrderedFace u) (huV : ∀ i, u i ∈ V ∪ P) :
    coboundary E (n + 1) (coneExtend K V P φ g) u = 0 := by
  by_cases h : ∀ i, u i ∈ V
  · rw [coboundary_apply, ← hc u hu h, coboundary_apply]
    exact sum_congr rfl fun i _ => by rw [coneExtend_of_mem hV (v := u ∘ i.succAbove) fun j => h _]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hia : u i ∈ P := (huV i).resolve_left hi
  have hrest : ∀ k, u (i.succAbove k) ∈ V := fun k => (huV _).resolve_right fun hk =>
    Fin.succAbove_ne i k (hu.1 (hP _ hu.2 _ (by simp) _ (by simp) hk hia))
  have e : u ∘ ⇑i.cycleRange.symm = Fin.cons (u i) (u ∘ i.succAbove) := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp [Fin.cycleRange_symm_zero]
    · simp [Fin.cycleRange_symm_succ]
  have hl : IsLinkListing K V (u i) (u ∘ i.succAbove) :=
    ⟨e ▸ (isOrderedFace_comp_perm u _).2 hu, hrest⟩
  have hsub : ∀ k : Fin (n + 2), IsLinkListing K V (u i) ((u ∘ i.succAbove) ∘ k.succAbove) :=
    fun k => by
      refine ⟨?_, fun l => hrest _⟩
      convert isOrderedFace_comp hl.1 (e := (Fin.cons 0 (Fin.succ ∘ k.succAbove) :
        Fin (n + 2) → Fin (n + 3))) (Fin.cons_injective_iff.2 ⟨by simp [Fin.succ_ne_zero],
          (Fin.succ_injective _).comp Fin.succAbove_right_injective⟩) using 1
      funext l
      refine Fin.cases ?_ (fun _ => ?_) l <;> simp
  have hz := (isAlternating_coneExtend (K := K) (V := V) (P := P) hφ hg).coboundary u
    i.cycleRange.symm
  rw [e, coboundary_cons, coneExtend_of_mem hV (v := u ∘ i.succAbove) hrest,
    show coboundary E n (fun w => coneExtend K V P φ g (Fin.cons (u i) w)) (u ∘ i.succAbove) =
      coboundary E n (g (u i)) (u ∘ i.succAbove) by
        rw [coboundary_apply, coboundary_apply]
        exact sum_congr rfl fun k _ => by rw [coneExtend_cons hV h0 hia (hsub k)],
    hδ _ hia _ hl, sub_self] at hz
  rcases Int.units_eq_one_or (Perm.sign (i.cycleRange.symm : Perm (Fin (n + 3)))) with hs | hs <;>
    simp [hs] at hz <;> linarith

omit hφ hg hV h0 in
/-- A cocycle on the faces in `V` extends over `P` if it is a coboundary on each link. -/
theorem exists_coneExtension (hφ : IsAlternating φ) (hV : ∀ x ∈ V, x ∉ P)
    (h0 : ∀ v, φ v ≠ 0 → K.IsOrderedFace v ∧ ∀ i, v i ∈ V)
    (hP : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, x ∈ P → y ∈ P → x = y)
    (hc : ∀ u, K.IsOrderedFace u → (∀ i, u i ∈ V) → coboundary E (n + 1) φ u = 0)
    (hex : ∀ a ∈ P, ∃ g : (Fin (n + 1) → E) → ℝ, IsAlternating g ∧
      ∀ h, IsLinkListing K V a h → coboundary E n g h = φ h) :
    ∃ φ' : (Fin (n + 2) → E) → ℝ, IsAlternating φ' ∧
      (∀ v, φ' v ≠ 0 → K.IsOrderedFace v ∧ ∀ i, v i ∈ V ∪ P) ∧
      (∀ u, K.IsOrderedFace u → (∀ i, u i ∈ V ∪ P) → coboundary E (n + 1) φ' u = 0) ∧
      ∀ v, (∀ i, v i ∈ V) → φ' v = φ v := by
  classical
  choose G hG hG' using hex
  have hg : ∀ a, IsAlternating
      (if h : a ∈ P then G a h else (0 : (Fin (n + 1) → E) → ℝ)) := fun a => by
    split_ifs with h
    · exact hG a h
    · exact fun _ _ => by simp
  refine ⟨coneExtend K V P φ fun a => if h : a ∈ P then G a h else 0,
    isAlternating_coneExtend hφ hg, fun _ h => of_coneExtend_ne_zero h0 h,
    fun _ hu huV => coboundary_coneExtend hφ hg hV h0 hP hc (fun a ha h hl => ?_) hu huV,
    fun _ h => coneExtend_of_mem hV h⟩
  rw [dif_pos ha]
  exact hG' a ha h hl

end SimplicialCochain
