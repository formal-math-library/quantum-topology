/-
Sets given by the signs of finitely many affine functions.
-/
import Canon.Lemmas.PiecewiseLinear.Cells
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Semilinear sets

A set is semilinear if the signs of finitely many affine functions decide which points lie in it.
Such sets are closed under the logical operations, quantifiers over finite-dimensional spaces
included: one eliminates the variables one after the other.

## Main definitions

* `PiecewiseLinear.IsSemilinear S`: the set `S` is semilinear.

## Main results

* `PiecewiseLinear.IsSemilinear.exists_snd`, `PiecewiseLinear.IsSemilinear.forall_snd`: quantifiers.
-/

open Set

namespace PiecewiseLinear

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- A set is **semilinear** if the signs of finitely many affine functions decide which points lie
in it. -/
def IsSemilinear (S : Set E) : Prop :=
  ∃ Λ : Finset (E →ᵃ[ℝ] ℝ), ∀ x y, (∀ l ∈ Λ, SignType.sign (l x) = SignType.sign (l y)) →
    x ∈ S → y ∈ S

theorem isSemilinear_of_sign (l : E →ᵃ[ℝ] ℝ) (T : Set SignType) :
    IsSemilinear {x | SignType.sign (l x) ∈ T} :=
  ⟨{l}, fun _ _ h (hx : _ ∈ T) => show _ ∈ T from h l (Finset.mem_singleton_self l) ▸ hx⟩

theorem isSemilinear_pos (l : E →ᵃ[ℝ] ℝ) : IsSemilinear {x | 0 < l x} := by
  simpa [sign_eq_one_iff] using isSemilinear_of_sign l {1}

theorem isSemilinear_eq_zero (l : E →ᵃ[ℝ] ℝ) : IsSemilinear {x | l x = 0} := by
  simpa [sign_eq_zero_iff] using isSemilinear_of_sign l {0}

theorem isSemilinear_const (p : Prop) : IsSemilinear {_x : E | p} :=
  ⟨∅, fun _ _ _ h => h⟩

namespace IsSemilinear

theorem not {p : E → Prop} (h : IsSemilinear {x | p x}) : IsSemilinear {x | ¬ p x} :=
  let ⟨Λ, hΛ⟩ := h
  ⟨Λ, fun _ _ h hx hy => hx (hΛ _ _ (fun l hl => (h l hl).symm) hy)⟩

theorem and {p q : E → Prop} (hp : IsSemilinear {x | p x}) (hq : IsSemilinear {x | q x}) :
    IsSemilinear {x | p x ∧ q x} := by
  classical
  obtain ⟨Λ, hΛ⟩ := hp
  obtain ⟨Λ', hΛ'⟩ := hq
  exact ⟨Λ ∪ Λ', fun x y h hx => ⟨hΛ x y (fun l hl => h l (Finset.mem_union_left _ hl)) hx.1,
    hΛ' x y (fun l hl => h l (Finset.mem_union_right _ hl)) hx.2⟩⟩

theorem or {p q : E → Prop} (hp : IsSemilinear {x | p x}) (hq : IsSemilinear {x | q x}) :
    IsSemilinear {x | p x ∨ q x} := by
  simpa only [not_and_or, not_not] using (hp.not.and hq.not).not

theorem imp {p q : E → Prop} (hp : IsSemilinear {x | p x}) (hq : IsSemilinear {x | q x}) :
    IsSemilinear {x | p x → q x} := by
  simpa only [imp_iff_not_or] using hp.not.or hq

theorem forall_finset {ι : Type*} (s : Finset ι) {p : ι → E → Prop}
    (h : ∀ i ∈ s, IsSemilinear {x | p i x}) : IsSemilinear {x | ∀ i ∈ s, p i x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemilinear_const True
  | insert i s _ ih =>
    simpa only [Finset.forall_mem_insert] using
      (h i (Finset.mem_insert_self i s)).and (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem forall_finite {ι : Type*} [Finite ι] {p : ι → E → Prop}
    (h : ∀ i, IsSemilinear {x | p i x}) : IsSemilinear {x | ∀ i, p i x} := by
  cases nonempty_fintype ι
  simpa using forall_finset Finset.univ fun i _ => h i

theorem exists_finite {ι : Type*} [Finite ι] {p : ι → E → Prop}
    (h : ∀ i, IsSemilinear {x | p i x}) : IsSemilinear {x | ∃ i, p i x} := by
  simpa only [not_forall, not_not] using (forall_finite fun i => (h i).not).not

theorem exists_mem {ι : Type*} {s : Set ι} (hs : s.Finite) {p : ι → E → Prop}
    (h : ∀ i ∈ s, IsSemilinear {x | p i x}) : IsSemilinear {x | ∃ i ∈ s, p i x} := by
  have := hs.to_subtype
  simpa using exists_finite (p := fun (i : s) x => p i x) fun i => h i i.2

theorem preimage {S : Set F} (hS : IsSemilinear S) (a : E →ᵃ[ℝ] F) : IsSemilinear (a ⁻¹' S) := by
  classical
  obtain ⟨Λ, hΛ⟩ := hS
  exact ⟨Λ.image fun l => l.comp a, fun x y h => hΛ _ _ fun l hl =>
    h _ (Finset.mem_image_of_mem _ hl)⟩

/-- Elimination of a real variable. -/
theorem exists_real {S : Set (E × ℝ)} (h : IsSemilinear S) :
    IsSemilinear {x | ∃ t, (x, t) ∈ S} := by
  classical
  obtain ⟨Λ, hΛ⟩ := h
  let α (l : E × ℝ →ᵃ[ℝ] ℝ) : E →ᵃ[ℝ] ℝ := l.comp ((AffineMap.id ℝ E).prod (.const ℝ E 0))
  let β (l : E × ℝ →ᵃ[ℝ] ℝ) : ℝ := l.linear (0, 1)
  have key (l : E × ℝ →ᵃ[ℝ] ℝ) (x : E) (t : ℝ) : l (x, t) = α l x + t * β l := by
    have h : ((x, t) : E × ℝ) = t • ((0, 1) : E × ℝ) +ᵥ ((x, 0) : E × ℝ) := by simp
    rw [h, AffineMap.map_vadd, map_smul, smul_eq_mul, vadd_eq_add, add_comm]
    rfl
  let r (l : E × ℝ →ᵃ[ℝ] ℝ) (x : E) : ℝ := -α l x / β l
  have hr {l : E × ℝ →ᵃ[ℝ] ℝ} (hl : β l ≠ 0) (x : E) (t : ℝ) :
      SignType.sign (l (x, t)) = SignType.sign (β l) * SignType.sign (t - r l x) := by
    rw [key, ← sign_mul]
    congr 1
    simp only [r]
    field_simp
    ring
  refine ⟨Λ.image α ∪ (Λ ×ˢ Λ).image fun q => β q.1 • α q.2 - β q.2 • α q.1, fun x y h => ?_⟩
  rintro ⟨t, ht⟩
  have h0 {l} (hl : l ∈ Λ) : SignType.sign (α l x) = SignType.sign (α l y) :=
    h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
  have h1 {l m} (hl : l ∈ Λ) (hm : m ∈ Λ) (hl0 : β l ≠ 0) (hm0 : β m ≠ 0) :
      SignType.sign (r l x - r m x) = SignType.sign (r l y - r m y) := by
    have e (z : E) : r l z - r m z = (β l * β m)⁻¹ * (β l • α m - β m • α l) z := by
      simp only [r, AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, e, sign_mul, sign_mul, h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun q : _ × _ => β q.1 • α q.2 - β q.2 • α q.1) (Finset.mk_mem_product hl hm)))]
  suffices ∃ t', ∀ l ∈ Λ, β l ≠ 0 → SignType.sign (t - r l x) = SignType.sign (t' - r l y) by
    obtain ⟨t', ht'⟩ := this
    refine ⟨t', hΛ (x, t) (y, t') (fun l hl => ?_) ht⟩
    by_cases hl0 : β l = 0
    · rw [key, key, hl0, mul_zero, mul_zero, add_zero, add_zero, h0 hl]
    · rw [hr hl0, hr hl0, ht' l hl hl0]
  by_cases hm : ∃ m ∈ Λ, β m ≠ 0 ∧ r m x = t
  · obtain ⟨m, hm, hm0, rfl⟩ := hm
    exact ⟨r m y, fun l hl hl0 => h1 hm hl hm0 hl0⟩
  push Not at hm
  obtain ⟨t', hlo, hhi⟩ := Order.exists_between_finsets
    ((Λ.filter fun l => β l ≠ 0 ∧ r l x < t).image fun l => r l y)
    ((Λ.filter fun l => β l ≠ 0 ∧ t < r l x).image fun l => r l y) (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨l, ⟨hl, hl0, hlt⟩, rfl⟩ _ ⟨m, ⟨hm, hm0, hmt⟩, rfl⟩
      have := h1 hl hm hl0 hm0
      rw [sign_neg (sub_neg.2 (hlt.trans hmt)), eq_comm, sign_eq_neg_one_iff, sub_neg] at this
      exact this)
  refine ⟨t', fun l hl hl0 => ?_⟩
  rcases lt_or_gt_of_ne (hm l hl hl0) with hlt | hlt
  · rw [sign_pos (sub_pos.2 hlt), sign_pos (sub_pos.2 (hlo _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hl, hl0, hlt⟩))))]
  · rw [sign_neg (sub_neg.2 hlt), sign_neg (sub_neg.2 (hhi _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hl, hl0, hlt⟩))))]

theorem exists_pi {n : ℕ} {S : Set (E × (Fin n → ℝ))} (h : IsSemilinear S) :
    IsSemilinear {x | ∃ w, (x, w) ∈ S} := by
  induction n generalizing E with
  | zero =>
    refine Eq.subst (Set.ext fun x => ?_) (h.preimage ((AffineMap.id ℝ E).prod (.const ℝ E 0)))
    exact ⟨fun h => ⟨0, h⟩, fun ⟨w, hw⟩ => (Subsingleton.elim w 0 ▸ hw : (x, 0) ∈ S)⟩
  | succ n ih =>
    let a : (E × ℝ) × (Fin n → ℝ) →ₗ[ℝ] E × (Fin (n + 1) → ℝ) :=
      (LinearMap.fst ℝ E ℝ ∘ₗ LinearMap.fst ℝ _ _).prod (LinearMap.pi (Fin.cons
        (LinearMap.snd ℝ E ℝ ∘ₗ LinearMap.fst ℝ _ _)
        fun i => LinearMap.proj i ∘ₗ LinearMap.snd ℝ _ _))
    have ha (x : E) (t : ℝ) (w : Fin n → ℝ) : a ((x, t), w) = (x, Fin.cons t w) :=
      Prod.ext rfl (funext (Fin.cases rfl fun _ => rfl))
    refine Eq.subst (Set.ext fun x => ?_) (exists_real (ih (h.preimage a.toAffineMap)))
    refine Iff.trans ?_ (Fin.exists_fin_succ_pi (P := fun w => (x, w) ∈ S)).symm
    exact exists₂_congr fun t w => by simp [ha]

/-- Elimination of the variables of a finite-dimensional space. -/
theorem exists_snd [FiniteDimensional ℝ F] {S : Set (E × F)} (h : IsSemilinear S) :
    IsSemilinear {x | ∃ w, (x, w) ∈ S} := by
  let e : (Fin (Module.finrank ℝ F) → ℝ) ≃ₗ[ℝ] F := (Module.finBasis ℝ F).equivFun.symm
  exact Eq.subst (Set.ext fun x => e.surjective.exists.symm) (exists_pi
    (h.preimage ((LinearMap.id (R := ℝ) (M := E)).prodMap e.toLinearMap).toAffineMap))

theorem forall_snd [FiniteDimensional ℝ F] {S : Set (E × F)} (h : IsSemilinear S) :
    IsSemilinear {x | ∀ w, (x, w) ∈ S} := by
  simpa only [not_exists, mem_compl_iff, not_not] using (exists_snd (S := Sᶜ) h.not).not

theorem exists_fst [FiniteDimensional ℝ E] {S : Set (E × F)} (h : IsSemilinear S) :
    IsSemilinear {y | ∃ x, (x, y) ∈ S} :=
  exists_snd (h.preimage ((LinearMap.snd ℝ F E).prod (LinearMap.fst ℝ F E)).toAffineMap)

end IsSemilinear

/-- Equality of two affine maps. -/
theorem isSemilinear_eq [FiniteDimensional ℝ F] (a b : E →ᵃ[ℝ] F) :
    IsSemilinear {x | a x = b x} := by
  let c := Module.finBasis ℝ F
  refine Eq.subst (Set.ext fun x => ?_) (IsSemilinear.forall_finite fun i =>
    isSemilinear_eq_zero ((c.coord i).toAffineMap.comp (a - b)))
  simp [c.ext_elem_iff, sub_eq_zero]

end PiecewiseLinear
