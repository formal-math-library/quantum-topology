import Canon.Lemmas.StableHomotopy.SphereFamilyNull
import Mathlib.Topology.Order.ProjIcc

/-!
# The cone of enlarging the group is the Thom space of the trivial bundle

Let `Γ'` act transitively on the unit sphere of `ℝ^{n+1}` with stabiliser `ι Γ` of the first basis
vector, and let `f : P ≃ₜ P'` be equivariant along `ι`. The map from the Thom space of the
complements of `(n+1)`-frames over the orbits of `Γ` to that over the orbits of `Γ'` has as its
cone the Thom space of the trivial bundle `ℝ^{q+(n+1)}` over the orbits of `Γ'`: a vector of the
trivial bundle is, after moving by the group, `v + s √(1 - |v|²) b₀` with `v` orthogonal to the
frame and `s` in `[0, 1]`. This description commutes with the structure maps.

## Main statements

* `StiefelThom.coneVec_raise`: the description commutes with suspension.
* `StiefelThom.exists_coneLift`: maps out of the Thom space of the trivial bundle are the
  compatible pairs of a map on the cylinder and a map on the target.
* `StiefelThom.coneLift_unique`: such a map is determined by the pair.
-/

open Matrix Topology
open scoped unitInterval

namespace StiefelThom

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {q n : ℕ} {P P' : Type}
  {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ}

namespace Disc

/-- The point of the trivial bundle at the height `s` over a point `(p, B, v)`: the vector is
`v + s √(1 - |v|²) b₀`. -/
noncomputable def lift (f : P → P') (s : I) (x : Disc P true q (n + 1) (n + 1)) :
    Disc P' false q (n + 1) (n + 1) :=
  ⟨(f x.1.1, x.1.2.1,
    fun i => x.1.2.2 i + (s : ℝ) * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * x.1.2.1 i 0), by
    refine ⟨x.2.1, fun h => absurd h Bool.false_ne_true, ?_⟩
    have hb : ∑ i, x.1.2.1 i 0 * x.1.2.1 i 0 = 1 := by
      have h := congrFun (congrFun x.2.1 0) 0
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hv : ∑ i, x.1.2.1 i 0 * x.1.2.2 i = 0 := congrFun (x.2.2.1 rfl) 0
    have hle := x.2.2.2
    have hz := Real.mul_self_sqrt (sub_nonneg.2 hle)
    simp only [dotProduct] at hz hle ⊢
    set z := √(1 - ∑ i, x.1.2.2 i * x.1.2.2 i)
    have e : ∀ i, (x.1.2.2 i + (s : ℝ) * z * x.1.2.1 i 0) *
        (x.1.2.2 i + (s : ℝ) * z * x.1.2.1 i 0) = x.1.2.2 i * x.1.2.2 i +
          2 * (s : ℝ) * z * (x.1.2.1 i 0 * x.1.2.2 i) +
            (s : ℝ) ^ 2 * (z * z) * (x.1.2.1 i 0 * x.1.2.1 i 0) := fun i => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hb, hv, hz]
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2
      (show (s : ℝ) ^ 2 ≤ 1 by nlinarith [s.2.1, s.2.2]))]⟩

/-- The square length of the lifted vector. -/
theorem lift_dotProduct (f : P → P') (s : I) (x : Disc P true q (n + 1) (n + 1)) :
    (lift f s x).1.2.2 ⬝ᵥ (lift f s x).1.2.2 =
      x.1.2.2 ⬝ᵥ x.1.2.2 + (s : ℝ) ^ 2 * (1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by
  have hb : ∑ i, x.1.2.1 i 0 * x.1.2.1 i 0 = 1 := by
    have h := congrFun (congrFun x.2.1 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hv : ∑ i, x.1.2.1 i 0 * x.1.2.2 i = 0 := congrFun (x.2.2.1 rfl) 0
  have hz := Real.mul_self_sqrt (sub_nonneg.2 x.2.2.2)
  simp only [lift, dotProduct] at hz ⊢
  set z := √(1 - ∑ i, x.1.2.2 i * x.1.2.2 i)
  have e : ∀ i, (x.1.2.2 i + (s : ℝ) * z * x.1.2.1 i 0) *
      (x.1.2.2 i + (s : ℝ) * z * x.1.2.1 i 0) = x.1.2.2 i * x.1.2.2 i +
        2 * (s : ℝ) * z * (x.1.2.1 i 0 * x.1.2.2 i) +
          (s : ℝ) ^ 2 * (z * z) * (x.1.2.1 i 0 * x.1.2.1 i 0) := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hb, hv, hz]
  ring

/-- At the height zero the point of the trivial bundle has the vector `v`. -/
theorem lift_zero (f : P → P') (x : Disc P true q (n + 1) (n + 1)) :
    (lift f 0 x).1 = (f x.1.1, x.1.2) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  simp [lift]

/-- Lifting commutes with suspension. -/
theorem lift_raise (f : P → P') (s t : I) (x : Disc P true q (n + 1) (n + 1)) :
    lift f s (raise t x) = raise t (lift f s x) := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  have hz : √(1 - (raise t x).1.2.2 ⬝ᵥ (raise t x).1.2.2) =
      √(1 - (2 * (t : ℝ) - 1) ^ 2) * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by
    rw [raise_dotProduct, ← Real.sqrt_mul ht]
    congr 1
    ring
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
  change (raise t x).1.2.2 i + (s : ℝ) * √(1 - (raise t x).1.2.2 ⬝ᵥ (raise t x).1.2.2) *
      snocRow x.1.2.1 i 0 =
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) *
      (x.1.2.2 i + (s : ℝ) * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * x.1.2.1 i 0)) (2 * (t : ℝ) - 1) i
  rw [hz]
  change snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) i + _ = _
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp; ring
  · simp; ring

variable [MulAction Γ P] [MulAction Γ' P'] {ρ₁ : Γ →* orthogonalGroup (Fin (n + 1)) ℝ}

/-- Lifting commutes with the groups. -/
theorem lift_smul (H : IsSphereQuotient ι ρ ρ') (hρ : ∀ γ, ρ₁ γ = ρ' (ι γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = ι γ • f p) (s : I) (γ : Γ) (x : Disc P true q (n + 1) (n + 1)) :
    lift f s (smul ρ₁ γ x) = smul ρ' (ι γ) (lift f s x) := by
  have h : (ρ₁ γ⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ⁻¹) := by
    rw [hρ, H.map_eq]
  refine Subtype.ext (Prod.ext (hf γ _) (Prod.ext ?_ ?_))
  · change x.1.2.1 * (ρ₁ γ⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = x.1.2.1 * _
    rw [hρ, map_inv ι]
  · funext i
    change x.1.2.2 i + (s : ℝ) * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) *
      (x.1.2.1 * (ρ₁ γ⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i 0 = _
    rw [h]
    simp [lift, smul, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Lifting is continuous. -/
theorem continuous_lift [TopologicalSpace P] [TopologicalSpace P'] {f : P → P'}
    (hf : Continuous f) :
    Continuous fun p : I × Disc P true q (n + 1) (n + 1) => lift f p.1 p.2 := by
  have hval : Continuous fun p : I × Disc P true q (n + 1) (n + 1) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk ((hf.comp hval.fst).prodMk (hval.snd.fst.prodMk
    (continuous_pi fun i => ?_))) _
  exact ((continuous_apply i).comp hval.snd.snd).add
    (((continuous_subtype_val.comp continuous_fst).mul (Real.continuous_sqrt.comp
      (continuous_const.sub (hval.snd.snd.dotProduct hval.snd.snd)))).mul
        (hval.snd.fst.matrix_elem i 0))

/-- The coefficient along `b₀` of the vector of an aligned point. -/
def height₀ (y : Disc P' false q (n + 1) (n + 1)) : ℝ :=
  (y.1.2.1ᵀ *ᵥ y.1.2.2) 0

/-- A point of the trivial bundle whose vector is `v + a b₀` with `a ≥ 0` and `v` orthogonal to
the frame. -/
def IsSplit (y : Disc P' false q (n + 1) (n + 1)) : Prop :=
  0 ≤ height₀ y ∧ ∀ j : Fin n, (y.1.2.1ᵀ *ᵥ y.1.2.2) j.succ = 0

/-- The orthogonal part of the vector of a split point, as a point of the complement bundle. -/
def splitPart (g : P' → P) (y : {y : Disc P' false q (n + 1) (n + 1) // IsSplit y}) :
    Disc P true q (n + 1) (n + 1) :=
  ⟨(g y.1.1.1, y.1.1.2.1, fun i => y.1.1.2.2 i - height₀ y.1 * y.1.1.2.1 i 0), by
    have hb : ∀ j k, ∑ i, y.1.1.2.1 i j * y.1.1.2.1 i k = if j = k then 1 else 0 := fun j k => by
      have h := congrFun (congrFun y.1.2.1 j) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have ha : ∑ i, y.1.1.2.1 i 0 * y.1.1.2.2 i = height₀ y.1 := rfl
    refine ⟨y.1.2.1, fun _ => funext fun j => ?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sub,
        Finset.sum_sub_distrib, mul_left_comm (y.1.1.2.1 _ j), ← Finset.mul_sum, hb]
      induction j using Fin.cases with
      | zero => simp [ha]
      | succ j =>
        have := y.2.2 j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at this
        simp [this, Fin.succ_ne_zero]
    · have hle := y.1.2.2.2
      simp only [dotProduct] at hle ⊢
      have e : ∀ i, (y.1.1.2.2 i - height₀ y.1 * y.1.1.2.1 i 0) *
          (y.1.1.2.2 i - height₀ y.1 * y.1.1.2.1 i 0) = y.1.1.2.2 i * y.1.1.2.2 i -
            2 * height₀ y.1 * (y.1.1.2.1 i 0 * y.1.1.2.2 i) +
              height₀ y.1 ^ 2 * (y.1.1.2.1 i 0 * y.1.1.2.1 i 0) := fun i => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hb, ha,
        if_true]
      nlinarith⟩

/-- The square length of the orthogonal part. -/
theorem splitPart_dotProduct (g : P' → P)
    (y : {y : Disc P' false q (n + 1) (n + 1) // IsSplit y}) :
    (splitPart g y).1.2.2 ⬝ᵥ (splitPart g y).1.2.2 =
      y.1.1.2.2 ⬝ᵥ y.1.1.2.2 - height₀ y.1 ^ 2 := by
  have hb : ∑ i, y.1.1.2.1 i 0 * y.1.1.2.1 i 0 = 1 := by
    have h := congrFun (congrFun y.1.2.1 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have ha : ∑ i, y.1.1.2.1 i 0 * y.1.1.2.2 i = height₀ y.1 := rfl
  simp only [splitPart, dotProduct]
  have e : ∀ i, (y.1.1.2.2 i - height₀ y.1 * y.1.1.2.1 i 0) *
      (y.1.1.2.2 i - height₀ y.1 * y.1.1.2.1 i 0) = y.1.1.2.2 i * y.1.1.2.2 i -
        2 * height₀ y.1 * (y.1.1.2.1 i 0 * y.1.1.2.2 i) +
          height₀ y.1 ^ 2 * (y.1.1.2.1 i 0 * y.1.1.2.1 i 0) := fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hb, ha]
  ring

/-- The height of a split point relative to what is left by the orthogonal part. -/
noncomputable def splitTime (y : Disc P' false q (n + 1) (n + 1)) : I :=
  Set.projIcc 0 1 zero_le_one (height₀ y / √(1 - y.1.2.2 ⬝ᵥ y.1.2.2 + height₀ y ^ 2))

/-- The split points form a closed set. -/
theorem isClosed_isSplit [TopologicalSpace P'] :
    IsClosed {y : Disc P' false q (n + 1) (n + 1) | IsSplit y} := by
  have hc : Continuous fun y : Disc P' false q (n + 1) (n + 1) => y.1.2.1ᵀ *ᵥ y.1.2.2 :=
    Continuous.matrix_mulVec continuous_subtype_val.snd.fst.matrix_transpose
      continuous_subtype_val.snd.snd
  have h : {y : Disc P' false q (n + 1) (n + 1) | IsSplit y} =
      {y | 0 ≤ (y.1.2.1ᵀ *ᵥ y.1.2.2) 0} ∩
        ⋂ j : Fin n, {y | (y.1.2.1ᵀ *ᵥ y.1.2.2) j.succ = 0} := by
    ext y
    simp [IsSplit, height₀]
  rw [h]
  exact (isClosed_le continuous_const ((continuous_apply 0).comp hc)).inter
    (isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply j.succ).comp hc) continuous_const)

end Disc

section Cone

variable [MulAction Γ P] [MulAction Γ' P'] [TopologicalSpace P] [TopologicalSpace P']
  {ρ₁ : Γ →* orthogonalGroup (Fin (n + 1)) ℝ} (H : IsSphereQuotient ι ρ ρ')
  (hρ : ∀ γ, ρ₁ γ = ρ' (ι γ)) {f : P ≃ₜ P'} (hf : ∀ γ p, f (γ • p) = ι γ • f p)

include H hρ hf in
/-- Lifts of equal classes have equal classes. -/
theorem Space.mk_lift_rel (s : I) (a b : Disc P true q (n + 1) (n + 1) ⊕ Unit) (h : Rel ρ₁ a b) :
    Sum.elim (fun x => Space.mk ρ' (Disc.lift f s x)) (fun _ => Space.base ρ') a =
      Sum.elim (fun x => Space.mk ρ' (Disc.lift f s x)) (fun _ => Space.base ρ') b := by
  have hc : ∀ d : Disc P true q (n + 1) (n + 1) ⊕ Unit, IsCollapsed d →
      Sum.elim (fun x => Space.mk ρ' (Disc.lift f s x)) (fun _ => Space.base ρ') d =
        Space.base ρ' := by
    rintro (x | u) hd
    · refine Space.mk_eq_base ?_
      have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := hd
      rw [Disc.lift_dotProduct, hx]
      ring
    · rfl
  rcases h with h | ⟨γ, rfl⟩
  · rw [hc a h.1, hc b h.2]
  · rcases a with x | u
    · exact ((congrArg (Space.mk ρ') (Disc.lift_smul H hρ hf s γ x)).trans
        (Space.mk_smul _ _)).symm
    · rfl

/-- The cylinder on the source as a part of the Thom space of the trivial bundle. -/
noncomputable def coneVec : C(I × Space ρ₁ P true (n + 1) q, Space ρ' P' false (n + 1) q) :=
  ⟨fun p => Quotient.lift (Sum.elim (fun x => Space.mk ρ' (Disc.lift f p.1 x))
      fun _ => Space.base ρ') (Space.mk_lift_rel H hρ hf p.1) p.2, by
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
    refine ((((Space.continuous_mk ρ').comp (Disc.continuous_lift f.continuous)).sumElim
      (continuous_const (y := Space.base ρ'))).comp
        (Homeomorph.prodSumDistrib : I × (Disc P true q (n + 1) (n + 1) ⊕ Unit) ≃ₜ _).continuous
      ).congr ?_
    rintro ⟨t, x | u⟩ <;> rfl⟩

/-- The inclusion of the complement bundle in the trivial bundle, on Thom spaces. -/
noncomputable def complementIncl :
    C(Space ρ' P' true (n + 1) q, Space ρ' P' false (n + 1) q) :=
  ⟨Quotient.map' (Sum.map (fun x => ⟨x.1, x.2.1, fun h => absurd h Bool.false_ne_true, x.2.2.2⟩) id)
    (by
      rintro a b (h | ⟨γ, rfl⟩)
      · refine Or.inl ⟨?_, ?_⟩
        · rcases a with x | u
          · exact h.1
          · trivial
        · rcases b with x | u
          · exact h.2
          · trivial
      · refine Or.inr ⟨γ, ?_⟩
        rcases a with x | u <;> rfl),
    Continuous.quotient_map' ((Continuous.subtype_mk continuous_subtype_val _).sumMap
      continuous_id) _⟩

/-- The cylinder part commutes with the structure maps. -/
theorem coneVec_raise (s t : I) (z : Space ρ₁ P true (n + 1) q) :
    coneVec H hρ hf (s, Space.structFun ρ₁ (t, z)) =
      Space.structFun ρ' (t, coneVec H hρ hf (s, z)) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Disc.lift_raise _ s t x)
    · rfl

omit [MulAction Γ P] [TopologicalSpace P] in
/-- The inclusion commutes with the structure maps. -/
theorem complementIncl_raise (t : I) (z : Space ρ' P' true (n + 1) q) :
    complementIncl (Space.structFun ρ' (t, z)) = Space.structFun ρ' (t, complementIncl z) := by
  induction z using Quotient.inductionOn with
  | _ a => rcases a with x | u <;> rfl

/-- At the height zero the cylinder meets the inclusion. -/
theorem coneVec_zero (z : Space ρ₁ P true (n + 1) q) :
    coneVec H hρ hf (0, z) =
      complementIncl (Space.map (φ := ι) (fun γ => (hρ γ).symm) hf z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Subtype.ext (Disc.lift_zero _ x))
    · rfl

/-- At the height one and over the base point the cylinder is the base point. -/
theorem coneVec_end (s : I) (z : Space ρ₁ P true (n + 1) q) (h : s = 1 ∨ z = Space.base ρ₁) :
    coneVec H hρ hf (s, z) = Space.base ρ' := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · rcases h with rfl | h
      · refine Space.mk_eq_base ?_
        rw [Disc.lift_dotProduct]
        simp
      · refine (Space.mk_lift_rel H hρ hf s (Sum.inl x) (Sum.inr ()) (Quotient.exact h)).trans ?_
        rfl
    · rfl

include H hρ hf in
/-- Every point of the Thom space of the trivial bundle comes from the cylinder or is the base
point. -/
theorem exists_coneVec_eq (z : Space ρ' P' false (n + 1) q) :
    z = Space.base ρ' ∨ ∃ s w, coneVec H hρ hf (s, w) = z := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · obtain ⟨g, hg₀, hg⟩ := H.exists_aligned (Disc.coef x)
      rw [← Disc.coef_smul] at hg₀ hg
      let y : {y : Disc P' false q (n + 1) (n + 1) // Disc.IsSplit y} :=
        ⟨Disc.smul ρ' g x, hg₀, hg⟩
      by_cases hy : y.1.1.2.2 ⬝ᵥ y.1.1.2.2 = 1
      · left
        exact (Space.mk_smul g x).symm.trans (Space.mk_eq_base hy)
      refine Or.inr ⟨Disc.splitTime y.1, Space.mk ρ₁ (Disc.splitPart f.symm y), ?_⟩
      refine Eq.trans ?_ (Space.mk_smul g x)
      refine congrArg (Space.mk ρ') (Subtype.ext (Prod.ext (f.apply_symm_apply _)
        (Prod.ext rfl (funext fun i => ?_))))
      change y.1.1.2.2 i - Disc.height₀ y.1 * y.1.1.2.1 i 0 + (Disc.splitTime y.1 : ℝ) *
        √(1 - (Disc.splitPart f.symm y).1.2.2 ⬝ᵥ (Disc.splitPart f.symm y).1.2.2) *
          y.1.1.2.1 i 0 = y.1.1.2.2 i
      have hlt : y.1.1.2.2 ⬝ᵥ y.1.1.2.2 < 1 := lt_of_le_of_ne y.1.2.2.2 hy
      have hz : 0 < 1 - y.1.1.2.2 ⬝ᵥ y.1.1.2.2 + Disc.height₀ y.1 ^ 2 := by nlinarith
      have hle : Disc.height₀ y.1 ≤ √(1 - y.1.1.2.2 ⬝ᵥ y.1.1.2.2 + Disc.height₀ y.1 ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      rw [Disc.splitPart_dotProduct, show 1 - (y.1.1.2.2 ⬝ᵥ y.1.1.2.2 - Disc.height₀ y.1 ^ 2) =
        1 - y.1.1.2.2 ⬝ᵥ y.1.1.2.2 + Disc.height₀ y.1 ^ 2 by ring, Disc.splitTime,
        Set.projIcc_of_mem _ ⟨div_nonneg y.2.1 (Real.sqrt_nonneg _),
          (div_le_one (Real.sqrt_pos.2 hz)).2 hle⟩, div_mul_cancel₀ _ (Real.sqrt_pos.2 hz).ne']
      ring
    · exact Or.inl rfl

variable {W : Type*} [TopologicalSpace W]

omit [TopologicalSpace W] in
include H hρ hf in
/-- Two maps out of the Thom space of the trivial bundle that agree on the cylinder and at the
base point are equal. -/
theorem coneLift_unique {k k' : Space ρ' P' false (n + 1) q → W}
    (hb : k (Space.base ρ') = k' (Space.base ρ'))
    (h : ∀ s w, k (coneVec H hρ hf (s, w)) = k' (coneVec H hρ hf (s, w))) : k = k' := by
  funext z
  rcases exists_coneVec_eq H hρ hf z with rfl | ⟨s, w, rfl⟩
  · exact hb
  · exact h s w

include H hρ hf in
/-- A compatible pair of a map on the cylinder and a map on the target extends to the Thom space
of the trivial bundle, for a compact group `Γ'` acting continuously. -/
theorem exists_coneLift [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P']
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (g : C(I × Space ρ₁ P true (n + 1) q, W)) (t : C(Space ρ' P' true (n + 1) q, W))
    (h₀ : ∀ z, g (0, z) = t (Space.map (φ := ι) (fun γ => (hρ γ).symm) hf z))
    (h₁ : ∀ z, g (1, z) = t (Space.base ρ')) (hb : ∀ s, g (s, Space.base ρ₁) = t (Space.base ρ')) :
    ∃ k : C(Space ρ' P' false (n + 1) q, W),
      (∀ s z, k (coneVec H hρ hf (s, z)) = g (s, z)) ∧ ∀ z, k (complementIncl z) = t z := by
  let Y := {y : Disc P' false q (n + 1) (n + 1) // Disc.IsSplit y}
  let val : Y → W := fun y =>
    g (Disc.splitTime y.1, Space.mk ρ₁ (Disc.splitPart f.symm y))
  -- the value is continuous on split points
  have hpart : Continuous fun y : Y => Space.mk ρ₁ (Disc.splitPart f.symm y) := by
    have hval : Continuous fun y : Y => y.1.1 := continuous_subtype_val.comp continuous_subtype_val
    have hh : Continuous fun y : Y => Disc.height₀ y.1 :=
      (continuous_apply 0).comp (hval.snd.fst.matrix_transpose.matrix_mulVec hval.snd.snd)
    exact (Space.continuous_mk ρ₁).comp (Continuous.subtype_mk
      ((f.symm.continuous.comp hval.fst).prodMk (hval.snd.fst.prodMk (continuous_pi fun i =>
        ((continuous_apply i).comp hval.snd.snd).sub (hh.mul (hval.snd.fst.matrix_elem i 0))))) _)
  have hvalc : Continuous val := by
    rw [continuous_iff_continuousAt]
    intro y
    have hval : Continuous fun y : Y => y.1.1 := continuous_subtype_val.comp continuous_subtype_val
    have hh : Continuous fun y : Y => Disc.height₀ y.1 :=
      (continuous_apply 0).comp (hval.snd.fst.matrix_transpose.matrix_mulVec hval.snd.snd)
    have hd : Continuous fun y : Y =>
        √(1 - y.1.1.2.2 ⬝ᵥ y.1.1.2.2 + Disc.height₀ y.1 ^ 2) :=
      Real.continuous_sqrt.comp
        ((continuous_const.sub (hval.snd.snd.dotProduct hval.snd.snd)).add (hh.pow 2))
    by_cases hy : √(1 - y.1.1.2.2 ⬝ᵥ y.1.1.2.2 + Disc.height₀ y.1 ^ 2) = 0
    · have hbase : Space.mk ρ₁ (Disc.splitPart f.symm y) = Space.base ρ₁ := by
        refine Space.mk_eq_base ?_
        have h1 := y.1.2.2.2
        have h2 : 0 ≤ Disc.height₀ y.1 ^ 2 := sq_nonneg _
        have h3 := Real.sqrt_eq_zero'.1 hy
        rw [Disc.splitPart_dotProduct]
        linarith
      rw [ContinuousAt, show val y = t (Space.base ρ') from
        (congrArg (fun w => g (_, w)) hbase).trans (hb _)]
      intro U hU
      rw [Filter.mem_map]
      obtain ⟨O, hOU, hO, hmem⟩ := mem_nhds_iff.1 hU
      obtain ⟨u, v, hu, hv, hIu, hyv, huv⟩ := generalized_tube_lemma isCompact_univ
        (isCompact_singleton (x := Space.mk ρ₁ (Disc.splitPart f.symm y)))
        (hO.preimage g.continuous) (by
          rintro ⟨s, w⟩ ⟨-, hw⟩
          obtain rfl : w = _ := hw
          show g (s, _) ∈ O
          rw [hbase, hb]
          exact hmem)
      filter_upwards [hpart.continuousAt.preimage_mem_nhds (hv.mem_nhds (hyv rfl))] with y' hy'
      exact hOU (huv ⟨hIu (Set.mem_univ _), hy'⟩)
    · exact g.continuous.continuousAt.comp
        (((continuous_projIcc.continuousAt).comp (hh.continuousAt.div hd.continuousAt hy)).prodMk
          hpart.continuousAt)
  -- the value does not depend on the split point of an orbit
  have hind : ∀ (k : Γ') (y y' : Y), Disc.smul ρ' k y.1 = y'.1 → val y = val y' := by
    intro k y y' hk
    rcases y.2.1.lt_or_eq with hpos | hzero
    · have hc : y'.1.1.2.1ᵀ *ᵥ y'.1.1.2.2 = (ρ' k).1 *ᵥ (y.1.1.2.1ᵀ *ᵥ y.1.1.2.2) := by
        rw [← hk]
        exact Disc.coef_smul ρ' k y.1
      have h00 : (ρ' k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
        refine apply_zero_zero_eq_one (ρ' k).2 hpos y.2.2 ?_ ?_
        · exact hc ▸ y'.2.1
        · exact hc ▸ y'.2.2
      obtain ⟨γ, rfl⟩ := H.mem_range k h00
      have hh : Disc.height₀ y'.1 = Disc.height₀ y.1 := by
        rw [← hk]
        change Disc.coef (Disc.smul ρ' (ι γ) y.1) 0 = Disc.coef y.1 0
        rw [Disc.coef_smul, H.map_eq]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hw : y'.1.1.2.2 = y.1.1.2.2 := by
        rw [← hk]
        rfl
      have e : Disc.splitPart f.symm y' = Disc.smul ρ₁ γ (Disc.splitPart f.symm y) := by
        refine Subtype.ext (Prod.ext (f.injective ?_) (Prod.ext ?_ (funext fun i => ?_)))
        · change f (f.symm y'.1.1.1) = f (γ • f.symm y.1.1.1)
          rw [hf, f.apply_symm_apply, f.apply_symm_apply, ← hk]
          rfl
        · change y'.1.1.2.1 = y.1.1.2.1 * (ρ₁ γ⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          rw [hρ, map_inv ι, ← hk]
          rfl
        · change y'.1.1.2.2 i - Disc.height₀ y'.1 * y'.1.1.2.1 i 0 =
            y.1.1.2.2 i - Disc.height₀ y.1 * y.1.1.2.1 i 0
          have hcol : y'.1.1.2.1 i 0 = y.1.1.2.1 i 0 := by
            rw [← hk]
            change (y.1.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i 0 = _
            rw [← map_inv ι, H.map_eq]
            exact (by simp [Matrix.mul_apply, Fin.sum_univ_succ] :
              ∀ (B : Matrix (Fin q ⊕ Fin (n + 1)) (Fin (n + 1)) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
                (B * succDiag R) i 0 = B i 0) _ _
          rw [hw, hh, hcol]
      show g (_, _) = g (_, _)
      rw [e, Space.mk_smul, Disc.splitTime, Disc.splitTime, hh, hw]
    · have hc : y.1.1.2.1ᵀ *ᵥ y.1.1.2.2 = 0 := funext fun i => by
        induction i using Fin.cases with
        | zero => exact hzero.symm
        | succ j => exact y.2.2 j
      have hc' : y'.1.1.2.1ᵀ *ᵥ y'.1.1.2.2 = 0 := by
        rw [← hk]
        refine (Disc.coef_smul ρ' k y.1).trans ?_
        rw [show Disc.coef y.1 = 0 from hc, Matrix.mulVec_zero]
      have key : ∀ (y : Y) (hc : y.1.1.2.1ᵀ *ᵥ y.1.1.2.2 = 0),
          val y = t (Space.mk ρ' ⟨y.1.1, y.1.2.1, fun _ => hc, y.1.2.2.2⟩) := by
        intro y hc
        have h0 : Disc.height₀ y.1 = 0 := congrFun hc 0
        have hs : Disc.splitTime y.1 = 0 := by
          rw [Disc.splitTime, h0, zero_div]
          exact Set.projIcc_left _
        show g (_, _) = _
        rw [hs, h₀]
        refine congrArg (fun x => t (Space.mk ρ' x)) (Subtype.ext ?_)
        refine Prod.ext (f.apply_symm_apply _) (Prod.ext rfl (funext fun i => ?_))
        change y.1.1.2.2 i - Disc.height₀ y.1 * y.1.1.2.1 i 0 = y.1.1.2.2 i
        rw [h0, zero_mul, sub_zero]
      rw [key y hc, key y' hc']
      refine congrArg t ((Space.mk_smul (ρ := ρ') k _).symm.trans
        (congrArg (Space.mk ρ') (Subtype.ext ?_)))
      have e : (Disc.smul ρ' k y.1).1 = y'.1.1 := congrArg Subtype.val hk
      exact e
  have hsplit : ∀ x : Disc P' false q (n + 1) (n + 1),
      ∃ k : Γ', Disc.IsSplit (Disc.smul ρ' k x) := fun x => by
    obtain ⟨k, hk₀, hk⟩ := H.exists_aligned (Disc.coef x)
    rw [← Disc.coef_smul] at hk₀ hk
    exact ⟨k, hk₀, hk⟩
  let onDisc : Disc P' false q (n + 1) (n + 1) → W := fun x =>
    val ⟨Disc.smul ρ' (hsplit x).choose x, (hsplit x).choose_spec⟩
  have honDisc : ∀ x k (hk : Disc.IsSplit (Disc.smul ρ' k x)),
      onDisc x = val ⟨Disc.smul ρ' k x, hk⟩ := fun x k hk =>
    hind (k * (hsplit x).choose⁻¹) _ _ (by rw [← Disc.smul_mul, inv_mul_cancel_right])
  have hone : ∀ x, x.1.2.2 ⬝ᵥ x.1.2.2 = 1 → onDisc x = t (Space.base ρ') := by
    intro x hx
    set y : Y := ⟨_, (hsplit x).choose_spec⟩
    have hy : y.1.1.2.2 ⬝ᵥ y.1.1.2.2 = 1 := hx
    show g (_, _) = _
    rcases y.2.1.lt_or_eq with hpos | hzero
    · have hs : Disc.splitTime y.1 = 1 := by
        rw [Disc.splitTime, hy, sub_self, zero_add, Real.sqrt_sq hpos.le, div_self hpos.ne']
        exact Set.projIcc_right _
      rw [hs, h₁]
    · rw [Space.mk_eq_base, hb]
      rw [Disc.splitPart_dotProduct, hy, ← hzero]
      ring
  let K : Space ρ' P' false (n + 1) q → W :=
    Quotient.lift (Sum.elim onDisc fun _ => t (Space.base ρ')) (by
      rintro a b (⟨ha, hb'⟩ | ⟨k, rfl⟩)
      · have hc : ∀ d : Disc P' false q (n + 1) (n + 1) ⊕ Unit, IsCollapsed d →
            Sum.elim onDisc (fun _ => t (Space.base ρ')) d = t (Space.base ρ') := by
          rintro (x | u) hd
          · exact hone x hd
          · rfl
        rw [hc a ha, hc b hb']
      · rcases a with x | u
        · have hh : Disc.IsSplit
              (Disc.smul ρ' ((hsplit (Disc.smul ρ' k x)).choose * k) x) := by
            rw [Disc.smul_mul]
            exact (hsplit _).choose_spec
          refine (honDisc x _ hh).trans (congrArg val (Subtype.ext ?_))
          exact Disc.smul_mul ρ' _ k x
        · rfl)
  have hdisc : Continuous onDisc := by
    have hE : IsClosed
        {p : Γ' × Disc P' false q (n + 1) (n + 1) | Disc.IsSplit (Disc.smul ρ' p.1 p.2)} :=
      Disc.isClosed_isSplit.preimage (Disc.continuous_smul ρ' hρ')
    have hπ : IsQuotientMap fun e :
        {p : Γ' × Disc P' false q (n + 1) (n + 1) | Disc.IsSplit (Disc.smul ρ' p.1 p.2)} =>
          e.1.2 := by
      refine IsClosedMap.isQuotientMap ?_ (continuous_snd.comp continuous_subtype_val) ?_
      · exact isClosedMap_snd_of_compactSpace.comp hE.isClosedEmbedding_subtypeVal.isClosedMap
      · intro x
        obtain ⟨k, hk⟩ := hsplit x
        exact ⟨⟨(k, x), hk⟩, rfl⟩
    rw [hπ.continuous_iff]
    refine Continuous.congr ?_ fun e => (honDisc e.1.2 e.1.1 e.2).symm
    exact hvalc.comp (Continuous.subtype_mk
      ((Disc.continuous_smul ρ' hρ').comp continuous_subtype_val) _)
  refine ⟨⟨K, (hdisc.sumElim continuous_const).quotient_lift _⟩, fun s z => ?_, fun z => ?_⟩
  · induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · show onDisc (Disc.lift f s x) = g (s, Space.mk ρ₁ x)
        have hb0 : ∑ i, x.1.2.1 i 0 * x.1.2.1 i 0 = 1 := by
          have h := congrFun (congrFun x.2.1 0) 0
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        set z := √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) with hz
        have hco : (Disc.lift f s x).1.2.1ᵀ *ᵥ (Disc.lift f s x).1.2.2 =
            fun j => if j = 0 then (s : ℝ) * z else 0 := by
          funext j
          have hv : ∑ i, x.1.2.1 i j * x.1.2.2 i = 0 := congrFun (x.2.2.1 rfl) j
          have hbj : ∑ i, x.1.2.1 i j * x.1.2.1 i 0 = if j = 0 then 1 else 0 := by
            have h := congrFun (congrFun x.2.1 j) 0
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          simp only [Disc.lift, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_add,
            Finset.sum_add_distrib, mul_left_comm (x.1.2.1 _ j), ← Finset.mul_sum, hv, hbj]
          simp only [dotProduct] at hz
          rw [← hz]
          split_ifs <;> simp
        have hh : Disc.IsSplit (Disc.smul ρ' 1 (Disc.lift f s x)) := by
          rw [Disc.smul_one]
          refine ⟨?_, fun j => ?_⟩
          · rw [Disc.height₀, hco]
            simpa using mul_nonneg s.2.1 (Real.sqrt_nonneg _)
          · rw [hco]
            simp [Fin.succ_ne_zero]
        rw [honDisc _ 1 hh]
        have ha : Disc.height₀ (Disc.smul ρ' 1 (Disc.lift f s x)) = (s : ℝ) * z := by
          rw [Disc.smul_one, Disc.height₀, hco]
          simp
        have hpart' : Disc.splitPart f.symm ⟨_, hh⟩ = x := by
          refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_)))
          · change f.symm (Disc.smul ρ' 1 (Disc.lift f s x)).1.1 = x.1.1
            rw [Disc.smul_one]
            exact f.symm_apply_apply _
          · change (Disc.smul ρ' 1 (Disc.lift f s x)).1.2.1 = x.1.2.1
            rw [Disc.smul_one]
            rfl
          · change (Disc.smul ρ' 1 (Disc.lift f s x)).1.2.2 i -
              Disc.height₀ (Disc.smul ρ' 1 (Disc.lift f s x)) *
                (Disc.smul ρ' 1 (Disc.lift f s x)).1.2.1 i 0 = x.1.2.2 i
            rw [ha, Disc.smul_one]
            simp only [Disc.lift]
            ring
        show g (_, _) = _
        rw [hpart']
        rcases eq_or_ne z 0 with hz0 | hz0
        · have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
            have := Real.sqrt_eq_zero'.1 hz0
            linarith [x.2.2.2]
          rw [Space.mk_eq_base hx, hb, hb]
        · congr 2
          refine Subtype.ext ?_
          rw [Disc.splitTime, ha]
          have hw : (Disc.smul ρ' 1 (Disc.lift f s x)).1.2.2 = (Disc.lift f s x).1.2.2 := rfl
          simp only [hw]
          rw [Disc.lift_dotProduct,
            show 1 - (x.1.2.2 ⬝ᵥ x.1.2.2 + (s : ℝ) ^ 2 * (1 - x.1.2.2 ⬝ᵥ x.1.2.2)) +
              ((s : ℝ) * z) ^ 2 = z * z by
              rw [hz, mul_pow, Real.sq_sqrt (sub_nonneg.2 x.2.2.2),
                Real.mul_self_sqrt (sub_nonneg.2 x.2.2.2)]
              ring,
            Real.sqrt_mul_self (Real.sqrt_nonneg _), mul_div_assoc, div_self hz0, mul_one,
            Set.projIcc_of_mem _ s.2]
      · exact (hb s).symm
  · induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · show onDisc ⟨x.1, _⟩ = t (Space.mk ρ' x)
        have hc : (x.1.2.1ᵀ *ᵥ x.1.2.2) = 0 := x.2.2.1 rfl
        let x₀ : Disc P' false q (n + 1) (n + 1) :=
          ⟨x.1, x.2.1, fun h => absurd h Bool.false_ne_true, x.2.2.2⟩
        have hh : Disc.IsSplit (Disc.smul ρ' 1 x₀) := by
          rw [Disc.smul_one]
          exact ⟨le_of_eq (congrFun hc 0).symm, fun j => congrFun hc j.succ⟩
        rw [honDisc x₀ 1 hh]
        have hs : Disc.splitTime (Disc.smul ρ' 1 x₀) = 0 := by
          rw [Disc.smul_one, Disc.splitTime, show Disc.height₀ x₀ = 0 from congrFun hc 0,
            zero_div]
          exact Set.projIcc_left _
        show g (_, _) = _
        rw [hs, h₀]
        refine congrArg (fun y => t (Space.mk ρ' y)) (Subtype.ext ?_)
        refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
        · change f (f.symm (Disc.smul ρ' 1 x₀).1.1) = x.1.1
          rw [f.apply_symm_apply, Disc.smul_one]
        · change (Disc.smul ρ' 1 x₀).1.2.1 = x.1.2.1
          rw [Disc.smul_one]
        · change (Disc.smul ρ' 1 x₀).1.2.2 i - Disc.height₀ (Disc.smul ρ' 1 x₀) *
            (Disc.smul ρ' 1 x₀).1.2.1 i 0 = x.1.2.2 i
          rw [Disc.smul_one, show Disc.height₀ x₀ = 0 from congrFun hc 0, zero_mul, sub_zero]
      · rfl

end Cone

end StiefelThom
