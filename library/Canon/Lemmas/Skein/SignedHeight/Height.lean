/-
The signed height of a fibred three-manifold over a surface, from finitely many fibre charts.
-/
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Skein.SignedHeight.BaseSign
import Canon.Lemmas.Skein.SignedHeight.Transition

/-!
# The signed height from finitely many fibre charts

Let `p : M → F` be a smooth map with a smooth section `s` from an oriented three-manifold to a
surface (the projection and the zero section of an `I`-bundle), and let `(e a, ψ a)` be finitely
many fibre charts of `p` with smooth functions `ρ a ≥ 0` on `F` supported in the domains of the
base charts.  For a point `x` of the interior of `M` the height of `x` in the chart `ψ a` minus
the height of the point of the section in the same fibre is the relative height
`relHeight (ψ a) p s x`.  The relative heights of different charts are different functions on
the fibre, increasing or decreasing according to the sign of the change of base charts.  Their
combination

`signedHeight p s e ψ ρ e₀ x = ∑ a, ρ a (p x) * baseSign e₀ (e a) (p x) * relHeight (ψ a) p s x`,

with the signs taken relative to a smooth chart `e₀` of the base, is a coordinate on the interior
of every fibre over the domain of `e₀` on which some `ρ a` is positive, and its square does not
depend on `e₀`.  Together with `e₀ ∘ p` it is the inverse of a fibre chart over `e₀`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SignedHeight

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M} {n : ℕ}
  {e : Fin n → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : Fin n → EuclideanSpace ℝ (Fin 3) → M} {ρ : Fin n → F → ℝ}
  {e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- The base chart of a fibre chart of a smooth map with a smooth section is a smooth chart. -/
theorem isSmoothChart_of_isFibreChart {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFibreChart o p e ψ) (hps : IsSectioned I J p s) :
    IsSmoothChart J e :=
  ⟨h.contMDiffOn_chart hps, (h.contMDiff_symm hps.contMDiff_proj).contMDiffOn⟩

/-- The maps `ψ a : ℝ³ → M` are fibre charts of `p` over the charts `e a` of the surface, and the
functions `ρ a` on the surface are smooth, nonnegative and supported in the domains of the
charts `e a`. -/
structure IsBumpAtlas (J : ModelWithCorners ℝ E' H') (o : Manifold.Orientation I M) (p : M → F)
    (e : Fin n → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : Fin n → EuclideanSpace ℝ (Fin 3) → M) (ρ : Fin n → F → ℝ) : Prop where
  /-- The charts are fibre charts. -/
  isFibreChart : ∀ a, IsFibreChart o p (e a) (ψ a)
  /-- The functions are smooth. -/
  contMDiff : ∀ a, ContMDiff J 𝓘(ℝ, ℝ) ∞ (ρ a)
  /-- The functions are nonnegative. -/
  nonneg : ∀ a y, 0 ≤ ρ a y
  /-- The functions are supported in the domains of the base charts. -/
  tsupport_subset : ∀ a, tsupport (ρ a) ⊆ (e a).source

/-- The height of the point `x` in the chart `ψ` relative to the point of the section `s` in the
fibre of `x`. -/
def relHeight (ψ : EuclideanSpace ℝ (Fin 3) → M) (p : M → F) (s : F → M) (x : M) : ℝ :=
  fibreInv ψ x 2 - fibreInv ψ (s (p x)) 2

/-- The signed height of the point `x` with respect to the chart `e₀` of the surface: the
combination of the relative heights of the charts `ψ a` with the weights `ρ a` and the signs of
the changes of charts from `e₀`. -/
def signedHeight (p : M → F) (s : F → M)
    (e : Fin n → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : Fin n → EuclideanSpace ℝ (Fin 3) → M) (ρ : Fin n → F → ℝ)
    (e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (x : M) : ℝ :=
  ∑ a, ρ a (p x) * baseSign e₀ (e a) (p x) * relHeight (ψ a) p s x

/-- The squared height of the point `x`: a combination of products of relative heights which is
the square of the signed height with respect to every smooth chart of the surface around the
shadow of `x`. -/
def sqHeight (p : M → F) (s : F → M)
    (e : Fin n → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : Fin n → EuclideanSpace ℝ (Fin 3) → M) (ρ : Fin n → F → ℝ) (x : M) : ℝ :=
  ∑ a, ∑ b, ρ a (p x) * ρ b (p x) * baseSign (e a) (e b) (p x) * relHeight (ψ a) p s x *
    relHeight (ψ b) p s x

/-- The part of the surface on which some weight is positive. -/
def covered (ρ : Fin n → F → ℝ) : Set F := {y | 0 < ∑ a, ρ a y}

omit [TopologicalSpace F] in
/-- At a point of the covered part of the surface some weight is positive. -/
theorem exists_pos_of_mem_covered {ρ : Fin n → F → ℝ} {y : F} (hy : y ∈ covered ρ) :
    ∃ a, 0 < ρ a y := by
  by_contra hcon
  push Not at hcon
  have h0 : ∑ a, ρ a y ≤ 0 := Finset.sum_nonpos fun a _ => hcon a
  exact absurd hy (not_lt.2 h0)

namespace IsBumpAtlas

/-- A point at which a weight does not vanish lies in the domain of the corresponding chart. -/
theorem mem_source_of_ne_zero (h : IsBumpAtlas J o p e ψ ρ) {a : Fin n} {y : F}
    (hy : ρ a y ≠ 0) : y ∈ (e a).source :=
  h.tsupport_subset a (subset_tsupport _ hy)

/-- The charts of the surface under the fibre charts are smooth. -/
theorem isSmoothChart (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s) (a : Fin n) :
    IsSmoothChart J (e a) :=
  isSmoothChart_of_isFibreChart (h.isFibreChart a) hps

/-- The covered part of the surface is open. -/
theorem isOpen_covered (h : IsBumpAtlas J o p e ψ ρ) : IsOpen (covered ρ) :=
  isOpen_lt continuous_const (continuous_finsetSum _ fun a _ => (h.contMDiff a).continuous)

/-- **The squared height is the square of the signed height** with respect to any smooth chart
of the surface around the shadow of the point. -/
theorem sqHeight_eq_sq (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s)
    (he₀ : IsSmoothChart J e₀) {x : M} (hx : p x ∈ e₀.source) :
    sqHeight p s e ψ ρ x = signedHeight p s e ψ ρ e₀ x ^ 2 := by
  rw [sqHeight, signedHeight, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : ρ a (p x) = 0
  · rw [ha]; ring
  by_cases hb : ρ b (p x) = 0
  · rw [hb]; ring
  have hya := h.mem_source_of_ne_zero ha
  have hyb := h.mem_source_of_ne_zero hb
  have h1 : baseSign (e a) (e b) (p x) =
      baseSign e₀ (e a) (p x) * baseSign e₀ (e b) (p x) := by
    rw [← baseSign_mul_baseSign (h.isSmoothChart hps a) he₀ (h.isSmoothChart hps b) hya hx hyb,
      baseSign_symm he₀ (h.isSmoothChart hps a) hx hya]
  rw [h1]
  ring

end IsBumpAtlas

/-! ### The signed height along a fibre -/

/-- A differentiable function on the line whose derivative is bounded below by a positive
constant is a bijection of the line. -/
theorem bijective_of_le_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g) {m : ℝ} (hm : 0 < m)
    (h : ∀ z, m ≤ deriv g z) : Function.Bijective g := by
  have key : ∀ ⦃x y : ℝ⦄, x ≤ y → m * (y - x) ≤ g y - g x :=
    mul_sub_le_image_sub_of_le_deriv hg h
  have hmono : StrictMono g := fun x y hxy => by
    have h1 := key hxy.le
    have h2 : 0 < m * (y - x) := mul_pos hm (sub_pos.2 hxy)
    linarith
  refine ⟨hmono.injective, hg.continuous.surjective ?_ ?_⟩
  · have h1 : Tendsto (fun z : ℝ => g 0 + m * z) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hm)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have := key hz
    simp only [sub_zero] at this
    linarith
  · have h1 : Tendsto (fun z : ℝ => g 0 + m * z) atBot atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hm)
    refine tendsto_atBot_mono' _ ?_ h1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
    have := key hz
    simp only [zero_sub] at this
    linarith

/-- A positive product of a real number with the sign of another. -/
theorem sign_mul_pos_of_mul_pos {d c : ℝ} (h : 0 < d * c) : 0 < Real.sign d * c := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rw [Real.sign_of_neg hd]
    have : c < 0 := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hd.le hc
      linarith
    linarith
  · simp at h
  · rw [Real.sign_of_pos hd, one_mul]
    exact (mul_pos_iff_of_pos_left hd).1 h

/-- The shadow of a point of a fibre chart over the point `v` of the plane. -/
theorem IsBumpAtlas.proj_chart (h : IsBumpAtlas J o p e ψ ρ) (a : Fin n)
    (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    p (ψ a (planeLift v + heightLift z)) = (e a).symm v := by
  rw [(h.isFibreChart a).proj, shadow_planeLift_add_heightLift]

/-- The inverse of the base chart of a fibre chart takes its values in the domain. -/
theorem IsBumpAtlas.symm_mem_source (h : IsBumpAtlas J o p e ψ ρ) (a : Fin n)
    (v : EuclideanSpace ℝ (Fin 2)) : (e a).symm v ∈ (e a).source :=
  (e a).map_target (by rw [(h.isFibreChart a).target_eq]; trivial)

/-- The base chart of a fibre chart undoes its inverse. -/
theorem IsBumpAtlas.apply_symm (h : IsBumpAtlas J o p e ψ ρ) (a : Fin n)
    (v : EuclideanSpace ℝ (Fin 2)) : e a ((e a).symm v) = v :=
  (e a).right_inv (by rw [(h.isFibreChart a).target_eq]; trivial)

/-- **One term of the signed height along a fibre.**  Along the fibre of the chart `ψ a` over
the point `v`, the term of the chart `ψ b` in the signed height with respect to `e₀` is
differentiable, its derivative has the sign of the change of charts from `e₀` to `e a` (or
vanishes), and for `b = a` it is that sign times the weight `ρ a`. -/
theorem IsBumpAtlas.exists_hasDerivAt_term (h : IsBumpAtlas J o p e ψ ρ)
    (hps : IsSectioned I J p s) (he₀ : IsSmoothChart J e₀) (a b : Fin n)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : (e a).symm v ∈ e₀.source) (z : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun z : ℝ => ρ b ((e a).symm v) * baseSign e₀ (e b) ((e a).symm v) *
        relHeight (ψ b) p s (ψ a (planeLift v + heightLift z))) d z ∧
      0 ≤ baseSign e₀ (e a) ((e a).symm v) * d ∧
      (b = a → baseSign e₀ (e a) ((e a).symm v) * d = ρ a ((e a).symm v)) := by
  set y : F := (e a).symm v with hy
  have hya : y ∈ (e a).source := h.symm_mem_source a v
  by_cases hb : ρ b y = 0
  · refine ⟨0, ?_, by simp, fun hba => ?_⟩
    · simp only [hb, zero_mul]
      exact hasDerivAt_const z 0
    · subst hba
      rw [hb, mul_zero]
  have hyb : y ∈ (e b).source := h.mem_source_of_ne_zero hb
  obtain ⟨c, hc, hpos⟩ := exists_hasDerivAt_transition_line (h.isFibreChart a) (h.isFibreChart b)
    hyb z
  have hsign : 0 < baseSign (e a) (e b) y * c := by
    rw [baseSign, h.apply_symm]
    exact sign_mul_pos_of_mul_pos hpos
  have hfun : (fun z : ℝ => ρ b y * baseSign e₀ (e b) y *
      relHeight (ψ b) p s (ψ a (planeLift v + heightLift z))) =
      fun z : ℝ => ρ b y * baseSign e₀ (e b) y *
        (fibreInv (ψ b) (ψ a (planeLift v + heightLift z)) 2 - fibreInv (ψ b) (s y) 2) := by
    funext z
    rw [relHeight, h.proj_chart]
  have hmul : baseSign e₀ (e a) y * baseSign e₀ (e b) y = baseSign (e a) (e b) y := by
    rw [← baseSign_mul_baseSign (h.isSmoothChart hps a) he₀ (h.isSmoothChart hps b) hya hv hyb,
      baseSign_symm he₀ (h.isSmoothChart hps a) hv hya]
  refine ⟨ρ b y * baseSign e₀ (e b) y * c, ?_, ?_, fun hba => ?_⟩
  · rw [hfun]
    exact (hc.sub_const _).const_mul _
  · have h1 : baseSign e₀ (e a) y * (ρ b y * baseSign e₀ (e b) y * c) =
        ρ b y * (baseSign (e a) (e b) y * c) := by
      rw [← hmul]; ring
    rw [h1]
    exact mul_nonneg (h.nonneg b y) hsign.le
  · subst hba
    have hid : (fun z : ℝ => fibreInv (ψ b) (ψ b (planeLift v + heightLift z)) 2) = fun z => z := by
      funext z
      rw [(h.isFibreChart b).fibreInv_apply, planeLift_add_heightLift_apply_two]
    rw [hid] at hc
    have hc1 : c = 1 := hc.unique (hasDerivAt_id z)
    have h1 : baseSign e₀ (e b) y * (ρ b y * baseSign e₀ (e b) y * c) =
        ρ b y * (baseSign e₀ (e b) y * baseSign e₀ (e b) y) * c := by ring
    rw [h1, baseSign_mul_self he₀ (h.isSmoothChart hps b) hv hyb, hc1, mul_one, mul_one]

/-- **The signed height along a fibre.**  Along the fibre of the chart `ψ a` over the point
`v`, the signed height with respect to `e₀` is differentiable, and its derivative times the sign
of the change of charts from `e₀` to `e a` is at least the weight `ρ a`. -/
theorem IsBumpAtlas.exists_hasDerivAt_signedHeight (h : IsBumpAtlas J o p e ψ ρ)
    (hps : IsSectioned I J p s) (he₀ : IsSmoothChart J e₀) (a : Fin n)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : (e a).symm v ∈ e₀.source) (z : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun z : ℝ =>
        signedHeight p s e ψ ρ e₀ (ψ a (planeLift v + heightLift z))) d z ∧
      ρ a ((e a).symm v) ≤ baseSign e₀ (e a) ((e a).symm v) * d := by
  choose d hd hd0 hda using fun b => h.exists_hasDerivAt_term hps he₀ a b hv z
  refine ⟨∑ b, d b, ?_, ?_⟩
  · have h1 : (fun z : ℝ => signedHeight p s e ψ ρ e₀ (ψ a (planeLift v + heightLift z))) =
        fun z : ℝ => ∑ b, ρ b ((e a).symm v) * baseSign e₀ (e b) ((e a).symm v) *
          relHeight (ψ b) p s (ψ a (planeLift v + heightLift z)) := by
      funext z
      rw [signedHeight]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [h.proj_chart]
    rw [h1]
    exact HasDerivAt.fun_sum fun b _ => hd b
  · rw [Finset.mul_sum, ← hda a rfl]
    exact Finset.single_le_sum (f := fun b => baseSign e₀ (e a) ((e a).symm v) * d b)
      (fun b _ => hd0 b) (Finset.mem_univ a)

/-- **The signed height is a coordinate on the fibres.**  Over a point `v` of the base chart of
the fibre chart `ψ a` at which the weight `ρ a` is positive, the signed height with respect to
a smooth chart `e₀` around the point is a bijective function of the height of the chart
`ψ a`. -/
theorem IsBumpAtlas.bijective_signedHeight_line (h : IsBumpAtlas J o p e ψ ρ)
    (hps : IsSectioned I J p s) (he₀ : IsSmoothChart J e₀) (a : Fin n)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : (e a).symm v ∈ e₀.source)
    (hpos : 0 < ρ a ((e a).symm v)) :
    Function.Bijective fun z : ℝ =>
      signedHeight p s e ψ ρ e₀ (ψ a (planeLift v + heightLift z)) := by
  set σ : ℝ := baseSign e₀ (e a) ((e a).symm v) with hσ
  have hσσ : σ * σ = 1 :=
    baseSign_mul_self he₀ (h.isSmoothChart hps a) hv (h.symm_mem_source a v)
  set g : ℝ → ℝ := fun z => σ * signedHeight p s e ψ ρ e₀ (ψ a (planeLift v + heightLift z))
    with hg
  have hgd : ∀ z, ∃ d, HasDerivAt g d z ∧ ρ a ((e a).symm v) ≤ d := by
    intro z
    obtain ⟨d, hd, hle⟩ := h.exists_hasDerivAt_signedHeight hps he₀ a hv z
    exact ⟨σ * d, hd.const_mul σ, hle⟩
  have hgdiff : Differentiable ℝ g := fun z => by
    obtain ⟨d, hd, -⟩ := hgd z
    exact hd.differentiableAt
  have hgbij : Function.Bijective g := by
    refine bijective_of_le_deriv hgdiff hpos fun z => ?_
    obtain ⟨d, hd, hle⟩ := hgd z
    rw [hd.deriv]
    exact hle
  have hfun : (fun z : ℝ => signedHeight p s e ψ ρ e₀ (ψ a (planeLift v + heightLift z))) =
      (fun t : ℝ => σ * t) ∘ g := by
    funext z
    simp only [hg, Function.comp_apply]
    rw [← mul_assoc, hσσ, one_mul]
  rw [hfun]
  have hσ0 : σ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hσσ; exact zero_ne_one hσσ
  exact (mulLeft_bijective₀ σ hσ0).comp hgbij

end Skein.SignedHeight
