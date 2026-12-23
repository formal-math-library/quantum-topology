/-
The fibre chart over a smooth chart of the base in which the signed height is the height.
-/
import Canon.Lemmas.Skein.SignedHeight.Height
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.WideStrip.Basic

/-!
# The flat fibre chart over a smooth chart of the base

In the setting of `Canon/Lemmas/Skein/SignedHeight/Height.lean` (finitely many fibre charts
`(e a, ψ a)` with weights `ρ a`), let `e₀` be a smooth chart of the surface onto the plane whose
domain lies in the part of the surface where some weight is positive.  The map

`chartMap p s e ψ ρ e₀ x = (e₀ (p x), signedHeight p s e ψ ρ e₀ x)`

is an orientation preserving diffeomorphism of the interior of `M` over the domain of `e₀` onto
`ℝ³`.  Its inverse is a fibre chart over `e₀` in which the squared height `sqHeight p s e ψ ρ`
is the square of the third coordinate.

## Main results

* `Skein.SignedHeight.IsBumpAtlas.injOn_chartMap`, `surjOn_chartMap`, `contMDiffAt_chartMap`,
  `preservesAt_chartMap`: the chart map is injective, onto, smooth and orientation preserving.
* `Skein.SignedHeight.IsBumpAtlas.exists_isFibreChart_chartMap`: the fibre chart over `e₀`
  inverse to the chart map.
* `Skein.SignedHeight.IsBumpAtlas.sqHeight_eq_chartMap_sq`: the squared height is the square of
  the height of the chart map.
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

/-- The point of `ℝ³` over the image of the shadow of `x` in the chart `e₀`, at the signed
height of `x`. -/
def chartMap (p : M → F) (s : F → M)
    (e : Fin n → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : Fin n → EuclideanSpace ℝ (Fin 3) → M) (ρ : Fin n → F → ℝ)
    (e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (x : M) :
    EuclideanSpace ℝ (Fin 3) :=
  planeLift (e₀ (p x)) + heightLift (signedHeight p s e ψ ρ e₀ x)

/-- The interior points of `M` over the domain of the chart `e₀` of the surface. -/
def chartDomain (I : ModelWithCorners ℝ E H) (p : M → F)
    (e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Set M :=
  {x | I.IsInteriorPoint x ∧ p x ∈ e₀.source}

/-- The interior of `M` over the domain of a chart of the surface is open. -/
theorem isOpen_chartDomain (hps : IsSectioned I J p s) : IsOpen (chartDomain I p e₀) :=
  (I.isOpen_interior (M := M) (n := ∞) (by simp)).inter
    (e₀.open_source.preimage hps.contMDiff_proj.continuous)

omit [TopologicalSpace M] in
/-- The shadow of the image of a point under the chart map. -/
theorem shadowL_chartMap (x : M) :
    Reidemeister.shadowL (chartMap p s e ψ ρ e₀ x) = e₀ (p x) :=
  shadowL_planeLift_add_heightLift _ _

omit [TopologicalSpace M] in
/-- The height of the image of a point under the chart map is the signed height. -/
theorem chartMap_apply_two (x : M) :
    chartMap p s e ψ ρ e₀ x 2 = signedHeight p s e ψ ρ e₀ x :=
  planeLift_add_heightLift_apply_two _ _

/-- A positive product of a real number with the sign of another. -/
theorem mul_pos_of_sign_mul_pos {D d : ℝ} (h : 0 < Real.sign D * d) : 0 < D * d := by
  rcases lt_trichotomy D 0 with hD | rfl | hD
  · rw [Real.sign_of_neg hD] at h
    exact mul_pos_of_neg_of_neg hD (by linarith)
  · simp at h
  · rw [Real.sign_of_pos hD, one_mul] at h
    exact mul_pos hD h

namespace IsBumpAtlas

/-- An interior point over the domain of the base chart of a fibre chart, read in the chart. -/
theorem eq_chart (h : IsBumpAtlas J o p e ψ ρ) (a : Fin n) {x : M} (hx : I.IsInteriorPoint x)
    (hxa : p x ∈ (e a).source) :
    x = ψ a (planeLift (e a (p x)) + heightLift (fibreInv (ψ a) x 2)) := by
  have hr : x ∈ range (ψ a) := (h.isFibreChart a).mem_range x hx hxa
  have h1 := planeLift_shadowL_add_heightLift (fibreInv (ψ a) x)
  rw [← (h.isFibreChart a).chart_proj_fibreInv hr] at h1
  rw [h1, (h.isFibreChart a).apply_fibreInv hr]

/-- **The chart map is injective** on the interior of `M` over the domain of `e₀`, if some
weight is positive at every point of the domain. -/
theorem injOn_chartMap (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s)
    (he₀ : IsSmoothChart J e₀) (hcov : e₀.source ⊆ covered ρ) :
    InjOn (chartMap p s e ψ ρ e₀) (chartDomain I p e₀) := by
  intro x₁ hx₁ x₂ hx₂ h12
  have hsh : e₀ (p x₁) = e₀ (p x₂) := by
    rw [← shadowL_chartMap (s := s) (e := e) (ψ := ψ) (ρ := ρ) x₁, h12, shadowL_chartMap]
  have hp : p x₁ = p x₂ := e₀.injOn hx₁.2 hx₂.2 hsh
  obtain ⟨a, ha⟩ := exists_pos_of_mem_covered (hcov hx₁.2)
  have hya : p x₁ ∈ (e a).source := h.mem_source_of_ne_zero ha.ne'
  have e1 := h.eq_chart a hx₁.1 hya
  have e2 := h.eq_chart a hx₂.1 (hp ▸ hya)
  rw [← hp] at e2
  have hv : (e a).symm (e a (p x₁)) ∈ e₀.source := by
    rw [(e a).left_inv hya]; exact hx₁.2
  have hbij := h.bijective_signedHeight_line hps he₀ a hv
    (by rw [(e a).left_inv hya]; exact ha)
  have hh : signedHeight p s e ψ ρ e₀ x₁ = signedHeight p s e ψ ρ e₀ x₂ := by
    rw [← chartMap_apply_two, h12, chartMap_apply_two]
  have hz : fibreInv (ψ a) x₁ 2 = fibreInv (ψ a) x₂ 2 := by
    apply hbij.1
    simp only
    rw [← e1, ← e2]
    exact hh
  rw [e1, e2, hz]

/-- **The chart map is onto `ℝ³`**, if the chart `e₀` is onto the plane and some weight is
positive at every point of its domain. -/
theorem surjOn_chartMap (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s)
    (he₀ : IsSmoothChart J e₀) (hcov : e₀.source ⊆ covered ρ) (htar : e₀.target = univ) :
    SurjOn (chartMap p s e ψ ρ e₀) (chartDomain I p e₀) univ := by
  intro q _
  have hqt : Reidemeister.shadowL q ∈ e₀.target := by rw [htar]; trivial
  set y : F := e₀.symm (Reidemeister.shadowL q) with hy
  have hy₀ : y ∈ e₀.source := e₀.map_target hqt
  obtain ⟨a, ha⟩ := exists_pos_of_mem_covered (hcov hy₀)
  have hya : y ∈ (e a).source := h.mem_source_of_ne_zero ha.ne'
  have hv : (e a).symm (e a y) ∈ e₀.source := by rw [(e a).left_inv hya]; exact hy₀
  obtain ⟨z, hz⟩ := (h.bijective_signedHeight_line hps he₀ a hv
    (by rw [(e a).left_inv hya]; exact ha)).2 (q 2)
  simp only at hz
  have hpx : p (ψ a (planeLift (e a y) + heightLift z)) = y := by
    rw [h.proj_chart, (e a).left_inv hya]
  refine ⟨ψ a (planeLift (e a y) + heightLift z), ⟨(h.isFibreChart a).isInteriorPoint _, ?_⟩, ?_⟩
  · rw [hpx]; exact hy₀
  · rw [chartMap, hz, hpx, hy, e₀.right_inv hqt]
    exact planeLift_shadowL_add_heightLift q

/-- **The signed height is smooth** at the interior points of `M` over the domain of `e₀`. -/
theorem contMDiffAt_signedHeight (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s)
    (he₀ : IsSmoothChart J e₀) {x : M} (hx : x ∈ chartDomain I p e₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (signedHeight p s e ψ ρ e₀) x := by
  have hp : ContMDiffAt I J ∞ p x := hps.contMDiff_proj.contMDiffAt
  refine contMDiffAt_finsetSum fun a _ => ?_
  by_cases hxa : p x ∈ (e a).source
  · have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => ρ a (p x)) x :=
      (h.contMDiff a).contMDiffAt.comp x hp
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => baseSign e₀ (e a) (p x)) x := by
      refine contMDiffAt_const (c := baseSign e₀ (e a) (p x)) |>.congr_of_eventuallyEq ?_
      exact hp.continuousAt.eventually
        (eventually_baseSign_eq he₀ (h.isSmoothChart hps a) hx.2 hxa)
    have hcoord : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun q : EuclideanSpace ℝ (Fin 3) => q 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
    have h3 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => fibreInv (ψ a) x 2) x :=
      hcoord.contMDiffAt.comp x
        ((h.isFibreChart a).contMDiffAt_fibreInv_of_mem_source hx.1 hxa)
    have h4 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => fibreInv (ψ a) (s (p x)) 2) x := by
      have h5 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fibreInv (ψ a)) (s (p x)) :=
        (h.isFibreChart a).contMDiffAt_fibreInv_of_mem_source
          (hps.isInteriorPoint_section (hps.isInteriorPoint_proj hx.1))
          (by rw [hps.proj_section]; exact hxa)
      exact hcoord.contMDiffAt.comp x
        (h5.comp x (hps.contMDiff_section.contMDiffAt.comp x hp))
    exact (h1.mul h2).mul (h3.sub h4)
  · have h0 : ρ a =ᶠ[𝓝 (p x)] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hmem => hxa (h.tsupport_subset a hmem)
    refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hp.continuousAt.eventually h0] with x' hx'
    simp only [Pi.zero_apply] at hx'
    rw [hx', zero_mul, zero_mul]

/-- **The chart map is smooth** at the interior points of `M` over the domain of `e₀`. -/
theorem contMDiffAt_chartMap (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s)
    (he₀ : IsSmoothChart J e₀) {x : M} (hx : x ∈ chartDomain I p e₀) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (chartMap p s e ψ ρ e₀) x := by
  have hp : ContMDiffAt I J ∞ p x := hps.contMDiff_proj.contMDiffAt
  have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun x => e₀ (p x)) x :=
    (he₀.1.contMDiffAt (e₀.open_source.mem_nhds hx.2)).comp x hp
  have h2 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun x => planeLift (e₀ (p x))) x :=
    planeLift.contDiff.contMDiff.contMDiffAt.comp x h1
  have h3 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x => heightLift (signedHeight p s e ψ ρ e₀ x)) x :=
    heightLift.contDiff.contMDiff.contMDiffAt.comp x (h.contMDiffAt_signedHeight hps he₀ hx)
  exact h2.add h3

/-- **The chart map preserves orientation** at the interior points of `M` over the domain of
`e₀`, if some weight is positive at every point of the domain. -/
theorem preservesAt_chartMap (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s)
    (he₀ : IsSmoothChart J e₀) (hcov : e₀.source ⊆ covered ρ) {x : M}
    (hx : x ∈ chartDomain I p e₀) :
    o.PreservesAt (Manifold.Orientation.euclidean 3) (chartMap p s e ψ ρ e₀) x := by
  obtain ⟨a, ha⟩ := exists_pos_of_mem_covered (hcov hx.2)
  have hya : p x ∈ (e a).source := h.mem_source_of_ne_zero ha.ne'
  set v : EuclideanSpace ℝ (Fin 2) := e a (p x) with hv
  set z₀ : ℝ := fibreInv (ψ a) x 2 with hz₀
  set q₀ : EuclideanSpace ℝ (Fin 3) := planeLift v + heightLift z₀ with hq₀
  have hxq : x = ψ a q₀ := h.eq_chart a hx.1 hya
  have hsymm : (e a).symm v = p x := (e a).left_inv hya
  have hv₀ : (e a).symm v ∈ e₀.source := by rw [hsymm]; exact hx.2
  have hsa := h.isSmoothChart hps a
  -- the chart map read in the fibre chart `ψ a`
  set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => chartMap p s e ψ ρ e₀ (ψ a q) with hT
  have hcm : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (chartMap p s e ψ ρ e₀) (ψ a q₀) := by
    rw [← hxq]; exact h.contMDiffAt_chartMap hps he₀ hx
  have hTsm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ T q₀ :=
    hcm.comp q₀ (h.isFibreChart a).contMDiff.contMDiffAt
  have hTd : DifferentiableAt ℝ T q₀ :=
    (contMDiffAt_iff_contDiffAt.1 hTsm).differentiableAt (by simp)
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ T q₀ with hA
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fderiv ℝ (fun w => e₀ ((e a).symm w)) v with hL
  have hLd : HasFDerivAt (fun w => e₀ ((e a).symm w)) L v :=
    ((hsa.contDiffAt_comp_symm he₀ hya hx.2).differentiableAt (by simp)).hasFDerivAt
  have hshq : Reidemeister.shadowL q₀ = v := shadowL_planeLift_add_heightLift v z₀
  -- the shadow of the chart map is the change of base charts
  have hsh : (fun q => Reidemeister.shadowL (T q)) =
      fun q => e₀ ((e a).symm (Reidemeister.shadowL q)) := by
    funext q
    rw [hT, shadowL_chartMap, (h.isFibreChart a).proj]
    rfl
  have hAB : ∀ u, Reidemeister.shadowL (A u) = L (Reidemeister.shadowL u) := by
    have h1 : HasFDerivAt (fun q => Reidemeister.shadowL (T q)) (Reidemeister.shadowL.comp A) q₀ :=
      Reidemeister.shadowL.hasFDerivAt.comp q₀ hTd.hasFDerivAt
    have h2 : HasFDerivAt (fun q => e₀ ((e a).symm (Reidemeister.shadowL q)))
        (L.comp Reidemeister.shadowL) q₀ := by
      have hLd' : HasFDerivAt (fun w => e₀ ((e a).symm w)) L (Reidemeister.shadowL q₀) := by
        rw [hshq]; exact hLd
      exact hLd'.comp q₀ Reidemeister.shadowL.hasFDerivAt
    rw [hsh] at h1
    have h3 := h1.unique h2
    intro u
    exact congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) => B u) h3
  -- the derivative of the height of the chart map along the fibre
  obtain ⟨d, hd, hle⟩ := h.exists_hasDerivAt_signedHeight hps he₀ a hv₀ z₀
  have hAd : A (heightLift 1) 2 = d := by
    have h1 : HasDerivAt (fun z : ℝ => planeLift v + heightLift z) (heightLift 1) z₀ := by
      have := (heightLift.hasFDerivAt (x := z₀)).hasDerivAt
      simpa using this.const_add (planeLift v)
    have h2 : HasFDerivAt T A (planeLift v + heightLift z₀) := hTd.hasFDerivAt
    have h3 : HasDerivAt (T ∘ fun z : ℝ => planeLift v + heightLift z) (A (heightLift 1)) z₀ :=
      h2.comp_hasDerivAt z₀ h1
    have h4 := (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z₀ h3
    have h5 : ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘
        (T ∘ fun z : ℝ => planeLift v + heightLift z)) =
        fun z : ℝ => signedHeight p s e ψ ρ e₀ (ψ a (planeLift v + heightLift z)) := by
      funext z
      exact chartMap_apply_two _
    rw [h5] at h4
    exact h4.unique hd
  have hdet : 0 < (fderiv ℝ T q₀).det := by
    have h1 : (fderiv ℝ T q₀).det = L.det * d := by
      rw [← hAd]
      exact det_eq_det_mul_of_shadowL_comp A L hAB
    rw [h1]
    apply mul_pos_of_sign_mul_pos
    have h2 : Real.sign L.det = baseSign e₀ (e a) ((e a).symm v) := by
      rw [hsymm, baseSign_symm hsa he₀ hya hx.2]
      rfl
    rw [h2]
    rw [hsymm] at hle ⊢
    exact lt_of_lt_of_le ha hle
  have hpres : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      T q₀ :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
  rw [hxq]
  exact Manifold.Orientation.PreservesAt.of_comp_right ((h.isFibreChart a).preserves q₀) hpres
    (hcm.mdifferentiableAt (by simp))
    ((h.isFibreChart a).contMDiff.mdifferentiable (by simp) q₀)

/-- **The flat fibre chart.**  Over a smooth chart `e₀` of the surface onto the plane, at every
point of whose domain some weight is positive, there is a fibre chart `ψ₀` in which the chart
map is the identity: the shadow of `ψ₀ q` is the point of `e₀` under `q`, and its signed height
with respect to `e₀` is the height of `q`. -/
theorem exists_isFibreChart_chartMap (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s)
    (he₀ : IsSmoothChart J e₀) (hcov : e₀.source ⊆ covered ρ) (htar : e₀.target = univ) :
    ∃ ψ₀ : EuclideanSpace ℝ (Fin 3) → M, IsFibreChart o p e₀ ψ₀ ∧
      ∀ q, chartMap p s e ψ ρ e₀ (ψ₀ q) = q := by
  have hinj := h.injOn_chartMap hps he₀ hcov
  have hsurj := h.surjOn_chartMap hps he₀ hcov htar
  obtain ⟨x₀, hx₀, -⟩ := hsurj (mem_univ (0 : EuclideanSpace ℝ (Fin 3)))
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨a₀, ha₀⟩ := exists_pos_of_mem_covered (hcov hx₀.2)
  have : FiniteDimensional ℝ E := (h.isFibreChart a₀).finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set ψ₀ : EuclideanSpace ℝ (Fin 3) → M :=
    Function.invFunOn (chartMap p s e ψ ρ e₀) (chartDomain I p e₀) with hψ₀
  have hmem : ∀ q, ψ₀ q ∈ chartDomain I p e₀ := fun q =>
    Function.invFunOn_mem (hsurj (mem_univ q))
  have hright : ∀ q, chartMap p s e ψ ρ e₀ (ψ₀ q) = q := fun q =>
    Function.invFunOn_eq (hsurj (mem_univ q))
  have hleft : ∀ x ∈ chartDomain I p e₀, ψ₀ (chartMap p s e ψ ρ e₀ x) = x := fun x hx =>
    hinj.leftInvOn_invFunOn hx
  have hpres : ∀ q, o.PreservesAt (Manifold.Orientation.euclidean 3) (chartMap p s e ψ ρ e₀)
      (ψ₀ q) := fun q => h.preservesAt_chartMap hps he₀ hcov (hmem q)
  have hsm : ∀ q, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ₀ q := by
    intro q
    have hloc : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (chartMap p s e ψ ρ e₀) (ψ₀ q) := by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hmem q).1 ?_
        ⟨injective_mfderiv_of_preservesAt (hpres q), surjective_mfderiv_of_preservesAt (hpres q)⟩
      filter_upwards [(isOpen_chartDomain hps).mem_nhds (hmem q)] with x hx
      exact h.contMDiffAt_chartMap hps he₀ hx
    have h1 := contMDiffAt_invFunOn (isOpen_chartDomain hps) hinj (hmem q) hloc
    rw [hright q] at h1
    exact h1
  refine ⟨ψ₀, ⟨htar, fun q => hsm q, fun q => ?_, fun q q' hqq' => ?_, fun q => (hmem q).1,
    fun q => ?_, fun x hx hxs => ⟨chartMap p s e ψ ρ e₀ x, hleft x ⟨hx, hxs⟩⟩⟩, hright⟩
  · have hid : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (chartMap p s e ψ ρ e₀ ∘ ψ₀) q := by
      have h1 : chartMap p s e ψ ρ e₀ ∘ ψ₀ = id := funext hright
      rw [h1]
      exact Manifold.Orientation.preservesAt_id _ q
    exact Manifold.Orientation.PreservesAt.of_comp_left (hpres q) hid
      ((h.contMDiffAt_chartMap hps he₀ (hmem q)).mdifferentiableAt (by simp))
      ((hsm q).mdifferentiableAt (by simp))
  · rw [← hright q, ← hright q', hqq']
  · have h1 : e₀ (p (ψ₀ q)) = Reidemeister.shadowL q := by
      rw [← shadowL_chartMap (s := s) (e := e) (ψ := ψ) (ρ := ρ), hright]
    have h2 : p (ψ₀ q) = e₀.symm (Reidemeister.shadowL q) := by
      rw [← h1, e₀.left_inv (hmem q).2]
    exact h2

/-- The squared height of a point of `M` over the domain of the smooth chart `e₀` is the square
of the height of its image under the chart map. -/
theorem sqHeight_eq_chartMap_sq (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s)
    (he₀ : IsSmoothChart J e₀) {x : M} (hx : p x ∈ e₀.source) :
    sqHeight p s e ψ ρ x = chartMap p s e ψ ρ e₀ x 2 ^ 2 := by
  rw [h.sqHeight_eq_sq hps he₀ hx, chartMap_apply_two]

end IsBumpAtlas

end Skein.SignedHeight
