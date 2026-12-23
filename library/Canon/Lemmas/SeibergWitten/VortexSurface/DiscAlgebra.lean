/-
The algebra of normal discs: left inverses, the line bundle, and the differential of a retraction.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative

/-!
# The algebra of normal discs

A section of the line bundle near a holomorphic curve is a coordinate on normal discs: the tangent
vectors of the product are pairs of a tangent vector of the curve and an element of the line. This
file has the linear algebra of such pairs, and the smoothness of the differential of the retraction.

## Main results

* `SeibergWitten.VortexSurface.apply_leftInv_toLp`, `SeibergWitten.VortexSurface.sum_inner_leftInv`:
  solutions of the equations for the components, and a trace.
* `SeibergWitten.VortexSurface.finrank_lineSpace`: the line bundle has rank two.
* `SeibergWitten.VortexSurface.IsRetraction.contMDiffAt`: the differential of the retraction.
-/

open AngularForm Manifold Module MonopoleFloer FurtherProofs.InstantonKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section LinearAlgebra

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {A : V →L[ℝ] WithLp 2 (W × W)} {K L : Submodule ℝ W}

/-- Injective maps to a product of spaces that is not too large are onto. -/
theorem exists_apply_eq_toLp (hA : Function.Injective A) (hK : ∀ x, (A x).fst ∈ K)
    (hL : ∀ x, (A x).snd ∈ L) (hKL : finrank ℝ K + finrank ℝ L ≤ finrank ℝ V) {k l : W}
    (hk : k ∈ K) (hl : l ∈ L) : ∃ x, A x = WithLp.toLp 2 (k, l) := by
  let T : V →ₗ[ℝ] K × L :=
    (((WithLp.fstL 2 ℝ W W ∘L A : V →L[ℝ] W) : V →ₗ[ℝ] W).codRestrict K hK).prod
      (((WithLp.sndL 2 ℝ W W ∘L A : V →L[ℝ] W) : V →ₗ[ℝ] W).codRestrict L hL)
  have h0 (x : V) : ((T x).1 : W) = (A x).fst ∧ ((T x).2 : W) = (A x).snd := ⟨rfl, rfl⟩
  have h1 : Function.Injective T := fun x y hxy => hA (by
    obtain ⟨a, b⟩ := h0 x
    obtain ⟨c, d⟩ := h0 y
    rw [hxy] at a b
    exact (WithLp.ofLp_injective 2) (Prod.ext (a.symm.trans c) (b.symm.trans d)))
  have h2 : finrank ℝ V = finrank ℝ (K × L) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective h1) (by rwa [finrank_prod])
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).1 h1
    (⟨k, hk⟩, ⟨l, hl⟩)
  obtain ⟨a, b⟩ := h0 x
  rw [hx] at a b
  exact ⟨x, (WithLp.ofLp_injective 2) (Prod.ext a.symm b.symm)⟩

/-- The left inverse solves the equation. -/
theorem apply_leftInv_toLp (hA : Function.Injective A) (hK : ∀ x, (A x).fst ∈ K)
    (hL : ∀ x, (A x).snd ∈ L) (hKL : finrank ℝ K + finrank ℝ L ≤ finrank ℝ V) {k l : W}
    (hk : k ∈ K) (hl : l ∈ L) :
    A (leftInv A (WithLp.toLp 2 (k, l))) = WithLp.toLp 2 (k, l) := by
  obtain ⟨x, hx⟩ := exists_apply_eq_toLp hA hK hL hKL hk hl
  rw [← hx, leftInv_apply_self (mem_immersive_of_injective hA)]

/-- The left inverse is bounded. -/
theorem norm_leftInv_le {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] {A : V →L[ℝ] V'} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖x‖ ≤ C * ‖A x‖)
    (v : V') : ‖leftInv A v‖ ≤ C * ‖v‖ := by
  have h1 : A ∈ immersive := mem_immersive_of_injective <| (injective_iff_map_eq_zero _).2
    fun x hx => by simpa [hx] using hA x
  exact (hA _).trans (mul_le_mul_of_nonneg_left (norm_rangeProj_le h1 v) hC)

/-- The trace of the projection to the kernel of the first component. -/
theorem sum_inner_leftInv (hA : Function.Injective A) (hK : ∀ x, (A x).fst ∈ K)
    (hL : ∀ x, (A x).snd ∈ L) (hKL : finrank ℝ K + finrank ℝ L ≤ finrank ℝ V)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ∑ i, ⟪b i, leftInv A (WithLp.toLp 2 (0, (A (b i)).snd))⟫ = finrank ℝ L := by
  have hi := mem_immersive_of_injective hA
  let F : V →ₗ[ℝ] W := (WithLp.fstL 2 ℝ W W ∘L A : V →L[ℝ] W)
  let J : W →L[ℝ] WithLp 2 (W × W) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm ∘L ContinuousLinearMap.inr ℝ W W
  have hJ (w : W) : J w = WithLp.toLp 2 (0, w) := rfl
  let P : V →ₗ[ℝ] V := (leftInv A ∘L J ∘L WithLp.sndL 2 ℝ W W ∘L A : V →L[ℝ] V)
  have h0 (x : V) : P x = leftInv A (WithLp.toLp 2 (0, (A x).snd)) := rfl
  have h3 (x : V) (hx : (A x).fst = 0) : A x = WithLp.toLp 2 (0, (A x).snd) :=
    (WithLp.ofLp_injective 2) (Prod.ext hx rfl)
  have h1 : LinearMap.IsProj (LinearMap.ker F) P :=
    ⟨fun x => congrArg WithLp.fst (apply_leftInv_toLp hA hK hL hKL K.zero_mem (hL x)),
      fun x hx => by rw [h0, ← h3 x hx, leftInv_apply_self hi]⟩
  have h2 : finrank ℝ (LinearMap.ker F) = finrank ℝ L := by
    let T : LinearMap.ker F →ₗ[ℝ] L :=
      ((WithLp.sndL 2 ℝ W W ∘L A : V →L[ℝ] W) : V →ₗ[ℝ] W).restrict fun x _ => hL x
    refine (LinearEquiv.ofBijective T ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun l => ?_⟩
      ).finrank_eq
    · have h4 : (A x).snd = 0 := congrArg (fun p : L => (p : W)) hx
      refine Subtype.ext (hA ?_)
      rw [h3 x x.2, h4]
      exact (map_zero A).symm
    · obtain ⟨x, hx⟩ := exists_apply_eq_toLp hA hK hL hKL K.zero_mem l.2
      exact ⟨⟨x, congrArg WithLp.fst hx⟩, Subtype.ext (congrArg WithLp.snd hx)⟩
  rw [← h2, ← h1.trace, LinearMap.trace_eq_sum_inner P b]
  rfl

end LinearAlgebra

section Line

/-- The spinors `w` with `v w = w n`. -/
def lineSpace (v n : Fin 3 → ℝ) : Submodule ℝ ℍ[ℝ] where
  carrier := {w | imQ v * w = w * imQ n}
  add_mem' {a b} ha hb := by
    show imQ v * (a + b) = (a + b) * imQ n
    rw [mul_add, add_mul, show imQ v * a = _ from ha, show imQ v * b = _ from hb]
  zero_mem' := by simp
  smul_mem' c a ha := by
    show imQ v * (c • a) = c • a * imQ n
    rw [mul_smul_comm, smul_mul_assoc, show imQ v * a = _ from ha]

/-- The projection as a linear map. -/
def alphaMap (v n : Fin 3 → ℝ) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := alphaPart v n
      map_add' := fun a b => by
        simp only [alphaPart, mul_add, add_mul]
        module
      map_smul' := fun c a => by
        simp only [alphaPart, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
        module }

theorem alphaMap_apply (v n : Fin 3 → ℝ) (w : ℍ[ℝ]) : alphaMap v n w = alphaPart v n w := rfl

variable {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)

include hv hn in
/-- It is the projection. -/
theorem isProj_alphaMap : LinearMap.IsProj (lineSpace v n) (alphaMap v n : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) :=
  ⟨fun w => imQ_mul_alphaPart hv hn, fun w hw => by
    show (1 / 2 : ℝ) • (w - imQ v * w * imQ n) = w
    rw [show imQ v * w = w * imQ n from hw, mul_assoc, imQ_mul_self_of_dotProduct_self hn]
    simp
    module⟩

include hv hn in
/-- The line bundle has rank two. -/
theorem finrank_lineSpace : finrank ℝ (lineSpace v n) = 2 := by
  have h := (isProj_alphaMap hv hn).trace
  rw [LinearMap.trace_eq_sum_inner _ unitBasis] at h
  have h1 : ∑ i, ⟪unitBasis i, (alphaMap v n : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (unitBasis i)⟫ = 2 := by
    simp only [unitBasis_apply]
    obtain h0 := inner_unit_left (alphaPart v n (unit 0))
    obtain h1 := inner_unit_left (alphaPart v n (unit 1))
    obtain h2 := inner_unit_left (alphaPart v n (unit 2))
    obtain h3 := inner_unit_left (alphaPart v n (unit 3))
    rw [Fin.sum_univ_four]
    show ⟪unit 0, alphaPart v n (unit 0)⟫ + ⟪unit 1, alphaPart v n (unit 1)⟫ +
      ⟪unit 2, alphaPart v n (unit 2)⟫ + ⟪unit 3, alphaPart v n (unit 3)⟫ = 2
    rw [h0.1, h1.2.1, h2.2.2.1, h3.2.2.2]
    simp [alphaPart, components_unit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [h1] at h
  exact_mod_cast h.symm

end Line

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} {f : ι → (x : M) → TangentSpace I x}
  {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The derivative of the solution of a linear equation. -/
theorem norm_frameDeriv_sub_leftInv_le {A : M → V →L[ℝ] V'} {X : M → V} {s : M → V'} {p : M}
    (hA : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] V') A p) (hX : MDifferentiableAt I 𝓘(ℝ, V) X p)
    (h : ∀ᶠ q in 𝓝 p, A q (X q) = s q) {C : ℝ} (hC : 0 ≤ C) (hA0 : ∀ x, ‖x‖ ≤ C * ‖A p x‖) (i : ι) :
    ‖frameDeriv f i X p - leftInv (A p) (frameDeriv f i s p)‖ ≤
      C * (‖frameDeriv f i A p‖ * ‖X p‖) := by
  have h1 : frameDeriv f i s p = frameDeriv f i A p (X p) + A p (frameDeriv f i X p) := by
    have h2 := frameDeriv_fun_bilin f i (ContinuousLinearMap.id ℝ (V →L[ℝ] V')) hA hX
    refine Eq.trans ?_ h2
    unfold frameDeriv
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := s) (f := fun y => A y (X y))
      (h.mono fun q hq => hq.symm)]
    rfl
  have h2 : A p ∈ immersive := mem_immersive_of_injective <| (injective_iff_map_eq_zero _).2
    fun x hx => by simpa [hx] using hA0 x
  rw [h1, map_add, leftInv_apply_self h2, sub_add_cancel_right, norm_neg]
  exact (norm_leftInv_le hC hA0 _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hC)

end Frame

section Retraction

/-- The components in a frame of the images of a smooth field under a map that is smooth on an open
set. -/
theorem contMDiffOn_coeff_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {ι : Type*} [Fintype ι]
    {f : ι → (y : M') → TangentSpace I' y} (hf : IsLocalFrameOn I' E' ∞ f univ) {J : M → M'}
    {U : Set M} (hU : IsOpen U) (hJ : ContMDiffOn I I' ∞ J U) {X : (p : M) → TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle I M)) (i : ι) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun p => hf.coeff i (J p) (mfderiv I I' J p (X p))) U := by
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contMDiff.comp_contMDiffOn
    ((contMDiff_frame_coeff_totalSpace hf).comp_contMDiffOn
      ((hJ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
        (hX.contMDiffOn (s := U)) fun p hp => hp))
  refine h1.congr fun p hp => ?_
  show _ = hf.coeff i (J p) (mfderivWithin I I' J U p (X p))
  rw [mfderivWithin_of_isOpen hU hp]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {d : ℝ} {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The frame of the product. -/
theorem isLocalFrameOn_product (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    IsLocalFrameOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × EuclideanSpace ℝ (Fin 3)) ∞ (cylinderFrame e)
      univ := by
  simpa using isLocalFrameOn_cylinderFrame he

/-- The differential of the retraction is smooth on the tube. -/
theorem IsRetraction.contMDiffAt (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : IsRetraction e σ d foot R) (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) {p : ℝ × Y}
    (hp : ‖σ p.1 p.2‖ < d) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun p : ℝ × Y => R p.1 p.2) p := by
  have hf := isLocalFrameOn_product he
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.norm continuous_const
  have h1 (k j : Fin 4) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => ⟪unit j, R p.1 p.2 (unit k)⟫) p := by
    have h2 := (contMDiffOn_coeff_mfderiv hf hU hd.contMDiffOn
      ((contMDiffOn_univ.1 (hf.contMDiffOn k))) j).contMDiffAt (hU.mem_nhds hp)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hp] with q hq
    rw [← tangentVector_unit, hd.mfderiv_apply q hq, tangentVector_eq_sum]
    exact (hf.coeff_sum_smul (mem_univ (foot q))
      (fun j => ⟪unit j, R q.1 q.2 (unit k)⟫) j).symm
  refine contMDiffAt_clm_of_apply fun h => ?_
  have h2 (q : ℝ × Y) :
      R q.1 q.2 h = ∑ k, ⟪unit k, h⟫ • ∑ j, ⟪unit j, R q.1 q.2 (unit k)⟫ • unit j := by
    simp only [sum_inner_unit_smul]
    conv_lhs => rw [← sum_inner_unit_smul h, map_sum]
    simp only [map_smul]
  simp only [h2]
  have h3 (k j : Fin 4) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun q : ℝ × Y => ⟪unit j, R q.1 q.2 (unit k)⟫ • unit j) p := (h1 k j).smul contMDiffAt_const
  have h4 (k : Fin 4) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun q : ℝ × Y => ∑ j, ⟪unit j, R q.1 q.2 (unit k)⟫ • unit j) p :=
    contMDiffAt_finsetSum fun j _ => h3 k j
  have h5 (k : Fin 4) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun _ : ℝ × Y => ⟪unit k, h⟫) p := contMDiffAt_const
  exact contMDiffAt_finsetSum fun k _ => (h5 k).smul (h4 k)

end Retraction

end SeibergWitten.VortexSurface
