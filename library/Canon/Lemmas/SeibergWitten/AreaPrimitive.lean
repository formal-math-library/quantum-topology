/-
A primitive of the difference of the pull-backs of the area form of the sphere by two maps which
are nowhere antipodal, in the calculus of a frame.
-/
import Canon.Lemmas.Manifold.AngularVelocity
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Two maps to the sphere which are nowhere antipodal

Let `N` and `N'` be maps from a manifold with a frame `e` to the unit sphere of `ℝ³`.  The
pull-back of the area form of the sphere by `N` has the value `N · (e i N × e j N)` on the frame
fields `e i, e j`.  Where `N` and `N'` are not antipodal, the difference of the two pull-backs is
the exterior derivative of the one-form with the components

`((N' × N) · (e l N + e l N')) / (1 + N · N')`

in the frame (`SeibergWitten.areaPrimitive`): this is
`SeibergWitten.areaComponent_sub_eq_frameCurl`.  The proof is the Leibniz rule, the commutation
rule of the derivatives along the frame, and two identities of vector algebra.

The pull-back of the area form by one map to the sphere is closed, in the components of the
frame: `SeibergWitten.sum_frameDeriv_areaComponent`.

On a closed three-manifold, Stokes' formula then gives
`SeibergWitten.integral_sum_mul_areaComponent_sub_eq_zero`: the integral of `η ∧ (N^* σ - N'^* σ)`
vanishes for a closed one-form `η` and two maps `N`, `N'` to the sphere which are joined, off an
open set on which `η` is exact, by a chain of maps with consecutive ones nowhere antipodal
(`SeibergWitten.areaComponent_sub_eq_frameCurl_of_chain` gives the primitive of the chain).
-/

open scoped Manifold ContDiff Topology
open Set Matrix Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

/-! ### Vector algebra -/

/-- Three vectors orthogonal to a unit vector of `ℝ³` are linearly dependent. -/
theorem dotProduct_cross_eq_zero_of_orthogonal (n X Y Z : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (hX : n ⬝ᵥ X = 0) (hY : n ⬝ᵥ Y = 0) (hZ : n ⬝ᵥ Z = 0) : X ⬝ᵥ (Y ⨯₃ Z) = 0 := by
  linear_combination (norm := (simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring))
    (-(X ⬝ᵥ (Y ⨯₃ Z))) * hn + (n ⬝ᵥ (Y ⨯₃ Z)) * hX + (X ⬝ᵥ (n ⨯₃ Z)) * hY
      + (X ⬝ᵥ (Y ⨯₃ n)) * hZ

/-- For unit vectors `N`, `N'` and tangent vectors `X` at `N`, `Y'` at `N'`: the mixed part of
the exterior derivative of the primitive vanishes. -/
theorem area_mixed (N N' X Y' : Fin 3 → ℝ) (hN : N ⬝ᵥ N = 1) (hN' : N' ⬝ᵥ N' = 1)
    (hX : N ⬝ᵥ X = 0) (hY' : N' ⬝ᵥ Y' = 0) :
    (1 + N ⬝ᵥ N') * ((N' - N) ⬝ᵥ (X ⨯₃ Y')) =
      ((N' ⨯₃ N) ⬝ᵥ Y') * (X ⬝ᵥ N') - ((N' ⨯₃ N) ⬝ᵥ X) * (N ⬝ᵥ Y') := by
  linear_combination (norm := (simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.sub_apply,
      Matrix.head_cons, Matrix.tail_cons]; ring))
    (-(N' ⬝ᵥ (X ⨯₃ Y'))) * hN - (N ⬝ᵥ (N' ⨯₃ Y')) * hX + (N ⬝ᵥ (X ⨯₃ Y')) * hN'
      + (N ⬝ᵥ (N' ⨯₃ X)) * hY'

/-- For unit vectors `N`, `N'` and tangent vectors `X`, `Y` at `N`: the area form at `N` is the
part of the exterior derivative of the primitive in which only `N` is differentiated. -/
theorem area_pure (N N' X Y : Fin 3 → ℝ) (hN : N ⬝ᵥ N = 1) (hN' : N' ⬝ᵥ N' = 1)
    (hX : N ⬝ᵥ X = 0) (hY : N ⬝ᵥ Y = 0) :
    (1 + N ⬝ᵥ N') ^ 2 * (N ⬝ᵥ (X ⨯₃ Y)) =
      (1 + N ⬝ᵥ N') * ((N' ⨯₃ X) ⬝ᵥ Y - (N' ⨯₃ Y) ⬝ᵥ X)
        - (((N' ⨯₃ N) ⬝ᵥ Y) * (X ⬝ᵥ N') - ((N' ⨯₃ N) ⬝ᵥ X) * (Y ⬝ᵥ N')) := by
  have hw : X ⨯₃ Y = (N ⬝ᵥ (X ⨯₃ Y)) • N := by
    have h1 := cross_cross_eq_smul_sub_smul' N N (X ⨯₃ Y)
    rw [cross_cross_eq_smul_sub_smul' N X Y, hY, dotProduct_comm X N, hX, zero_smul, zero_smul,
      sub_zero, map_zero, hN, one_smul] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  have h1 : N' ⬝ᵥ (X ⨯₃ Y) = (N ⬝ᵥ (X ⨯₃ Y)) * (N ⬝ᵥ N') := by
    conv_lhs => rw [hw, dotProduct_smul, smul_eq_mul, dotProduct_comm N' N]
  have h2 : (N' ⨯₃ X) ⬝ᵥ Y = N' ⬝ᵥ (X ⨯₃ Y) := by
    rw [dotProduct_comm, triple_product_permutation]
  have h3 : (N' ⨯₃ Y) ⬝ᵥ X = -(N' ⬝ᵥ (X ⨯₃ Y)) := by
    rw [dotProduct_comm, triple_product_permutation, ← cross_anticomm, dotProduct_neg]
  have h4 := cross_dot_cross N' N N' (Y ⨯₃ X)
  rw [cross_cross_eq_smul_sub_smul' N' Y X, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← cross_anticomm X Y, dotProduct_neg, dotProduct_neg, hN', h1] at h4
  rw [h2, h3, h1, dotProduct_comm X N']
  linear_combination h4

/-- **The area form of the sphere at two points which are not antipodal.**  For unit vectors
`N`, `N'`, tangent vectors `X`, `Y` at `N` and `X'`, `Y'` at `N'`, the difference
`N · (X × Y) - N' · (X' × Y')` of the area forms, times `(1 + N · N')²`, is the first order part
of the exterior derivative of the one-form `((N' × N) · (dN + dN')) / (1 + N · N')`. -/
theorem area_sub_area (N N' X Y X' Y' : Fin 3 → ℝ) (hN : N ⬝ᵥ N = 1) (hN' : N' ⬝ᵥ N' = 1)
    (hX : N ⬝ᵥ X = 0) (hY : N ⬝ᵥ Y = 0) (hX' : N' ⬝ᵥ X' = 0) (hY' : N' ⬝ᵥ Y' = 0) :
    (1 + N ⬝ᵥ N') ^ 2 * (N ⬝ᵥ (X ⨯₃ Y) - N' ⬝ᵥ (X' ⨯₃ Y')) =
      (1 + N ⬝ᵥ N') * ((X' ⨯₃ N + N' ⨯₃ X) ⬝ᵥ (Y + Y') - (Y' ⨯₃ N + N' ⨯₃ Y) ⬝ᵥ (X + X'))
        - (((N' ⨯₃ N) ⬝ᵥ (Y + Y')) * (X ⬝ᵥ N' + N ⬝ᵥ X')
          - ((N' ⨯₃ N) ⬝ᵥ (X + X')) * (Y ⬝ᵥ N' + N ⬝ᵥ Y')) := by
  have h1 := area_pure N N' X Y hN hN' hX hY
  have h2 := area_pure N' N X' Y' hN' hN hX' hY'
  have h3 := area_mixed N N' X Y' hN hN' hX hY'
  have h4 := area_mixed N' N X' Y hN' hN hX' hY
  have hc : ∀ u v w : Fin 3 → ℝ, u ⬝ᵥ (v ⨯₃ w) = (u ⨯₃ v) ⬝ᵥ w := fun u v w => by
    rw [dotProduct_comm (u ⨯₃ v), triple_product_permutation w]
  have ha : ∀ u v w : Fin 3 → ℝ, (u ⨯₃ v) ⬝ᵥ w = -((v ⨯₃ u) ⬝ᵥ w) := fun u v w => by
    rw [← cross_anticomm, neg_dotProduct]
  have hr : ∀ u v w : Fin 3 → ℝ, (u ⨯₃ v) ⬝ᵥ w = (w ⨯₃ u) ⬝ᵥ v := fun u v w => by
    rw [← hc, ← hc, triple_product_permutation w]
  rw [ha N X', ha N Y', ha N N', ha N N', dotProduct_comm N' N, dotProduct_comm X' N,
    dotProduct_comm Y' N] at h2
  rw [sub_dotProduct, hc, hc N X, hr N X] at h3
  rw [sub_dotProduct, hc, hc N' X', ha N X', hr N' X', ha Y N', ha N N', ha N N',
    dotProduct_comm N' N, dotProduct_comm X' N, dotProduct_comm N' Y] at h4
  simp only [add_dotProduct, dotProduct_add]
  linear_combination h1 - h2 - h3 + h4

/-! ### The primitive -/

section Primitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The components in the frame `e` of the one-form `((N' × N) · (dN + dN')) / (1 + N · N')`
attached to two maps `N`, `N'` to `ℝ³`.  For maps to the unit sphere which are not antipodal its
exterior derivative is the difference of the pull-backs of the area form of the sphere. -/
def areaPrimitive (e : Fin 3 → (x : M) → TangentSpace I x) (N N' : M → Fin 3 → ℝ) (l : Fin 3)
    (y : M) : ℝ :=
  ((N' y ⨯₃ N y) ⬝ᵥ (frameDeriv e l N y + frameDeriv e l N' y)) / (1 + N y ⬝ᵥ N' y)

/-- The value `N · (e i N × e j N)` on the frame fields `e i, e j` of the pull-back by the map
`N` of the area form of the unit sphere of `ℝ³`. -/
def areaComponent (e : Fin 3 → (x : M) → TangentSpace I x) (N : M → Fin 3 → ℝ) (i j : Fin 3)
    (y : M) : ℝ :=
  N y ⬝ᵥ (frameDeriv e i N y ⨯₃ frameDeriv e j N y)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The primitive near a point depends only on the two maps near the point. -/
theorem areaPrimitive_congr {N₁ N₂ N₁' N₂' : M → Fin 3 → ℝ} {x : M} (h : N₁ =ᶠ[𝓝 x] N₂)
    (h' : N₁' =ᶠ[𝓝 x] N₂') (l : Fin 3) :
    areaPrimitive e N₁ N₁' l =ᶠ[𝓝 x] areaPrimitive e N₂ N₂' l := by
  filter_upwards [h.eventually_nhds, h'.eventually_nhds] with y hy hy'
  have hy1 : N₁ =ᶠ[𝓝 y] N₂ := hy
  have hy2 : N₁' =ᶠ[𝓝 y] N₂' := hy'
  unfold areaPrimitive frameDeriv
  rw [hy1.mfderiv_eq, hy2.mfderiv_eq, hy1.self_of_nhds, hy2.self_of_nhds]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The pull-back of the area form near a point depends only on the map near the point. -/
theorem areaComponent_congr {N₁ N₂ : M → Fin 3 → ℝ} {x : M} (h : N₁ =ᶠ[𝓝 x] N₂)
    (i j : Fin 3) : areaComponent e N₁ i j =ᶠ[𝓝 x] areaComponent e N₂ i j := by
  filter_upwards [h.eventually_nhds] with y hy
  have hy1 : N₁ =ᶠ[𝓝 y] N₂ := hy
  unfold areaComponent frameDeriv
  rw [hy1.mfderiv_eq, hy1.self_of_nhds]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The components of the pull-back of the area form by a smooth map are smooth. -/
theorem contMDiff_areaComponent (he : IsLocalFrameOn I E ∞ e univ) {N : M → Fin 3 → ℝ}
    (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N) (i j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (areaComponent e N i j) :=
  contMDiff_dotProduct hN (contMDiff_cross
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hN)
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hN))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The primitive of two smooth maps is smooth at the points where they are not antipodal. -/
theorem contMDiffAt_areaPrimitive (he : IsLocalFrameOn I E ∞ e univ) {N N' : M → Fin 3 → ℝ}
    (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N) (hN' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N') {x : M}
    (hs : 1 + N x ⬝ᵥ N' x ≠ 0) (l : Fin 3) :
    ContMDiffAt I 𝓘(ℝ) ∞ (areaPrimitive e N N' l) x := by
  have hE := contMDiff_totalSpace_of_isLocalFrameOn he l
  have h1 : ContMDiff I 𝓘(ℝ) ∞ fun y =>
      (N' y ⨯₃ N y) ⬝ᵥ (frameDeriv e l N y + frameDeriv e l N' y) :=
    contMDiff_dotProduct (contMDiff_cross hN' hN)
      ((contMDiff_frameDeriv hE hN).add (contMDiff_frameDeriv hE hN'))
  have h2 : ContMDiff I 𝓘(ℝ) ∞ fun y => 1 + N y ⬝ᵥ N' y :=
    contMDiff_const.add (contMDiff_dotProduct hN hN')
  exact (h1 x).div₀ (h2 x) hs

/-- Two maps to the sphere which are not antipodal, smooth on the whole manifold.  Let `N`, `N'`
be smooth maps to `ℝ³` which have unit length near `x` and are not antipodal at `x`.  At `x` the
difference of the values `N · (e i N × e j N)` and `N' · (e i N' × e j N')` of the pull-backs of
the area form of the sphere on the frame fields is the value
`e i (μ j) - e j (μ i) - ∑ l, c i j l * μ l` of the exterior derivative of the one-form with
the components `μ l = SeibergWitten.areaPrimitive`. -/
theorem areaComponent_sub_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ)
    {N N' : M → Fin 3 → ℝ} (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N)
    (hN' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N') {x : M}
    (hu : ∀ᶠ y in 𝓝 x, N y ⬝ᵥ N y = 1) (hu' : ∀ᶠ y in 𝓝 x, N' y ⬝ᵥ N' y = 1)
    (hs : 1 + N x ⬝ᵥ N' x ≠ 0) (i j : Fin 3) :
    areaComponent e N i j x - areaComponent e N' i j x =
      frameDeriv e i (areaPrimitive e N N' j) x - frameDeriv e j (areaPrimitive e N N' i) x
        - ∑ l, structureFunction he i j l x * areaPrimitive e N N' l x := by
  unfold areaComponent
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  have hdN : ∀ l, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (frameDeriv e l N) :=
    fun l => contMDiff_frameDeriv (hE l) hN
  have hdN' : ∀ l, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (frameDeriv e l N') :=
    fun l => contMDiff_frameDeriv (hE l) hN'
  have md : ∀ {f : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
      MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) f x := fun h => (h x).mdifferentiableAt (by simp)
  have md1 : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → MDifferentiableAt I 𝓘(ℝ) f x :=
    fun h => (h x).mdifferentiableAt (by simp)
  -- the tangency conditions
  have hc : ∀ {F : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ F →
      (∀ᶠ y in 𝓝 x, F y ⬝ᵥ F y = 1) → ∀ l, F x ⬝ᵥ frameDeriv e l F x = 0 := by
    intro F hF hF1 l
    have h1 : frameDeriv e l (fun y => F y ⬝ᵥ F y) x = 0 := by
      have h2 : (fun y => F y ⬝ᵥ F y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hF1
      unfold frameDeriv
      rw [h2.mfderiv_eq, mfderiv_const]
      rfl
    rw [frameDeriv_fun_dotProduct e l (md hF) (md hF), dotProduct_comm (frameDeriv e l F x)] at h1
    linarith
  -- abbreviations
  set s : M → ℝ := fun y => 1 + N y ⬝ᵥ N' y with hsdef
  set w : M → Fin 3 → ℝ := fun y => N' y ⨯₃ N y with hwdef
  set m : Fin 3 → M → Fin 3 → ℝ := fun l y => frameDeriv e l N y + frameDeriv e l N' y
    with hmdef
  set P : Fin 3 → M → ℝ := fun l y => w y ⬝ᵥ m l y with hPdef
  have hμ : ∀ l, areaPrimitive e N N' l = fun y => P l y / s y := fun l => rfl
  have hsm : ContMDiff I 𝓘(ℝ) ∞ s := contMDiff_const.add (contMDiff_dotProduct hN hN')
  have hwm : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ w := contMDiff_cross hN' hN
  have hmm : ∀ l, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (m l) := fun l => (hdN l).add (hdN' l)
  have hPm : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (P l) := fun l => contMDiff_dotProduct hwm (hmm l)
  -- first derivatives
  have hds : ∀ l, frameDeriv e l s x =
      frameDeriv e l N x ⬝ᵥ N' x + N x ⬝ᵥ frameDeriv e l N' x := by
    intro l
    have h1 : frameDeriv e l s x = frameDeriv e l (fun _ : M => (1 : ℝ)) x
        + frameDeriv e l (fun y => N y ⬝ᵥ N' y) x :=
      frameDeriv_fun_add e l (md1 contMDiff_const) (md1 (contMDiff_dotProduct hN hN'))
    rw [h1, frameDeriv_fun_const, zero_add, frameDeriv_fun_dotProduct e l (md hN) (md hN'),
      add_comm]
  have hdw : ∀ l, frameDeriv e l w x =
      frameDeriv e l N' x ⨯₃ N x + N' x ⨯₃ frameDeriv e l N x := fun l => by
    rw [add_comm]
    exact frameDeriv_fun_cross e l (md hN') (md hN)
  have hdm : ∀ l k, frameDeriv e l (m k) x =
      frameDeriv e l (frameDeriv e k N) x + frameDeriv e l (frameDeriv e k N') x :=
    fun l k => frameDeriv_fun_add e l (md (hdN k)) (md (hdN' k))
  have hdP : ∀ l k, frameDeriv e l (P k) x =
      w x ⬝ᵥ frameDeriv e l (m k) x + frameDeriv e l w x ⬝ᵥ m k x :=
    fun l k => frameDeriv_fun_dotProduct e l (md hwm) (md (hmm k))
  -- the quotient rule
  have hsx : s x ≠ 0 := hs
  have hdμ : ∀ l k, frameDeriv e l (areaPrimitive e N N' k) x =
      (frameDeriv e l (P k) x - P k x / s x * frameDeriv e l s x) / s x := by
    intro l k
    have hμd : MDifferentiableAt I 𝓘(ℝ) (areaPrimitive e N N' k) x :=
      (contMDiffAt_areaPrimitive he hN hN' hs k).mdifferentiableAt (by simp)
    have hev : P k =ᶠ[𝓝 x] fun y => areaPrimitive e N N' k y * s y := by
      have h0 : ∀ᶠ y in 𝓝 x, s y ≠ 0 := hsm.continuous.continuousAt.eventually_ne hsx
      filter_upwards [h0] with y hy
      rw [hμ k]
      field_simp
    have h1 : frameDeriv e l (P k) x =
        frameDeriv e l (fun y => areaPrimitive e N N' k y * s y) x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x)) hev.mfderiv_eq
    rw [frameDeriv_fun_mul e l hμd (md1 hsm)] at h1
    rw [h1, hμ k]
    field_simp
    ring
  -- the commutation rule
  have hcomm : ∀ {F : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ F →
      frameDeriv e i (frameDeriv e j F) x - frameDeriv e j (frameDeriv e i F) x =
        ∑ l, structureFunction he i j l x • frameDeriv e l F x :=
    fun hF => frameDeriv_frameDeriv_sub he i j hF x
  have hw2 : w x ⬝ᵥ frameDeriv e i (m j) x - w x ⬝ᵥ frameDeriv e j (m i) x =
      ∑ l, structureFunction he i j l x * P l x := by
    rw [← dotProduct_sub, hdm, hdm]
    have h1 : frameDeriv e i (frameDeriv e j N) x + frameDeriv e i (frameDeriv e j N') x
        - (frameDeriv e j (frameDeriv e i N) x + frameDeriv e j (frameDeriv e i N') x) =
        ∑ l, structureFunction he i j l x • m l x := by
      have h2 := hcomm hN
      have h3 := hcomm hN'
      simp only [hmdef, smul_add, Finset.sum_add_distrib]
      rw [← h2, ← h3]
      abel
    rw [h1, dotProduct_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [dotProduct_smul, smul_eq_mul]
  -- the algebraic identity
  have halg := area_sub_area (N x) (N' x) (frameDeriv e i N x) (frameDeriv e j N x)
    (frameDeriv e i N' x) (frameDeriv e j N' x) (hu.self_of_nhds) (hu'.self_of_nhds)
    (hc hN hu i) (hc hN hu j) (hc hN' hu' i) (hc hN' hu' j)
  have hsq : (s x) ^ 2 ≠ 0 := pow_ne_zero 2 hsx
  refine mul_left_cancel₀ hsq ?_
  have hsum : ∑ l, structureFunction he i j l x * areaPrimitive e N N' l x =
      (∑ l, structureFunction he i j l x * P l x) / s x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by rw [hμ l]; ring
  rw [hdμ i j, hdμ j i, hsum, ← hw2, hdP, hdP, hds, hds, hdw, hdw]
  have hPi : P i x = (N' x ⨯₃ N x) ⬝ᵥ (frameDeriv e i N x + frameDeriv e i N' x) := rfl
  have hPj : P j x = (N' x ⨯₃ N x) ⬝ᵥ (frameDeriv e j N x + frameDeriv e j N' x) := rfl
  have hmi : m i x = frameDeriv e i N x + frameDeriv e i N' x := rfl
  have hmj : m j x = frameDeriv e j N x + frameDeriv e j N' x := rfl
  have hwx : w x = N' x ⨯₃ N x := rfl
  have hsx' : s x = 1 + N x ⬝ᵥ N' x := rfl
  rw [hPi, hPj, hmi, hmj, hwx, hsx'] at *
  rw [halg]
  field_simp
  ring

variable [T2Space M] [CompactSpace M]

omit [BoundarylessManifold I M] in
/-- The primitive of two maps is smooth at a point near which the maps are smooth and at which
they are not antipodal. -/
theorem contMDiffAt_areaPrimitive_of_eventually (he : IsLocalFrameOn I E ∞ e univ)
    {N N' : M → Fin 3 → ℝ} {x : M}
    (hN : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ N y)
    (hN' : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ N' y)
    (hs : 1 + N x ⬝ᵥ N' x ≠ 0) (l : Fin 3) :
    ContMDiffAt I 𝓘(ℝ) ∞ (areaPrimitive e N N' l) x := by
  obtain ⟨G, hG, hGN⟩ := Manifold.exists_contMDiff_eventuallyEq hN
  obtain ⟨G', hG', hGN'⟩ := Manifold.exists_contMDiff_eventuallyEq hN'
  have hs' : 1 + G x ⬝ᵥ G' x ≠ 0 := by rwa [hGN.self_of_nhds, hGN'.self_of_nhds]
  exact (contMDiffAt_areaPrimitive he hG hG' hs' l).congr_of_eventuallyEq
    (areaPrimitive_congr hGN hGN' l).symm

/-- **Two maps to the sphere which are not antipodal.**  Let `N`, `N'` be maps to `ℝ³` which
are smooth and of unit length near `x`, and not antipodal at `x`.  At `x` the difference of the
pull-backs of the area form of the sphere by `N` and by `N'` is the exterior derivative of the
one-form with the components `μ l = SeibergWitten.areaPrimitive`, in the components of the
frame: `N · (e (k + 1) N × e (k + 2) N) - N' · (e (k + 1) N' × e (k + 2) N') = (dμ)_k`. -/
theorem areaComponent_sub_eq_frameCurl (he : IsLocalFrameOn I E ∞ e univ)
    {N N' : M → Fin 3 → ℝ} {x : M}
    (hN : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ N y)
    (hN' : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ N' y)
    (hu : ∀ᶠ y in 𝓝 x, N y ⬝ᵥ N y = 1) (hu' : ∀ᶠ y in 𝓝 x, N' y ⬝ᵥ N' y = 1)
    (hs : 1 + N x ⬝ᵥ N' x ≠ 0) (k : Fin 3) :
    areaComponent e N (k + 1) (k + 2) x - areaComponent e N' (k + 1) (k + 2) x =
      Manifold.frameCurl he (areaPrimitive e N N') k x := by
  obtain ⟨G, hG, hGN⟩ := Manifold.exists_contMDiff_eventuallyEq hN
  obtain ⟨G', hG', hGN'⟩ := Manifold.exists_contMDiff_eventuallyEq hN'
  have hs' : 1 + G x ⬝ᵥ G' x ≠ 0 := by rwa [hGN.self_of_nhds, hGN'.self_of_nhds]
  have hGu : ∀ᶠ y in 𝓝 x, G y ⬝ᵥ G y = 1 := by
    filter_upwards [hGN, hu] with y hy hy1
    rwa [hy]
  have hGu' : ∀ᶠ y in 𝓝 x, G' y ⬝ᵥ G' y = 1 := by
    filter_upwards [hGN', hu'] with y hy hy1
    rwa [hy]
  have h := areaComponent_sub_of_contMDiff he hG hG' hGu hGu' hs' (k + 1) (k + 2)
  rw [← (areaComponent_congr hGN (k + 1) (k + 2)).self_of_nhds,
    ← (areaComponent_congr hGN' (k + 1) (k + 2)).self_of_nhds, h,
    ← Manifold.frameCurl_congr he (fun l => areaPrimitive_congr hGN hGN' l) k]
  rfl

/-- **A chain of maps to the sphere.**  Let `N`, `N'` be maps to `ℝ³` which are joined on an
open set `U` by a chain `p 0 = N, p 1, …, p m = N'` of maps to the unit sphere, smooth on `U`,
consecutive ones nowhere antipodal on `U`.  At the points of `U` the sum of the primitives of
the consecutive pairs is a smooth one-form whose exterior derivative is the difference of the
pull-backs of the area form of the sphere by `N` and by `N'`. -/
theorem areaComponent_sub_eq_frameCurl_of_chain (he : IsLocalFrameOn I E ∞ e univ)
    {N N' : M → Fin 3 → ℝ} {U : Set M} (hU : IsOpen U) {m : ℕ} {p : ℕ → M → Fin 3 → ℝ}
    (hp : ∀ i ≤ m, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ (p i) x)
    (hp1 : ∀ i ≤ m, ∀ x ∈ U, p i x ⬝ᵥ p i x = 1)
    (hp0 : ∀ x ∈ U, p 0 x = N x) (hpm : ∀ x ∈ U, p m x = N' x)
    (hpa : ∀ i < m, ∀ x ∈ U, 1 + p i x ⬝ᵥ p (i + 1) x ≠ 0) {x : M} (hx : x ∈ U) :
    (∀ l, ContMDiffAt I 𝓘(ℝ) ∞
        (fun y => ∑ i ∈ Finset.range m, areaPrimitive e (p i) (p (i + 1)) l y) x) ∧
      ∀ k, areaComponent e N (k + 1) (k + 2) x - areaComponent e N' (k + 1) (k + 2) x =
        Manifold.frameCurl he
          (fun l y => ∑ i ∈ Finset.range m, areaPrimitive e (p i) (p (i + 1)) l y) k x := by
  have hnhds : ∀ i ≤ m, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ (p i) y := fun i hi =>
    Filter.eventually_of_mem (hU.mem_nhds hx) (hp i hi)
  have hnhds1 : ∀ i ≤ m, ∀ᶠ y in 𝓝 x, p i y ⬝ᵥ p i y = 1 :=
    fun i hi => Filter.eventually_of_mem (hU.mem_nhds hx) (hp1 i hi)
  have hμs : ∀ i ∈ Finset.range m, ∀ l,
      ContMDiffAt I 𝓘(ℝ) ∞ (areaPrimitive e (p i) (p (i + 1)) l) x := by
    intro i hi l
    have hi' : i < m := Finset.mem_range.1 hi
    exact contMDiffAt_areaPrimitive_of_eventually he (hnhds i hi'.le) (hnhds (i + 1) hi')
      (hpa i hi' x hx) l
  refine ⟨fun l => ContMDiffAt.sum fun i hi => hμs i hi l, fun k => ?_⟩
  rw [Manifold.frameCurl_finsetSum he (Finset.range m)
    (fun i hi l => (hμs i hi l).mdifferentiableAt (by simp)) k]
  have h0 : N =ᶠ[𝓝 x] p 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hp0 y hy).symm
  have hm : N' =ᶠ[𝓝 x] p m :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hpm y hy).symm
  rw [(areaComponent_congr h0 (k + 1) (k + 2)).self_of_nhds,
    (areaComponent_congr hm (k + 1) (k + 2)).self_of_nhds,
    ← Finset.sum_range_sub' (fun i => areaComponent e (p i) (k + 1) (k + 2) x) m]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m := Finset.mem_range.1 hi
  exact areaComponent_sub_eq_frameCurl he (hnhds i hi'.le) (hnhds (i + 1) hi')
    (hnhds1 i hi'.le) (hnhds1 (i + 1) hi') (hpa i hi' x hx) k

end Primitive

/-! ### The pull-back of the area form is closed -/

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The pull-back of the area form of the sphere is closed.**  Let `N` be a smooth map to `ℝ³`
which has unit length near `x`.  The components `κ i = N · (e (i + 1) N × e (i + 2) N)` in the
frame of the pull-back of the area form of the sphere by `N` satisfy at `x` the equation
`∑ i, (e i (κ i) + (div e i) * κ i) = 0` of closed two-forms. -/
theorem sum_frameDeriv_areaComponent (he : IsLocalFrameOn I E ∞ e univ)
    {N : M → Fin 3 → ℝ} (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N) {x : M}
    (hu : ∀ᶠ y in 𝓝 x, N y ⬝ᵥ N y = 1) :
    ∑ i : Fin 3, (frameDeriv e i (areaComponent e N (i + 1) (i + 2)) x
      + frameDivergence he i x * areaComponent e N (i + 1) (i + 2) x) = 0 := by
  unfold areaComponent
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  have hdN : ∀ l, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (frameDeriv e l N) :=
    fun l => contMDiff_frameDeriv (hE l) hN
  have md : ∀ {f : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
      MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) f x := fun h => (h x).mdifferentiableAt (by simp)
  -- the tangency conditions
  have hc : ∀ l, N x ⬝ᵥ frameDeriv e l N x = 0 := by
    intro l
    have h1 : frameDeriv e l (fun y => N y ⬝ᵥ N y) x = 0 := by
      have h2 : (fun y => N y ⬝ᵥ N y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hu
      unfold frameDeriv
      rw [h2.mfderiv_eq, mfderiv_const]
      rfl
    rw [frameDeriv_fun_dotProduct e l (md hN) (md hN), dotProduct_comm (frameDeriv e l N x)] at h1
    linarith
  -- the Leibniz rule
  have hk : ∀ i j k, frameDeriv e i
      (fun y => N y ⬝ᵥ (frameDeriv e j N y ⨯₃ frameDeriv e k N y)) x =
      N x ⬝ᵥ (frameDeriv e j N x ⨯₃ frameDeriv e i (frameDeriv e k N) x
        + frameDeriv e i (frameDeriv e j N) x ⨯₃ frameDeriv e k N x)
      + frameDeriv e i N x ⬝ᵥ (frameDeriv e j N x ⨯₃ frameDeriv e k N x) := by
    intro i j k
    rw [frameDeriv_fun_dotProduct e i (md hN) (md (contMDiff_cross (hdN j) (hdN k))),
      frameDeriv_fun_cross e i (md (hdN j)) (md (hdN k))]
  -- the commutation rule
  have hcomm : ∀ i j, frameDeriv e j (frameDeriv e i N) x =
      frameDeriv e i (frameDeriv e j N) x
        - ∑ l, structureFunction he i j l x • frameDeriv e l N x := by
    intro i j
    rw [← frameDeriv_frameDeriv_sub he i j hN x]
    abel
  have hs : ∀ i k, structureFunction he i i k x = 0 := fun i k => by
    have := structureFunction_swap he i i k x
    linarith
  have a10 := fun k => structureFunction_swap he 1 0 k x
  have a21 := fun k => structureFunction_swap he 2 1 k x
  have a02 := fun k => structureFunction_swap he 0 2 k x
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have hdet := dotProduct_cross_eq_zero_of_orthogonal (N x) (frameDeriv e 0 N x)
    (frameDeriv e 1 N x) (frameDeriv e 2 N x) hu.self_of_nhds (hc 0) (hc 1) (hc 2)
  simp only [Fin.sum_univ_three, e01, e02, e11, e12, e21, e22, hk, frameDivergence, hs]
  rw [hcomm 0 1, hcomm 1 2, hcomm 2 0]
  simp only [a10, a21, a02, Fin.sum_univ_three]
  linear_combination (norm := skip) 3 * hdet
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Closed

/-! ### A chain of maps to the sphere -/

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Stokes' formula for two maps to the sphere whose pull-backs of the area form differ by
an exact form off a set on which the one-form is exact.**  On a compact Hausdorff three-manifold
without boundary with a smooth frame, let `η` be a closed one-form with smooth components and
let `N`, `N'` be smooth maps to the unit sphere of `ℝ³`.  Suppose the manifold is the union of
an open set `V` on which `η = df`, and of an open set `U` on which `N^* σ - N'^* σ = dμ`, `σ` the
area form of the sphere, for a one-form `μ` smooth on `U`.  Then the integral of
`η ∧ (N^* σ - N'^* σ)`, evaluated on the frame, vanishes. -/
theorem integral_sum_mul_areaComponent_sub_eq_zero_of_frameCurl
    (he : IsLocalFrameOn I E ∞ e univ)
    {η : Fin 3 → M → ℝ} (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l))
    (hηcl : ∀ k x, frameCurl he η k x = 0) {N N' : M → Fin 3 → ℝ}
    (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N) (hN' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N')
    (hN1 : ∀ x, N x ⬝ᵥ N x = 1) (hN'1 : ∀ x, N' x ⬝ᵥ N' x = 1)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {f : M → ℝ} (hf : ∀ x ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (hηf : ∀ l, ∀ x ∈ V, η l x = frameDeriv e l f x)
    {μ : Fin 3 → M → ℝ} (hμ : ∀ l, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ (μ l) x)
    (hNμ : ∀ k, ∀ x ∈ U, areaComponent e N (k + 1) (k + 2) x
      - areaComponent e N' (k + 1) (k + 2) x = frameCurl he μ k x) :
    ∫ x, ∑ k, η k x * (areaComponent e N (k + 1) (k + 2) x
      - areaComponent e N' (k + 1) (k + 2) x) ∂frameVolume e = 0 := by
  have hA : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (areaComponent e N (k + 1) (k + 2)) :=
    fun k => contMDiff_areaComponent he hN _ _
  have hA' : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (areaComponent e N' (k + 1) (k + 2)) :=
    fun k => contMDiff_areaComponent he hN' _ _
  have md1 : ∀ {g : M → ℝ} (x : M), ContMDiff I 𝓘(ℝ) ∞ g → MDifferentiableAt I 𝓘(ℝ) g x :=
    fun x h => (h x).mdifferentiableAt (by simp)
  -- the two-form is smooth and closed
  have hκ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ fun x => areaComponent e N (k + 1) (k + 2) x
      - areaComponent e N' (k + 1) (k + 2) x := fun k => (hA k).sub (hA' k)
  have hκcl : ∀ x, ∑ i : Fin 3, (frameDeriv e i (fun x => areaComponent e N (i + 1) (i + 2) x
        - areaComponent e N' (i + 1) (i + 2) x) x
      + frameDivergence he i x * (areaComponent e N (i + 1) (i + 2) x
        - areaComponent e N' (i + 1) (i + 2) x)) = 0 := by
    intro x
    have h1 := sum_frameDeriv_areaComponent he hN (x := x) (Filter.Eventually.of_forall hN1)
    have h2 := sum_frameDeriv_areaComponent he hN' (x := x) (Filter.Eventually.of_forall hN'1)
    have hsub : ∀ i : Fin 3, frameDeriv e i (fun x => areaComponent e N (i + 1) (i + 2) x
        - areaComponent e N' (i + 1) (i + 2) x) x =
        frameDeriv e i (areaComponent e N (i + 1) (i + 2)) x
          - frameDeriv e i (areaComponent e N' (i + 1) (i + 2)) x := fun i =>
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
        ((md1 x (hA i)).hasMFDerivAt.sub (md1 x (hA' i)).hasMFDerivAt).mfderiv
    simp only [hsub]
    rw [← sub_eq_zero.2 (h1.trans h2.symm), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact integral_sum_mul_eq_zero_of_cover he hη hκ hηcl hκcl hU hV hUV hμ hNμ hf hηf

/-- **Stokes' formula for two maps to the sphere joined by a chain.**  On a compact Hausdorff
three-manifold without boundary with a smooth frame, let `η` be a closed one-form with smooth
components and let `N`, `N'` be smooth maps to the unit sphere of `ℝ³`.  Suppose the manifold is
the union of an open set `V` on which `η = df`, and of an open set `U` on which `N` and `N'` are
joined by a chain `p 0 = N, p 1, …, p m = N'` of smooth maps to the sphere, consecutive ones
nowhere antipodal.  Then the integral of `η ∧ (N^* σ - N'^* σ)`, evaluated on the frame,
vanishes, `σ` the area form of the sphere: on `U` the two-form is the exterior derivative of the
sum of the primitives of the consecutive pairs. -/
theorem integral_sum_mul_areaComponent_sub_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {η : Fin 3 → M → ℝ} (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l))
    (hηcl : ∀ k x, frameCurl he η k x = 0) {N N' : M → Fin 3 → ℝ}
    (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N) (hN' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N')
    (hN1 : ∀ x, N x ⬝ᵥ N x = 1) (hN'1 : ∀ x, N' x ⬝ᵥ N' x = 1)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {f : M → ℝ} (hf : ∀ x ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (hηf : ∀ l, ∀ x ∈ V, η l x = frameDeriv e l f x)
    {m : ℕ} {p : ℕ → M → Fin 3 → ℝ}
    (hp : ∀ i ≤ m, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ (p i) x)
    (hp1 : ∀ i ≤ m, ∀ x ∈ U, p i x ⬝ᵥ p i x = 1)
    (hp0 : ∀ x ∈ U, p 0 x = N x) (hpm : ∀ x ∈ U, p m x = N' x)
    (hpa : ∀ i < m, ∀ x ∈ U, 1 + p i x ⬝ᵥ p (i + 1) x ≠ 0) :
    ∫ x, ∑ k, η k x * (areaComponent e N (k + 1) (k + 2) x
      - areaComponent e N' (k + 1) (k + 2) x) ∂frameVolume e = 0 :=
  integral_sum_mul_areaComponent_sub_eq_zero_of_frameCurl he hη hηcl hN hN' hN1 hN'1 hU hV hUV hf
    hηf
    (fun l _ hx => (areaComponent_sub_eq_frameCurl_of_chain he hU hp hp1 hp0 hpm hpa hx).1 l)
    (fun k _ hx => (areaComponent_sub_eq_frameCurl_of_chain he hU hp hp1 hp0 hpm hpa hx).2 k)

end Chain

end SeibergWitten
