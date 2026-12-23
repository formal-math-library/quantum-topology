/-
The affine transport of a flat connection and a twisted closed form.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.Cocycle
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.LocalPotential
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation.Basic
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The affine transport

The local potentials `(S, q)` of a flat connection `A` and a form `b` with `*d_A b = 0` are
potentials of a path transport with values in the affine group `ℍ ⋊ S³`.  Its holonomy is a
representation with a cocycle.  Where a multiple of the cocycle is the coboundary of `u`, the same
multiple of `b` is the covariant derivative of a function with value `-u` at the base point.

* `FarTopology.InstantonClosed.Poincare.Affine`: the affine group.
* `FarTopology.InstantonClosed.Poincare.exists_affineHolonomy`: the holonomy and the functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed.Poincare

/-- Conjugation by unit quaternions on the additive group of quaternions. -/
def conjAction : unitary ℍ[ℝ] →* MulAut (Multiplicative ℍ[ℝ]) where
  toFun q := AddEquiv.toMultiplicative
    { toFun := fun v => (q : ℍ[ℝ]) * v * star (q : ℍ[ℝ])
      invFun := fun v => star (q : ℍ[ℝ]) * v * (q : ℍ[ℝ])
      left_inv := fun v => by
        simp only [← mul_assoc, (Unitary.mem_iff.1 q.2).1, one_mul]
        rw [mul_assoc, (Unitary.mem_iff.1 q.2).1, mul_one]
      right_inv := fun v => by
        simp only [← mul_assoc, (Unitary.mem_iff.1 q.2).2, one_mul]
        rw [mul_assoc, (Unitary.mem_iff.1 q.2).2, mul_one]
      map_add' := fun v w => by simp only [mul_add, add_mul] }
  map_one' := MulEquiv.ext fun v => congrArg Multiplicative.ofAdd
    (show ((1 : unitary ℍ[ℝ]) : ℍ[ℝ]) * v.toAdd * star ((1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = v.toAdd by
      simp)
  map_mul' p q := MulEquiv.ext fun v => congrArg Multiplicative.ofAdd
    (show ((p * q : unitary ℍ[ℝ]) : ℍ[ℝ]) * v.toAdd * star ((p * q : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      (p : ℍ[ℝ]) * ((q : ℍ[ℝ]) * v.toAdd * star (q : ℍ[ℝ])) * star (p : ℍ[ℝ]) by
      simp [mul_assoc])

/-- The affine group of the quaternions with unit linear parts acting by conjugation. -/
abbrev Affine : Type :=
  Multiplicative ℍ[ℝ] ⋊[conjAction] unitary ℍ[ℝ]

/-- The translation part of an element of the affine group. -/
def translation (a : Affine) : ℍ[ℝ] :=
  Multiplicative.toAdd a.left

/-- The linear part of an element of the affine group, as a homomorphism. -/
def linearPart : Affine →* ℍ[ℝ] :=
  (unitary ℍ[ℝ]).subtype.comp SemidirectProduct.rightHom

/-- The translation part of one is zero. -/
@[simp] theorem translation_one : translation 1 = 0 :=
  rfl

/-- The translation part of a product. -/
theorem translation_mul (a b : Affine) :
    translation (a * b) =
      translation a + linearPart a * translation b * star (linearPart a) :=
  rfl

/-- The conjugate of the linear part is a left inverse. -/
theorem star_linearPart_mul (a : Affine) : star (linearPart a) * linearPart a = 1 :=
  (Unitary.mem_iff.1 a.right.2).1

/-- The conjugate of the linear part is a right inverse. -/
theorem linearPart_mul_star (a : Affine) : linearPart a * star (linearPart a) = 1 :=
  (Unitary.mem_iff.1 a.right.2).2

/-- The linear part has squared norm one. -/
theorem normSq_linearPart (a : Affine) : Quaternion.normSq (linearPart a) = 1 := by
  have h := linearPart_mul_star a
  rw [Quaternion.self_mul_star, ← Quaternion.coe_one] at h
  exact Quaternion.coe_injective h

/-- The linear part of an inverse is the conjugate. -/
theorem linearPart_inv (a : Affine) : linearPart a⁻¹ = star (linearPart a) :=
  rfl

/-- The translation part of an inverse. -/
theorem translation_inv (a : Affine) :
    translation a⁻¹ = -(star (linearPart a) * translation a * linearPart a) := by
  show star (linearPart a) * -translation a * star (star (linearPart a)) = _
  rw [star_star, mul_neg, neg_mul]

/-- An element of the affine group is given by its two parts. -/
theorem affine_ext {a b : Affine} (ht : translation a = translation b)
    (hl : linearPart a = linearPart b) : a = b :=
  SemidirectProduct.ext ht (Subtype.ext hl)

/-- The real part of the translation, a homomorphism. -/
def translationRe : Affine →* Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd (translation a).re
  map_one' := rfl
  map_mul' a b := by
    rw [translation_mul, Quaternion.re_add, re_conj (normSq_linearPart a), ofAdd_add]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A b : Form M}

/-- The potential with values in the affine group of a gauge transformation and a function. -/
def affinePoint {q : M → ℍ[ℝ]} (hq : q ∈ gaugeGroup M) (S : M → ℍ[ℝ]) (y : M) : Affine :=
  ⟨Multiplicative.ofAdd (S y), ⟨q y, Unitary.mem_iff.2
    ⟨star_mul_of_mem_gaugeGroup hq y, mul_star_of_mem_gaugeGroup hq y⟩⟩⟩

omit [IsManifold (𝓡 3) ∞ M] in
@[simp] theorem translation_affinePoint {q : M → ℍ[ℝ]} (hq : q ∈ gaugeGroup M) (S : M → ℍ[ℝ])
    (y : M) : translation (affinePoint hq S y) = S y :=
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
@[simp] theorem linearPart_affinePoint {q : M → ℍ[ℝ]} (hq : q ∈ gaugeGroup M) (S : M → ℍ[ℝ])
    (y : M) : linearPart (affinePoint hq S y) = q y :=
  rfl

/-- Two local potentials differ by a locally constant element on the left. -/
theorem eventually_affinePoint_mul_inv_eq {U U' : Set M} {q q' S S' : M → ℍ[ℝ]} (hU : IsOpen U)
    (hU' : IsOpen U') (hq : q ∈ gaugeGroup M) (hq' : q' ∈ gaugeGroup M)
    (hS : ∀ y ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) S y)
    (hS' : ∀ y ∈ U', MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) S' y)
    (hd : ∀ y ∈ U, ∀ a, e.deriv a q y = q y * A a y ∧
      e.deriv a S y = q y * b a y * star (q y))
    (hd' : ∀ y ∈ U', ∀ a, e.deriv a q' y = q' y * A a y ∧
      e.deriv a S' y = q' y * b a y * star (q' y)) {x : M} (hx : x ∈ U ∩ U') :
    ∀ᶠ y in 𝓝 x, affinePoint hq' S' y * (affinePoint hq S y)⁻¹ =
      affinePoint hq' S' x * (affinePoint hq S x)⁻¹ := by
  have hN : U ∩ U' ∈ 𝓝 x := (hU.inter hU').mem_nhds hx
  set C : M → ℍ[ℝ] := fun y => q' y * star (q y) with hC
  have hCx : ∀ᶠ y in 𝓝 x, C y = C x := by
    have hCs := mul_mem_gaugeGroup hq' (star_mem_gaugeGroup hq)
    refine Manifold.eventually_eq_of_frameDeriv_eq_zero e.isFrame
      (Eventually.of_forall fun y => mdifferentiableAt_of_mem_gaugeGroup hCs y) ?_
    filter_upwards [hN] with y hy a
    change e.deriv a C y = 0
    rw [hC, e.deriv_fun_mul a (mdifferentiableAt_of_mem_gaugeGroup hq' y)
      (mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hq) y),
      deriv_star_of_mem_gaugeGroup e hq, (hd y hy.1 a).1, (hd' y hy.2 a).1,
      ← mul_assoc (star (q y)), star_mul_of_mem_gaugeGroup hq, one_mul]
    noncomm_ring
  -- the translation part
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := -ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (C x) (star (C x)) with hL
  have hLS : ∀ y ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => L (S y)) y := fun y hy =>
    L.differentiableAt.mdifferentiableAt.comp y (hS y hy)
  have hDx : ∀ᶠ y in 𝓝 x, S' y + L (S y) = S' x + L (S x) := by
    refine Manifold.eventually_eq_of_frameDeriv_eq_zero e.isFrame ?_ ?_
    · filter_upwards [hN] with y hy
      exact (hS' y hy.2).add (hLS y hy.1)
    · filter_upwards [hN, hCx] with y hy hy' a
      change e.deriv a (fun y => S' y + L (S y)) y = 0
      rw [e.deriv_fun_add a (hS' y hy.2) (hLS y hy.1),
        show e.deriv a (fun y => L (S y)) y = L (e.deriv a S y) from
          deriv_clm_comp e L (hS y hy.1) a, (hd y hy.1 a).2, (hd' y hy.2 a).2, hL, ← hy']
      simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hC,
        star_mul, star_star, mul_assoc]
      simp only [← mul_assoc (star (q y)) (q y), star_mul_of_mem_gaugeGroup hq, one_mul,
        add_neg_cancel]
  filter_upwards [hCx, hDx] with y hy hy'
  refine affine_ext ?_ ?_
  · simp only [hL, neg_apply, ContinuousLinearMap.mulLeftRight_apply] at hy'
    simp only [translation_mul, translation_inv, translation_affinePoint, linearPart_affinePoint,
      mul_neg, neg_mul]
    have hz : ∀ z, q' z * (star (q z) * S z * q z) * star (q' z) = C z * S z * star (C z) :=
      fun z => by simp only [hC, star_mul, star_star, mul_assoc]
    rw [hz, hz, hy]
    exact hy'
  · simpa only [map_mul, linearPart_inv, linearPart_affinePoint] using hy

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The affine holonomy.**  A flat connection `A` and a form `b` with `*d_A b = 0` have a
holonomy in the affine group with imaginary translations, and where `r` times the translations
is the coboundary of `u` there is an imaginary function `φ` with `d_A φ = r b` and value `-u` at
the base point. -/
theorem exists_affineHolonomy (hA : IsConnection A) (hflat : starCurvature e A = 0)
    (hb : IsConnection b) (hcl : starCovCurl e A b = 0) (x₀ : M) :
    ∃ Φ : FundamentalGroup M x₀ →* Affine, (∀ γ, (translation (Φ γ)).re = 0) ∧
      ∀ (u : ℍ[ℝ]) (r : ℝ), u.re = 0 →
        (∀ γ, r • translation (Φ γ) = u - linearPart (Φ γ) * u * star (linearPart (Φ γ))) →
          ∃ φ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ (∀ x, (φ x).re = 0) ∧
            covDeriv e A φ = r • b ∧ φ x₀ = -u := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose U q S hUo hxU hq hS hd using exists_localPotential (e := e) hA hflat hb hcl
  have hSd : ∀ i, ∀ y ∈ U i, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (S i) y := fun i y hy =>
    (hS i y hy).2.mdifferentiableAt (by simp)
  obtain ⟨T, hT⟩ := PathTransport.exists_forall_isPotentialOn U hUo (fun x => ⟨x, hxU x⟩)
    (fun i => affinePoint (hq i) (S i)) fun i j x hx =>
      eventually_affinePoint_mul_inv_eq (hUo i) (hUo j) (hq i) (hq j) (hSd i) (hSd j) (hd i)
        (hd j) hx
  -- the translations are imaginary
  have hre : ∀ {x y : M} (p : Path x y), (translation (T.toFun p)).re = 0 := by
    intro x y p
    have h := PathTransport.eq_of_forall_nhds (T.map translationRe)
      (PathTransport.trivial M (Multiplicative ℝ)) (fun z => ⟨U z, (hUo z).mem_nhds (hxU z),
        fun a c γ hγ => ?_⟩) p
    · exact congrArg Multiplicative.toAdd h
    · change translationRe (T.toFun γ) = 1
      rw [hT z γ hγ, map_mul, map_inv]
      have e₁ : ∀ d ∈ U z, translationRe (affinePoint (hq z) (S z) d) = 1 := fun d hd =>
        congrArg Multiplicative.ofAdd (hS z d hd).1
      rw [e₁ a (γ.source ▸ hγ 0), e₁ c (γ.target ▸ hγ 1), inv_one, one_mul]
  refine ⟨T.holonomyHom x₀, fun γ => ?_, fun u r hu hinv => ?_⟩
  · induction γ using Quotient.inductionOn with
    | _ p =>
      change (translation (T.toFun p)⁻¹).re = 0
      rw [← PathTransport.toFun_symm, hre]
  -- the value at the end of a path
  set F : Affine → ℍ[ℝ] := fun a =>
    star (linearPart a) * (r • translation a - u) * linearPart a with hF
  have hloop : ∀ (l : Path x₀ x₀), r • translation (T.toFun l) =
      u - linearPart (T.toFun l) * u * star (linearPart (T.toFun l)) := fun l => by
    have h := hinv (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))⁻¹
    rwa [map_inv, PathTransport.holonomyHom_mk, inv_inv] at h
  have hFmul : ∀ a c : Affine, F (a * c) = star (linearPart c) *
      (F a + r • translation c) * linearPart c := fun a c => by
    simp only [hF, map_mul, star_mul, translation_mul, smul_add, mul_add, add_mul, mul_sub,
      sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    simp only [← mul_assoc (star (linearPart a)) (linearPart a), star_linearPart_mul, one_mul]
    abel
  have hindep : ∀ {x : M} (p p' : Path x₀ x), F (T.toFun p) = F (T.toFun p') := fun p p' => by
    have hp : T.toFun p = T.toFun (p.trans p'.symm) * T.toFun p' := by
      rw [T.map_trans, PathTransport.toFun_symm, inv_mul_cancel_right]
    have h1 : F (T.toFun (p.trans p'.symm)) = -u := by
      simp only [hF, hloop, sub_sub_cancel_left, mul_neg, neg_mul, ← mul_assoc,
        star_linearPart_mul, one_mul]
      rw [mul_assoc, star_linearPart_mul, mul_one]
    rw [hp, hFmul, h1]
    simp only [hF]
    rw [neg_add_eq_sub]
  set φ : M → ℍ[ℝ] := fun x => F (T.toFun (PathConnectedSpace.somePath x₀ x)) with hφ
  -- near every point the function is `q⁻¹ (K + r S) q`
  have hlocal : ∀ x, ∃ K : ℍ[ℝ], K.re = 0 ∧
      φ =ᶠ[𝓝 x] fun y => star (q x y) * (K + r • S x y) * q x y := fun x => by
    set a := T.toFun (PathConnectedSpace.somePath x₀ x) * (affinePoint (hq x) (S x) x)⁻¹ with ha
    refine ⟨F a, ?_, ?_⟩
    · have hta : (translation a).re = 0 := by
        rw [ha, translation_mul, Quaternion.re_add, re_conj (normSq_linearPart _), hre,
          translation_inv, Quaternion.re_neg, translation_affinePoint, linearPart_affinePoint,
          re_star_mul_mul (star_mul_of_mem_gaugeGroup (hq x) x), (hS x x (hxU x)).1]
        simp
      rw [hF, re_star_mul_mul (star_linearPart_mul a)]
      simp [hta, hu]
    · filter_upwards [((hUo x).pathComponentIn x).mem_nhds (mem_pathComponentIn_self (hxU x))]
        with y hy
      have hj : JoinedIn (U x) x y := hy
      simp only [hφ]
      rw [hindep _ ((PathConnectedSpace.somePath x₀ x).trans hj.somePath), T.map_trans,
        hT x hj.somePath hj.somePath_mem, ← mul_assoc, ← ha, hFmul]
      rfl
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := r • ContinuousLinearMap.id ℝ ℍ[ℝ] with hL
  have hrS : ∀ x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => r • S x y) x := fun x => by
    have h := L.contDiff.contMDiff.contMDiffAt.comp x (hS x x (hxU x)).2
    simpa [hL, Function.comp_def] using h
  have hKS : ∀ (x : M) (K : ℍ[ℝ]),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => K + r • S x y) x := fun x K =>
    contMDiffAt_const.add (hrS x)
  have hsm' : ∀ (x : M) (K : ℍ[ℝ]), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun y => star (q x y) * (K + r • S x y)) x := fun x K =>
    contDiff_mul.comp_contMDiffAt (((star_mem_gaugeGroup (hq x)).1 x).prodMk_space (hKS x K))
  have hsm : ∀ (x : M) (K : ℍ[ℝ]), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun y => star (q x y) * (K + r • S x y) * q x y) x := fun x K =>
    contDiff_mul.comp_contMDiffAt ((hsm' x K).prodMk_space ((hq x).1 x))
  refine ⟨φ, fun x => ?_, fun x => ?_, funext fun a => funext fun x => ?_, ?_⟩
  · obtain ⟨K, -, hK⟩ := hlocal x
    exact (hsm x K).congr_of_eventuallyEq hK
  · obtain ⟨K, hK0, hK⟩ := hlocal x
    rw [hK.eq_of_nhds, re_star_mul_mul (star_mul_of_mem_gaugeGroup (hq x) x)]
    simp [hK0, (hS x x (hxU x)).1]
  · obtain ⟨K, -, hK⟩ := hlocal x
    have hq₁ := mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup (hq x)) x
    have hq₂ := (hKS x K).mdifferentiableAt (by simp)
    have hq₁₂ := (hsm' x K).mdifferentiableAt (by simp)
    have hd₂ : e.deriv a (fun y => K + r • S x y) x = r • e.deriv a (S x) x := by
      rw [e.deriv_fun_add a mdifferentiableAt_const ((hrS x).mdifferentiableAt (by simp))]
      refine (congrArg₂ (· + ·) (Manifold.frameDeriv_fun_const e.toFun a K x)
        (deriv_clm_comp e L (hSd x x (hxU x)) a)).trans ?_
      simp [hL]
    simp only [covDeriv, Pi.smul_apply, Ring.lie_def, Casson.deriv_congr_germ e a hK,
      hK.eq_of_nhds]
    rw [e.deriv_fun_mul a hq₁₂ (mdifferentiableAt_of_mem_gaugeGroup (hq x) x),
      e.deriv_fun_mul a hq₁ hq₂, hd₂, deriv_star_of_mem_gaugeGroup e (hq x),
      (hd x x (hxU x) a).1, (hd x x (hxU x) a).2]
    have hs := star_mul_of_mem_gaugeGroup (hq x) x
    simp only [← mul_assoc (star (q x x)) (q x x), hs, one_mul, add_mul, mul_add, mul_smul_comm,
      smul_mul_assoc, mul_assoc, mul_one, neg_mul]
    module
  · change F (T.toFun (PathConnectedSpace.somePath x₀ x₀)) = -u
    rw [hindep _ (Path.refl x₀), T.map_refl]
    simp [hF]

end FarTopology.InstantonClosed.Poincare
