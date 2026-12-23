import Canon.Other.Proofs.Knot.PeripheralSystem
import Canon.Other.Proofs.Lemmas.Knot.Seifert.Twist
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Knot.Tube.Precomp
import Canon.Other.Proofs.Lemmas.Knot.Tube.Torus
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Peripheral pairs and Seifert-framed tubes

Twisting a tube `k` times about its core carries the push-off with framing `k` to the longitude,
so a tube with a peripheral pair can be replaced by a Seifert-framed tube about the same directed
knot whose meridian and longitude correspond to that pair.

## Main results

* `Canon.IsTube.IsPeripheralPair.exists_seifertTube`
-/

noncomputable section

open Topology
open scoped ContDiff

namespace Canon

/-- A homeomorphism gives an isomorphism of fundamental groups at corresponding base points. -/
theorem exists_mulEquiv_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) {x : X} {y : Y} (h : φ x = y) :
    ∃ e : FundamentalGroup X x ≃* FundamentalGroup Y y,
      ∀ g, e g = FundamentalGroup.mapOfEq (φ : C(X, Y)) h g := by
  subst h
  refine ⟨MulEquiv.ofBijective (FundamentalGroup.map (φ : C(X, Y)) x)
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      φ.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _), fun g => ?_⟩
  exact ((FundamentalGroup.mapOfEq_apply _ _ _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-- The homeomorphism `(z, w) ↦ (z, z ^ k w)` of the cylinder, `k` turns about the core. -/
private def cylinderTwist (k : ℤ) : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun x := (x.1, ((x.1 ^ k : Circle) : ℂ) * x.2)
  invFun x := (x.1, ((x.1 ^ (-k) : Circle) : ℂ) * x.2)
  left_inv x := Prod.ext rfl (by simp [-Circle.coe_zpow])
  right_inv x := Prod.ext rfl (by simp [-Circle.coe_zpow])
  continuous_toFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp ((continuous_zpow (G := Circle) k).comp continuous_fst)).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp ((continuous_zpow (G := Circle) (-k)).comp continuous_fst)).mul continuous_snd)

variable {τ : SolidTorus → SphereThree}

/-- The tube turned `k` times about its core. -/
private def twistTube (τ : SolidTorus → SphereThree) (k : ℤ) (x : SolidTorus) : SphereThree :=
  τ (x.1, ⟨((x.1 ^ k : Circle) : ℂ) * x.2, by
    simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 x.2.2⟩)

private theorem isOrientationPreservingTube_twistTube (ho : IsOrientationPreservingTube τ)
    (k : ℤ) : IsOrientationPreservingTube (twistTube τ k) := by
  refine ho.comp_lift (g := cylinderTwist k) (G := axisTurn fun θ => k * θ)
    (cylinderTwist k).isOpenEmbedding (contDiff_axisTurn (contDiff_const.mul contDiff_id))
    (fun u => ?_) (fun u => ?_) fun f hf x => ?_
  · rw [circlePlane_axisTurn]
    show ((circlePlane u).1, (((circlePlane u).1 ^ k : Circle) : ℂ) * (circlePlane u).2) = _
    rw [circlePlane_apply, Circle.exp_intCast_mul]
  · exact lt_of_lt_of_eq one_pos
      (det_fderiv_axisTurn (φ := fun θ => (k : ℝ) * θ) (contDiff_const.mul contDiff_id) u).symm
  · rw [twistTube, hf]
    rfl

/-- A change of base point along the boundary torus takes each peripheral class to the class of
the straight loop with the same coefficients. -/
theorem IsTube.exists_mulEquiv_peripheralClass {X : Type*} [TopologicalSpace X]
    {τ : SolidTorus → X} (hτ : IsTube τ) (p : Torus) :
    ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
        FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1),
      ∀ a b, e (hτ.peripheralClass p a b) =
        FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass a b) := by
  let L : C(Torus, Torus) := ⟨(p * ·), continuous_const_mul p⟩
  obtain ⟨γ⟩ : Joined p 1 := PathConnectedSpace.joined p 1
  have hom : (hτ.torusToCompl.comp L).Homotopic hτ.torusToCompl :=
    ⟨⟨⟨fun x => hτ.torusToCompl (γ x.1 * x.2), by fun_prop⟩,
      fun x => by simp [L], fun x => by simp⟩⟩
  have hL : (hτ.torusToCompl.comp L) 1 = hτ.torusBasePoint p :=
    congrArg hτ.torusBasePoint (mul_one p)
  obtain ⟨q, hq⟩ := exists_mulEquiv_of_homotopic hom hL rfl
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath q, fun a b => ?_⟩
  refine Eq.trans (congrArg _ ?_) (hq (torusBaseClass a b))
  exact (mapOfEq_comp (hτ.torusToCompl.comp L) (torusCurve a b) _ hL
    (by simp [torusCurve, L, ← Prod.one_eq_mk]; rfl) _).symm

/-- A peripheral pair is the meridian and longitude of an orientation-preserving Seifert-framed
tube with the same parametrised core, up to an isomorphism of the knot groups. -/
theorem IsTube.IsPeripheralPair.exists_seifertTube {hτ : IsTube τ} {p : Torus}
    {μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)}
    (h : hτ.IsPeripheralPair p μ ℓ) :
    ∃ (σ : SolidTorus → SphereThree) (hσ : IsTube σ),
      IsOrientationPreservingTube σ ∧ IsSeifertFramed σ ∧
      (∀ z, σ (SolidTorus.core z) = τ (SolidTorus.core z)) ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
          FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1),
        e μ = FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 1 0) ∧
        e ℓ = FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 0 1) := by
  obtain ⟨ho, rfl, k, rfl, hnull⟩ := h
  have ho' := isOrientationPreservingTube_twistTube ho k
  have hσ : IsTube (twistTube τ k) :=
    let ⟨f, hf, hfσ, _⟩ := ho'
    ⟨f, hf, hfσ⟩
  have hcore : ∀ z, twistTube τ k (SolidTorus.core z) = τ (SolidTorus.core z) := fun z =>
    congrArg τ (Prod.ext rfl (Subtype.ext (mul_zero _)))
  have hK : tubeCore (twistTube τ k) = tubeCore τ := congrArg Set.range (funext hcore)
  let M : C(Torus, Torus) := torusMatrixMap 1 0 k 1
  have hbd : ∀ x, tubeComplCongr hK (hσ.torusToCompl x) = hτ.torusToCompl (M x) := fun x =>
    Subtype.ext (congrArg τ (Prod.ext (by simp [M, torusMatrixMap, torusCharacter,
      SolidTorus.boundaryMap]) (Subtype.ext (by simp [M, torusMatrixMap, torusCharacter,
      SolidTorus.boundaryMap]))))
  have hnull₁ : IsNullHomologousCurve (hτ.torusToCompl.comp (torusCurve k 1)) := by
    obtain ⟨γ⟩ : Joined p 1 := PathConnectedSpace.joined p 1
    refine ((isNullHomologous_mapOfEq_iff _).1 hnull).of_homotopic
      ⟨⟨⟨fun x => hτ.torusToCompl (γ x.1 * torusCurve k 1 x.2), by fun_prop⟩,
        fun x => by simp; rfl, fun x => by simp⟩⟩
  have hS : IsSeifertFramed (twistTube τ k) := by
    refine ⟨hσ, ?_⟩
    convert hnull₁.comp (tubeComplCongr hK.symm) using 1
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    refine (congrArg Subtype.val (hbd (z, 1))).trans ?_
    simp [M, torusMatrixMap, torusCharacter, torusCurve, tubeComplCongr]
  obtain ⟨e₁, he₁⟩ := hτ.exists_mulEquiv_peripheralClass p
  let φ : ↥(tubeCore τ)ᶜ ≃ₜ ↥(tubeCore (twistTube τ k))ᶜ := Homeomorph.setCongr (by rw [hK])
  have hφ : ∀ x, φ (hτ.torusToCompl (M x)) = hσ.torusToCompl x := fun x =>
    Subtype.ext (congrArg Subtype.val (hbd x).symm :)
  have hpt : φ (hτ.torusToCompl 1) = hσ.torusToCompl 1 := by
    rw [← hφ 1, torusMatrixMap_one]
  obtain ⟨e₂, he₂⟩ := exists_mulEquiv_mapOfEq φ hpt
  have he : ∀ i j, e₂ (FundamentalGroup.mapOfEq hτ.torusToCompl rfl
      (torusBaseClass (k * j + i) j)) =
        FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass i j) := fun i j => by
    have e : torusBaseClass (k * j + i) j = FundamentalGroup.mapOfEq M
        (torusMatrixMap_one 1 0 k 1) (torusBaseClass i j) := by
      rw [mapOfEq_torusMatrixMap]; simp
    rw [he₂, e, mapOfEq_comp hτ.torusToCompl M (torusMatrixMap_one 1 0 k 1) rfl
      (congrArg hτ.torusToCompl (torusMatrixMap_one 1 0 k 1))]
    exact (mapOfEq_comp _ _ _ _ ((hφ 1).trans rfl) _).trans
      (mapOfEq_congr (ContinuousMap.ext hφ) _ _ _)
  refine ⟨twistTube τ k, hσ, ho', hS, hcore, e₁.trans e₂, ?_, ?_⟩
  · rw [MulEquiv.trans_apply, he₁]
    simpa using he 1 0
  · rw [MulEquiv.trans_apply, he₁]
    simpa using he 0 1

end Canon
