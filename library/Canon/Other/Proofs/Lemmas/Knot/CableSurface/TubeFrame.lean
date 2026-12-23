import Canon.Other.Proofs.Lemmas.Knot.CableSurface.PartsGlue
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.PatternLift
import Canon.Other.Proofs.Lemmas.Knot.Exterior.CircleMap
import Canon.Other.Proofs.Lemmas.Knot.Seifert.Twist
import Canon.Other.Proofs.Lemmas.Knot.Tube.Precomp
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy

/-!
# The tube about a cable is a smooth Seifert framed tube

If the tube of the companion is smooth, orientation preserving or Seifert framed, then so is the
tube about the cable. For the framing, the meridian angle of the exterior of the companion, to the
power `q`, continues over the cable space as the level function `u ^ p g`, and on the boundary
torus of the cable it is the meridian coordinate.

## Main results

* `Canon.CableSurface.tubeCore_cableTube`
* `Canon.CableSurface.isSmoothTube_cableTube`
* `Canon.CableSurface.isOrientationPreservingTube_cableTube`
* `Canon.CableSurface.isSeifertFramed_cableTube`
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

variable {p : ℤ} {q : ℕ} (hq : 1 ≤ q)

/-- The core of the tube is the cable. -/
theorem tubeCore_cableTube {X : Type*} (τ : SolidTorus → X) :
    tubeCore (cableTube τ p q hq) = τ '' cablePattern p q := by
  have h : ∀ z : Circle, cableTube τ p q hq (SolidTorus.core z) =
      τ (halfwayMap (torusCurve p q z)) := fun z => by
    have hz : framedPatternMap p q (z, 0) = ((halfwayMap (torusCurve p q z)).1,
        ((halfwayMap (torusCurve p q z)).2 : ℂ)) := by
      rw [← tubeMap_core]
      simp [framedPatternMap, shear]
    refine congrArg τ (Prod.ext ?_ (Subtype.ext ?_))
    · exact (congrArg Prod.fst hz :)
    · exact (congrArg Prod.snd hz :)
  rw [tubeCore, cablePattern, ← range_comp, ← range_comp]
  exact congrArg range (funext h)

variable {τ : SolidTorus → SphereThree}

/-- The tube about the cable is smooth. -/
theorem isSmoothTube_cableTube (hτ : IsSmoothTube τ) (hpq : IsCoprime p (q : ℤ)) :
    IsSmoothTube (cableTube τ p q hq) := by
  obtain ⟨G, hG, hgG, hdet⟩ := exists_lift_framedPatternMap p q hq
  exact hτ.comp_lift (isOpenEmbedding_framedPatternMap p q hq hpq) hG hgG
    (fun u => (hdet u).ne') fun f hf => cableTube_apply hq hf

/-- The tube about the cable preserves orientation. -/
theorem isOrientationPreservingTube_cableTube (hτ : IsOrientationPreservingTube τ)
    (hpq : IsCoprime p (q : ℤ)) : IsOrientationPreservingTube (cableTube τ p q hq) := by
  obtain ⟨G, hG, hgG, hdet⟩ := exists_lift_framedPatternMap p q hq
  exact hτ.comp_lift (isOpenEmbedding_framedPatternMap p q hq hpq) hG hgG hdet
    fun f hf => cableTube_apply hq hf

/-- A map of the exterior of the companion to the circle that is the meridian coordinate on the
boundary torus continues, to the power `q`, over the cable space as the level function `u ^ p g`,
which is the meridian coordinate on the boundary torus of the cable. -/
theorem exists_levelExtension {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {σ : SolidTorus → X} (hσ : IsTube σ) {f : Circle × ℂ → X} (hf : IsOpenEmbedding f)
    (hfσ : ∀ x : SolidTorus, σ x = f (x.1, x.2)) (hpq : IsCoprime p (q : ℤ))
    (ψ : C(knotExterior σ, Circle))
    (hψ : ∀ t : Torus, ψ (hσ.isTubeFamily.boundaryTorus () t) = t.2) :
    ∃ Φ : C(knotExterior (cableTube σ p q hq), Circle),
      (∀ y, Φ (fromSpace hf hfσ hq hpq y) = levelMap p q p 1 y) ∧ ∀ t : Torus,
        Φ ((isTube_cableTube hq hf hfσ hpq).isTubeFamily.boundaryTorus () t) = t.2 := by
  obtain ⟨g, -, hC⟩ := exists_glue hf hfσ hq hpq hσ (W := Unit)
    ⟨fun x : Unit × knotExterior σ => ψ x.2 ^ q, by fun_prop⟩
    ((levelMap p q p 1).comp ⟨Prod.snd, continuous_snd⟩) fun w z y hz => by
      show ψ (hσ.isTubeFamily.boundaryTorus () z) ^ q = levelMap p q p 1 y
      rw [levelMap_outer p q hq _ _ y (by simp [hz, Circle.norm_coe]) z.2 (by rw [hz]), hψ]
      simp
  let Φ : C(knotExterior (cableTube σ p q hq), Circle) := g.comp ⟨fun x => ((), x), by fun_prop⟩
  refine ⟨Φ, hC (), fun t => ?_⟩
  set z₁ : Circle := t.2 * t.1 ^ (-(p * q))
  have hy : shear (-(p * q)) (t.1, (t.2 : ℂ)) = (t.1, (z₁ : ℂ)) := by simp [shear, z₁]
  have hmem : tubeMap p q (t.1, (z₁ : ℂ)) ∈ space p q := by
    refine ⟨(norm_tubeMap_lt p q hq _).le, ?_⟩
    rw [norm_orbitCoord_tubeMap_sub_one p q hq,
      squeeze_of_norm_eq_one (Circle.norm_coe z₁), Circle.norm_coe]
  have ht : (isTube_cableTube hq hf hfσ hpq).isTubeFamily.boundaryTorus () t =
      fromSpace hf hfσ hq hpq ⟨_, hmem⟩ := by
    refine Subtype.ext ?_
    show cableTube σ p q hq (SolidTorus.boundaryMap t) = f (tubeMap p q (t.1, (z₁ : ℂ)))
    rw [cableTube_apply hq hfσ, ← hy]
    rfl
  show g ((), _) = _
  rw [ht, hC, ContinuousMap.comp_apply]
  show levelMap p q p 1 ⟨_, hmem⟩ = _
  rw [levelMap_near_inner p q hq _ _ _ z₁ (by simp [Circle.norm_coe])
    (by rw [squeeze_of_norm_eq_one (Circle.norm_coe z₁), Circle.norm_coe]; norm_num),
    zpow_one, mul_left_comm, ← zpow_add, mul_comm (q : ℤ), add_neg_cancel, zpow_zero, mul_one]

/-- The exterior of the cable has a map to the circle that is the meridian coordinate on the
boundary torus. -/
theorem exists_meridianAngle_cableTube (K : Knot) (hτ : IsOrientationPreservingTube τ)
    (hs : IsSeifertFramed τ) (hK : tubeCore τ = K.1.sphereImage) (hpq : IsCoprime p (q : ℤ))
    (hc : IsTube (cableTube τ p q hq)) :
    ∃ Φ : C(knotExterior (cableTube τ p q hq), Circle),
      ∀ t : Torus, Φ (hc.isTubeFamily.boundaryTorus () t) = t.2 := by
  obtain ⟨ψ, hψ⟩ := hτ.exists_meridianAngle K hs hK
  obtain ⟨f, hf, hfτ⟩ := hτ.isTube
  obtain ⟨Φ, -, hΦ⟩ := exists_levelExtension hq hτ.isTube hf hfτ hpq ψ hψ
  exact ⟨Φ, hΦ⟩

/-- The tube about the cable is Seifert framed. -/
theorem isSeifertFramed_cableTube (K : Knot) (hτ : IsOrientationPreservingTube τ)
    (hs : IsSeifertFramed τ) (hK : tubeCore τ = K.1.sphereImage) (hpq : IsCoprime p (q : ℤ)) :
    IsSeifertFramed (cableTube τ p q hq) := by
  obtain ⟨f, hf, hfτ⟩ := hτ.isTube
  have hc := isTube_cableTube hq hf hfτ hpq
  obtain ⟨k, hk⟩ := hc.exists_isNullHomologousCurve_torusCurve
  obtain ⟨Φ, hΦ⟩ := exists_meridianAngle_cableTube hq K hτ hs hK hpq hc
  obtain ⟨r, hr, -⟩ := hc.exists_exteriorRetraction
  obtain ⟨l, hl⟩ := exists_lift_of_isNullHomologousCurve hk (Φ.comp r)
  have hl' : ∀ z, Circle.exp (l z) = z ^ k := fun z => by
    refine (hl z).trans ((congrArg Φ (hr (hc.exteriorTorusMap (torusCurve k 1 z)))).trans ?_)
    exact (hΦ _).trans rfl
  obtain ⟨c, hc'⟩ := id_nullhomotopic ℝ
  have hn : ((Circle.exp : C(ℝ, Circle)).comp l).Nullhomotopic :=
    ⟨Circle.exp c, ((ContinuousMap.Homotopic.refl (Circle.exp : C(ℝ, Circle))).comp hc').comp
      (ContinuousMap.Homotopic.refl l)⟩
  obtain rfl : k = 0 := Circle.eq_zero_of_nullhomotopic_zpow hl' hn
  refine ⟨hc, ?_⟩
  convert hk using 1
  exact ContinuousMap.ext fun z => congrArg hc.torusToCompl (by simp [torusCurve])

end Canon.CableSurface

end
