/-
The longitudinal filling of the circle of a crossing.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingFillings
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.FillingExtend

/-!
# The longitudinal filling

A filling of the circle of a crossing in which the parallel bounds and the meridian runs `u = ± 1`
times round the core takes the plane of classes to `ℤ` by the first coordinate: the classes of
the exterior which kill the parallel extend over the solid torus.

## Main results

* `SeibergWitten.TorsionSide.exists_torus_coordinates`: the classes of the torus.
* `SeibergWitten.TorsionSide.IsCrossingLink.exists_longitudinalHom`: the classes of the filling.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide

/-- Every class of the torus is a combination of the parallel and the meridian. -/
theorem exists_torus_coordinates (c : integralH1 Torus) :
    ∃ a b : ℤ, c = a • integralH1.map parallelCurve integralH1.circleGenerator +
      b • integralH1.map meridianCurve integralH1.circleGenerator := by
  obtain ⟨a, ha⟩ := integralH1.exists_zsmul_circleGenerator (integralH1.map ContinuousMap.fst c)
  obtain ⟨b, hb⟩ := integralH1.exists_zsmul_circleGenerator (integralH1.map ContinuousMap.snd c)
  refine ⟨a, b, (integralH1.map_fst_add_map_snd c).symm.trans ?_⟩
  rw [integralH1.map_comp_apply, integralH1.map_comp_apply, ha, hb, map_zsmul, map_zsmul]
  rfl

/-- Where a filling takes a curve of the filled torus. -/
theorem TorusFilling.inclH_torusCurve_eq {E M : TorusManifold} (f : TorusFilling E M)
    {g : C(Torus, Circle × ℂ)} (hg : f.solidTorus.comp g = f.incl.comp (E.torus f.slot))
    (γ : C(Circle, Torus)) {u : ℤ}
    (hu : integralH1.map (ContinuousMap.fst.comp g)
      (integralH1.map γ integralH1.circleGenerator) = u • integralH1.circleGenerator) :
    f.inclH (E.classMap (integralH1.map (E.torus f.slot)
      (integralH1.map γ integralH1.circleGenerator))) = u • f.core := by
  refine (f.inclH_torusCurve γ (g.comp γ) (by rw [← hg]; rfl)).trans ?_
  rw [show ContinuousMap.fst.comp (g.comp γ) = (ContinuousMap.fst.comp g).comp γ from rfl,
    integralH1.map_comp_apply (ContinuousMap.fst.comp g) γ, hu, map_zsmul, map_zsmul]
  rfl

variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)} {T :
  Tube L} {σ : ℤˣ} {k : ℤ}

/-- **The classes of the longitudinal filling.** -/
theorem IsCrossingLink.exists_longitudinalHom (h : IsCrossingLink T σ k)
    {π : (linkPiece T (Manifold.sphereOrientation 3)).H →+ ℤ × (ℤ × ℤ)}
    (hm : ∀ i, π (linkMeridian T (Manifold.sphereOrientation 3) i) = crossingValue n i)
    (hc : π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last (n + 1))) = (0, (0, (σ : ℤ))))
    (hk₁ : (π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last n).castSucc)).1 = k)
    (hk₂ : (π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last n).castSucc)).2.1 = σ)
    {M : TorusManifold} (f : TorusFilling (linkPiece T (Manifold.sphereOrientation 3)) M) (hslot :
      f.slot = Fin.last (n + 1))
    {g : C(Torus, Circle × ℂ)}
    (hg : f.solidTorus.comp g = f.incl.comp ((linkPiece T (Manifold.sphereOrientation 3)).torus
      f.slot)) (u : ℤˣ)
    (hgm : integralH1.map (ContinuousMap.fst.comp g)
      (integralH1.map meridianCurve integralH1.circleGenerator) =
        (u : ℤ) • integralH1.circleGenerator)
    (hgp : integralH1.map (ContinuousMap.fst.comp g)
      (integralH1.map parallelCurve integralH1.circleGenerator) = 0) :
    ∃ p : M.H →+ ℤ × ℤ,
      p.comp f.inclH = ((AddMonoidHom.id ℤ).prodMap (AddMonoidHom.fst ℤ ℤ)).comp π ∧
      p f.core = (0, (u : ℤ)) ∧
      ∀ (N : ℤ) (s : ℤ →+ ℤ), |s 1| < N → M.IsAdmissible ((sliceLevel N s).comp p) := by
  have hsp : (linkPiece T (Manifold.sphereOrientation 3)).torus f.slot = (linkPiece T
    (Manifold.sphereOrientation 3)).torus (Fin.last (n + 1)) :=
    congrArg _ hslot
  set ρ := ((AddMonoidHom.id ℤ).prodMap (AddMonoidHom.fst ℤ ℤ)).comp π with hρ
  have hker : ∀ c : integralH1 Torus, integralH1.map (ContinuousMap.fst.comp g) c = 0 →
      ρ ((linkPiece T (Manifold.sphereOrientation 3)).classMap (integralH1.map ((linkPiece T
        (Manifold.sphereOrientation 3)).torus f.slot) c)) = 0 := by
    intro c hc0
    obtain ⟨a, b, rfl⟩ := exists_torus_coordinates c
    have hb : b = 0 := by
      rw [map_add, map_zsmul, map_zsmul, hgp, hgm, smul_smul] at hc0
      simp only [zsmul_zero, zero_add] at hc0
      have := congrArg (Hurewicz.circleHomologyOneEquiv (AlgebraicTopology.coeffEquiv.{0} ℤ)) hc0
      rw [map_zsmul, integralH1.circleHomologyOneEquiv_circleGenerator, map_zero, smul_eq_mul,
        mul_one, mul_eq_zero] at this
      exact this.resolve_right u.ne_zero
    rw [hb, zero_smul, add_zero, map_zsmul, map_zsmul, map_zsmul, hsp]
    refine (congrArg (a • ·) (?_ : ρ (linkParallel T (Manifold.sphereOrientation 3) (Fin.last (n +
      1))) = 0)).trans
      (smul_zero a)
    rw [hρ, AddMonoidHom.comp_apply, hc]
    rfl
  obtain ⟨p, hp⟩ := f.exists_hom_comp_inclH ρ g hg hker
  have hcore : p f.core = (0, (u : ℤ)) := by
    have h1 := f.inclH_torusCurve_eq hg meridianCurve hgm
    rw [hsp] at h1
    have h2 : ρ (linkMeridian T (Manifold.sphereOrientation 3) (Fin.last (n + 1))) = (u : ℤ) • p
      f.core := by
      rw [← hp, AddMonoidHom.comp_apply, ← map_zsmul]
      exact congrArg p h1
    have h3 : ρ (linkMeridian T (Manifold.sphereOrientation 3) (Fin.last (n + 1))) = (0, 1) := by
      simp [hρ, hm, crossingValue]
    rcases Int.units_eq_one_or u with e | e
    · simpa [e] using (h2.symm.trans h3)
    · rw [e, Units.val_neg, Units.val_one, neg_smul, one_smul, h3] at h2
      simpa [e] using (neg_eq_iff_eq_neg.1 h2.symm)
  refine ⟨p, hp, hcore, fun N s hs => ?_⟩
  have hN0 : 0 < N := (abs_nonneg _).trans_lt hs
  -- an end of the filling comes from the end of a component
  have hend : ∀ j : Fin M.numEnds, ∃ i : Fin (n + 1), ∀ c,
      p (M.classMap (integralH1.map (M.torus j) c)) =
        ρ ((linkPiece T (Manifold.sphereOrientation 3)).classMap (integralH1.map ((linkPiece T
          (Manifold.sphereOrientation 3)).torus i.castSucc) c)) :=
    fun j => by
    obtain ⟨⟨i, hi⟩, rfl⟩ := f.endEquiv.surjective j
    rw [hslot] at hi
    obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.2 (show (i : Fin (n + 2)) ≠ Fin.last (n + 1) from hi)
    refine ⟨i', fun c => ?_⟩
    subst hi'
    rw [← hp, AddMonoidHom.comp_apply, TorusManifold.mapH_classMap,
      ← integralH1.map_comp_apply]
    exact congrArg (fun u => p (M.classMap (integralH1.map u c))) (f.inclH_torus ⟨_, _⟩).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, True := ⟨⟨0, h.pos⟩, trivial⟩
  refine ⟨fun h0 => ?_, fun j => ?_⟩
  · have h1 := congrArg (fun v : M.H →+ ℤ => v (f.inclH (linkMeridian T (Manifold.sphereOrientation
    3) i₀.castSucc.castSucc))) h0
    simp [← AddMonoidHom.comp_apply (g := p), hp, hρ, hm, crossingValue, hN0.ne'] at h1
  · obtain ⟨i, hi⟩ := hend j
    cases i using Fin.lastCases with
    | last =>
      refine ⟨integralH1.map parallelCurve integralH1.circleGenerator, ?_⟩
      rw [AddMonoidHom.comp_apply, hi]
      show sliceLevel N s
        (ρ (linkParallel T (Manifold.sphereOrientation 3) (Fin.last n).castSucc)) ≠ 0
      intro h0
      have hs1 : s σ = σ * s 1 := by
        conv_lhs => rw [← mul_one (σ : ℤ), ← smul_eq_mul, map_zsmul, smul_eq_mul]
      simp [hρ, hk₁, hk₂, hs1] at h0
      have h1 : |k| * N = |s 1| := by
        rw [← abs_of_pos hN0, ← abs_mul, show k * N = -((σ : ℤ) * s 1) by linarith, abs_neg,
          abs_mul]
        rcases Int.units_eq_one_or σ with e | e <;> simp [e]
      have h2 : N ≤ |k| * N :=
        le_mul_of_one_le_left hN0.le (Int.one_le_abs h.linking_knot_ne_zero)
      linarith
    | cast i =>
      refine ⟨integralH1.map meridianCurve integralH1.circleGenerator, ?_⟩
      rw [AddMonoidHom.comp_apply, hi]
      show sliceLevel N s (ρ (linkMeridian T (Manifold.sphereOrientation 3) i.castSucc.castSucc)) ≠
        0
      simp [hρ, hm, crossingValue, hN0.ne']

end SeibergWitten.TorsionSide

end
