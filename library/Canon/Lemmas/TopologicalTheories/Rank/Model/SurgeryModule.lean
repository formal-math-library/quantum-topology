/-
The root module of the zero surgery on a knot with the group of the closed braid of the model.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Model.RootModule
import Canon.Lemmas.TopologicalTheories.Rank.Model.SurgeryGroup
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Gauge.KirkKlassen.ExteriorGroup
import Canon.Lemmas.Knot.TubeLoops

/-!
# The module of a zero surgery

If the group of a knot is the group of the braid of `8₂₀` and a curve of the exterior represents
`x₀ x₁⁻¹`, then the Alexander module of the zero surgery is cyclic on that curve: the framing
curve has degree zero and commutes with the meridian, whose degree is a generator.

## Main results

* `FarTopology.Rank.hasCyclicRootModule_toSurgery`: the module of the zero surgery.
-/

open Set Metric Knot FundamentalGroup Multiplicative TopologicalFour.InfiniteRank
open TopologicalFour.InfiniteRank.Model (BraidGroupOf generatorLoop degree_surjective)
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.Rank

open CappedTube (Sphere₃)

/-- The class of a loop is that of its circle path. -/
theorem loopClass_eq_circleLoop {M : Type} [TopologicalSpace M] (α : C(Circle, M)) :
    loopClass α = fromPath ⟦FundamentalGroup.circleLoop α⟧ := by
  rfl

/-- An integer homomorphism for which killing an element kills everything modulo every number
takes a unit as value there. -/
theorem toAdd_eq_one_or_neg_one {G : Type*} [Group G] (d : G →* Multiplicative ℤ) (μ : G)
    (hd : Function.Surjective d)
    (hgen : ∀ g, Abelianization.of g ∈ Subgroup.zpowers (Abelianization.of μ)) :
    toAdd (d μ) = 1 ∨ toAdd (d μ) = -1 := by
  obtain ⟨g, hg⟩ := hd (ofAdd 1)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen g)
  have h := congrArg (fun x => toAdd (Abelianization.lift d x)) hk
  simp [hg] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h)

/-- **The module of the zero surgery.** -/
theorem hasCyclicRootModule_toSurgery {K : Link (𝓡 3) Sphere₃ 1} (T : Tube K)
    (hz : T.IsZeroFramed) {c₀ : K.complement}
      (E₀ : BraidGroupOf ≃* FundamentalGroup K.complement c₀)
    (a : C(Circle, T.exterior))
    (ha : RepresentsLoop (E₀ (generatorLoop : BraidGroupOf)) (T.exteriorInclusion.comp a)) :
    HasCyclicRootModule T.ZeroSurgerySpace (T.toSurgery.comp a) := by
  have := K.pathConnectedSpace_complement_knot
  let l : C(Circle, T.exterior) :=
    ⟨fun u => T.framingTorus (u, 1), T.isClosedEmbedding_framingTorus.continuous.comp (by fun_prop)⟩
  let m : C(Circle, T.exterior) :=
    ⟨fun u => T.framingTorus (1, u), T.isClosedEmbedding_framingTorus.continuous.comp (by fun_prop)⟩
  set y : T.exterior := T.framingTorus (1, 1) with hy
  set y' := T.exteriorInclusion y with hy'
  let p₀ : Path c₀ y' := PathConnectedSpace.somePath _ _
  set E := E₀.trans (fundamentalGroupMulEquivOfPath p₀)
  let R' : FundamentalGroup K.complement y' →* FundamentalGroup T.exterior y :=
    mapOfEq T.exteriorRetraction (T.exteriorRetraction_exteriorInclusion y)
  have hR : ∀ g, R' (FundamentalGroup.map T.exteriorInclusion y g) = g := fun g => by
    rw [← mapOfEq_rfl_apply T.exteriorInclusion, ← MonoidHom.comp_apply,
      mapOfEq_comp _ _ rfl _ (T.exteriorRetraction_exteriorInclusion y)]
    refine DFunLike.congr_fun (?_ : mapOfEq _ _ = MonoidHom.id _) g
    exact mapOfEq_eq_id_of_homotopicRel (by
      rw [show T.exteriorRetraction.comp T.exteriorInclusion = ContinuousMap.id _ from
        ContinuousMap.ext T.exteriorRetraction_exteriorInclusion]
      exact ContinuousMap.HomotopicRel.refl _) _
  have hRbij : Function.Bijective R' := by
    obtain ⟨-, hs⟩ := T.map_exteriorInclusion_bijective y
    exact ⟨fun x x' h => by
      obtain ⟨g, rfl⟩ := hs x
      obtain ⟨g', rfl⟩ := hs x'
      rw [hR, hR] at h
      rw [h], fun g => ⟨_, hR g⟩⟩
  -- the parallel and the meridian
  let Lc : Path y' y' := FundamentalGroup.circleLoop (T.exteriorInclusion.comp l)
  let Mc : Path y' y' := FundamentalGroup.circleLoop (T.exteriorInclusion.comp m)
  set le := E.symm (fromPath (Path.Homotopic.Quotient.mk Lc)) with hle
  set me := E.symm (fromPath (Path.Homotopic.Quotient.mk Mc)) with hme
  let dd : FundamentalGroup K.complement y' →* Multiplicative ℤ :=
    Model.degree.comp E.symm.toMonoidHom
  have hdd : Function.Surjective dd := degree_surjective.comp E.symm.surjective
  have hl : Model.degree le = 1 := by
    have h := (T.isZeroFramed_iff_abelianization_of_eq_one Lc fun s => by
      show ((T.framingTorus (Circle.exp (2 * Real.pi * s), 1)) : Sphere₃) = _
      rw [T.framingTorus_exp]
      simp).1 hz
    simpa [dd, hle] using congrArg (Abelianization.lift dd) h
  have hμ : toAdd (Model.degree me) = 1 ∨ toAdd (Model.degree me) = -1 := by
    have : SimplyConnectedSpace Sphere₃ :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    refine toAdd_eq_one_or_neg_one dd _ hdd fun g => ?_
    rw [T.zpowers_abelianization_meridian_complement Mc fun s => ?_]
    · exact Subgroup.mem_top _
    · show ((T.framingTorus (1, Circle.exp (2 * Real.pi * s))) : Sphere₃) = _
      rw [← Circle.exp_zero, T.framingTorus_exp, Circle.coe_exp]
      push_cast
      ring_nf
  have hc : me * le = le * me := by
    rw [hle, hme, ← map_mul, ← map_mul]
    refine congrArg E.symm (torus_commute (f := fun u => T.exteriorInclusion (T.framingTorus u))
      (T.exteriorInclusion.continuous.comp T.isClosedEmbedding_framingTorus.continuous) 1 1 Lc Mc
      (fun s => ?_) fun s => ?_).eq.symm
    · simp [Lc, l, FundamentalGroup.circleLoop]
    · simp [Mc, m, FundamentalGroup.circleLoop]
  -- onto the group of the surgery
  let Q₀ : BraidGroupOf →* FundamentalGroup T.ZeroSurgerySpace (T.toSurgery y) :=
    (FundamentalGroup.map T.toSurgery y).comp (R'.comp E.toMonoidHom)
  have hQ₀ : Function.Surjective Q₀ :=
    (surjective_map_toSurgery T y).comp (hRbij.2.comp E.surjective)
  have hker : Q₀.ker ≤ Subgroup.normalClosure {le} := by
    intro x hx
    set N := Subgroup.normalClosure {le}
    let φ : FundamentalGroup T.exterior y →* BraidGroupOf ⧸ N :=
      (QuotientGroup.mk' N).comp (E.symm.toMonoidHom.comp
        (FundamentalGroup.map T.exteriorInclusion y))
    obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_toSurgery T y φ l
      (fun t => T.framingTorus_exp t 1) (KillsLoop.of_representsLoop
        (representsLoop_circleClass l) ((QuotientGroup.eq_one_iff _).2 (by
          show E.symm (fromPath (Path.Homotopic.Quotient.mk Lc)) ∈ N
          exact Subgroup.subset_normalClosure rfl)))
    obtain ⟨g, hg⟩ := (T.map_exteriorInclusion_bijective y).2 (E x)
    have h := DFunLike.congr_fun hψ g
    rw [MonoidHom.comp_apply] at h
    have hxg : R' (E x) = g := by rw [← hg, hR]
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply] at hx
    rw [← hxg, show FundamentalGroup.map T.toSurgery y (R' (E x)) = 1 from hx, map_one] at h
    rw [← QuotientGroup.eq_one_iff]
    simpa [φ, hxg, hg] using h.symm
  -- the curve
  have hrep : RepresentsLoop (Q₀ (generatorLoop : BraidGroupOf)) (T.toSurgery.comp a) := by
    refine RepresentsLoop.map ?_ T.toSurgery
    have h := ((representsLoop_mulEquivOfPath_iff p₀).2 ha).map_of_eq
      (f := T.exteriorRetraction) (T.exteriorRetraction_exteriorInclusion y)
    rwa [← ContinuousMap.comp_assoc, show T.exteriorRetraction.comp T.exteriorInclusion =
      ContinuousMap.id _ from ContinuousMap.ext T.exteriorRetraction_exteriorInclusion,
      ContinuousMap.id_comp] at h
  obtain ⟨π, hπ⟩ := hrep
  let P := fundamentalGroupMulEquivOfPath π
  refine hasCyclicRootModule_of_surjective (T.toSurgery.comp a) (P.toMonoidHom.comp Q₀)
    (P.surjective.comp hQ₀) (hπ.trans (loopClass_eq_circleLoop _).symm) le me hl hμ hc ?_
  intro x hx
  exact hker (P.map_eq_one_iff.1 hx)

end FarTopology.Rank

end
