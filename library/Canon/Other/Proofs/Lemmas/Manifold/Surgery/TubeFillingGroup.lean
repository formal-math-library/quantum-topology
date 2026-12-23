import Canon.Other.Proofs.Lemmas.Manifold.DehnSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops
import Canon.Other.Proofs.Lemmas.Knot.TameComplement

/-!
# The group of a surgery on a knot

The group of the complement of the core maps onto the group of the surgery and sends the class
of the curve `p μ + q λ` to one; conversely a homomorphism which sends it to one extends, as
permutations of its target, to the group of the surgery.

## Main results

* `Canon.IsTube.exists_hom_surgery`, `Canon.IsTube.exists_hom_surgery_ker`
* `Canon.IsTube.exists_perm_surgery`, `Canon.IsTube.exists_perm_surgery_exterior`
* `Canon.IsTube.eq_one_of_meridian`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

open SolidTorus SolidTorusCore

namespace IsTube

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X} (hτ : IsTube τ)

/-- The class of the curve `p μ + q λ` in the group of the complement. -/
abbrev slopeLoopClass (p q : ℤ) : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) :=
  FundamentalGroup.mapOfEq hτ.torusInCompl rfl (torusBaseClass p q)

/-- The classes of straight loops on the boundary torus are products of powers of two of them. -/
theorem slopeLoopClass_zpow (p q : ℤ) :
    hτ.slopeLoopClass p q = hτ.slopeLoopClass 1 0 ^ p * hτ.slopeLoopClass 0 1 ^ q := by
  show FundamentalGroup.mapOfEq _ _ _ =
    FundamentalGroup.mapOfEq _ _ _ ^ p * FundamentalGroup.mapOfEq _ _ _ ^ q
  rw [← map_zpow, ← map_zpow, ← map_mul, torusBaseClass_zpow, torusBaseClass_zpow,
    torusBaseClass_mul]
  simp

include hτ in
/-- A space is the surgery along the meridian on each of its tubes, by the identity. -/
theorem isDehnFillingBy_meridian [T2Space X] :
    IsDehnFillingBy (fun _ : Unit => hτ.isTubeFamily.boundaryTorus ()) (fun _ => Slope.meridian)
      (Subtype.val : knotExterior τ → X) fun _ => τ where
  isEmbedding _ := IsEmbedding.of_comp
    ((hτ.isEmbedding.continuous.comp continuous_boundaryMap).subtype_mk _) continuous_subtype_val
    (hτ.isEmbedding.comp
      (continuous_boundaryMap.isClosedEmbedding boundaryMap_injective).isEmbedding)
  isClosedEmbedding := hτ.isClosed_knotExterior.isClosedEmbedding_subtypeVal
  isClosedEmbedding_solidTorus _ :=
    hτ.isEmbedding.continuous.isClosedEmbedding hτ.isEmbedding.injective
  disjoint := Subsingleton.pairwise
  union_eq_univ := by rw [iUnion_const, Subtype.range_coe, hτ.knotExterior_union_range]
  inter_eq _ := by rw [Subtype.range_coe, hτ.knotExterior_inter_range]
  image_torus _ := by
    rw [← range_comp, SolidTorus.boundary, ← range_comp]
    rfl
  meridian_slope _ := by
    refine Slope.ofCoprime_isRepresentedBy isCoprime_one_left ?_
    rw [← meridian_eq_range_torusCurve]
    ext t
    exact ⟨fun ⟨u, hu, e⟩ => boundaryMap_injective (hτ.isEmbedding.injective e) ▸ hu,
      fun ht => ⟨t, ht, rfl⟩⟩

include hτ in
/-- The complement of the core retracts to the exterior of the tube, up to homotopy. -/
theorem exists_exteriorRetraction [T2Space X] :
    ∃ r : C(↥(tubeCore τ)ᶜ, knotExterior τ), (∀ a, r (knotExteriorToCompl τ a) = a) ∧
      ((knotExteriorToCompl τ).comp r).Homotopic (ContinuousMap.id _) := by
  obtain ⟨φ, hφ⟩ := hτ.isDehnFillingBy_meridian.exists_gluingMap ()
  obtain ⟨r, hra, -, hom⟩ := hτ.isDehnFillingBy_meridian.exists_coreRetraction hφ
  exact ⟨r, hra, hom⟩

include hτ in
theorem pathConnectedSpace_knotExterior [T2Space X] [LocallyPathConnectedSpace X]
    [PreconnectedSpace X] : PathConnectedSpace (knotExterior τ) := by
  obtain ⟨r, hra, -⟩ := hτ.exists_exteriorRetraction
  have := isPathConnected_iff_pathConnectedSpace.1 hτ.isPathConnected_compl_tubeCore
  exact Function.Surjective.pathConnectedSpace (fun a => ⟨_, hra a⟩) r.continuous

include hτ in
theorem locallyPathConnectedSpace_knotExterior [T2Space X] [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace (knotExterior τ) := by
  obtain ⟨r, hra, -⟩ := hτ.exists_exteriorRetraction
  have hopen : IsOpen (tubeCore τ)ᶜ := (isCompact_range
    (hτ.isEmbedding.continuous.comp (by unfold core; fun_prop))).isClosed.isOpen_compl
  have := hopen.locallyPathConnectedSpace
  exact (IsQuotientMap.of_comp (knotExteriorToCompl τ).continuous r.continuous
    (by rw [show (r ∘ knotExteriorToCompl τ) = id from funext hra]
        exact IsQuotientMap.id)).locallyPathConnectedSpace

include hτ in
theorem surjective_map_knotExteriorToCompl [T2Space X] (a₀ : knotExterior τ) :
    Function.Surjective (FundamentalGroup.map (knotExteriorToCompl τ) a₀) := by
  obtain ⟨r, hra, hom⟩ := hτ.exists_exteriorRetraction
  exact surjective_map_of_homotopic_id (hra a₀) hom

variable {N : Type*} [TopologicalSpace N] [T2Space N] [LocallyPathConnectedSpace N] {s : Slope}
  {j : knotExterior τ → N} {h : Unit → SolidTorus → N}
  (hf : IsDehnFillingBy (fun _ : Unit => hτ.isTubeFamily.boundaryTorus ()) (fun _ => s) j h)
  {p q : ℤ} {hpq : IsCoprime p q} (hs : s = Slope.ofCoprime p q hpq)

include hf hs in
/-- The group of the complement maps onto the group of the surgery compatibly with the exterior,
and the slope dies. -/
theorem exists_hom_surgery_exterior [T2Space X] [LocallyPathConnectedSpace X]
    [PreconnectedSpace X] :
    ∃ Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →*
        FundamentalGroup N (j (hτ.isTubeFamily.boundaryTorus () (1, 1))),
      Function.Surjective Φ ∧ Φ (hτ.slopeLoopClass p q) = 1 ∧
        ∀ x, Φ (FundamentalGroup.map (knotExteriorToCompl τ)
            (hτ.isTubeFamily.boundaryTorus () (1, 1)) x) =
          FundamentalGroup.map ⟨j, hf.isClosedEmbedding.continuous⟩
            (hτ.isTubeFamily.boundaryTorus () (1, 1)) x := by
  obtain ⟨r, hra, -⟩ := hτ.exists_exteriorRetraction
  have := hτ.pathConnectedSpace_knotExterior
  let a₀ := hτ.isTubeFamily.boundaryTorus () (1, 1)
  let J : C(knotExterior τ, N) := ⟨j, hf.isClosedEmbedding.continuous⟩
  have hJr : (J.comp r) (hτ.torusInCompl (1, 1)) = j a₀ := congrArg j (hra a₀)
  have hcompat : ∀ x, FundamentalGroup.mapOfEq (J.comp r) hJr
      (FundamentalGroup.map (knotExteriorToCompl τ) a₀ x) = FundamentalGroup.map J a₀ x :=
    fun x => by
      induction x using Quotient.inductionOn with | _ l
      refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
      exact congrArg _ (Path.ext (funext fun t => congrArg j (hra (l t))))
  refine ⟨FundamentalGroup.mapOfEq (J.comp r) hJr, fun g => ?_, ?_, hcompat⟩
  · obtain ⟨x, rfl⟩ := hf.surjective_map a₀ g
    exact ⟨_, hcompat x⟩
  · obtain ⟨c, hc⟩ := hf.nullhomotopic_slopeCurve hs
    let γ : C(Circle, N) := (J.comp ⟨_, (hf.isEmbedding ()).continuous⟩).comp (torusCurve p q)
    rw [slopeLoopClass, mapOfEq_comp _ _ rfl hJr hJr]
    have hy : (J.comp r).comp hτ.torusInCompl 1 = γ 1 :=
      (congrArg j (hra a₀)).trans (by simp [γ, torusCurve, J, a₀])
    have key := mapOfEq_torusBaseClass ((J.comp r).comp hτ.torusInCompl) γ p q
      (fun z => congrArg j (hra (hτ.isTubeFamily.boundaryTorus () (torusCurve p q z)))) hy
    have h1 : curveClass γ = 1 := by
      have h2 := killsLoopsThrough_of_nullhomotopic
        (MonoidHom.id (FundamentalGroup N (γ 1))) ⟨c, hc⟩ 1 (Path.refl (γ 1)) circlePath
      refine (congrArg FundamentalGroup.fromPath ?_).trans h2
      simp only [Path.Homotopic.Quotient.mk_trans, Path.refl_symm]
      rw [Path.Homotopic.Quotient.mk_refl]
      erw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
      rfl
    have hbase : ∀ y (hy : (J.comp r).comp hτ.torusInCompl 1 = y),
        FundamentalGroup.mapOfEq ((J.comp r).comp hτ.torusInCompl) hy (torusBaseClass p q) = 1 ↔
          FundamentalGroup.mapOfEq ((J.comp r).comp hτ.torusInCompl) rfl
            (torusBaseClass p q) = 1 := fun y hy => by subst hy; rfl
    exact (hbase _ hJr).2 ((hbase _ hy).1 (key.trans h1))

include hf hs in
/-- The group of the complement maps onto the group of the surgery, and the slope dies. -/
theorem exists_hom_surgery [T2Space X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] :
    ∃ Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →*
        FundamentalGroup N (j (hτ.isTubeFamily.boundaryTorus () (1, 1))),
      Function.Surjective Φ ∧ Φ (hτ.slopeLoopClass p q) = 1 :=
  let ⟨Φ, hΦ, hslope, _⟩ := exists_hom_surgery_exterior hτ hf hs
  ⟨Φ, hΦ, hslope⟩

include hf hs in
/-- A homomorphism of the group of the complement that kills the slope extends to the surgery,
compatibly on the group of the exterior. -/
theorem exists_perm_surgery_exterior (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [T2Space X] [ChartedSpace E X] [LocallyPathConnectedSpace X] [PreconnectedSpace X]
    {G : Type*} [Group G]
    (ψ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →* G)
    (hψ : ψ (hτ.slopeLoopClass p q) = 1) :
    ∃ Ψ : FundamentalGroup N (j (hτ.isTubeFamily.boundaryTorus () (1, 1))) →* Equiv.Perm G,
      ∀ x, Ψ (FundamentalGroup.map ⟨j, hf.isClosedEmbedding.continuous⟩
          (hτ.isTubeFamily.boundaryTorus () (1, 1)) x) =
        Equiv.mulRight (ψ (FundamentalGroup.map (knotExteriorToCompl τ)
          (hτ.isTubeFamily.boundaryTorus () (1, 1)) x))⁻¹ := by
  have := hτ.pathConnectedSpace_knotExterior
  let a₀ := hτ.isTubeFamily.boundaryTorus () (1, 1)
  let k := knotExteriorToCompl τ
  let eC : C(Torus, knotExterior τ) := ⟨_, (hf.isEmbedding ()).continuous⟩
  let γ : C(Circle, ↥(tubeCore τ)ᶜ) := (k.comp eC).comp (torusCurve p q)
  have hγ1 : hτ.torusInCompl (1, 1) = γ 1 := by simp [γ, torusCurve]; rfl
  have hkill : KillsLoopsThrough ψ γ := by
    refine killsLoopsThrough_of_curve ψ γ ((Path.refl _).cast rfl hγ1.symm) ?_
    refine Eq.trans (congrArg ψ ?_) hψ
    have key := mapOfEq_torusBaseClass hτ.torusInCompl γ p q (fun z => rfl) hγ1
    have hcast : ∀ y (hy : hτ.torusInCompl (1, 1) = y) (l : Path y y),
        FundamentalGroup.mapOfEq hτ.torusInCompl hy (torusBaseClass p q) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) →
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((((Path.refl _).cast rfl hy.symm).trans l).trans
            ((Path.refl _).cast rfl hy.symm).symm)) =
          FundamentalGroup.mapOfEq hτ.torusInCompl (y := hτ.torusInCompl (1, 1)) rfl
            (torusBaseClass p q) := by
      intro y hy l hl
      subst hy
      refine Eq.trans ?_ hl.symm
      refine congrArg _ ?_
      simp [Path.Homotopic.Quotient.mk_trans]
    exact hcast _ hγ1 _ key
  have hU : IsOpen (tubeCore τ)ᶜ := (isCompact_range
    (hτ.isEmbedding.continuous.comp (by unfold core; fun_prop))).isClosed.isOpen_compl
  obtain ⟨Ψ, hΨ⟩ := hf.exists_perm_extending hs k a₀ ψ (fun x => by
    obtain ⟨V, hV, hnull⟩ := exists_nhds_loops_nullhomotopic E hU x
    refine ⟨V, hV, fun a c l hl => ?_⟩
    have hl' := Path.Homotopic.Quotient.eq.2 (hnull a l hl)
    rw [show Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm) =
      Path.Homotopic.Quotient.refl _ by
      simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hl']]
    exact map_one ψ) hkill
  exact ⟨Ψ, hΨ⟩

include hf hs in
/-- The group of the surgery is the quotient by the slope: a homomorphism of the group of the
complement kills the kernel as soon as it kills the slope. -/
theorem exists_hom_surgery_ker (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [T2Space X] [ChartedSpace E X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] :
    ∃ Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →*
        FundamentalGroup N (j (hτ.isTubeFamily.boundaryTorus () (1, 1))),
      Function.Surjective Φ ∧ Φ (hτ.slopeLoopClass p q) = 1 ∧
        Φ.ker ≤ Subgroup.normalClosure {hτ.slopeLoopClass p q} := by
  obtain ⟨Φ, hΦ, hslope, hc⟩ := exists_hom_surgery_exterior hτ hf hs
  let ψ := QuotientGroup.mk' (Subgroup.normalClosure {hτ.slopeLoopClass p q})
  refine ⟨Φ, hΦ, hslope, fun g hg => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := exists_perm_surgery_exterior hτ hf hs E ψ
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl))
  obtain ⟨x, rfl⟩ :=
    hτ.surjective_map_knotExteriorToCompl (hτ.isTubeFamily.boundaryTorus () (1, 1)) g
  refine (QuotientGroup.eq_one_iff _).1 ?_
  have h := hΨ x
  rw [← hc, MonoidHom.mem_ker.1 hg, map_one] at h
  simpa [ψ] using congrArg (fun e : Equiv.Perm _ => e 1) h.symm

include hf hs in
/-- A homomorphism of the group of the complement that kills the slope extends to the surgery,
and the extension takes only values of the regular representation on its image. -/
theorem exists_perm_surgery_range (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [T2Space X]
    [ChartedSpace E X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] {G : Type*} [Group G]
    (ψ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →* G)
    (hψ : ψ (hτ.slopeLoopClass p q) = 1) :
    ∃ Ψ : FundamentalGroup N (j (hτ.isTubeFamily.boundaryTorus () (1, 1))) →* Equiv.Perm G,
      (∀ g, ∃ n, Ψ n = Equiv.mulRight (ψ g)⁻¹) ∧ ∀ n, ∃ g, Ψ n = Equiv.mulRight (ψ g)⁻¹ := by
  have := hτ.pathConnectedSpace_knotExterior
  obtain ⟨Ψ, hΨ⟩ := exists_perm_surgery_exterior hτ hf hs E ψ hψ
  refine ⟨Ψ, fun g => ?_, fun n => ?_⟩
  · obtain ⟨x, rfl⟩ :=
      hτ.surjective_map_knotExteriorToCompl (hτ.isTubeFamily.boundaryTorus () (1, 1)) g
    exact ⟨_, hΨ x⟩
  · obtain ⟨x, rfl⟩ := hf.surjective_map (hτ.isTubeFamily.boundaryTorus () (1, 1)) n
    exact ⟨_, hΨ x⟩

include hf hs in
/-- A homomorphism of the group of the complement that kills the slope extends to the surgery. -/
theorem exists_perm_surgery (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [T2Space X]
    [ChartedSpace E X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] {G : Type*} [Group G]
    (ψ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →* G)
    (hψ : ψ (hτ.slopeLoopClass p q) = 1) :
    ∃ Ψ : FundamentalGroup N (j (hτ.isTubeFamily.boundaryTorus () (1, 1))) →* Equiv.Perm G,
      ∀ g, ∃ n, Ψ n = Equiv.mulRight (ψ g)⁻¹ :=
  let ⟨Ψ, h, _⟩ := exists_perm_surgery_range hτ hf hs E ψ hψ
  ⟨Ψ, h⟩

end IsTube

/-- In a simply connected manifold a homomorphism of the group of the complement that kills the
meridian is trivial. -/
theorem IsTube.eq_one_of_meridian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {τ : SolidTorus → X} (hτ : IsTube τ) {G : Type*} [Group G]
    (ψ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →* G)
    (hψ : ψ (hτ.slopeLoopClass 1 0) = 1) : ψ = 1 := by
  obtain ⟨Ψ, hΨ⟩ := hτ.exists_perm_surgery hτ.isDehnFillingBy_meridian (p := 1) (q := 0)
    (hpq := isCoprime_one_left) rfl E ψ hψ
  refine MonoidHom.ext fun g => ?_
  obtain ⟨n, hn⟩ := hΨ g
  rw [Subsingleton.elim n 1, map_one] at hn
  simpa using congrArg (fun e : Equiv.Perm G => e 1) hn.symm

end Canon

end
