/-
The soundness of a crushing step.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CentralLoci
import Canon.Lemmas.NormalSurfaces.Crushing.ChainPartition
import Canon.Lemmas.NormalSurfaces.Crushing.CrushSigns
import Canon.Lemmas.NormalSurfaces.Crushing.OuterBands
import Canon.Lemmas.NormalSurfaces.Crushing.StepData
import Canon.Lemmas.NormalSurfaces.Decide.CrushLoop
import Canon.NormalSurfaces.Crushing.Proofs.CrushedFilling
import Canon.NormalSurfaces.Crushing.Proofs.StepFibres
import Canon.NormalSurfaces.Crushing.Proofs.StepFilling
import Canon.NormalSurfaces.Crushing.Proofs.StepParting
import Canon.NormalSurfaces.Crushing.Proofs.StepStrips

/-!
# One step of crushing

Crushing along a crushing sphere keeps closed manifolds and signs, and under the checks on small
cocycles also the property that every component is a sphere, both ways.

## Main results

* `NormalSurfaces.isSoundStep`.
-/

open Set Metric Topology Canon NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

/-- An empty part of a split core gives an empty part of the space. -/
private theorem Filling.CoreSplit.partSet_eq_empty {X ι κ μ : Type*} [TopologicalSpace X]
    [T2Space X] {F : Filling X ι κ} {K : μ → Set X} (hK : F.CoreSplit K) {m : μ} (h : K m = ∅) :
    hK.partSet m = ∅ := by
  have hbody : hK.partBody m = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro z (hz | hz)
    · exact h.subset hz
    · obtain ⟨i, -⟩ := mem_iUnion.1 hz
      obtain ⟨w, hw⟩ := (F.isConnected_strip i.1).nonempty
      exact h.subset (i.2 hw)
  refine eq_empty_of_forall_notMem ?_
  rintro z (hz | hz)
  · exact hbody.subset hz
  · obtain ⟨⟨k, w, -, hw⟩, -⟩ := mem_iUnion.1 hz
    exact hbody.subset hw

/-- A disjoint family with one more set disjoint from all of it. -/
private theorem pairwise_disjoint_elim {X ι : Type*} {P : Set X} {A : ι → Set X}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hP : ∀ i, Disjoint P (A i)) :
    Pairwise fun o o' : Option ι => Disjoint (o.elim P A) (o'.elim P A) := by
  rintro (_ | i) (_ | j) hne
  exacts [absurd rfl hne, hP j, (hP i).symm, hA fun e => hne (congrArg some e)]

/-- **The gluing on the survivors** is a closed manifold, a union of spheres exactly when the
gluing before the step is one. -/
theorem IsCrushingSphere.isClosedManifold_crush_and_iff {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {x : Fin n × Fin 10 → ℕ} (h : IsCrushingSphere g x)
    (hM : TopManifold.IsClosedManifold 3 g.space) {μ : Fin n → ZMod 2} (hμ : IsSigning g μ)
    (hchk : HasExactSmallCocycles g) :
    TopManifold.IsClosedManifold 3 (crush g (squareTypes x)).space ∧
      (IsSphereUnion g.space ↔ IsSphereUnion (crush g (squareTypes x)).space) := by
  obtain ⟨t₀, -⟩ := h.exists_square
  have hne : Nonempty g.space := ⟨Quot.mk _ ⟨t₀, stdSimplex.vertex 0⟩⟩
  have := g.t2Space_space
  have := (crush g (squareTypes x)).t2Space_space
  set q := squareTypes x
  have hx := h.isFlatCoordinates
  have hc : IsSquareChoice (withLinks x) q := isSquareChoice_squareTypes x
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 := ⟨1 / 4, by norm_num, by norm_num⟩
  obtain ⟨ε, hε, hm⟩ := exists_isMargin (withLinks x) hη hη'
  set hlo := bandMargin_isMargin hm hε (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  set hhi := bandMargin_isMargin hm hε (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  set C₀ := outerSet g x η \ openBands hμ x q η ε with hC₀
  set C := centralRegion (withLinks x) η (bandMargin ε 1) g q
  set P := (crushFibres hx hc hlo).bundle
  have hCP : C₀ = C ∪ P := hx.outerSet_diff_openBands hc hm hε
  have hdCP : Disjoint C P :=
    hx.disjoint_central_bundle hc hlo
      (not_le.1 ((bandMargin_le_iff hε).not.2 (by norm_num)))
  -- the filling
  obtain ⟨κ, _, V, _, _, hVc, hVM, hiff, hp2, hp3, F, j, hreg, hjc, hji, hcore, hhor, hstrip,
    hcirc⟩ := h.exists_stepFilling hM hμ hchk hε hm hC₀
  -- the parts of the central region
  have H : IsCentralData g q (withLinks x) η (bandMargin ε 1) := ⟨hx.addLinks, hhi, hc⟩
  set R := survivorRegion g q (withLinks x) η (bandMargin ε 1)
  obtain ⟨N, Z, hZd, hRZ, hRc, hZc, hU, hΦ⟩ := H.exists_chains hμ
  let A : Option (Fin N) → Set g.space := fun o => o.elim R Z
  have hAc : ∀ o, IsCompact (A o) := by rintro (_ | i); exacts [hRc, hZc i]
  have hAd : Pairwise fun o o' => Disjoint (A o) (A o') :=
    pairwise_disjoint_elim hZd fun i => (hRZ i).symm
  have hAU : ⋃ o, A o = C := by rw [iUnion_option]; exact hU
  let K' : Option (Option (Fin N)) → Set g.space := fun o => o.elim P A
  have hK'c : ∀ o, IsCompact (K' o) := by
    rintro (_ | c)
    exacts [(crushFibres hx hc hlo).isCompact_bundle, hAc c]
  have hK'd : Pairwise fun o o' => Disjoint (K' o) (K' o') :=
    pairwise_disjoint_elim hAd fun c => (hdCP.mono_left (hAU ▸ subset_iUnion A c)).symm
  have hK'U : ⋃ o, K' o = C₀ := by
    rw [iUnion_option, hCP]
    show P ∪ ⋃ c, A c = _
    rw [hAU, union_comm]
  have hK := F.coreSplit_image hK'c hK'd hK'U hjc hji hcore
  have hsub : ∀ o, K' o ⊆ C₀ := fun o => hK'U ▸ subset_iUnion K' o
  have hC₀c : IsCompact C₀ := hK'U ▸ isCompact_iUnion hK'c
  -- the strips over a part of the central region
  have hSC : ∀ o, A o ⊆ C := fun o => hAU ▸ subset_iUnion A o
  have hstrips : ∀ o, (⋃ i, F.strip i) ∩ j '' A o =
      j '' (A o ∩ (crushFibres hx hc hhi).bundle) := fun o =>
    hx.iUnion_strip_inter_image hc hm hε F hji hstrip (hSC o)
  have : CompactSpace (hK.partSet (some none)) :=
    isCompact_iff_compactSpace.1 (hK.isClopen_partSet _).isClosed.isCompact
  suffices hsurv : TopManifold.IsClosedManifold 3 (crush g q).space ∧
      (IsSphereUnion (hK.partSet (some none)) ↔ IsSphereUnion (crush g q).space) by
    refine ⟨hsurv.1, ?_⟩
    rw [hiff, hK.isSphereUnion_iff, ← hsurv.2]
    refine ⟨fun H => H (some none), fun H o => ?_⟩
    rcases o with _ | (_ | c)
    · exact isSphereUnion_fibrePart hx hc hε hm
        (injectiveOnInteriors_of_hasNoReversedEdge
          (g.hasNoReversedEdge_of_isClosedManifold hM)) F hreg hjc hji hhor hstrip hcirc hK rfl hp2
    · exact H
    · obtain ⟨π, hπ, Φ, hΦ, hΦim, hΦeq, hΦc, hΦs⟩ := hΦ c
      exact isSphereUnion_chainPart F hreg hK (m := some (some c)) hjc hji (hsub (some (some c)))
        rfl hhor (hstrips (some c)) hπ hΦ hΦim hΦeq
        (by show Φ '' _ = Z c ∩ _; erw
            [hΦc, ← hx.centralRegion_inter_outerBoundary hc hm.eta_pos hm.eta_lt, ← inter_assoc,
          show Z c ∩ C = Z c from inter_eq_left.2 (hSC (some c))])
        (by show Φ '' _ = Z c ∩ _; erw [hΦs, ← hx.centralRegion_inter_bundle hc hhi, ← inter_assoc,
          show Z c ∩ C = Z c from inter_eq_left.2 (hSC (some c))]) hp3
  rcases isEmpty_or_nonempty (Survivor q) with hS | ⟨⟨s₀⟩⟩
  · have hY : IsEmpty (crush g q).space := ⟨Quot.ind fun p => hS.false p.1⟩
    have hR : A none = ∅ := H.survivorRegion_eq_empty
    have hpart := hK.partSet_eq_empty (m := some none)
      (show j '' A none = ∅ by rw [hR, image_empty])
    exact ⟨TopManifold.isClosedManifold_of_compactSpace fun z => (hY.false z).elim,
      iff_of_true (fun z => absurd z.2 (eq_empty_iff_forall_notMem.1 hpart _))
        fun z => (hY.false z).elim⟩
  have : Nonempty (crush g q).space := ⟨Quot.mk _ ⟨s₀, stdSimplex.vertex 0⟩⟩
  obtain ⟨f, hf, hfb, hfh, hfs⟩ := H.exists_coreMap
  rw [← horizontal_crushedFilling (hμ := isSigning_crush (q := q) hμ),
    ← hx.centralRegion_inter_outerBoundary hc hm.eta_pos hm.eta_lt, ← inter_assoc,
    show R ∩ C = R from inter_eq_left.2 (hSC none)] at hfh
  rw [← iUnion_strip_crushedFilling (hμ := isSigning_crush (q := q) hμ),
    ← hx.centralRegion_inter_bundle hc hhi, ← inter_assoc,
    show R ∩ C = R from inter_eq_left.2 (hSC none)] at hfs
  obtain ⟨hh, hhc, hhb, hhs, hhh⟩ := hK.exists_map_part hjc hji hC₀c (m := some none)
    (hsub (some none)) rfl hhor (hstrips none) inter_subset_left hf hfb
  have hreg' := fun k => hK.isBallPair_piece_region (some none) k (hreg k.1)
  exact ⟨(hK.piece (some none)).isClosedManifold_of_cores (crushedFilling (isSigning_crush hμ))
      (isClosedManifold_of_isClopen hVM (hK.isClopen_partSet _)) hreg'
      (isConeOn_crushedFilling (hμ := isSigning_crush hμ)) hhc hhb (hhs.trans hfs)
      (hhh.trans hfh),
    (hK.piece (some none)).isSphereUnion_iff_of_cores
      (crushedFilling (isSigning_crush hμ)) hreg'
      (isConeOn_crushedFilling (hμ := isSigning_crush hμ)) hhc hhb (hhs.trans hfs)
      (hhh.trans hfh)⟩

/-- **A step of crushing is sound.** -/
theorem isSoundStep : IsSoundStep := by
  intro n g x hM hs hchk h
  obtain ⟨μ, hμ⟩ := id hs
  obtain ⟨e⟩ := nonempty_homeomorph_crush_crushed g x
  obtain ⟨hM', hiff⟩ := h.isClosedManifold_crush_and_iff hM hμ hchk
  exact ⟨hM'.of_homeomorph e, hasSigns_crushed hs x,
    hiff.trans ⟨fun H => H.of_homeomorph e, fun H => H.of_homeomorph e.symm⟩⟩

end NormalSurfaces
