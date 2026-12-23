import Canon.Other.Proofs.Lemmas.LinkHomology.BracketComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.InducedEquiv
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovChains
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleMove
import Canon.Other.Proofs.Lemmas.LinkHomology.UnsignedEdge

/-!
# The explicit isomorphism at a third Reidemeister move

The summands of the splitting are homogeneous, the map between the essential ones keeps the
bidegree, and so it induces an isomorphism of Khovanov homology in every bidegree.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R]

theorem SmallCircleTriangle.raisesBidegree_unit {D : UnorientedDiagram}
    (T : SmallCircleTriangle D) (hD : D.IsPlanar) : RaisesBidegree R (T.unit R) (-1, 0) := by
  intro g
  by_cases h : T.block g.state = 3
  swap
  · rw [T.unit_single_of_ne h]
    exact Submodule.zero_mem _
  obtain ⟨k, hs, hl, hres, hT⟩ := T.exists_unit_single (R := R) hD h
  have hB := hs ▸ T.absorbs_erase h
  have hg : g.state = insert T.q k.state := by
    rw [hs, Finset.insert_erase ((T.block_eq_iff _).2.2.2.1.1 h).2.1]
  have hne : differentialCoeff (0 : ℤ) 0 k g ≠ 0 := by
    classical
    rw [differentialCoeff_of_insert hB.1.2.1 hg,
      edgeCoeff_merge hD hB.1 (Or.inl rfl) hg hl, if_pos hres, mul_one]
    exact pow_ne_zero _ (by norm_num)
  obtain ⟨h₁, h₂⟩ := degree_of_differentialCoeff_ne_zero hD hne
  rw [hT]
  refine Submodule.smul_mem _ _ (single_mem_supportedChains ⟨?_, ?_⟩ 1)
  · rw [h₁]; simp
  · rw [h₂]; simp

/-- A homogeneous submodule is closed under the projections to the bidegrees. -/
theorem bidegreePart_mem_of_homogeneous {D : UnorientedDiagram}
    {X : Submodule R (KhovanovGenerator D → R)}
    (hX : ⨆ p, X ⊓ bracketChains R D p = X) (p : ℤ × ℤ) {v : KhovanovGenerator D → R}
    (hv : v ∈ X) : bidegreePart p v ∈ X := by
  rw [← hX] at hv
  refine Submodule.iSup_induction (motive := fun v => bidegreePart p v ∈ X) _ hv ?_
    (by simp) (fun x y hx hy => by simpa using add_mem hx hy)
  rintro q v ⟨hvX, hvq⟩
  by_cases hq : q = p
  · subst hq
    rwa [bidegreePart_of_mem hvq]
  · rw [bidegreePart, supportProjection_eq_zero hvq]
    · exact X.zero_mem
    · rintro g ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
      exact hq (Prod.ext (h₁'.symm.trans h₁) (h₂'.symm.trans h₂))

/-- A homogeneous splitting of the bracket of a planar diagram gives one in each bidegree of the
Khovanov complex. -/
theorem splitInDegree_khovanov {D : LinkDiagram} (hD : D.IsPlanar)
    {X₁ X₂ X₃ : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R)}
    (hint : DirectSum.IsInternal ![X₁, X₂, X₃])
    (h₁ : IsSubcomplex (bracketDifferential R D.toUnorientedDiagram 0 0)
      (bracketChains R D.toUnorientedDiagram) X₁)
    (h₂ : IsSubcomplex (bracketDifferential R D.toUnorientedDiagram 0 0)
      (bracketChains R D.toUnorientedDiagram) X₂)
    (h₃ : IsSubcomplex (bracketDifferential R D.toUnorientedDiagram 0 0)
      (bracketChains R D.toUnorientedDiagram) X₃)
    (ha₂ : IsAcyclicSubcomplex (bracketDifferential R D.toUnorientedDiagram 0 0) X₂)
    (ha₃ : IsAcyclicSubcomplex (bracketDifferential R D.toUnorientedDiagram 0 0) X₃) (i j : ℤ) :
    SplitInDegree (bracketDifferential R D.toUnorientedDiagram 0 0) (khovanovChains R D i j)
      (khovanovChains R D (i - 1) j) X₁ X₂ X₃
      (bidegreePart (i + D.numNegative, j - D.numPositive + 2 * D.numNegative)) where
  isInternal := hint
  map_le := ⟨h₁.map_le, h₂.map_le, h₃.map_le⟩
  acyclic := ⟨ha₂, ha₃⟩
  proj_mem x := khovanovChains_eq_bracketChains (R := R) D i j ▸ bidegreePart_mem _ x
  proj_of_mem x hx := bidegreePart_of_mem (khovanovChains_eq_bracketChains (R := R) D i j ▸ hx)
  proj_stable _ hx := bidegreePart_mem_of_homogeneous h₁.iSup_inf_eq _ hx
  proj_d x := by
    refine ⟨bidegreePart (i - 1 + D.numNegative, j - D.numPositive + 2 * D.numNegative) x,
      khovanovChains_eq_bracketChains (R := R) D (i - 1) j ▸ bidegreePart_mem _ x, ?_⟩
    rw [← (raisesBidegree_bracketDifferential hD).bidegreePart_apply]
    rw [show (i + D.numNegative, j - D.numPositive + 2 * D.numNegative) =
      (i - 1 + D.numNegative, j - D.numPositive + 2 * D.numNegative) + ((1, 0) : ℤ × ℤ) by
        ext <;> simp; omega]
  d_proj x hx := by
    rw [← (raisesBidegree_bracketDifferential hD).bidegreePart_apply, hx, map_zero]

theorem TriangleBlocks.map_range_proj_unit {M₁ : Type*} [AddCommGroup M₁] [Module R M₁]
    {d : M₁ →ₗ[R] M₁}
    (T : TriangleBlocks d) : (LinearMap.range (T.proj 3)).map T.unit = LinearMap.range T.unit := by
  rw [← LinearMap.range_comp, show T.unit ∘ₗ T.proj 3 = T.unit from LinearMap.ext T.unit_proj]

theorem TriangleBlocks.essential_eq {M₁ : Type*} [AddCommGroup M₁] [Module R M₁] {d : M₁ →ₗ[R] M₁}
    (T : TriangleBlocks d) : T.essential =
      (LinearMap.range (T.proj 2)).map (LinearMap.id + T.correction) ⊔
        LinearMap.range (T.proj 4) := by
  rw [TriangleBlocks.essential, ← LinearMap.range_comp]
  congr 2
  exact LinearMap.ext fun x => by simp [T.correction_proj]

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

include M in
theorem numSigns_eq : D'.numPositive = D.numPositive ∧ D'.numNegative = D.numNegative := by
  have h : ∀ v : Bool, (Finset.univ.filter fun c => D'.isPositive c = v).card =
      (Finset.univ.filter fun c => D.isPositive c = v).card := fun v => by
    refine (Finset.card_equiv ((Equiv.swap (lastThreeCrossing M.three_le 0)
      (lastThreeCrossing M.three_le 1)).trans (finCongr M.numCrossings_eq)) fun c => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, finCongr_apply,
      M.isPositive_eq]
  exact ⟨h true, h false⟩

/-- Over the resolution `100` no crossing after `b` has the `1`-smoothing. -/
theorem card_later_crossingB {g : KhovanovGenerator D.toUnorientedDiagram}
    (hg : g.state ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA}) :
    (g.state.filter fun x => M.crossingB < x).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hlt
  by_cases hk : ∀ k, M.corner k ≠ x
  · exact lt_asymm hlt (M.lt_corner hk 1)
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  push Not at hk
  obtain ⟨k, rfl⟩ := hk
  fin_cases k
  · exact lt_asymm hlt (M.corner_lt_corner (j := 0) (k := 1) (by decide))
  · exact lt_irrefl _ hlt
  · exact hac.symm (Finset.mem_singleton.1 ((mem_of_inter_eq hg (by simp)).1 hx))

/-- Over the resolution `010` of the slid diagram the only `1`-smoothing after `a'` is at `b'`. -/
theorem card_later_slidCrossingA {g : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : g.state ∩ {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} =
      {M.samePlace M.crossingB}) :
    (g.state.filter fun x => M.samePlace M.crossingA < x).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨M.samePlace M.crossingB, Finset.ext fun y => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hlt⟩
    obtain ⟨x, rfl⟩ : ∃ x, M.samePlace x = y := ⟨Fin.cast M.numCrossings_eq.symm y, rfl⟩
    by_cases hk : ∀ k, M.corner k ≠ x
    · exact absurd (show M.crossingA < x from hlt) (lt_asymm (M.lt_corner hk 0))
    obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
    push Not at hk
    obtain ⟨k, rfl⟩ := hk
    fin_cases k
    · exact absurd hlt (lt_irrefl _)
    · rfl
    · exact Finset.mem_singleton.1 ((mem_of_inter_eq hg (by simp [crossingC, corner])).1 hy)
  · rintro rfl
    exact ⟨(mem_of_inter_eq hg (by simp)).2 (Finset.mem_singleton_self _),
      M.corner_lt_corner (j := 0) (k := 1) (by decide)⟩

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)
include hD hD'

theorem correction_eq :
    (M.blocks R hD).correction = M.correctionMap R ∧
      (M.slidBlocks R hD').correction = M.correctionMap' R := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hd : differentialComponent R D.toUnorientedDiagram
      {M.crossingA, M.crossingB, M.crossingC} {M.crossingA} {M.crossingA, M.crossingB} =
        (-1 : R) ^ 0 • (supportProjection R D.toUnorientedDiagram
          (fun g => g.state ∩ {M.crossingA, M.crossingB, M.crossingC} =
            {M.crossingA, M.crossingB}) ∘ₗ
          crossingDifferential R D.toUnorientedDiagram M.crossingB) :=
    differentialComponent_eq_crossingDifferential (by simp) (by simp [hab.symm])
      (Finset.pair_comm _ _) fun g hg => M.card_later_crossingB hg
  have hd' : differentialComponent R D'.toUnorientedDiagram
      {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
      {M.samePlace M.crossingB} {M.samePlace M.crossingA, M.samePlace M.crossingB} =
        (-1 : R) ^ 1 • (supportProjection R D'.toUnorientedDiagram
          (fun g => g.state ∩ {M.samePlace M.crossingA, M.samePlace M.crossingB,
            M.samePlace M.crossingC} = {M.samePlace M.crossingA, M.samePlace M.crossingB}) ∘ₗ
          crossingDifferential R D'.toUnorientedDiagram (M.samePlace M.crossingA)) :=
    differentialComponent_eq_crossingDifferential (by simp)
      (by simp [M.samePlace_injective.eq_iff, hab]) rfl
      fun g hg => M.card_later_slidCrossingA hg
  constructor <;> refine LinearMap.ext fun v => ?_
  · have h3 : ∀ w, (M.blocks R hD).proj 3 w = supportProjection R D.toUnorientedDiagram
        (fun g => g.state ∩ {M.crossingA, M.crossingB, M.crossingC} =
          {M.crossingA, M.crossingB}) w := fun w => by
      funext g
      simp only [blocks, SmallCircleTriangle.blocks, SmallCircleTriangle.proj_apply,
        supportProjection_apply]
      exact if_congr (M.block_iff _).2.2.1 rfl rfl
    show (M.blocks R hD).unit _ = _
    rw [← (M.blocks R hD).unit_proj, LinearMap.comp_apply, (M.proj_eq hD _).1, h3,
      correctionMap, LinearMap.comp_apply]
    refine Eq.trans (congrArg _ (LinearMap.congr_fun hd v)) ?_
    rw [LinearMap.smul_apply, pow_zero, one_smul R, LinearMap.comp_apply, ← h3,
      (M.blocks R hD).unit_proj]
    exact LinearMap.congr_fun M.unit_eq _
  · have h3 : ∀ w, (M.slidBlocks R hD').proj 3 w = supportProjection R D'.toUnorientedDiagram
        (fun g => g.state ∩ {M.samePlace M.crossingA, M.samePlace M.crossingB,
          M.samePlace M.crossingC} = {M.samePlace M.crossingA, M.samePlace M.crossingB}) w :=
      fun w => by
        funext g
        simp only [slidBlocks, SmallCircleTriangle.blocks, SmallCircleTriangle.proj_apply,
          supportProjection_apply]
        exact if_congr (M.block'_iff _).2.2.1 rfl rfl
    have hu : ∀ w, (M.slidBlocks R hD').unit w = -M.unitMap' R w :=
      LinearMap.congr_fun (M.unit'_eq (R := R))
    show (M.slidBlocks R hD').unit _ = _
    rw [← (M.slidBlocks R hD').unit_proj, LinearMap.comp_apply, (M.proj'_eq hD' _).1, h3,
      correctionMap', LinearMap.comp_apply]
    refine Eq.trans (congrArg _ (LinearMap.congr_fun hd' v)) ?_
    rw [LinearMap.smul_apply, pow_one, neg_one_smul R, map_neg, LinearMap.comp_apply, ← h3,
      (M.slidBlocks R hD').unit_proj, hu, neg_neg]

omit hD' in
theorem range_proj :
    LinearMap.range ((M.blocks R hD).proj 0) = M.part R ∅ ∧
    LinearMap.range ((M.blocks R hD).proj 2) = M.part R {M.crossingA} ∧
    LinearMap.range ((M.blocks R hD).proj 3) = M.part R {M.crossingA, M.crossingB} ∧
    LinearMap.range ((M.blocks R hD).proj 4) =
      resolutionPart R D.toUnorientedDiagram {M.crossingC} {M.crossingC} := by
  have h : ∀ i (P : KhovanovGenerator D.toUnorientedDiagram → Prop) [DecidablePred P],
      (∀ g, M.smallCircle.block g.state = i ↔ P g) →
      LinearMap.range ((M.blocks R hD).proj i) = supportedChains R D.toUnorientedDiagram P := by
    intro i P _ hP
    refine (range_supportProjection _).trans ?_
    exact congrArg _ (funext fun g => propext (hP g))
  exact ⟨h 0 _ fun g => (M.block_iff _).1, h 2 _ fun g => (M.block_iff _).2.1,
    h 3 _ fun g => (M.block_iff _).2.2.1, h 4 _ fun g => (M.block_iff _).2.2.2⟩

omit hD in
theorem range_proj' :
    LinearMap.range ((M.slidBlocks R hD').proj 0) = M.part' R ∅ ∧
    LinearMap.range ((M.slidBlocks R hD').proj 2) = M.part' R {M.samePlace M.crossingB} ∧
    LinearMap.range ((M.slidBlocks R hD').proj 3) =
      M.part' R {M.samePlace M.crossingA, M.samePlace M.crossingB} ∧
    LinearMap.range ((M.slidBlocks R hD').proj 4) = resolutionPart R D'.toUnorientedDiagram
      {M.samePlace M.crossingC} {M.samePlace M.crossingC} := by
  have h : ∀ i (P : KhovanovGenerator D'.toUnorientedDiagram → Prop) [DecidablePred P],
      (∀ g, M.slidSmallCircle.block g.state = i ↔ P g) →
      LinearMap.range ((M.slidBlocks R hD').proj i) =
        supportedChains R D'.toUnorientedDiagram P := by
    intro i P _ hP
    refine (range_supportProjection _).trans ?_
    exact congrArg _ (funext fun g => propext (hP g))
  exact ⟨h 0 _ fun g => (M.block'_iff _).1, h 2 _ fun g => (M.block'_iff _).2.1,
    h 3 _ fun g => (M.block'_iff _).2.2.1, h 4 _ fun g => (M.block'_iff _).2.2.2⟩

/-- The summands in the terms of the parts of the resolutions. -/
theorem summands_eq :
    (M.blocks R hD).essential = (M.part R {M.crossingA}).map (LinearMap.id + M.correctionMap R) ⊔
        resolutionPart R D.toUnorientedDiagram {M.crossingC} {M.crossingC} ∧
    (M.blocks R hD).bottom = M.part R ∅ ⊔
        (M.part R ∅).map (bracketDifferential R D.toUnorientedDiagram 0 0) ∧
    (M.blocks R hD).circle = (M.part R {M.crossingA, M.crossingB}).map (M.unitMap R) ⊔
        ((M.part R {M.crossingA, M.crossingB}).map (M.unitMap R)).map
          (bracketDifferential R D.toUnorientedDiagram 0 0) := by
  obtain ⟨h0, h2, h3, h4⟩ := M.range_proj (R := R) hD
  refine ⟨?_, ?_, ?_⟩
  · rw [TriangleBlocks.essential_eq, h2, h4, (M.correction_eq hD hD').1]
  · rw [TriangleBlocks.bottom, h0]
  · rw [TriangleBlocks.circle, ← TriangleBlocks.map_range_proj_unit (M.blocks R hD), h3]
    rw [show (M.blocks R hD).unit = M.unitMap R from M.unit_eq]

theorem summands'_eq :
    (M.slidBlocks R hD').essential =
      (M.part' R {M.samePlace M.crossingB}).map (LinearMap.id + M.correctionMap' R) ⊔
        resolutionPart R D'.toUnorientedDiagram {M.samePlace M.crossingC}
          {M.samePlace M.crossingC} ∧
    (M.slidBlocks R hD').bottom = M.part' R ∅ ⊔
        (M.part' R ∅).map (bracketDifferential R D'.toUnorientedDiagram 0 0) ∧
    (M.slidBlocks R hD').circle =
      (M.part' R {M.samePlace M.crossingA, M.samePlace M.crossingB}).map (M.unitMap' R) ⊔
        ((M.part' R {M.samePlace M.crossingA, M.samePlace M.crossingB}).map (M.unitMap' R)).map
          (bracketDifferential R D'.toUnorientedDiagram 0 0) := by
  obtain ⟨h0, h2, h3, h4⟩ := M.range_proj' (R := R) hD'
  refine ⟨?_, ?_, ?_⟩
  · rw [TriangleBlocks.essential_eq, h2, h4, (M.correction_eq hD hD').2]
  · rw [TriangleBlocks.bottom, h0]
  · rw [TriangleBlocks.circle, ← TriangleBlocks.map_range_proj_unit (M.slidBlocks R hD'), h3]
    rw [show (M.slidBlocks R hD').unit = -M.unitMap' R from M.unit'_eq, Submodule.map_neg]

theorem raisesBidegree_correction :
    RaisesBidegree R (M.correctionMap R) 0 ∧ RaisesBidegree R (M.correctionMap' R) 0 := by
  obtain ⟨e, e'⟩ := M.correction_eq (R := R) hD hD'
  rw [← e, ← e']
  constructor
  · have h := ((raisesBidegree_supportProjection (R := R) fun g => M.smallCircle.block g.state = 2
      ).comp (raisesBidegree_bracketDifferential hD)).comp (M.smallCircle.raisesBidegree_unit hD)
    rw [zero_add, show ((1, 0) : ℤ × ℤ) + (-1, 0) = 0 from rfl] at h
    exact h
  · have h := ((raisesBidegree_supportProjection (R := R) fun g =>
      M.slidSmallCircle.block g.state = 2).comp (raisesBidegree_bracketDifferential hD')).comp
      (M.slidSmallCircle.raisesBidegree_unit hD')
    rw [zero_add, show ((1, 0) : ℤ × ℤ) + (-1, 0) = 0 from rfl] at h
    exact h

theorem raisesBidegree_transferMap :
    RaisesBidegree R (M.comparisonMap R) 0 := by
  have h := M.isPartEquiv_bigon.raisesBidegree (R := R) |>.comp
    (raisesBidegree_id.add (M.raisesBidegree_correction (R := R) hD hD').2)
  rw [add_zero] at h
  exact h.add M.isPartEquiv_isotopy.raisesBidegree

/-- The three summands of `D` are subcomplexes. -/
theorem isSubcomplex_blocks :
    let d := bracketDifferential R D.toUnorientedDiagram 0 0
    let C := bracketChains R D.toUnorientedDiagram
    IsSubcomplex d C (M.blocks R hD).essential ∧ IsSubcomplex d C (M.blocks R hD).bottom ∧
      IsSubcomplex d C (M.blocks R hD).circle := by
  intro d C
  have hd := raisesBidegree_bracketDifferential (R := R) hD
  obtain ⟨e1, e2, e3⟩ := M.summands_eq (R := R) hD hD'
  refine ⟨.of_bracket hD (M.blocks R hD).map_essential_le ?_,
    .of_bracket hD (M.blocks R hD).map_bottom_le ?_,
    .of_bracket hD (M.blocks R hD).map_circle_le ?_⟩
  · rw [e1]
    exact iSup_inf_sup ((raisesBidegree_id.add
      (M.raisesBidegree_correction (R := R) hD hD').1).iSup_inf_map _) (iSup_inf_supportedChains _)
  · rw [e2]
    exact iSup_inf_sup (iSup_inf_supportedChains _) (hd.iSup_inf_map _)
  · rw [e3, ← Submodule.map_comp]
    have hu : RaisesBidegree R (M.unitMap R) (-1, 0) :=
      M.unit_eq (R := R) ▸ M.smallCircle.raisesBidegree_unit hD
    exact iSup_inf_sup (hu.iSup_inf_map _) ((hu.comp hd).iSup_inf_map _)

/-- The three summands of `D'` are subcomplexes. -/
theorem isSubcomplex_slidBlocks :
    let d := bracketDifferential R D'.toUnorientedDiagram 0 0
    let C := bracketChains R D'.toUnorientedDiagram
    IsSubcomplex d C (M.slidBlocks R hD').essential ∧
      IsSubcomplex d C (M.slidBlocks R hD').bottom ∧
      IsSubcomplex d C (M.slidBlocks R hD').circle := by
  intro d C
  have hd := raisesBidegree_bracketDifferential (R := R) hD'
  obtain ⟨e1, e2, e3⟩ := M.summands'_eq (R := R) hD hD'
  refine ⟨.of_bracket hD' (M.slidBlocks R hD').map_essential_le ?_,
    .of_bracket hD' (M.slidBlocks R hD').map_bottom_le ?_,
    .of_bracket hD' (M.slidBlocks R hD').map_circle_le ?_⟩
  · rw [e1]
    exact iSup_inf_sup ((raisesBidegree_id.add
      (M.raisesBidegree_correction (R := R) hD hD').2).iSup_inf_map _) (iSup_inf_supportedChains _)
  · rw [e2]
    exact iSup_inf_sup (iSup_inf_supportedChains _) (hd.iSup_inf_map _)
  · rw [e3, ← Submodule.map_comp]
    have hu : RaisesBidegree R (M.unitMap' R) (-1, 0) := by
      have := (M.slidSmallCircle.raisesBidegree_unit (R := R) hD').neg
      rwa [M.unit'_eq, neg_neg] at this
    exact iSup_inf_sup (hu.iSup_inf_map _) ((hu.comp hd).iSup_inf_map _)

theorem transfer_map_eq : (M.triangleTransfer R hD hD').map = M.comparisonMap R := by
  rw [comparisonMap, ← (M.correction_eq (R := R) hD hD').2]
  rfl

/-- The map between the essential summands induces isomorphisms of Khovanov homology. -/
theorem exists_equiv (i j : ℤ) :
    ∃ e : khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j,
      ∀ z : khovanovCycles R D i j, z.1 ∈ (M.blocks R hD).essential →
        ∃ z' : khovanovCycles R D' i j, z'.1 = (M.triangleTransfer R hD hD').map z.1 ∧
          e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  obtain ⟨h₁, h₂, h₃⟩ := M.isSubcomplex_blocks (R := R) hD hD'
  obtain ⟨h₁', h₂', h₃'⟩ := M.isSubcomplex_slidBlocks (R := R) hD hD'
  refine exists_equiv_of_split
    (splitInDegree_khovanov hD (M.blocks R hD).isInternal h₁ h₂ h₃
      (M.blocks R hD).isAcyclic_bottom (M.blocks R hD).isAcyclic_circle i j)
    (splitInDegree_khovanov hD' (M.slidBlocks R hD').isInternal h₁' h₂' h₃'
      (M.slidBlocks R hD').isAcyclic_bottom (M.slidBlocks R hD').isAcyclic_circle i j)
    (M.triangleTransfer R hD hD').map (M.triangleTransfer R hD hD').injOn
    (M.triangleTransfer R hD hD').map_essential
    (fun v hv => (M.triangleTransfer R hD hD').map_d hv) fun v _ => ?_
  have h := (M.raisesBidegree_transferMap (R := R) hD hD').bidegreePart_apply
    (i + D.numNegative, j - D.numPositive + 2 * D.numNegative) v
  rw [add_zero] at h
  rw [M.numSigns_eq.1, M.numSigns_eq.2, M.transfer_map_eq hD hD']
  exact h

theorem transferMap_apply {x y : KhovanovGenerator D.toUnorientedDiagram → R}
    (hx : x ∈ M.part R {M.crossingA})
    (hy : y ∈ resolutionPart R D.toUnorientedDiagram {M.crossingC} {M.crossingC}) :
    M.comparisonMap R (x + M.correctionMap R x + y) =
      M.bigonTransfer R x + M.correctionMap' R (M.bigonTransfer R x) +
        M.isotopyTransfer R y := by
  have hx2 : (M.blocks R hD).proj 2 x = x :=
    ((M.proj_eq hD x).1).trans (supportProjection_of_mem hx)
  have hy4 : (M.blocks R hD).proj 4 y = y :=
    ((M.proj_eq hD y).2).trans (supportProjection_of_mem hy)
  have h := (M.triangleTransfer R hD hD').map_sum x y
  rw [hx2, hy4, (M.correction_eq hD hD').1, (M.correction_eq hD hD').2,
    M.transfer_map_eq hD hD'] at h
  rw [h]
  rfl

variable (R) in
/-- The explicit invariance under a third Reidemeister move in standard position. -/
theorem explicit_invariance :
    let d := bracketDifferential R D.toUnorientedDiagram 0 0
    let d' := bracketDifferential R D'.toUnorientedDiagram 0 0
    let C := bracketChains R D.toUnorientedDiagram
    let C' := bracketChains R D'.toUnorientedDiagram
    let a := M.crossingA
    let b := M.crossingB
    let c := M.crossingC
    let a' := M.samePlace a
    let b' := M.samePlace b
    let c' := M.samePlace c
    let P₁ := resolutionPart R D.toUnorientedDiagram {c} {c}
    let P₁' := resolutionPart R D'.toUnorientedDiagram {c'} {c'}
    let α := M.unitMap R
    let α' := M.unitMap' R
    let β := M.correctionMap R
    let β' := M.correctionMap' R
    let τ₀ := M.bigonTransfer R
    let τ₁ := M.isotopyTransfer R
    let X₁ := (M.part R {a}).map (LinearMap.id + β) ⊔ P₁
    let X₂ := M.part R ∅ ⊔ (M.part R ∅).map d
    let X₃ := (M.part R {a, b}).map α ⊔ ((M.part R {a, b}).map α).map d
    let Y₁ := (M.part' R {b'}).map (LinearMap.id + β') ⊔ P₁'
    let Y₂ := M.part' R ∅ ⊔ (M.part' R ∅).map d'
    let Y₃ := (M.part' R {a', b'}).map α' ⊔ ((M.part' R {a', b'}).map α').map d'
    let ρ := M.comparisonMap R
    ((IsSubcomplex d C X₁ ∧ IsSubcomplex d C X₂ ∧ IsSubcomplex d C X₃) ∧
      DirectSum.IsInternal ![X₁, X₂, X₃] ∧
      IsAcyclicSubcomplex d X₂ ∧ IsAcyclicSubcomplex d X₃) ∧
    ((IsSubcomplex d' C' Y₁ ∧ IsSubcomplex d' C' Y₂ ∧ IsSubcomplex d' C' Y₃) ∧
      DirectSum.IsInternal ![Y₁, Y₂, Y₃] ∧
      IsAcyclicSubcomplex d' Y₂ ∧ IsAcyclicSubcomplex d' Y₃) ∧
    (Set.InjOn τ₀ (M.part R {a}) ∧ (M.part R {a}).map τ₀ = M.part' R {b'} ∧
      (∀ p, (M.part R {a} ⊓ C p).map τ₀ ≤ C' p) ∧
      τ₀ ∘ₗ differentialComponent R D.toUnorientedDiagram {a, b, c} {a} {a} =
        differentialComponent R D'.toUnorientedDiagram {a', b', c'} {b'} {b'} ∘ₗ τ₀) ∧
    (Set.InjOn τ₁ P₁ ∧ P₁.map τ₁ = P₁' ∧ (∀ p, (P₁ ⊓ C p).map τ₁ ≤ C' p) ∧
      τ₁ ∘ₗ differentialComponent R D.toUnorientedDiagram {c} {c} {c} =
        differentialComponent R D'.toUnorientedDiagram {c'} {c'} {c'} ∘ₗ τ₁) ∧
    ((∀ x ∈ M.part R {a}, ∀ y ∈ P₁, ρ (x + β x + y) = τ₀ x + β' (τ₀ x) + τ₁ y) ∧
      Set.InjOn ρ X₁ ∧ X₁.map ρ = Y₁ ∧ (∀ p, (X₁ ⊓ C p).map ρ ≤ C' p) ∧
      ∀ v ∈ X₁, ρ (d v) = d' (ρ v)) ∧
    ∀ i j, ∃ e : khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j,
      ∀ z : khovanovCycles R D i j, z.1 ∈ X₁ →
        ∃ z' : khovanovCycles R D' i j, z'.1 = ρ z.1 ∧
          e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  intro d d' C C' a b c a' b' c' P₁ P₁' α α' β β' τ₀ τ₁ X₁ X₂ X₃ Y₁ Y₂ Y₃ ρ
  obtain ⟨e1, e2, e3⟩ := M.summands_eq (R := R) hD hD'
  obtain ⟨e1', e2', e3'⟩ := M.summands'_eq (R := R) hD hD'
  replace e1 : (M.blocks R hD).essential = X₁ := e1
  replace e2 : (M.blocks R hD).bottom = X₂ := e2
  replace e3 : (M.blocks R hD).circle = X₃ := e3
  replace e1' : (M.slidBlocks R hD').essential = Y₁ := e1'
  replace e2' : (M.slidBlocks R hD').bottom = Y₂ := e2'
  replace e3' : (M.slidBlocks R hD').circle = Y₃ := e3'
  have hρ : (M.triangleTransfer R hD hD').map = ρ := M.transfer_map_eq hD hD'
  have hX : DirectSum.IsInternal ![X₁, X₂, X₃] := by
    have h := (M.blocks R hD).isInternal
    rwa [e1, e2, e3] at h
  have hY : DirectSum.IsInternal ![Y₁, Y₂, Y₃] := by
    have h := (M.slidBlocks R hD').isInternal
    rwa [e1', e2', e3'] at h
  have hmap : ∀ (v : _) (p), v ∈ C p → ρ v ∈ C' p := fun v p hv => by
    have := (M.raisesBidegree_transferMap (R := R) hD hD').map_mem hv
    rwa [add_zero] at this
  refine ⟨⟨?_, hX, e2 ▸ (M.blocks R hD).isAcyclic_bottom,
      e3 ▸ (M.blocks R hD).isAcyclic_circle⟩,
    ⟨?_, hY, e2' ▸ (M.slidBlocks R hD').isAcyclic_bottom,
      e3' ▸ (M.slidBlocks R hD').isAcyclic_circle⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := M.isSubcomplex_blocks (R := R) hD hD'
    exact ⟨e1 ▸ h₁, e2 ▸ h₂, e3 ▸ h₃⟩
  · obtain ⟨h₁, h₂, h₃⟩ := M.isSubcomplex_slidBlocks (R := R) hD hD'
    exact ⟨e1' ▸ h₁, e2' ▸ h₂, e3' ▸ h₃⟩
  · refine ⟨M.isPartEquiv_bigon.injOn, M.isPartEquiv_bigon.map_part, fun p => ?_,
      M.isPartEquiv_bigon.transfer_differentialComponent hD⟩
    rintro _ ⟨v, hv, rfl⟩
    exact add_zero p ▸ M.isPartEquiv_bigon.raisesBidegree.map_mem hv.2
  · refine ⟨M.isPartEquiv_isotopy.injOn, M.isPartEquiv_isotopy.map_part, fun p => ?_,
      M.isPartEquiv_isotopy.transfer_differentialComponent hD⟩
    rintro _ ⟨v, hv, rfl⟩
    exact add_zero p ▸ M.isPartEquiv_isotopy.raisesBidegree.map_mem hv.2
  · refine ⟨fun x hx y hy => ?_, ?_, ?_, fun p => ?_, fun v hv => ?_⟩
    · exact M.transferMap_apply hD hD' hx hy
    · exact e1 ▸ hρ ▸ (M.triangleTransfer R hD hD').injOn
    · rw [← e1, ← e1', ← hρ]
      exact (M.triangleTransfer R hD hD').map_essential
    · rintro _ ⟨v, hv, rfl⟩
      exact hmap v p hv.2
    · rw [← hρ]
      exact (M.triangleTransfer R hD hD').map_d (e1.symm ▸ hv)
  · intro i j
    obtain ⟨e, he⟩ := M.exists_equiv (R := R) hD hD' i j
    refine ⟨e, fun z hz => ?_⟩
    rw [← hρ]
    exact he z (e1.symm ▸ hz)

end ReidemeisterThreeData

end Canon.LinkHomology
