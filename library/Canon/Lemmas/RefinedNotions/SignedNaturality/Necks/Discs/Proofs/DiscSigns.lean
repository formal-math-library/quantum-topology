/-
The absolute signs of the discs of a long neck with a constant crossing of the torus.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingSection
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.CornerSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.JoinedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.SectionHomotopy
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Signs of the discs of a long neck

A disc of a path of a long neck on a triple that is the pair of a disc of the triple and a crossing
of the circles of the torus has the sign of that disc, up to the signs of its two corners with the
crossing added.

## Main definitions

* `RefinedNotions.SignedNecks.neckSign`: the sign of a generator with a crossing added.

## Main results

* `RefinedNotions.SignedNecks.exists_section_neck`: the signs of all representatives.
* `RefinedNotions.SignedNecks.hasDiskSign_neck`: the signs of discs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.Orientation FarFloer.Signs FarFloer.Sutured SeidelSmith
open FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FloerTheory.TorusTwist (pointDiffeo)
open Supplements.ContactIndependence (isSignSystem_angleSigns)
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions.SignedNecks

/-- The angle between two circles of the torus at a crossing. -/
def crossAngle (T : MarkedCircles) (i j : Fin 3) (p : AngleTorus) : ℝ :=
  (crossingFrame (fun _ : Fin 1 => T.circle i) (fun _ => T.circle j) (pointDiffeo.symm p)).1 0

/-- The sign of a generator when a crossing of the torus is added to it. -/
def neckSign {D : MultiDiagram 3} (T : MarkedCircles) {i j : Fin 3} (p : AngleTorus)
    (x : D.Generator i j) : ℤˣ :=
  haveI : NeZero D.d := ⟨D.d_pos.ne'⟩
  cornerSign D.d (crossAngle T i j p) (crossingFrame (D.curve i) (D.curve j) x.1).1

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hcross : ∀ i, range (T.circle i) ⊆ crossNbhd 1) {i j : Fin 3} (hij : i ≠ j)

/-- The absolute orientations of the discs of two families of a multi-diagram. -/
def multiOrientation {n : ℕ} (D : MultiDiagram n) {i j : Fin n} (hij : i ≠ j) :=
  discOrientation ((areCrossing_curve D).isSmoothFamily i) ((areCrossing_curve D).isSmoothFamily j)
    (D.transverse i j hij)

include h hcross hij

/-- Two of the families of a long neck, in any order. -/
theorem areJoined_neck_pair {F : SymmetricProductSpace D.Surface D.d ×
      SymmetricProductSpace AngleTorus 1 → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hF : ∀ q, F q = Θ (sumTuple q.1 (pointDiffeo q.2))) :
    AreJoined (oldMap c) (newMap c) F (fun k : Fin 2 => D.curve (![i, j] k))
      (fun k (_ : Fin 1) => T.circle (![i, j] k))
      fun k => (modelMultiDiagram D c hc hdis T.isTorusSystem).curve (![i, j] k) := by
  have hA := areJoined_neck h hF hcross
  refine ⟨areCrossing_comp_curve (injective_pair_iff_ne.2 hij), areCrossing_comp_curve
    (D := torusMultiDiagram (by norm_num) T.isTorusSystem) (injective_pair_iff_ne.2 hij),
    areCrossing_comp_curve (injective_pair_iff_ne.2 hij), fun k => hA.isJoinedFamily _,
    fun k => hA.apply_mk _, fun k => hA.mdifferentiableAt _, fun k => hA.isComplexAt _,
    fun k l hkl => ?_⟩
  rcases lt_or_gt_of_ne ((injective_pair_iff_ne.2 hij).ne hkl.ne) with hl | hl
  · exact hA.inter_subset _ _ hl
  · exact (inter_comm _ _).subset.trans ((hA.inter_subset _ _ hl).trans
      (image_mono (prod_mono (inter_comm _ _).subset (inter_comm _ _).subset)))

variable (hρ : ρ ≤ 2 * T.radius) {p : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
  {P : D.PathOn} {P' : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  (hP : (Δ.pairData i j hij).IsPath P) (hP' : (Δ'.pairData i j hij).IsPath P')
  (hst : ∀ s ∈ Icc (0 : ℝ) 1,
    IsMarkedStructure S.coord C χ O T.mark T.radius t c β Δ'.metric Θ (P s) (P' s))

include hρ hp hP hP' hst

/-- **The tuples that have a place in the neck with a crossing** are a crossed section.  The sign of
a representative of a class of discs in it is that of its image, up to the signs of the corners. -/
theorem exists_section_neck :
    ∃ (W : TopologicalSpace.Opens (SymmetricProductSpace D.Surface D.d))
      (e : C(W, SymmetricProductSpace (ModelSurface c) (D.d + 1)))
      (N : W → (Fin 1 → ℂ) →L[ℝ] (Fin (D.d + 1) → ℂ)) (f : _ → Fin 1 → ℂ) (V₀ : Set _),
      (∀ x, x ∈ W ↔ sumTuple x p ∈ Θ.source) ∧ (∀ z : W, e z = Θ (sumTuple z.1 p)) ∧
      IsNormalCoordinateOn (by exact P') e N f V₀ ∧
      ∃ hcs : IsCrossedSection (lastSplitting D.d) (fun _ => crossAngle T i j p) e N
          (restrictPath W P) (by exact P')
          (((↑) : W → SymmetricProductSpace D.Surface D.d) ⁻¹'
            torus (range ∘ D.curve i)) ((↑) ⁻¹' torus (range ∘ D.curve j))
          (torus (S := ModelSurface c) (d := D.d + 1)
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
          (torus (S := ModelSurface c) (d := D.d + 1)
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)),
        ∀ (x y : ↥(((↑) : W → SymmetricProductSpace D.Surface D.d) ⁻¹' torus (range ∘ D.curve i) ∩
            (↑) ⁻¹' torus (range ∘ D.curve j)))
          (φ : WhitneyClass (((↑) : W → SymmetricProductSpace D.Surface D.d) ⁻¹'
            torus (range ∘ D.curve i)) ((↑) ⁻¹' torus (range ∘ D.curve j)) (x : W) y)
          (r : StripRep D.d W) (b : StripBorder D.d), r.IsOver φ →
          b.IsFraming (r.operator (restrictPath W P)) (stripSections D.d) (stripTargets D.d)
            (stripForms D.d) →
          (multiOrientation (modelMultiDiagram D c hc hdis T.isTorusSystem) hij).sign
              (x := hcs.point x) (y := hcs.point y) (crossedClass hcs.mapsTo_fst hcs.mapsTo_snd φ)
              P' (crossedRep (X := SymmetricProductSpace (ModelSurface c) (D.d + 1))
                (lastSplitting D.d) (fun _ => crossAngle T i j p) e N r)
              (liftBorder (lastSplitting D.d) b) =
            neckSign (D := D) T (i := i) (j := j) p (inclPoint W x) *
              neckSign (D := D) T (i := i) (j := j) p (inclPoint W y) *
              (multiOrientation D hij).sign (x := inclPoint W x) (y := inclPoint W y)
                (inclClass W φ) P (inclRep r) b := by
  obtain ⟨G, hsrc, hval, hG, hG', hJG⟩ := exists_pairChart h.contMDiffOn h.contMDiffOn_symm
  set q := pointDiffeo.symm p
  have hqp : pointDiffeo q = p := pointDiffeo.apply_symm_apply p
  have hA := areJoined_neck_pair h hcross hij hval
  have h01 : (0 : Fin 2) < 1 := by decide
  obtain ⟨η, hη⟩ := hA.exists_isPairFrame h01 (q := q)
    ⟨mem_torus_iff_pointDiffeo.2 (hqp.symm ▸ hp.1), mem_torus_iff_pointDiffeo.2 (hqp.symm ▸ hp.2)⟩
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  let P₁ : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
    (SymmetricProductSpace (ModelSurface c) (D.d + 1)) := P'
  have hT := isTamedPath_of_isPath hP
  have hT' := isTamedPath_of_isPath hP'
  -- the cut-off is one near the crossing
  have hχ : χ p = 1 := h.cutoff_eq_one _ (crossNbhd_mono (by norm_num) (hcross i hp.1)) fun hm =>
    disjoint_left.1 (T.markDiscs_disjoint i)
      (image_mono (iUnion_mono fun i => closedBall_subset_closedBall hρ) hm) hp.1
  have hJq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (x, q) ∈ G.source → ∀ (v : Fin D.d → ℂ) (b : Fin 1 → ℂ),
      Scaling.modelMap (P₁ s (G (x, q))) (pairDeriv G (x, q) (v, b)) =
        pairDeriv G (x, q) (Scaling.modelMap (P s x) v, Complex.I • b) := by
    intro s hs x hx v b
    have h1 := hJG χ _ _ (hst s hs).intertwines (x, q) hx v b
    rw [hqp, hχ, scaleToI_one_of_isPath hP hs] at h1
    exact h1
  obtain ⟨Q, hQ⟩ := exists_isSectionHomotopy h hsrc hval hG hG' (P := P) (P' := P₁)
    (fun s hs x hx => ContinuousLinearMap.ext (hP.2.1 s hs x (S.mem_nearDiagonal x hx))) hJq hij hP
    hP' hη
  have hcs := hQ.isCrossedSection_one hT hT'
  obtain ⟨f, V₀, hf⟩ := exists_isNormalCoordinateOn (q := q) (K := P₁) hη.ne_zero hG hG'
    fun s hs r hr v b => ⟨_, hJG χ _ _ (hst s hs).intertwines r hr v b⟩
  refine ⟨pairPart G q, pairSection G q, pairNormal G q η, f, V₀, fun x =>
    (hsrc (x, q)).trans (by rw [hqp]), fun z => (hval _).trans (by rw [hqp]), hf, hcs,
    fun x y φ r b hr hb => ?_⟩
  have h1 := hQ.orientationSign_crossedRep hT hT' (NeZero.pos D.d) (hη.isSectionFrame hG)
    (hA.old.extendsLocally_tori h01) (hA.extendsLocally_tori h01)
      (isSignSystem_stripSigns (D.d + 1)).isModelSign hr hb
  have h2 := sign_discOrientation (hA.joined.isSmoothFamily 0) (hA.joined.isSmoothFamily 1)
    (hA.joined.crosses 0 1 h01) (hA.frame 0) (hA.frame 1) ⟨1, h01, rfl⟩ ⟨0, h01, rfl⟩
      (x := hcs.point x) (y := hcs.point y) (hcs.isOver_crossedRep hr) hT'
        (liftBorder (lastSplitting D.d) b)
  have h3 := sign_discOrientation (hA.old.isSmoothFamily 0) (hA.old.isSmoothFamily 1)
    (hA.old.crosses 0 1 h01) (hA.old.frame 0) (hA.old.frame 1) ⟨1, h01, rfl⟩ ⟨0, h01, rfl⟩
      (x := inclPoint _ x) (y := inclPoint _ y) (isOver_inclRep hr) hT b
  have h4 := (isSystemSign_cornerSign D.d hη.isGeneric).orientationSign_eq
    (isSignSystem_stripSigns D.d).isModelSign (isSignSystem_angleSigns hη.isGeneric
      (NeZero.pos D.d) (isSignSystem_stripSigns _)).isModelSign hT
        (hA.old.extendsLocally_tori h01) (isOver_inclRep hr) b
  exact h2.trans (h1.trans (h4.trans (congrArg (_ * ·) h3.symm)))

/-- **The sign of a disc with a crossing of the torus.** -/
theorem hasDiskSign_neck {x y : D.Generator i j}
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (hx : Θ (sumTuple x.1 p) = x'.1) (hy : Θ (sumTuple y.1 p) = y'.1) {φ : D.DiscClass x y}
    {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ)
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
      P' (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
    (hpair : IsPairDisc Θ u (.const _ p) u') {ε : ℤ}
    (hε : (multiOrientation D hij).HasDiskSign P φ {v | IsTranslate u v} ε) :
    (multiOrientation (modelMultiDiagram D c hc hdis T.isTorusSystem) hij).HasDiskSign P' φ'
      {v | IsTranslate u' v} (neckSign T p x * neckSign T p y * ε) := by
  obtain ⟨W, e, N, f, V₀, hW', he, hf, hcs, hsign⟩ :=
    exists_section_neck h hcross hij hρ hp hP hP' hst
  have : CompactSpace (ModelSurface c) :=
    (modelMultiDiagram D c hc hdis T.isTorusSystem).isOfType.compactSpace
  have hT := isTamedPath_of_isPath hP
  have hT' := isTamedPath_of_isPath hP'
  have hmem : ∀ z, u z ∈ W := fun z => (hW' _).2 (hpair.mem_source z)
  obtain ⟨hac, hW, rfl, hol⟩ := id hu
  set u₀ : C(closedBall (0 : ℂ) 1, W) := ⟨fun z => ⟨u z, hmem z⟩, by fun_prop⟩
  set x₀ : ↥(((↑) : W → SymmetricProductSpace D.Surface D.d) ⁻¹' torus (range ∘ D.curve i) ∩
    (↑) ⁻¹' torus (range ∘ D.curve j)) :=
      ⟨⟨x.1, hW.1 ⟨-Complex.I, by simp⟩ rfl ▸ hmem _⟩, x.2⟩
  set y₀ : ↥(((↑) : W → SymmetricProductSpace D.Surface D.d) ⁻¹' torus (range ∘ D.curve i) ∩
    (↑) ⁻¹' torus (range ∘ D.curve j)) :=
      ⟨⟨y.1, hW.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hmem _⟩, y.2⟩
  have hW₀ : IsWhitneyDisk (((↑) : W → SymmetricProductSpace D.Surface D.d) ⁻¹'
      torus (range ∘ D.curve i)) ((↑) ⁻¹' torus (range ∘ D.curve j)) x₀.1 y₀.1 u₀ :=
    ⟨fun z hz => Subtype.ext (hW.1 z hz), fun z hz => Subtype.ext (hW.2.1 z hz), hW.2.2.1, hW.2.2.2⟩
  have hu₀ : u₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (restrictPath W P)
      ((↑) ⁻¹' torus (range ∘ D.curve i)) ((↑) ⁻¹' torus (range ∘ D.curve j)) x₀.1 y₀.1
        (Quot.mk _ ⟨u₀, hW₀⟩) :=
    ⟨isAlmostComplexPath_restrictPath _ hac, hW₀, rfl, (isHolomorphicDisk_inclDisk u₀).1 hol⟩
  obtain rfl : u' = e.comp u₀ := ContinuousMap.ext fun z => (hpair.apply z).trans (he (u₀ z)).symm
  obtain rfl : hcs.point x₀ = x' := Subtype.ext ((he x₀.1).trans hx)
  obtain rfl : hcs.point y₀ = y' := Subtype.ext ((he y₀.1).trans hy)
  obtain ⟨-, hW'', rfl, -⟩ := hu'
  refine hasDiskSign_section (Y := SymmetricProductSpace (ModelSurface c) (D.d + 1))
    (o := multiOrientation D hij)
    (o' := by exact multiOrientation (modelMultiDiagram D c hc hdis T.isTorusSystem) hij) hcs hf
      (Supplements.ContactIndependence.isStraightPair_torus ?_ ?_ ?_ ?_ ?_) hT'
        (Δ'.pairData i j hij).toNearlySymmetricData.isPath_complexStructurePath.1 hac hT hT' hu₀
          (fun r b hr hb => hsign x₀ y₀ _ r b hr hb) hε
  · exact ((areCrossing_curve (modelMultiDiagram D c hc hdis T.isTorusSystem)).isSmoothFamily i).1
  · exact ((areCrossing_curve (modelMultiDiagram D c hc hdis T.isTorusSystem)).isSmoothFamily j).1
  · exact (modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij
  · exact ((areCrossing_curve (modelMultiDiagram D c hc hdis T.isTorusSystem)).isSmoothFamily i).2
  · exact ((areCrossing_curve (modelMultiDiagram D c hc hdis T.isTorusSystem)).isSmoothFamily j).2

end RefinedNotions.SignedNecks
