import Canon.CobordismProgram.Collapse.Proofs.SpectrumMap
import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.CollapseLadder
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.ColimitHomotopy
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.TupleLadder

/-!
# The two collapse maps of Γ-spaces

The collapse map of `Published5`, from the Γ-space of the Madsen–Tillmann spectrum to that of loops
of closed manifolds, and the one of the proof are homotopic, naturally in the pointed set.

## Main definitions

* `Links5.SubmanifoldSpace.gammaHomotopy`: the homotopy.

## Main results

* `Links5.SubmanifoldSpace.ι₀_gammaHomotopy`, `Links5.SubmanifoldSpace.ι₁_gammaHomotopy`: its ends
  are the two collapse maps.
* `Links5.SubmanifoldSpace.isWeakEquivalence_collapseMap`: both are weak equivalences.
-/

open Set Bundle CategoryTheory Limits MonoidalCategory Simplicial HigherBord HigherCat Published5
open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Collapse
open CobordismProgram.MadsenTillmann
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)} {m N : ℕ}

/-- When the structures of two closed manifolds differ by a colour, their members differ by this
colour. -/
theorem toMember_eq_colourMember {M : ThetaSpace N (colours θ m)} {M₀ : ThetaSpace N θ} {j : Fin m}
    (h : M.manifold.1 = M₀.manifold.1)
    (h' : ∀ q hq hq₀, M.toFun ⟨q, hq⟩ =
      ⟨((M₀.toFun ⟨q, hq₀⟩).proj, j), (M₀.toFun ⟨q, hq₀⟩).snd⟩) :
    toMember M = colourMember j.succ (toMember M₀) := by
  refine toMember_eq (Set.ext fun e => ?_) fun e y hy => ?_
  · rw [h]
    exact Option.isSome_iff_exists.trans
      ⟨fun ⟨_, hy⟩ => mem_of_toMember (colourMember_eq_some.1 hy).2,
        fun he => ⟨((_, j), _), colourMember_eq_some.2 ⟨rfl, dif_pos he⟩⟩⟩
  · obtain ⟨hj, hy⟩ := colourMember_eq_some.1 hy
    refine ⟨(isThetaValue_toMember hy).1, ?_⟩
    rintro q rfl
    have hq : q.1 ∈ tangentVectors M₀.manifold.1 := h ▸ q.2
    obtain ⟨h1, h2⟩ := columnsMap_toMember (q := ⟨q.1, hq⟩) hy
    rw [h' q.1 q.2 hq]
    exact ⟨Prod.ext h1 (Fin.succ_injective _ hj).symm, h2⟩

/-- Colouring the empty manifold leaves it empty. -/
theorem toMember_empty_eq_colourMember (i : Fin (m + 1)) :
    toMember (.empty : ThetaSpace N (colours θ m)) = colourMember i (toMember .empty) :=
  toMember_empty.trans (congrArg (colourMember i) toMember_empty).symm

/-- Coloured with the base point a member becomes empty. -/
theorem colourMember_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Member (thetaKind θ E)) : colourMember (m := m) 0 μ = emptyMember _ :=
  funext fun _ => Option.eq_none_iff_forall_ne_some.2 fun _ hy =>
    Fin.succ_ne_zero _ (colourMember_eq_some.1 hy).1

/-- The collapse maps colour the manifold of a coloured point of the Thom space. -/
theorem toMember_mixCollapse_addColour (u : I) (j : Fin m) (z : ThomSpace θ N) :
    toMember (mixCollapse (colours θ m) N (u, addColour θ N j z)) =
      colourMember j.succ (toMember (mixCollapse θ N (u, z))) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with p | _
    swap
    · exact toMember_empty_eq_colourMember _
    change toMember ((planeManifold (colours θ m) N ⟨(p.1.1, j), p.2.1⟩).translate _) =
      colourMember j.succ (toMember ((planeManifold θ N ⟨p.1.1, p.2.1⟩).translate _))
    generalize OnePoint.map (mixVector u) (discCoordinate p.1.2) = a
    cases a with
    | infty => exact toMember_empty_eq_colourMember _
    | coe v => exact toMember_eq_colourMember rfl fun _ _ _ => rfl

/-- The member of a tuple with one manifold is that manifold in one colour. -/
theorem tupleMember_single (i : Fin (m + 1)) (M : ThetaSpace N θ) :
    tupleMember (DisjointManifolds.single i M) = colourMember i (toMember M) := by
  refine funext fun e => Option.ext fun y => tupleMember_eq_some.trans
    (Iff.trans ?_ colourMember_eq_some.symm)
  by_cases h : i ∈ Fin.succ '' {y.1.2}
  · obtain ⟨j, rfl, rfl⟩ := h
    refine (iff_of_eq (congrArg (fun M => toMember M e = _) (if_pos ⟨_, rfl, rfl⟩))).trans
      (and_iff_right rfl).symm
  · refine iff_of_false (fun hy => ?_) fun hi => h ⟨_, rfl, hi.1⟩
    exact (mem_of_toMember ((congrArg (fun M => toMember M e) (if_neg h)).symm.trans hy)).elim

/-- The collapse maps send a point of a wedge of Thom spaces to a tuple with one manifold. -/
theorem toMember_mixCollapse_colouredPoint {q : ℕ} (u : I) (z : ThomSpace θ (d + q))
    (i : Fin (m + 1)) :
    toMember (mixCollapse (colours θ m) (d + q) (u, colouredPoint θ m q (Quot.mk _ (z, i)))) =
      tupleMember (DisjointManifolds.single i (mixCollapse θ (d + q) (u, z))) := by
  rw [tupleMember_single]
  induction i using Fin.cases with
  | zero => exact toMember_empty.trans (colourMember_zero _).symm
  | succ j => exact toMember_mixCollapse_addColour u j z

/-- The collapse maps commute with maps of pointed sets. -/
theorem toMember_mixCollapse_map {m' q : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (u : I)
    (w : WedgeSpace θ m q) :
    toMember (mixCollapse (colours θ m') (d + q) (u, colouredPoint θ m' q
      (SequentialSpectrum.Hom.app ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).map α) q
        w))) =
      recolour θ α (toMember (mixCollapse (colours θ m) (d + q) (u, colouredPoint θ m q w))) := by
  induction w using Quot.ind with
  | mk w =>
    refine (toMember_mixCollapse_colouredPoint u w.1 (α.hom.toFun w.2)).trans ?_
    rw [toMember_mixCollapse_colouredPoint u w.1 w.2, ← tupleMember_map,
      DisjointManifolds.map_single α.hom.map_point]

variable (θ)

/-- The homotopy of collapse maps of loops with colours. -/
def colouredHomotopy (m : ℕ) :
    loopSystem ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj m) ⋙ tensorRight Δ[1] ⟶
      closedLadder (colours θ m) :=
  Functor.whiskerRight (loopSystemMap (colouredMap θ m)) _ ≫ collapseHomotopy (colours θ m)

/-- The homotopies commute with maps of pointed sets. -/
theorem colouredHomotopy_recolourStage {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (q : ℕ) :
    (loopSystemMap ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).map α)).app q ▷ Δ[1] ≫
      (colouredHomotopy θ m').app q = (colouredHomotopy θ m).app q ≫ recolourStage θ α q := by
  ext L x
  exact Subtype.ext (funext fun s => funext fun y => toMember_mixCollapse_map α _ _)

/-- The collapse map of `Published5` on a wedge of Thom spaces is the one on coloured points. -/
theorem toMember_thomManifold_colouredPoint {q : ℕ} (w : WedgeSpace θ m q) :
    toMember (thomManifold (colours θ m) (d + q) (colouredPoint θ m q w)) =
      tupleMember (SequentialSpectrum.Hom.app
        ((wedgeToTuples (spectrumShiftMap (spectrumCollapse θ) d)).app m) q w) := by
  rw [← mixCollapse_zero]
  induction w using Quot.ind with
  | mk w =>
    exact (toMember_mixCollapse_colouredPoint 0 w.1 w.2).trans
      (congrArg (fun M => tupleMember (DisjointManifolds.single w.2 M)) (mixCollapse_zero _))

/-- The homotopies begin at the collapse map of `Published5`. -/
theorem ι₀_colouredHomotopy (m q : ℕ) : SSet.ι₀ ≫ (colouredHomotopy θ m).app q =
    (loopSystemMap ((wedgeToTuples (spectrumShiftMap (spectrumCollapse θ) d)).app m) ≫
      tupleLadderHom θ m).app q := by
  refine (congrArg ((loopSystemMap (colouredMap θ m)).app q ≫ ·)
    (ι₀_collapseHomotopy (colours θ m) q)).trans ?_
  ext L x
  exact Subtype.ext (funext fun s => funext fun y => toMember_thomManifold_colouredPoint θ _)

/-- The homotopies end at the collapse map of the proof. -/
theorem ι₁_colouredHomotopy (m q : ℕ) :
    SSet.ι₁ ≫ (colouredHomotopy θ m).app q = (colouredCollapse θ m).app q :=
  congrArg ((loopSystemMap (colouredMap θ m)).app q ≫ ·) (ι₁_collapseHomotopy (colours θ m) q)

/-- The homotopy from the collapse map of Γ-spaces of `Published5` to the one of the proof. -/
def gammaHomotopy :
    infiniteLoopGamma (spectrumShift (madsenTillmann θ) d) ⋙ tensorRight Δ[1] ⟶ loopGamma θ where
  app m := colimHomotopy (colouredHomotopy θ m)
  naturality _ _ α := colimMap_colimHomotopy (colouredHomotopy_recolourStage θ α)

/-- The homotopy begins at the collapse map of `Published5`. -/
theorem ι₀_gammaHomotopy (m : SegalGamma) :
    SSet.ι₀ ≫ (gammaHomotopy θ).app m = (Published5.collapseMap θ d ≫ gammaHom θ).app m := by
  refine (ι₀_colimHomotopy (ι₀_colouredHomotopy θ m)).trans (colimit.hom_ext fun q => ?_)
  change _ = colimit.ι (loopSystem _) q ≫ colimMap (loopSystemMap _) ≫ colimMap (tupleLadderHom θ m)
  rw [ι_colimMap, ι_colimMap_assoc, ι_colimMap]
  exact Category.assoc _ _ _

/-- The homotopy ends at the collapse map of the proof. -/
theorem ι₁_gammaHomotopy (m : SegalGamma) :
    SSet.ι₁ ≫ (gammaHomotopy θ).app m = (Collapse.collapseMap θ).app m :=
  ι₁_colimHomotopy (ι₁_colouredHomotopy θ m)

/-- The collapse map of `Published5` is a weak equivalence at every pointed set. -/
theorem isWeakEquivalence_collapseMap (m : SegalGamma) :
    HigherCat.IsWeakEquivalence ((Published5.collapseMap θ d).app m) := by
  have h := (isWeakEquivalence_iff_of_homotopy _ (ι₀_gammaHomotopy θ m)
    (ι₁_gammaHomotopy θ m)).2 (Collapse.isWeakEquivalence_collapseMap θ m)
  exact (isWeakEquivalence_of_isIso ((gammaHom θ).app m)).of_comp_right h

end Links5.SubmanifoldSpace
