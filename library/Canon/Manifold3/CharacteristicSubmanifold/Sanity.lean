/-
Tests for characteristic submanifolds and guts.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic.Sanity
import Canon.Lemmas.FurtherTheory.Manifold3.ComponentEuler
import Canon.Lemmas.FurtherTheory.Manifold3.DiscSide
import Canon.Lemmas.FurtherTheory.Manifold3.EssentialAnnuli
import Canon.Lemmas.FurtherTheory.Manifold3.FibredPieces
import Canon.Lemmas.FurtherTheory.Manifold3.HandlebodyLoops
import Canon.Lemmas.FurtherTheory.Manifold3.HoledTorusEuler
import Canon.Lemmas.FurtherTheory.Manifold3.HoledTorusRim
import Canon.Lemmas.FurtherTheory.Manifold3.MarkedAnnulus
import Canon.Lemmas.FurtherTheory.Manifold3.ModelPairs
import Canon.Lemmas.FurtherTheory.Manifold3.OnePageBook
import Canon.Lemmas.FurtherTheory.Manifold3.ParabolicCollars
import Canon.Lemmas.FurtherTheory.Manifold3.SideDiscGuts
import Canon.Lemmas.FurtherTheory.Manifold3.ThickAnnulus
import Canon.Lemmas.FurtherTheory.Manifold3.ThickAnnulusPieces
import Canon.Lemmas.SkeinStructure.Guts.IntervalBlocks

/-!
# Tests for `Manifold3.IsCharacteristicSubmanifold` and its guts

* **Interval bundles.**  The exterior of the trefoil or of the figure eight knot, cut along its
  fibre, is its own characteristic submanifold, the only one, and has no guts.  So is the exterior
  of the crossingless circle cut along its disc, but not with one side of the disc alone for `P`.
* **Solid tori.**  The exterior of the trefoil, cut along its Möbius band, is a Seifert fibred piece
  and no interval bundle.  An annulus that winds twice around a solid torus makes it a twisted
  interval bundle.  A disc on its boundary is no union of fibres, and the whole of its boundary
  compresses.
* **Guts.**  A handlebody of genus two with nothing for `P` is all guts, and `χ₋` of them is `1`.
* **Frontier annuli.**  With a disc on its side in `P`, the thickened one-holed torus has a smaller
  one for characteristic submanifold, whose frontier is one essential annulus.  Without an annulus
  in the top and one in the bottom, every characteristic submanifold has a frontier.  Every
  essential annulus moves into the characteristic submanifold.
* **The thickened annulus.**  An arch over one end is not essential.  Two parallel slabs are
  redundant, as an isotopy moves both into one, and not full, as they come from a larger slab by
  splitting it.  A collar of the rest of the boundary is fibred but not characteristic.
* **Uniqueness.**  Any two characteristic submanifolds of a connected manifold move into each other
  so that their components match one-to-one, and in a handlebody `χ₋` of the guts is the same for
  both.
* **Euler characteristics.**  In a handlebody the components of the characteristic submanifold have
  `χ ≤ 0`, and `χ < 0` for interval bundles only.  The guts make up the rest of `χ`.
* **Guts in general.**  They meet the characteristic submanifold in essential annuli, and `χ₋` of
  them does not change when adjoining pieces are glued together.  They can be moved into what any
  fibred submanifold leaves over.
* **All is guts.**  The source's characteristic submanifold may be empty.  Here it then consists of
  collars of the parabolic locus, and the guts are a copy of the whole pair.
* **Books of interval bundles.**  Their guts can be moved into the product regions between the
  pieces, and `χ₋` is zero.  A book with a single page is the thickened one-holed torus with its two
  ends and an annulus around its side for `P`.
-/

namespace Manifold3.CharacteristicSubmanifoldSanity

open Set Topology AlgebraicTopology TopManifold CharacteristicPairExamples FurtherTheory

/-! ### Interval bundles -/

/-- The one-holed torus: the torus without an open square. -/
abbrev OneHoledTorus : Type := {q : Circle × Circle // 0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re}

theorem isIncompressiblePair_fibre :
    IsIncompressiblePair {p : OneHoledTorus × unitInterval | p.2 = 0 ∨ p.2 = 1} :=
  have ⟨h1, h2, h3, h4⟩ := holedTorus_ends
  holedTorus_pair h1 h2 h3 h4

/-- The exterior of the trefoil, or of the figure eight knot, cut along its fibre is the one-holed
torus times an interval.  With its two ends it is its own characteristic submanifold, the only one.
-/
theorem isCharacteristicSubmanifold_fibre_iff {C : Set (OneHoledTorus × unitInterval)} :
    IsCharacteristicSubmanifold {p | p.2 = 0 ∨ p.2 = 1} C ↔ C = univ := by
  have := HoledTorus.compactSpace_surface
  have := connectedSpace_holedTorus
  refine isCharacteristicSubmanifold_iff_eq_univ isIncompressiblePair_fibre fun _ => Or.inl ?_
  exact isIntervalBundlePiece_over isCompact_univ

/-- Its guts are empty. -/
theorem guts_fibre : ∃ h : IsCharacteristicSubmanifold
    {p : OneHoledTorus × unitInterval | p.2 = 0 ∨ p.2 = 1} univ, guts h = ∅ :=
  ⟨isCharacteristicSubmanifold_fibre_iff.2 rfl, by simp [guts]⟩

/-- An incompressible product over a compact connected space is its own characteristic
submanifold. -/
theorem isCharacteristicSubmanifold_univ (F : Type*) [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] (hP : IsIncompressiblePair (ends F)) :
    IsCharacteristicSubmanifold (ends F) univ :=
  (isCharacteristicSubmanifold_iff_eq_univ hP fun _ =>
    Or.inl (isIntervalBundlePiece_over isCompact_univ)).2 rfl

/-- The exterior of the crossingless circle cut along its disc is a cylinder, and with its two ends
it is its own characteristic submanifold. -/
theorem isCharacteristicSubmanifold_cylinder :
    IsCharacteristicSubmanifold {p : Cylinder | p.2 = 0 ∨ p.2 = 1} univ :=
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall _ _).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  isCharacteristicSubmanifold_univ _ (cylinder_pair (isClosed_ends _) ends_subset_boundary_cylinder
    (isTopologicalManifold_ends isTopologicalManifold_complexClosedBall) (isPi1Injective_ends _))

/-- With a single end it is no interval bundle, and not characteristic.  A tube around its axis
bounds discs, so it is not essential. -/
theorem not_isCharacteristicSubmanifold_cylinder :
    ¬ IsCharacteristicSubmanifold {p : Cylinder | p.2 = 1} univ ∧
      ¬ IsEssentialAnnulus {p : Cylinder | p.2 = 0 ∨ p.2 = 1} {p | ‖(p.1 : ℂ)‖ = 1 / 2} := by
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hne : Nonempty (Metric.closedBall (0 : ℂ) 1) := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  refine ⟨fun h => ?_, ?_⟩
  · rcases isPiece_univ h.2.1 with ⟨τ, -, hτ, hne, -⟩ | ⟨S, -⟩
    · let e : ↥((univ : Set Cylinder) ∩ {p | p.2 = 1}) ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
        { toFun := fun p => p.1.1
          invFun := fun z => ⟨(z, 1), trivial, rfl⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.symm)
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact (exists_fixedPoint_disc e hτ).elim hne
    · exact isEmpty_seifertFibration_cylinder.false (S.map (Homeomorph.Set.univ _))
  · rintro ⟨c, -, -, -, hinj, -⟩
    exact ParallelAnnuli.not_isPi1Injective_tube hinj

/-! ### Solid tori -/

/-- The solid torus. -/
abbrev Torus : Type := Metric.closedBall (0 : ℂ) 1 × Circle

theorem isIncompressiblePair_windingAnnulus {n : ℕ} (hn : n ≠ 0) :
    IsIncompressiblePair (windingAnnulus n) :=
  solidTorus_pair (isClosed_windingAnnulus n) (windingAnnulus_subset_boundary n)
    (isTopologicalManifold_windingAnnulus n) (isPi1Injective_windingAnnulus hn)

theorem isSeifertPiece_windingAnnulus {n : ℕ} (hn : n ≠ 0) :
    IsSeifertPiece (windingAnnulus n) univ := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_windingAnnulus hn
  exact ⟨S, fun x y h => ⟨(hS x y h).1, fun hx => by simp at hx, (hS x y h).2⟩⟩

theorem isCharacteristicSubmanifold_windingAnnulus_iff {n : ℕ} (hn : n ≠ 0) {C : Set Torus} :
    IsCharacteristicSubmanifold (windingAnnulus n) C ↔ C = univ := by
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  exact isCharacteristicSubmanifold_iff_eq_univ (isIncompressiblePair_windingAnnulus hn)
    fun _ => Or.inr (isSeifertPiece_windingAnnulus hn)

/-- The exterior of the trefoil cut along its Möbius band is a solid torus, in which the two sides
of the band form an annulus that winds three times around it.  It is its own characteristic
submanifold, the only one. -/
theorem isCharacteristicSubmanifold_trefoil_iff {C : Set Torus} : IsCharacteristicSubmanifold
    {x : Torus | ‖(x.1 : ℂ)‖ = 1 ∧ 0 ≤ ((x.1 : ℂ) ^ 3 * star (x.2 : ℂ)).re} C ↔ C = univ :=
  isCharacteristicSubmanifold_windingAnnulus_iff three_ne_zero

/-- It is a Seifert fibred piece and no interval bundle, and there are no guts. -/
theorem guts_trefoil : ∃ h : IsCharacteristicSubmanifold
    {x : Torus | ‖(x.1 : ℂ)‖ = 1 ∧ 0 ≤ ((x.1 : ℂ) ^ 3 * star (x.2 : ℂ)).re} univ,
    guts h = ∅ ∧ ¬ IsIntervalBundlePiece
      {x : Torus | ‖(x.1 : ℂ)‖ = 1 ∧ 0 ≤ ((x.1 : ℂ) ^ 3 * star (x.2 : ℂ)).re} univ := by
  refine ⟨isCharacteristicSubmanifold_trefoil_iff.2 rfl, by simp [guts], ?_⟩
  rintro ⟨τ, h, hτ, hne, hh, hcl, h1, hinj, hr⟩
  have := dvd_two_of_involution three_ne_zero (univ_inter _) hτ hne hh hcl h1 hinj hr
  omega

/-- If the annulus winds twice around the solid torus, then that is the twisted interval bundle over
the Möbius band. -/
theorem isIntervalBundlePiece_twisted : IsCharacteristicSubmanifold
    {x : Torus | ‖(x.1 : ℂ)‖ = 1 ∧ 0 ≤ ((x.1 : ℂ) ^ 2 * star (x.2 : ℂ)).re} univ ∧
    IsIntervalBundlePiece
      {x : Torus | ‖(x.1 : ℂ)‖ = 1 ∧ 0 ≤ ((x.1 : ℂ) ^ 2 * star (x.2 : ℂ)).re} univ := by
  refine ⟨(isCharacteristicSubmanifold_windingAnnulus_iff two_ne_zero).2 rfl, ?_⟩
  obtain ⟨φ, hφ, hline, hP, hmeet, hr⟩ := exists_segments_windingAnnulus_two
  exact hr ▸ SkeinStructure.Guts.isIntervalBundlePiece_range φ hφ hline hP hmeet

/-- A solid torus with a disc on its boundary is not its own characteristic submanifold: the disc is
no union of fibres. -/
theorem not_isCharacteristicSubmanifold_disc : ¬ IsCharacteristicSubmanifold
    {x : Torus | ‖(x.1 : ℂ)‖ = 1 ∧ 0 ≤ (x.1 : ℂ).re ∧ 0 ≤ (x.2 : ℂ).re} univ := fun h => by
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have : Nonempty Torus := ⟨(Circle.toClosedBall 1, 1)⟩
  obtain ⟨e⟩ := nonempty_homeomorph_discSide
  let e' : ↥((univ : Set Torus) ∩ discSide) ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    (Homeomorph.setCongr (univ_inter _)).trans e
  rcases isPiece_univ h.2.1 with ⟨τ, -, hτ, hne, -⟩ | ⟨S, hS⟩
  · exact (exists_fixedPoint_disc e' hτ).elim hne
  · exact false_of_seifertFibration_disc S (fun x y hxy => (hS x y hxy).1) e'

/-- A solid torus with the whole of its boundary has no characteristic submanifold: that torus
compresses. -/
theorem not_isCharacteristicSubmanifold_boundary (C : Set Torus) :
    ¬ IsCharacteristicSubmanifold {x : Torus | ‖(x.1 : ℂ)‖ = 1} C := fun h =>
  SolidTorus.not_isLoopContractible_boundary h.1.2.2.2.2.2.2.2.isLoopContractible

/-! ### A handlebody with nothing for the annuli to end on -/

theorem isIncompressiblePair_handlebody :
    IsIncompressiblePair (∅ : Set (OneHoledTorus × unitInterval)) :=
  holedTorus_pair isClosed_empty (empty_subset _) ⟨inferInstance, inferInstance, fun x => x.2.elim⟩
    fun x => x.2.elim

/-- The thickened one-holed torus, with nothing for the annuli to end on, has an empty
characteristic submanifold, the only one. -/
theorem isCharacteristicSubmanifold_handlebody_iff {C : Set (OneHoledTorus × unitInterval)} :
    IsCharacteristicSubmanifold ∅ C ↔ C = ∅ := by
  have := connectedSpace_holedTorus
  refine isCharacteristicSubmanifold_iff_eq_empty isIncompressiblePair_handlebody ?_ ?_ ?_
  · rintro A ⟨c, -, -, h, -⟩
    exact (h 1).1.1
  · rintro ⟨τ, h, -, -, -, -, -, -, hr⟩
    obtain ⟨⟨x, -⟩, -⟩ := hr.superset (mem_univ (⟨(1, 1), Or.inl (by simp)⟩, 0))
    exact x.2.2
  · rintro ⟨S, -⟩
    exact isEmpty_seifertFibration_holedTorus.false (S.map (Homeomorph.Set.univ _))

/-- All of it is guts, with the negative Euler characteristic of the one-holed torus. -/
theorem guts_handlebody : ∃ h : IsCharacteristicSubmanifold
    (∅ : Set (OneHoledTorus × unitInterval)) ∅,
    guts h = univ ∧ negEulerCharacteristic ↥(guts h) = 1 := by
  have h := isCharacteristicSubmanifold_handlebody_iff.2 rfl
  have e : guts h = univ := by simp [guts]
  refine ⟨h, e, ?_⟩
  have := connectedSpace_holedTorus
  have : ConnectedSpace ↥(guts h) := by
    rw [e]
    exact isConnected_iff_connectedSpace.1 isConnected_univ
  rw [NegEulerCharacteristicSanity.negEulerCharacteristic_of_connectedSpace,
    eulerCharacteristic_eq_of_homeomorph ((Homeomorph.setCongr e).trans (Homeomorph.Set.univ _)),
    eulerCharacteristic_thickHoledTorus]
  rfl

/-! ### Frontier annuli -/

theorem isIncompressiblePair_pinched : IsIncompressiblePair pinchedSides :=
  holedTorus_pair isClosed_pinchedSides pinchedSides_subset_boundary
    isTopologicalManifold_pinchedSides isPi1Injective_pinchedSides

/-- The vertical annulus around the hole is essential. -/
theorem exists_isEssentialAnnulus_pinched : ∃ A, IsEssentialAnnulus pinchedSides A := by
  obtain ⟨κ, hκ, hinj, hre, hdisc⟩ := exists_rim_collar
  have h1 : Continuous fun q : OneHoledTorus => (q.1.1 : ℂ).re := by fun_prop
  have h2 : Continuous fun q : OneHoledTorus => (q.1.2 : ℂ).re := by fun_prop
  refine ⟨_, exists_neighbourhood_vertical HoledTorus.isTopologicalManifold_surface
    (fun p hp => hp.elim (fun h => Or.inr h.1) fun h => Or.inl h.1) hκ hinj
    ((isOpen_lt h1 (continuous_const (y := (1 / 2 : ℝ)))).inter
      (isOpen_lt h2 (continuous_const (y := (1 / 2 : ℝ))))) hre (fun x hx t ht => ?_) hdisc⟩
  exact ht.symm.imp (fun h => ⟨h, hx.2.le⟩) fun h => ⟨h, hx.1.le⟩

/-- **Frontier annuli.**  Take an annulus around one curve out of the top of the thickened one-holed
torus, and an annulus around a curve which meets the first one once out of the bottom.  The
manifold is then neither an interval bundle over what is left of its ends nor Seifert fibred, and a
characteristic submanifold has essential annuli for frontier. -/
theorem nonempty_frontier_pinched {C : Set (OneHoledTorus × unitInterval)}
    (hC : IsCharacteristicSubmanifold
      {p | (p.2 = 1 ∧ (p.1.1.2 : ℂ).re ≤ 1 / 2) ∨ (p.2 = 0 ∧ (p.1.1.1 : ℂ).re ≤ 1 / 2)} C) :
    (frontier C).Nonempty := by
  by_contra h
  have := connectedSpace_holedTorus
  rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)) with
    rfl | rfl
  · obtain ⟨A, hA⟩ := exists_isEssentialAnnulus_pinched
    obtain ⟨f, -, -, -, hf⟩ := isIsotopicInto_of_isEssentialAnnulus hC hA
    obtain ⟨c, -, hr, -⟩ := hA
    exact hf ⟨_, hr.subset ⟨(1, 0), rfl⟩, rfl⟩
  · rcases isPiece_univ hC.2.1 with ⟨τ, h, hτ, hne, hh, hcl, h1, hinj, hr⟩ | ⟨S, -⟩
    · exact false_of_involution_pinchedSides (univ_inter _) hτ hne hh hcl h1 hinj hr
    · exact isEmpty_seifertFibration_holedTorus.false (S.map (Homeomorph.Set.univ _))

/-- The two ends of the thickened one-holed torus, and a disc on its side. -/
def endsAndDisc : Set (OneHoledTorus × unitInterval) :=
  {p | (p.2 = 0 ∨ p.2 = 1) ∨
    ((p.1.1.1 : ℂ) = Complex.I ∧ (p.1.1.2 : ℂ).re ≤ 0 ∧ |(p.2 : ℝ) - 1 / 2| ≤ 1 / 4)}

/-- The part of the thickened one-holed torus away from its side. -/
def inner : Set (OneHoledTorus × unitInterval) :=
  {p | 1 / 2 ≤ (p.1.1.1 : ℂ).re ∨ 1 / 2 ≤ (p.1.1.2 : ℂ).re}

/-- **An interval bundle with a frontier annulus.**  If `P` has a disc on the side of the thickened
one-holed torus as well, then no piece reaches that side, as the disc is neither a union of circles
nor one of the ends of an interval bundle.  The characteristic submanifold is a smaller thickened
one-holed torus, and its frontier is one essential annulus. -/
theorem isCharacteristicSubmanifold_inner :
    IsCharacteristicSubmanifold endsAndDisc inner ∧ IsIntervalBundlePiece endsAndDisc inner ∧
      ¬ IsSeifertPiece endsAndDisc inner ∧ IsEssentialAnnulus endsAndDisc (frontier inner) :=
  ⟨isCharacteristicSubmanifold_sideDisc.1, pieces_sideDisc⟩

/-- Every essential annulus can be moved into the characteristic submanifold. -/
theorem isIsotopicInto_essentialAnnulus {M : Type} [TopologicalSpace M] {P C A : Set M}
    (hC : IsCharacteristicSubmanifold P C) (hA : IsEssentialAnnulus P A) : IsIsotopicInto P A C :=
  isIsotopicInto_of_isEssentialAnnulus hC hA

/-! ### The thickened annulus -/

/-- The thickened annulus. -/
abbrev Shell : Type := (Circle × unitInterval) × unitInterval

/-- The thickened annulus with its two ends is its own characteristic submanifold.  A vertical
annulus is essential, even if it is parallel into the rest of the boundary, but an arch over one end
is not.  The vertical annulus alone has no interior, so it is no fibred submanifold.  No isotopy
that keeps the ends exchanges them. -/
theorem isCharacteristicSubmanifold_shell :
    IsCharacteristicSubmanifold {p : Shell | p.2 = 0 ∨ p.2 = 1} univ ∧
      IsEssentialAnnulus {p : Shell | p.2 = 0 ∨ p.2 = 1} {p | (p.1.2 : ℝ) = 1 / 4} ∧
      ¬ IsEssentialAnnulus {p : Shell | p.2 = 0 ∨ p.2 = 1}
        {p | ((p.1.2 : ℝ) - 1 / 2) ^ 2 + (p.2 : ℝ) ^ 2 = 1 / 16} ∧
      ¬ IsFibredSubmanifold {p : Shell | p.2 = 0 ∨ p.2 = 1} {p | (p.1.2 : ℝ) = 1 / 4} ∧
      ¬ IsIsotopicInto {p : Shell | p.2 = 0 ∨ p.2 = 1} {p | p.2 = 0} {p | p.2 = 1} := by
  refine ⟨(isCharacteristicSubmanifold_iff_eq_univ ⟨isTopologicalManifold_thickAnnulus,
    inferInstance, nonempty_orientation_thickAnnulus, isIrreducible_thickAnnulus, isClosed_ends _,
    ends_subset_boundary_thickAnnulus, isTopologicalManifold_ends
    isTopologicalManifold_circle_prod_unitInterval, isPi1Injective_ends _⟩ fun _ => Or.inl
    (isIntervalBundlePiece_over isCompact_univ)).2 rfl, ?_, ?_, ?_, ?_⟩
  · have h := isEssentialAnnulus_circle (a := ⟨1 / 4, by norm_num⟩)
      (fun h => by norm_num [Subtype.ext_iff] at h) (fun h => by norm_num [Subtype.ext_iff] at h)
    refine (congrArg (IsEssentialAnnulus _) ?_).mp h
    ext p
    exact Subtype.ext_iff
  · rintro ⟨c, hc, hr, hends, -, hpar⟩
    refine hpar (exists_parallel_lowArch (c := fun p => c (p, 0)) (hc.continuous.comp (by fun_prop))
      (fun p q h => congrArg Prod.fst (hc.injective h)) (fun p => hr.subset ⟨p, rfl⟩) ?_)
    rintro ⟨z, t⟩ (rfl | rfl)
    exacts [(hends z).1.1, (hends z).2.1]
  · rintro ⟨-, h, -⟩
    have hi : interior {p : Shell | (p.1.2 : ℝ) = 1 / 4} = ∅ := by
      have e : {p : Shell | (p.1.2 : ℝ) = 1 / 4} =
          (univ ×ˢ ({⟨1 / 4, by norm_num⟩} : Set unitInterval)) ×ˢ (univ : Set unitInterval) := by
        ext p
        simp [Subtype.ext_iff]
      rw [e, interior_prod_eq, interior_prod_eq, interior_singleton]
      simp
    rw [hi, closure_empty] at h
    exact h.superset
      (show ((1, ⟨1 / 4, by norm_num⟩), 0) ∈ {p : Shell | (p.1.2 : ℝ) = 1 / 4} from rfl)
  · rintro ⟨f, hf, h0, hP, h1⟩
    let x : Shell := ((1, 0), 0)
    obtain ⟨e, -, he⟩ := exists_end_eq (f := fun t => f t x)
      (hf.comp (Continuous.prodMk_left x)) fun t => (hP t).subset ⟨x, Or.inl rfl, rfl⟩
    have h2 : (f 0 x).2 = 0 := by rw [h0]; rfl
    have h3 : (f 1 x).2 = 1 := h1 ⟨x, rfl, rfl⟩
    exact zero_ne_one ((h2.symm.trans (he 0)).trans ((he 1).symm.trans h3))

/-- Two parallel slabs of the thickened annulus. -/
def slabs : Set Shell := {p | (p.1.2 : ℝ) ∈ Icc (1 / 4) (1 / 3) ∪ Icc (2 / 5) (3 / 4)}

/-- Two parallel slabs are a fibred submanifold.  An isotopy moves both into one of them, and they
come from a larger slab by splitting it along an annulus, so they are not characteristic.  What lies
between them is a product region, but not if its sides are left out of `P`. -/
theorem not_isCharacteristicSubmanifold_slabs :
    IsFibredSubmanifold {p : Shell | p.2 = 0 ∨ p.2 = 1} slabs ∧
      ¬ IsIrredundant {p : Shell | p.2 = 0 ∨ p.2 = 1} slabs ∧
      ¬ IsFull {p : Shell | p.2 = 0 ∨ p.2 = 1} slabs ∧
      ¬ IsCharacteristicSubmanifold {p : Shell | p.2 = 0 ∨ p.2 = 1} slabs ∧
      IsProductRegion {p : Shell | p.2 = 0 ∨ p.2 = 1} slabs
        {p | (p.1.2 : ℝ) ∈ Icc (1 / 3) (2 / 5)} ∧
      ¬ IsProductRegion {p ∈ slabs | p.2 = 0 ∨ p.2 = 1} slabs
        {p | (p.1.2 : ℝ) ∈ Icc (1 / 3) (2 / 5)} := by
  refine ⟨isFibredSubmanifold_slabs, not_isIrredundant_slabs, not_isFull_slabs,
    fun h => not_isFull_slabs h.2.2.1.2, isProductRegion_gap, ?_⟩
  rintro ⟨g, -, -, hC, hg⟩
  have h1 := (hC (1, 0) ⟨1 / 2, by norm_num⟩).1 (hg (1, 0) _ (Or.inl rfl)).1
  norm_num [Subtype.ext_iff] at h1

/-- The collar of the boundary annulus `s = 0` of the thickened annulus. -/
def collar : Set Shell := {p | (p.1.2 : ℝ) ≤ 1 / 4}

/-- The collar is a fibred submanifold, with one essential annulus for frontier, and not
characteristic.  What lies beyond it meets it in one annulus only, so it is no product region. -/
theorem not_isCharacteristicSubmanifold_collar :
    IsFibredSubmanifold {p : Shell | p.2 = 0 ∨ p.2 = 1} collar ∧
      ¬ IsCharacteristicSubmanifold {p : Shell | p.2 = 0 ∨ p.2 = 1} collar ∧
      ¬ IsProductRegion {p : Shell | p.2 = 0 ∨ p.2 = 1} collar {p | 1 / 4 ≤ (p.1.2 : ℝ)} := by
  refine ⟨isFibredSubmanifold_collar, fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, -, -, -, hf⟩ := h.2.2.2 univ isCharacteristicSubmanifold_shell.1.2.1
    have h1 : (((1 : Circle), (1 : unitInterval)), (0 : unitInterval)) ∈ collar := by
      apply hf
      rw [image_univ, (f 1).surjective.range_eq]
      exact mem_univ _
    have h2 : ((1 : unitInterval) : ℝ) ≤ 1 / 4 := h1
    norm_num at h2
  · refine not_isPreconnected_of_isProductRegion h ?_
    have e : {p : Shell | 1 / 4 ≤ (p.1.2 : ℝ)} ∩ collar =
        range fun p : Circle × unitInterval => ((p.1, ⟨1 / 4, by norm_num⟩), p.2) := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(p.1.1, p.2), Prod.ext (Prod.ext rfl (Subtype.ext (le_antisymm h1 h2))) rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨le_refl (1 / 4 : ℝ), le_refl (1 / 4 : ℝ)⟩
    rw [e]
    exact isPreconnected_range (by fun_prop)

/-! ### Uniqueness -/

/-- **Uniqueness.**  In a connected manifold, an isotopy taking one characteristic submanifold into
another matches their components one-to-one. -/
theorem bijective_components {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {P C C₂ : Set M} (hC : IsCharacteristicSubmanifold P C)
    (hC₂ : IsCharacteristicSubmanifold P C₂) {f : unitInterval → M ≃ₜ M}
    (hf : Continuous fun p : unitInterval × M => f p.1 p.2) (h0 : f 0 = Homeomorph.refl M)
    (hP : ∀ t, f t '' P = P) (hfC : MapsTo (f 1) C C₂) :
    Function.Bijective ((f 1).continuous.restrict hfC).connectedComponentsMap := by
  have hM : IsTopologicalManifold 3 M := hC.1.1
  have := hM.t2Space
  choose e he using hM.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace 3) M :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hfin : Finite (ConnectedComponents ↥C) := by
    refine @Finite.of_injective _ _
      (SkeinStructure.Guts.finite_components_of_isFibred hC.2.1).to_subtype
      (fun a => ⟨connectedComponentIn C (Quotient.out a : ↥C),
        mem_image_of_mem _ (Subtype.coe_prop _)⟩)
      fun a b h => ?_
    have h1 := congrArg Subtype.val h
    simp only [connectedComponentIn_eq_image (Subtype.coe_prop _)] at h1
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    exact ConnectedComponents.coe_eq_coe.2 (Subtype.val_injective.image_injective h1)
  obtain ⟨g, g1, g2, g3, g4⟩ := hC.2.2.2 C₂ hC₂.2.1
  have hs := surjective_components hC hC₂ hf h0 hP hfC
  exact ⟨(Finite.injective_iff_surjective.2 ((surjective_components hC₂ hC g1 g2 g3
    (mapsTo_iff_image_subset.2 g4)).comp hs)).of_comp, hs⟩

/-! ### Euler characteristics -/

/-- In a handlebody, every component of the characteristic submanifold has Euler characteristic at
most zero, and one with negative Euler characteristic is an interval bundle. -/
theorem eulerCharacteristic_component_nonpos {M : Type} [TopologicalSpace M] {g : ℕ}
    (e : M ≃ₜ handlebody (g + 1)) {P C : Set M} (hC : IsCharacteristicSubmanifold P C) {x : M}
    (hx : x ∈ C) : eulerCharacteristic ↥(connectedComponentIn C x) ≤ 0 ∧
      (eulerCharacteristic ↥(connectedComponentIn C x) < 0 →
        IsIntervalBundlePiece P (connectedComponentIn C x)) :=
  eulerCharacteristic_component hC (exists_loop_of_handlebody e) hx

/-- The Euler characteristic of a handlebody is that of the guts plus that of the interval bundles
in the characteristic submanifold, and the negative Euler characteristic of the guts is `-χ`. -/
theorem eulerCharacteristic_eq_guts_add {M : Type} [TopologicalSpace M] {g : ℕ}
    (e : M ≃ₜ handlebody (g + 1)) {P C : Set M} (hC : IsCharacteristicSubmanifold P C) :
    eulerCharacteristic M = eulerCharacteristic ↥(guts hC) +
        eulerCharacteristic ↥{x ∈ C | IsIntervalBundlePiece P (connectedComponentIn C x)} ∧
      (negEulerCharacteristic ↥(guts hC) : ℤ) = -eulerCharacteristic ↥(guts hC) :=
  eulerCharacteristic_add_compl hC.1 hC.2.1 (exists_loop_of_handlebody e)

/-! ### The guts -/

/-- The manifold is the union of the characteristic submanifold and the guts, which meet in finitely
many disjoint essential annuli. -/
theorem union_guts {M : Type*} [TopologicalSpace M] {P C : Set M}
    (hC : IsCharacteristicSubmanifold P C) : IsClosed (guts hC) ∧ C ∪ guts hC = univ ∧
      ∃ 𝒜 : Finset (Set M), (∀ A ∈ 𝒜, IsEssentialAnnulus P A) ∧
        (𝒜 : Set (Set M)).PairwiseDisjoint id ∧ C ∩ guts hC = ⋃ A ∈ 𝒜, A := by
  obtain ⟨𝒜, h1, h2, h3⟩ := hC.2.1.2.2.2
  refine ⟨isClosed_closure, eq_univ_of_forall fun x => ?_, 𝒜, h1, h2, ?_⟩
  · by_cases hx : x ∈ C
    exacts [Or.inl hx, Or.inr (subset_closure hx)]
  · rw [← h3, frontier_eq_closure_inter_closure, hC.2.1.1.closure_eq]
    rfl

/-- The pieces of `C`, glued together across the product regions between them. -/
def glued {M : Type*} [TopologicalSpace M] (P C : Set M) : Set M :=
  C ∪ ⋃₀ {R | IsProductRegion P C R}

/-- **Gluing adjoining pieces.**  A product region between two pieces is a component of the guts.
When the pieces are glued together across these regions, what is left over still meets them in
essential annuli, and it has the negative Euler characteristic of the guts. -/
theorem guts_glued {M : Type} [TopologicalSpace M] {P C : Set M}
    (hC : IsCharacteristicSubmanifold P C) :
    (∀ R, IsProductRegion P C R → ∀ x ∈ R, connectedComponentIn (guts hC) x = R) ∧
      (∃ 𝒜 : Finset (Set M), (∀ A ∈ 𝒜, IsEssentialAnnulus P A) ∧
        (𝒜 : Set (Set M)).PairwiseDisjoint id ∧
          glued P C ∩ closure (glued P C)ᶜ = ⋃ A ∈ 𝒜, A) ∧
      negEulerCharacteristic ↥(closure (glued P C)ᶜ) = negEulerCharacteristic ↥(guts hC) :=
  ⟨fun _ hR _ hx => component_eq_of_isProductRegion hC.1 hC.2.1 hR hx,
    exists_annuli_union_products hC.1 hC.2.1, negEulerCharacteristic_union_products hC.1 hC.2.1⟩

/-- **The guts are least.**  They can be moved into what is left over by any fibred submanifold. -/
theorem isIsotopicInto_guts {M : Type*} [TopologicalSpace M] {P C B : Set M}
    (hC : IsCharacteristicSubmanifold P C) (hB : IsFibredSubmanifold P B) :
    IsIsotopicInto P (guts hC) (closure Bᶜ) :=
  have := hC.1.1.t2Space
  have := hC.1.2.1
  isIsotopicInto_compl (hC.2.2.2 B hB)

/-- In a handlebody, that has at least the negative Euler characteristic of the guts. -/
theorem negEulerCharacteristic_guts_le {M : Type} [TopologicalSpace M] {g : ℕ}
    (e : M ≃ₜ handlebody (g + 1)) {P C B : Set M} (hC : IsCharacteristicSubmanifold P C)
    (hB : IsFibredSubmanifold P B) :
    negEulerCharacteristic ↥(guts hC) ≤ negEulerCharacteristic ↥(closure Bᶜ) :=
  FurtherTheory.negEulerCharacteristic_guts_le hC (exists_loop_of_handlebody e) hB

/-- So their negative Euler characteristic does not depend on the characteristic submanifold. -/
theorem negEulerCharacteristic_guts_unique {M : Type} [TopologicalSpace M] {g : ℕ}
    (e : M ≃ₜ handlebody (g + 1)) {P C C₂ : Set M} (hC : IsCharacteristicSubmanifold P C)
    (hC₂ : IsCharacteristicSubmanifold P C₂) :
    negEulerCharacteristic ↥(guts hC) = negEulerCharacteristic ↥(guts hC₂) :=
  le_antisymm (negEulerCharacteristic_guts_le e hC hC₂.2.1)
    (negEulerCharacteristic_guts_le e hC₂ hC.2.1)

/-- The set `B` consists of **collars** of annuli of the parabolic locus: finitely many disjoint
products `A × [0, 1]`, with `A × {0}` for frontier, which meet `P` in their sides `∂A × [0, 1]`. -/
def IsParabolicCollars {M : Type*} [TopologicalSpace M] (P B : Set M) : Prop :=
  ∃ (k : ℕ) (g : (Fin k × (Circle × unitInterval)) × unitInterval → M), IsEmbedding g ∧
    range g = B ∧ (∀ q s, g (q, s) ∈ frontier B ↔ s = 0) ∧
    ∀ q s, g (q, s) ∈ P ↔ q.2.2 = 0 ∨ q.2.2 = 1

/-- **All is guts.**  Some knot exteriors cut along a surface have no essential annulus but those
parallel into the parabolic locus.  In the source the characteristic submanifold is then empty.
Here every fibred submanifold moves into collars `B` of that locus, which are characteristic, and
the guts are a copy of the whole pair. -/
theorem guts_parabolicCollars {M : Type} [TopologicalSpace M] {P B : Set M}
    (hP : IsIncompressiblePair P) (hB : IsFibredSubmanifold P B) (h : IsParabolicCollars P B)
    (habs : ∀ B', IsFibredSubmanifold P B' → IsIsotopicInto P B' B) :
    ∃ hC : IsCharacteristicSubmanifold P B, ∃ e : M ≃ₜ ↥(guts hC), ∀ x, (e x : M) ∈ P ↔ x ∈ P := by
  obtain ⟨k, g, hg, hr, hfr, hgP⟩ := h
  exact ⟨isCharacteristicSubmanifold_collars hP hB hg hr hfr hgP habs,
    exists_homeomorph_compl_collars hP hB hg hr hfr hgP⟩

/-- The two ends of the thickened annulus, and a disc on one of its sides. -/
def endsAndSideDisc : Set Shell :=
  {p | (p.2 = 0 ∨ p.2 = 1) ∨
    (p.1.2 = 0 ∧ (p.1.1 : ℂ).re ≤ 0 ∧ |(p.2 : ℝ) - 1 / 2| ≤ 1 / 4)}

/-- So it is with the thickened annulus, its two ends and a disc on one side: the collar of the
other side is characteristic, and the guts are a copy of the whole. -/
theorem guts_endsAndSideDisc : IsParabolicCollars endsAndSideDisc {p | 1 / 2 ≤ (p.1.2 : ℝ)} ∧
    ∃ hC : IsCharacteristicSubmanifold endsAndSideDisc {p | 1 / 2 ≤ (p.1.2 : ℝ)},
      ∃ e : Shell ≃ₜ ↥(guts hC), ∀ x, (e x : Shell) ∈ endsAndSideDisc ↔ x ∈ endsAndSideDisc := by
  have hC := isCharacteristicSubmanifold_shellDisc
  exact ⟨⟨1, exists_collar_shellDisc⟩,
    guts_parabolicCollars hC.1 hC.2.1 ⟨1, exists_collar_shellDisc⟩ hC.2.2.2⟩

/-- **Books of interval bundles.**  If interval bundles and solid tori, glued together along annuli,
make up the manifold, then the guts can be moved into the product regions between them, so there is
nothing else in them. -/
theorem isIsotopicInto_guts_book {M : Type} [TopologicalSpace M] {P C B : Set M}
    (hC : IsCharacteristicSubmanifold P C) (hB : IsFibredSubmanifold P B) (h : glued P B = univ) :
    IsIsotopicInto P (guts hC) (⋃₀ {R | IsProductRegion P B R}) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := isIsotopicInto_guts hC hB
  refine ⟨f, h1, h2, h3, h4.trans (sdiff_eq_empty.1 ?_)⟩
  rw [← closure_compl_union_products hC.1 hB, show B ∪ _ = univ from h, compl_univ, closure_empty]

/-- In a handlebody, their negative Euler characteristic is then zero. -/
theorem negEulerCharacteristic_guts_book {M : Type} [TopologicalSpace M] {g : ℕ}
    (e : M ≃ₜ handlebody (g + 1)) {P C B : Set M} (hC : IsCharacteristicSubmanifold P C)
    (hB : IsFibredSubmanifold P B) (h : glued P B = univ) :
    negEulerCharacteristic ↥(guts hC) = 0 :=
  FurtherTheory.negEulerCharacteristic_guts_book hC (exists_loop_of_handlebody e) hB h

/-- The two ends of the thickened one-holed torus, and an annulus around its side. -/
def endsAndBand : Set (OneHoledTorus × unitInterval) :=
  {p | (p.2 = 0 ∨ p.2 = 1) ∨
    ((p.1.1.1 : ℂ).re ≤ 0 ∧ (p.1.1.2 : ℂ).re ≤ 0 ∧ |(p.2 : ℝ) - 1 / 2| ≤ 1 / 4)}

/-- **A book with one page.**  If `P` has an annulus around the side of the thickened one-holed
torus as well, then this is neither an interval bundle nor Seifert fibred, but an interval bundle
and a solid torus glued together along an annulus.  So there is only a product region in the guts.
-/
theorem guts_endsAndBand : IsIncompressiblePair endsAndBand ∧
    ¬ IsFibredSubmanifold endsAndBand univ ∧
    ∃ B, IsFibredSubmanifold endsAndBand B ∧ glued endsAndBand B = univ ∧
      ∀ C, ∀ hC : IsCharacteristicSubmanifold endsAndBand C,
        IsIsotopicInto endsAndBand (guts hC) (⋃₀ {R | IsProductRegion endsAndBand B R}) ∧
          negEulerCharacteristic ↥(guts hC) = 0 := by
  obtain ⟨B, hB, h⟩ := exists_book_sideBand
  exact ⟨sideBand_pair, not_isFibredSubmanifold_sideBand, B, hB, h, fun _ hC =>
    ⟨isIsotopicInto_guts_book hC hB h,
      FurtherTheory.negEulerCharacteristic_guts_book hC exists_loop_torusBlock hB h⟩⟩

end Manifold3.CharacteristicSubmanifoldSanity
