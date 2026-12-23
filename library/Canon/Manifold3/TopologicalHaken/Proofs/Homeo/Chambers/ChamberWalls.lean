/-
The walls of a chamber in a tree of chambers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.WallEnds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Potential
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Complex.Circle

/-!
# The walls of a chamber

A chamber meets the band at a component of the surface on one side.  Behind it lies a neighbour
in the tree.  An element of the group of the chamber fixes the neighbour exactly when it fixes the
wall: over an annulus it is made of the core and the two reflections at the rims, over a torus it
is a loop of the torus.  Every neighbour is the translate of one behind a wall, and only walls at
one component and one side give translates of one neighbour.

## Main definitions

* `LowDimensionalTopology.Chambers.ChamberTree.wallNeighbour`: the neighbour behind a wall.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.annularWall_iff`: a wall over an annulus.
* `LowDimensionalTopology.Chambers.ChamberTree.torusWall_iff`: a wall over a torus.
* `LowDimensionalTopology.Chambers.ChamberTree.eq_of_smul_wallNeighbour`: different walls are kept apart.
* `LowDimensionalTopology.Chambers.ChamberTree.exists_smul_wallNeighbour`: walls reach every neighbour.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut Torus torusBaseClass torusCurve circlePath)
open NormalSurfaces.TorusUniqueness (cutSet)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

/-- A class of loops of the torus is that of its curve. -/
theorem mapOfEq_torusBaseClass_loop {Y : Type*} [TopologicalSpace Y] (F : C(Torus, Y)) {y : Y}
    (hy : F 1 = y) (p q : ℤ) (l : Path y y)
    (hl : ∀ t, l t = F (torusCurve p q (circlePath t))) :
    FundamentalGroup.mapOfEq F hy (torusBaseClass p q) = FundamentalGroup.fromPath (qmk l) := by
  subst hy
  rw [torusBaseClass, Canon.mapOfEq_comp F _ _ _
    (show F (torusCurve p q 1) = F 1 by simp [torusCurve]; rfl)]
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
  exact congrArg qmk (Path.ext (funext fun t => (hl t).symm))

/-- An arc that lies over the heights of a circle goes up one of its halves. -/
theorem exists_sign_exp (W : C(unitInterval, Circle)) (hW : ∀ t, Doubling.circleHeight (W t) = t) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ t : unitInterval, W t = Circle.exp (ε * (Real.pi * t)) := by
  let f : ℝ → ℝ := fun s => (W (projIcc 0 1 zero_le_one s) : ℂ).im
  have hre : ∀ t : unitInterval, (W t : ℂ).re = Real.cos (Real.pi * t) := fun t => by
    rw [← Doubling.cos_circleHeight, hW]
  have hsq : ∀ t : unitInterval, f t ^ 2 = Real.sin (Real.pi * t) ^ 2 := fun t => by
    have h := Complex.normSq_apply (W t : ℂ)
    rw [Circle.normSq_coe, hre] at h
    simp only [f, projIcc_val]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hpos : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → Real.sin (Real.pi * s) ≠ 0 := fun {s} hs =>
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
      (mul_lt_of_lt_one_right Real.pi_pos hs.2)).ne'
  obtain ⟨ε, hε, hin⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, f s = ε * Real.sin (Real.pi * s) := by
    rcases isPreconnected_Ioo.eq_or_eq_neg_of_sq_eq (f := f)
      (g := fun s => Real.sin (Real.pi * s)) (by fun_prop) (by fun_prop)
      (fun s hs => hsq ⟨s, hs.1.le, hs.2.le⟩) hpos with h | h
    · exact ⟨1, .inl rfl, fun s hs => by simpa using h hs⟩
    · exact ⟨-1, .inr rfl, fun s hs => by simpa using h hs⟩
  refine ⟨ε, hε, fun t => Circle.ext (Complex.ext ?_ ?_)⟩
  · rw [hre, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rcases hε with rfl | rfl <;> simp
  · have ht : (W t : ℂ).im = ε * Real.sin (Real.pi * t) := by
      by_cases hm : (t : ℝ) ∈ Ioo (0 : ℝ) 1
      · simpa [f, projIcc_val] using hin t hm
      have h0 : Real.sin (Real.pi * t) = 0 := by
        rcases t.2.1.eq_or_lt with h | h
        · simp [← h]
        · rcases t.2.2.eq_or_lt with h' | h'
          · simp [h']
          · exact absurd ⟨h, h'⟩ hm
      simpa [f, projIcc_val, h0] using hsq t
    rw [ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rcases hε with rfl | rfl <;> simp

namespace Chambers

/-- A sign is not zero. -/
theorem sign_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ ≠ 0 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- At a seam point of the surface the collar does not change a crossing. -/
theorem crossing_collar {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M}
    {a₀ : D.seam} {C : TwoSidedCut X}
    (hC : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam)
    {u : C.surface} (hu : (u : X) ∈ D.seam) {σ : ℝ} {s : D.seam}
    (hs : (s : X) = C.collar (u, σ)) (p : Path (a₀ : X) (C.collar (u, σ)))
    (q : Quotient (a₀ : X) (u : X)) (h : qmk p = q.trans (C.out u σ)) :
    D.crossing a₀ (a := s) ((qmk (p.cast rfl hs)).map (D.copy false)) =
      D.crossing a₀ (a := ⟨u, hu⟩) (q.map (D.copy false)) := by
  obtain rfl : s = ⟨C.collar (u, σ), (hC u σ).2 hu⟩ := Subtype.ext hs
  let d : Path (⟨u, hu⟩ : D.seam) ⟨C.collar (u, σ), (hC u σ).2 hu⟩ :=
    ⟨⟨fun t => ⟨(C.fibrePath u 0 σ).cast (C.collar_zero u).symm rfl t, (hC u _).2 hu⟩,
      by fun_prop⟩, Subtype.ext (Path.source _), Subtype.ext (Path.target _)⟩
  rw [← D.crossing_map_seam q d]
  show D.crossing a₀ (a := (⟨C.collar (u, σ), (hC u σ).2 hu⟩ : D.seam))
    ((qmk p).map (D.copy false)) = _
  rw [h, C.out_eq]
  rfl

variable {X M : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [TopologicalSpace M] [T2Space M]
  {D : Doubling X M} {a₀ : D.seam} {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W}
  (R : ChamberTree D a₀ T)

/-- The neighbour behind a wall: the region on the other side of the component at which a path
meets the band. -/
def ChamberTree.wallNeighbour {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : R.cut.surface)
    (p : Path (a₀ : X) (R.cut.collar (u, σ))) : W :=
  R.region (D.copyPiece a₀ (R.cut.side (neg_ne_zero.2 (sign_ne_zero hσ))
    (Piece.of u.2 ((qmk p).trans (R.cut.out u σ).symm)) : Piece (a₀ : X) R.cut.surfaceᶜ) :
      Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ))

namespace ChamberTree

/-- A component of the surface is path connected. -/
theorem isPathConnected_component {y : X} (hy : y ∈ R.cut.surface) :
    IsPathConnected (connectedComponentIn R.cut.surface y) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  rcases R.annulus_or_torus y hy with ⟨j, -, hr, -⟩ | ⟨-, ⟨τ⟩⟩
  · rw [← hr]
    exact isPathConnected_range j.continuous
  · exact isPathConnected_iff_pathConnectedSpace.2
      (τ.symm.surjective.pathConnectedSpace τ.symm.continuous)

/-- The preimage of a component is open in the preimage of the surface. -/
theorem isOpen_preimage_component (y : X) :
    IsOpen (Subtype.val ⁻¹' (D.fold ⁻¹' connectedComponentIn R.cut.surface y) :
      Set (D.doubledCut R.collar_mem_seam).surface) := by
  obtain ⟨-, hrest⟩ := R.isSurface.isClosed_component y
  convert ((hrest.preimage D.fold.continuous).preimage (continuous_subtype_val
    (p := (· ∈ (D.doubledCut R.collar_mem_seam).surface)))).isOpen_compl using 1
  ext z
  exact ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨z.2, h'⟩⟩

/-- A path in the chamber to the collar puts the chamber on the side of its wall. -/
theorem region_side_eq {x : X} (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x) {σ : ℝ}
    (hσ : σ ≠ 0) {u : R.cut.surface} (π : Path x (R.cut.collar (u, σ)))
    (hπ : ∀ t, π t ∈ piece R.cut x) :
    R.region ((D.doubledCut R.collar_mem_seam).side hσ (D.copyPiece a₀
      (Piece.of u.2 ((qmk (γ.trans π)).trans (R.cut.out u σ).symm)) :
        Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface)) =
      R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) := by
  rw [D.side_copyPiece a₀ R.collar_mem_seam, TwoSidedCut.side_of]
  refine congrArg (fun P => R.region (D.copyPiece a₀ P :
    Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ))) ?_
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_trans]
  exact Piece.of_trans _ _ _ π fun t =>
    cutSet_subset_compl R.cut (connectedComponentIn_subset _ _ (hπ t))

/-- The neighbour behind a wall lies on the other side. -/
theorem wallNeighbour_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u : R.cut.surface}
    (p : Path (a₀ : X) (R.cut.collar (u, σ))) :
    R.wallNeighbour hσ u p = R.region ((D.doubledCut R.collar_mem_seam).side
      (neg_ne_zero.2 (sign_ne_zero hσ)) (D.copyPiece a₀
        (Piece.of u.2 ((qmk p).trans (R.cut.out u σ).symm)) :
          Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface)) := by
  rw [wallNeighbour, D.side_copyPiece a₀ R.collar_mem_seam]

/-- An element moves a wall to one over the same point, with both of its sides. -/
theorem exists_smul_side (s : D.FlipGroup a₀) {y : M}
    (hy : y ∈ (D.doubledCut R.collar_mem_seam).surface) (q : Quotient (D.base a₀) y) :
    ∃ (y' : M) (hy' : y' ∈ (D.doubledCut R.collar_mem_seam).surface)
      (q' : Quotient (D.base a₀) y'), D.fold y' = D.fold y ∧ ∀ {a : ℝ} (ha : a ≠ 0),
        s • R.region ((D.doubledCut R.collar_mem_seam).side ha (Piece.of hy q)) =
          R.region ((D.doubledCut R.collar_mem_seam).side ha (Piece.of hy' q')) := by
  rcases exists_eq_inl s with ⟨-, g, rfl⟩ | ⟨g, rfl⟩
  · exact ⟨y, hy, g⁻¹.toPath.trans q, rfl, fun ha => by
      rw [← R.region_smul, ← TwoSidedCut.smul_side, Piece.smul_of]⟩
  · refine ⟨D.flip y, D.flip_mem_preimage hy, g⁻¹.toPath.trans (D.flipPath a₀ q),
      D.fold_flip y, fun ha => ?_⟩
    rw [mul_smul]
    refine (congrArg _ (R.region_flip _).symm).trans ?_
    rw [← D.side_flipPiece a₀ R.collar_mem_seam ha, ← R.region_smul, ← TwoSidedCut.smul_side]
    rfl

omit [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [T2Space M] in
/-- The torus over an annulus runs along the rim and up one of the copies. -/
theorem exists_torus_half (j : C(Circle × unitInterval, X)) (hj : Injective j)
    (hrims : ∀ q, j q ∈ D.seam ↔ q.2 = 0 ∨ q.2 = 1)
    {h : C(Torus, M)} (hh : IsEmbedding h) (hhr : range h = D.fold ⁻¹' range j)
    (hfold : ∀ z w, D.fold (h (z, w)) = j (z, Doubling.circleHeight w)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ t : unitInterval, h (1, Circle.exp (ε * (Real.pi * t))) = D.copy false (j (1, t))) ∧
      ∀ z, h (z, 1) = D.copy false (j (z, 0)) := by
  let eh := hh.toHomeomorph
  have hin : ∀ q, D.copy false (j q) ∈ range h := fun q => hhr.ge (by
    show D.fold _ ∈ range j
    rw [D.fold_copy]
    exact mem_range_self q)
  let c : C(Circle × unitInterval, Torus) :=
    ⟨fun q => eh.symm ⟨D.copy false (j q), hin q⟩, by fun_prop⟩
  have hc : ∀ q, h (c q) = D.copy false (j q) := fun q =>
    congrArg Subtype.val (eh.apply_symm_apply ⟨_, hin q⟩)
  have hcj : ∀ q, ((c q).1, Doubling.circleHeight (c q).2) = q := fun q => hj (by
    rw [← hfold, Prod.mk.eta, hc, D.fold_copy])
  obtain ⟨ε, hε, hW⟩ := exists_sign_exp ⟨fun t => (c (1, t)).2, by fun_prop⟩
    fun t => congrArg Prod.snd (hcj (1, t))
  have hup : ∀ t : unitInterval,
      h (1, Circle.exp (ε * (Real.pi * t))) = D.copy false (j (1, t)) := fun t => by
    rw [← hc, ← hW t]
    exact congrArg h (Prod.ext (congrArg Prod.fst (hcj (1, t))).symm rfl)
  refine ⟨ε, hε, hup, fun z => ?_⟩
  have hf : D.fold (h (z, 1)) = j (z, 0) := by
    rw [hfold, show Doubling.circleHeight (1 : Circle) = 0 from Subtype.ext (by
      simp [Doubling.circleHeight])]
  obtain ⟨b, y, hb⟩ := D.exists_copy (h (z, 1))
  rw [← hb, D.fold_copy] at hf
  subst hf
  rw [← hb]
  exact D.copy_seam ((hrims _).2 (.inl rfl)) _ _

omit [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [T2Space M] in
/-- **The loops of the torus over an annulus.**  The core is the longitude and the two reflections
at the rims make a meridian. -/
theorem exists_meridian (j : C(Circle × unitInterval, X)) (hj : Injective j)
    (hrims : ∀ q, j q ∈ D.seam ↔ q.2 = 0 ∨ q.2 = 1) (core : Path (j (1, 0)) (j (1, 0)))
    (hcore : ∀ t : unitInterval, core t = j (Circle.exp (2 * Real.pi * t), 0))
    (arc : Path (j (1, 0)) (j (1, 1))) (harc : ∀ t, arc t = j (1, t))
    {h : C(Torus, M)} (hh : IsEmbedding h) (hhr : range h = D.fold ⁻¹' range j)
    (hfold : ∀ z w, D.fold (h (z, w)) = j (z, Doubling.circleHeight w))
    (hu0 : j (1, 0) ∈ D.seam) (hu1 : j (1, 1) ∈ D.seam) (Γ : Path (a₀ : X) (j (1, 0))) :
    ∃ (hy : h 1 = D.copy false ((⟨j (1, 0), hu0⟩ : D.seam) : X)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      FundamentalGroup.map (D.copy false) (a₀ : X) (FundamentalGroup.fromPath
          ((qmk Γ).trans ((qmk core).trans (qmk Γ).symm))) =
        torusLoop h hy (Γ.map (D.copy false).continuous) 0 1 ∧
      SemidirectProduct.inl (D.crossing a₀ (a := (⟨j (1, 0), hu0⟩ : D.seam))
          ((qmk Γ).map (D.copy false))) * D.flipElem a₀ *
        (SemidirectProduct.inl (D.crossing a₀ (a := (⟨j (1, 1), hu1⟩ : D.seam))
          (((qmk Γ).trans (qmk arc)).map (D.copy false))) * D.flipElem a₀) =
        SemidirectProduct.inl (torusLoop h hy (Γ.map (D.copy false).continuous) ε 0) := by
  have hflip := D.flip_torus hh hrims hfold
  obtain ⟨ε, hε, hup, hrim0⟩ := exists_torus_half j hj hrims hh hhr hfold
  have hy : h 1 = D.copy false ((⟨j (1, 0), hu0⟩ : D.seam) : X) := hrim0 1
  let P : Path (D.base a₀) (D.copy false ((⟨j (1, 0), hu0⟩ : D.seam) : X)) :=
    Γ.map (D.copy false).continuous
  -- the core is the longitude
  have hlong : FundamentalGroup.map (D.copy false) (a₀ : X)
      (FundamentalGroup.fromPath ((qmk Γ).trans ((qmk core).trans (qmk Γ).symm))) =
        torusLoop h hy P 0 1 := by
    rw [torusLoop, mapOfEq_torusBaseClass_loop h hy 0 1 (core.map (D.copy false).continuous)
      fun t => by
        show D.copy false (core t) = _
        rw [hcore, ← hrim0]
        simp [torusCurve, circlePath]]
    refine congrArg FundamentalGroup.fromPath
      (a₁ := ((qmk Γ).trans ((qmk core).trans (qmk Γ).symm)).map (D.copy false))
      (a₂ := (qmk P).trans ((qmk (core.map (D.copy false).continuous)).trans (qmk P).symm)) ?_
    rw [map_trans_quotient, map_trans_quotient, map_symm_quotient]
    rfl
  -- the two reflections make the meridian
  let up : Path (D.copy false ((⟨j (1, 0), hu0⟩ : D.seam) : X))
      (D.copy false ((⟨j (1, 1), hu1⟩ : D.seam) : X)) := arc.map (D.copy false).continuous
  let down : Path (D.copy false ((⟨j (1, 0), hu0⟩ : D.seam) : X))
      (D.copy false ((⟨j (1, 1), hu1⟩ : D.seam) : X)) :=
    (up.map D.flip.continuous).cast (D.flip_seam _).symm (D.flip_seam _).symm
  have hmer : ∀ t, up.trans down.symm t = h (torusCurve ε 0 (circlePath t)) := fun t => by
    have hpt : torusCurve ε 0 (circlePath t) =
        ((1 : Circle), Circle.exp (ε * (2 * Real.pi * t))) := by
      refine Prod.ext (zpow_zero _) ?_
      show Circle.exp (2 * Real.pi * t) ^ ε = _
      rw [← Circle.exp_zsmul, zsmul_eq_mul]
    rw [hpt, Path.trans_apply]
    split_ifs with ht
    · show D.copy false (arc _) = _
      rw [harc, ← hup]
      congr 3
      show (ε : ℝ) * (Real.pi * (2 * (t : ℝ))) = _
      ring
    · show D.flip (D.copy false (arc _)) = _
      rw [harc, ← hup, hflip, ← Circle.exp_neg]
      congr 2
      show Circle.exp (-((ε : ℝ) * (Real.pi * (1 - (2 * (t : ℝ) - 1))))) = _
      rw [show -((ε : ℝ) * (Real.pi * (1 - (2 * (t : ℝ) - 1)))) =
        ε * (2 * Real.pi * t) - ε * (2 * Real.pi) by ring, Circle.exp_sub,
        Circle.exp_int_mul_two_pi, div_one]
  have hmul : SemidirectProduct.inl (D.crossing a₀ (qmk P)) * D.flipElem a₀ *
      (SemidirectProduct.inl (D.crossing a₀ (a := (⟨j (1, 1), hu1⟩ : D.seam))
        (((qmk Γ).trans (qmk arc)).map (D.copy false))) * D.flipElem a₀) =
        SemidirectProduct.inl (torusLoop h hy P ε 0) := by
    set c₁ := D.crossing a₀ (a := (⟨j (1, 1), hu1⟩ : D.seam))
      (((qmk Γ).trans (qmk arc)).map (D.copy false)) with hc₁
    rw [mul_assoc, ← mul_assoc (D.flipElem a₀), D.flipElem_mul_inl, mul_assoc _ (D.flipElem a₀),
      D.flipElem_mul_self, mul_one, ← map_mul, eq_inv_of_mul_eq_one_right
        (D.crossing_mul_flipHom a₀ (a := (⟨j (1, 1), hu1⟩ : D.seam)) _), ← hc₁, torusLoop,
      mapOfEq_torusBaseClass_loop h hy ε 0 (up.trans down.symm) hmer]
    refine congrArg _ (congrArg FundamentalGroup.fromPath
      (a₁ := c₁.toPath.symm.trans (D.crossing a₀ (qmk P)).toPath)
      (a₂ := (qmk P).trans ((qmk (up.trans down.symm)).trans (qmk P).symm)) ?_)
    rw [hc₁, show ((qmk Γ).trans (qmk arc)).map (D.copy false) = (qmk P).trans (qmk up) from
      map_trans_quotient _ _ _]
    show ((D.flipTo a₀ ((qmk P).trans (qmk up))).trans ((qmk P).trans (qmk up)).symm).symm.trans
      ((D.flipTo a₀ (qmk P)).trans (qmk P).symm) = _
    rw [show D.flipTo a₀ (a := (⟨j (1, 1), hu1⟩ : D.seam)) ((qmk P).trans (qmk up)) =
        (D.flipTo a₀ (qmk P)).trans (qmk down) by
      rw [Doubling.flipTo, Doubling.flipTo, map_trans_quotient,
        trans_cast (D.flip_seam a₀).symm (D.flip_seam _).symm (D.flip_seam _).symm]
      congr 1]
    generalize D.flipTo a₀ (qmk P) = F
    simp only [Canon.quotient_trans_symm, Canon.quotient_symm_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc F.symm F, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  exact ⟨hy, ε, hε, hlong, hmul⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [ConnectedSpace M] {C₀ : TwoSidedCut M}
  (hC₀ : D.IsFlipCut a₀ C₀) {x : X} (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x)
include hC₀

/-- **The wall of a path to the band**: the neighbour is adjacent, and of the group of the
chamber what fixes it is what fixes the wall. -/
theorem wallNeighbour_spec {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u : R.cut.surface}
    (π : Path x (R.cut.collar (u, σ))) (hπ : ∀ t, π t ∈ piece R.cut x) :
    T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)))
      (R.wallNeighbour hσ u (γ.trans π)) ∧
    ∀ s : D.FlipGroup a₀, s • R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))) →
      (s • R.wallNeighbour hσ u (γ.trans π) = R.wallNeighbour hσ u (γ.trans π) ↔
        s ∈ wallStabiliser R.region (D.copyPiece a₀
          (Piece.of u.2 ((qmk (γ.trans π)).trans (R.cut.out u σ).symm)) :
            Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rw [R.wallNeighbour_eq hσ, ← R.region_side_eq hx γ (sign_ne_zero hσ) π hπ]
  generalize (D.copyPiece a₀ (Piece.of u.2 ((qmk (γ.trans π)).trans (R.cut.out u σ).symm)) :
    Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface) = e
  have hadj := (R.adj_iff _ _).1
    ((D.doubledCut R.collar_mem_seam).adj_ends hC₀.smallLoops e)
  simp only [wallStabiliser, Subgroup.mem_inf, mem_stabilizer_iff, TwoSidedCut.minus,
    TwoSidedCut.plus] at hadj ⊢
  rcases hσ with rfl | rfl
  · exact ⟨hadj.symm, fun s hs => ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩⟩
  · simp only [neg_neg]
    exact ⟨hadj, fun s hs => ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩⟩

/-- **What fixes a wall over an annulus** is made of the core and the two reflections. -/
theorem mem_wallStabiliser_annulus_iff (j : C(Circle × unitInterval, X)) (hj : Injective j)
    (hrange : range j = connectedComponentIn R.cut.surface (j (1, 0)))
    (hmem : ∀ q, j q ∈ R.cut.surface) (hrims : ∀ q, j q ∈ D.seam ↔ q.2 = 0 ∨ q.2 = 1)
    (core : Path (j (1, 0)) (j (1, 0)))
    (hcore : ∀ t : unitInterval, core t = j (Circle.exp (2 * Real.pi * t), 0))
    (arc : Path (j (1, 0)) (j (1, 1))) (harc : ∀ t, arc t = j (1, t))
    (hu0 : j (1, 0) ∈ D.seam) (hu1 : j (1, 1) ∈ D.seam) (Γ : Path (a₀ : X) (j (1, 0)))
    (s : D.FlipGroup a₀) :
    s ∈ wallStabiliser R.region (D.copyPiece a₀ (Piece.of (hmem (1, 0)) (qmk Γ)) :
        Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface) ↔
      s ∈ Subgroup.closure
        {SemidirectProduct.inl (FundamentalGroup.map (D.copy false) (a₀ : X)
          (FundamentalGroup.fromPath ((qmk Γ).trans ((qmk core).trans (qmk Γ).symm)))),
        SemidirectProduct.inl (D.crossing a₀ (a := (⟨j (1, 0), hu0⟩ : D.seam))
          ((qmk Γ).map (D.copy false))) * D.flipElem a₀,
        SemidirectProduct.inl (D.crossing a₀ (a := (⟨j (1, 1), hu1⟩ : D.seam))
          (((qmk Γ).trans (qmk arc)).map (D.copy false))) * D.flipElem a₀} := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨h, hh, hhr, hfold⟩ := D.exists_torus_preimage j hj hrims
  let κ : Torus → (D.doubledCut R.collar_mem_seam).surface := fun z =>
    ⟨h z, by
      obtain ⟨q, hq⟩ := hhr.le (mem_range_self z)
      show D.fold (h z) ∈ R.cut.surface
      exact hq ▸ hmem q⟩
  have hκ : IsOpenEmbedding κ := by
    refine ⟨hh.codRestrict _ fun z => (κ z).2, ?_⟩
    convert R.isOpen_preimage_component (j (1, 0)) using 1
    ext z
    exact ⟨fun ⟨w, hw⟩ => hrange ▸ hhr.le ⟨w, congrArg Subtype.val hw⟩,
      fun hz => (hhr.ge (hrange ▸ hz :)).imp fun w hw => Subtype.ext hw⟩
  have hκc : IsClosed (range κ) := (isCompact_range hκ.continuous).isClosed
  obtain ⟨hy, ε, hε, hlong, hmul⟩ := exists_meridian (a₀ := a₀) j hj hrims core hcore arc harc hh
    hhr hfold hu0 hu1 Γ
  let P : Path (D.base a₀) (D.copy false ((⟨j (1, 0), hu0⟩ : D.seam) : X)) :=
    Γ.map (D.copy false).continuous
  have hsurf : D.copy false ((⟨j (1, 0), hu0⟩ : D.seam) : X) ∈
      (D.doubledCut R.collar_mem_seam).surface := hy ▸ (κ 1).2
  obtain ⟨hK, heven⟩ := exists_even_wallStabiliser (hy := hy) R.region_smul R.bijective.1
    hC₀.smallLoops hκ hκc (fun _ => rfl) hsurf P
  show s ∈ wallStabiliser R.region (Piece.of hsurf (qmk P)) ↔ _
  set r₀ : D.FlipGroup a₀ :=
    SemidirectProduct.inl (D.crossing a₀ (qmk P)) * D.flipElem a₀ with hr₀
  have hr₀K : r₀ ∈ wallStabiliser R.region (Piece.of hsurf (qmk P)) :=
    (inl_mul_flipElem_mem_wallStabiliser_iff R.region_smul R.region_flip R.bijective.1
      hC₀.smallLoops _ _).2 (D.flipPiece_seam a₀ hsurf (qmk P))
  have hr₀sq : r₀ * r₀ = 1 := D.inl_crossing_flipElem_sq a₀ (qmk P)
  rw [show ((qmk Γ).map (D.copy false)) = qmk P from rfl, ← hr₀, hlong]
  set r₁ := SemidirectProduct.inl (D.crossing a₀ (a := (⟨j (1, 1), hu1⟩ : D.seam))
      (((qmk Γ).trans (qmk arc)).map (D.copy false))) * D.flipElem a₀
  set H := Subgroup.closure
    {(SemidirectProduct.inl (torusLoop h hy P 0 1) : D.FlipGroup a₀), r₀, r₁}
  have hlH : (SemidirectProduct.inl (torusLoop h hy P 0 1) : D.FlipGroup a₀) ∈ H :=
    Subgroup.subset_closure (.inl rfl)
  have hr₀H : r₀ ∈ H := Subgroup.subset_closure (.inr (.inl rfl))
  have hmH : (SemidirectProduct.inl (torusLoop h hy P 1 0) : D.FlipGroup a₀) ∈ H := by
    have h1 : (SemidirectProduct.inl (torusLoop h hy P ε 0) : D.FlipGroup a₀) ∈ H :=
      hmul ▸ mul_mem hr₀H (Subgroup.subset_closure (.inr (.inr rfl)))
    rcases hε with rfl | rfl
    · exact h1
    · rwa [show torusLoop h hy P (-1) 0 = (torusLoop h hy P 1 0)⁻¹ by
        rw [← zpow_neg_one, torusLoop_zpow]; norm_num, map_inv, inv_mem_iff] at h1
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hev : ∀ z ∈ wallStabiliser R.region (Piece.of hsurf (qmk P)),
        SemidirectProduct.rightHom z = 1 → z ∈ H := fun z hz h1 => by
      obtain ⟨k, n, rfl⟩ := heven z hz h1
      exact mul_mem (zpow_mem hlH k) (zpow_mem hmH n)
    rcases exists_eq_inl s with ⟨h1, -⟩ | ⟨g, rfl⟩
    · exact hev s hs h1
    · have h1 := hev _ (mul_mem hs hr₀K) (by
        rw [hr₀]
        simp only [map_mul, SemidirectProduct.rightHom_inl, one_mul, ← map_mul _ (D.flipElem a₀),
          D.flipElem_mul_self, map_one])
      simpa [mul_assoc, hr₀sq] using mul_mem h1 hr₀H
  · refine (Subgroup.closure_le _).2 ?_ hs
    rintro z (rfl | rfl | rfl)
    · exact hK 0 1
    · exact hr₀K
    · have h1 : r₁ = r₀ * SemidirectProduct.inl (torusLoop h hy P ε 0) := by
        rw [← hmul, ← mul_assoc]
        exact (mul_eq_right.2 hr₀sq).symm
      exact h1 ▸ mul_mem hr₀K (hK ε 0)

/-- **A wall over an annulus.**  Of the group of the chamber the core and the reflections at the
two rims make what fixes the neighbour. -/
theorem annularWall_iff (j : C(Circle × unitInterval, X)) (hj : Injective j)
    (hrange : range j = connectedComponentIn R.cut.surface (j (1, 0)))
    (hmem : ∀ q, j q ∈ R.cut.surface) (hrims : ∀ q, j q ∈ D.seam ↔ q.2 = 0 ∨ q.2 = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (π : Path x (R.cut.collar (⟨j (1, 0), hmem _⟩, σ))) (hπ : ∀ t, π t ∈ piece R.cut x)
    (l : Path (R.cut.collar (⟨j (1, 0), hmem _⟩, σ)) (R.cut.collar (⟨j (1, 0), hmem _⟩, σ)))
    (hl : ∀ t : unitInterval,
      l t = R.cut.collar (⟨j (Circle.exp (2 * Real.pi * t), 0), hmem _⟩, σ))
    (v : Path (R.cut.collar (⟨j (1, 0), hmem _⟩, σ)) (R.cut.collar (⟨j (1, 1), hmem _⟩, σ)))
    (hv : ∀ t, v t = R.cut.collar (⟨j (1, t), hmem _⟩, σ))
    {s₀ s₁ : D.seam} (hs₀ : (s₀ : X) = R.cut.collar (⟨j (1, 0), hmem _⟩, σ))
    (hs₁ : (s₁ : X) = R.cut.collar (⟨j (1, 1), hmem _⟩, σ)) :
    T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)))
      (R.wallNeighbour hσ _ (γ.trans π)) ∧
    ∀ s : D.FlipGroup a₀, s • R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))) →
      (s • R.wallNeighbour hσ _ (γ.trans π) = R.wallNeighbour hσ _ (γ.trans π) ↔
      s ∈ Subgroup.closure
        {SemidirectProduct.inl (FundamentalGroup.map (D.copy false) (a₀ : X)
          (FundamentalGroup.fromPath (qmk (((γ.trans π).trans l).trans (γ.trans π).symm)))),
        SemidirectProduct.inl (D.crossing a₀ (a := s₀)
          ((qmk ((γ.trans π).cast rfl hs₀)).map (D.copy false))) * D.flipElem a₀,
        SemidirectProduct.inl (D.crossing a₀ (a := s₁)
          ((qmk (((γ.trans π).trans v).cast rfl hs₁)).map (D.copy false))) * D.flipElem a₀}) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hadj, hiff⟩ := R.wallNeighbour_spec hC₀ hx γ hσ π hπ
  refine ⟨hadj, fun s hs => (hiff s hs).trans ?_⟩
  let u₀ : R.cut.surface := ⟨j (1, 0), hmem _⟩
  let u₁ : R.cut.surface := ⟨j (1, 1), hmem _⟩
  have hu0 : (u₀ : X) ∈ D.seam := (hrims _).2 (.inl rfl)
  have hu1 : (u₁ : X) ∈ D.seam := (hrims _).2 (.inr rfl)
  obtain ⟨q₀, hq₀⟩ : ∃ q : Quotient (a₀ : X) (j (1, 0)),
      q = (qmk (γ.trans π)).trans (R.cut.out ⟨j (1, 0), hmem _⟩ σ).symm := ⟨_, rfl⟩
  rw [← hq₀]
  have hp₀ : qmk (γ.trans π) = q₀.trans (R.cut.out u₀ σ) := by
    rw [hq₀, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  -- the core and the arc pushed to the surface
  let core : Path (j (1, 0)) (j (1, 0)) :=
    ⟨⟨fun t => j (Circle.exp (2 * Real.pi * t), 0), by fun_prop⟩, by simp, by simp⟩
  let coreS : Path u₀ u₀ := ⟨⟨fun t => ⟨core t, hmem _⟩, by fun_prop⟩,
    Subtype.ext core.source, Subtype.ext core.target⟩
  let arc : Path (j (1, 0)) (j (1, 1)) :=
    ⟨⟨fun t => j (1, t), by fun_prop⟩, rfl, rfl⟩
  let arcS : Path u₀ u₁ := ⟨⟨fun t => ⟨arc t, hmem _⟩, by fun_prop⟩, rfl, rfl⟩
  have hcore : (R.cut.out u₀ σ).trans (qmk l) = (qmk core).trans (R.cut.out u₀ σ) := by
    have h := R.cut.out_trans_collar (coreS.prod (Path.refl σ))
    rwa [show (coreS.prod (Path.refl σ)).map R.cut.isOpenEmbedding.continuous = l from
      Path.ext (funext fun t => (hl t).symm)] at h
  have harc : (R.cut.out u₀ σ).trans (qmk v) = (qmk arc).trans (R.cut.out u₁ σ) := by
    have h := R.cut.out_trans_collar (arcS.prod (Path.refl σ))
    rwa [show (arcS.prod (Path.refl σ)).map R.cut.isOpenEmbedding.continuous = v from
      Path.ext (funext fun t => (hv t).symm)] at h
  rw [crossing_collar R.collar_mem_seam hu0 hs₀ _ q₀ hp₀,
    crossing_collar R.collar_mem_seam hu1 hs₁ _ (q₀.trans (qmk arc)) (by
      rw [Path.Homotopic.Quotient.mk_trans, hp₀, Path.Homotopic.Quotient.trans_assoc, harc,
        Path.Homotopic.Quotient.trans_assoc]),
    show qmk (((γ.trans π).trans l).trans (γ.trans π).symm) =
        q₀.trans ((qmk core).trans q₀.symm) by
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, hp₀, Canon.quotient_trans_symm]
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (R.cut.out u₀ σ), hcore,
        Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (R.cut.out u₀ σ),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]]
  obtain ⟨Γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q₀
  exact R.mem_wallStabiliser_annulus_iff hC₀ j hj hrange hmem hrims core (fun _ => rfl) arc
    (fun _ => rfl) hu0 hu1 Γ s

/-- **A wall over a torus.**  Of the group of the chamber the loops of the torus make what fixes
the neighbour. -/
theorem torusWall_iff (h : C(Circle × Circle, X)) (hh : IsEmbedding h)
    (hmem : ∀ q, h q ∈ R.cut.surface) (hoff : ∀ q, h q ∉ D.seam)
    (hrange : range h = connectedComponentIn R.cut.surface (h (1, 1)))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (π : Path x (R.cut.collar (⟨h (1, 1), hmem _⟩, σ))) (hπ : ∀ t, π t ∈ piece R.cut x) :
    T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)))
      (R.wallNeighbour hσ _ (γ.trans π)) ∧
    ∀ s : D.FlipGroup a₀, s • R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))) →
      (s • R.wallNeighbour hσ _ (γ.trans π) = R.wallNeighbour hσ _ (γ.trans π) ↔
      ∃ (l : Path (h (1, 1)) (h (1, 1))), (∀ t, l t ∈ range h) ∧
        s = SemidirectProduct.inl (FundamentalGroup.map (D.copy false) (a₀ : X)
          (FundamentalGroup.fromPath ((((qmk (γ.trans π)).trans (R.cut.out _ σ).symm).trans
            (qmk l)).trans ((qmk (γ.trans π)).trans (R.cut.out _ σ).symm).symm)))) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hadj, hiff⟩ := R.wallNeighbour_spec hC₀ hx γ hσ π hπ
  refine ⟨hadj, fun s hs => (hiff s hs).trans ?_⟩
  clear hiff
  generalize (qmk (γ.trans π)).trans (R.cut.out ⟨h (1, 1), hmem _⟩ σ).symm = q
  obtain ⟨Γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let h' : C(Torus, M) := (D.copy false).comp h
  have hh' : IsEmbedding h' :=
    (LeftInverse.isEmbedding (D.fold_copy false) D.fold.continuous
      (D.copy false).continuous).comp hh
  let κ : Torus → (D.doubledCut R.collar_mem_seam).surface := fun z =>
    ⟨h' z, D.mapsTo_copy _ (hmem z)⟩
  have hκ : IsOpenEmbedding κ := by
    refine ⟨hh'.codRestrict _ fun z => (κ z).2, ?_⟩
    convert (R.isOpen_preimage_component (h (1, 1))).inter
      (((D.isClosed_range_copy true).preimage (continuous_subtype_val
        (p := (· ∈ (D.doubledCut R.collar_mem_seam).surface)))).isOpen_compl) using 1
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(?_ : D.fold (D.copy false (h w)) ∈ connectedComponentIn _ _), fun ⟨y, hy⟩ =>
        Bool.false_ne_true (D.eq_of_copy_eq (b := false) (x := h w) hy.symm (hoff w))⟩
      rw [D.fold_copy, ← hrange]
      exact mem_range_self w
    · rintro ⟨hza, hzb⟩
      obtain ⟨b, y, hz⟩ := D.exists_copy (z : M)
      cases b
      · obtain ⟨w, rfl⟩ : y ∈ range h := by
          rw [hrange, ← D.fold_copy false y, hz]
          exact hza
        exact ⟨w, Subtype.ext hz⟩
      · exact absurd ⟨y, hz⟩ hzb
  have hy : h' 1 = D.copy false (h (1, 1)) := rfl
  have hκc : IsClosed (range κ) := (isCompact_range hκ.continuous).isClosed
  let P : Path (D.base a₀) (D.copy false (h (1, 1))) := Γ.map (D.copy false).continuous
  have hconj : ∀ (l : Path (h (1, 1)) (h (1, 1))),
      FundamentalGroup.map (D.copy false) (a₀ : X)
        (FundamentalGroup.fromPath (((qmk Γ).trans (qmk l)).trans (qmk Γ).symm)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath P).symm
        (FundamentalGroup.fromPath (qmk (l.map (D.copy false).continuous))) := fun l => by
    refine congrArg FundamentalGroup.fromPath
      (a₁ := (((qmk Γ).trans (qmk l)).trans (qmk Γ).symm).map (D.copy false))
      (a₂ := (qmk P).trans ((qmk (l.map (D.copy false).continuous)).trans (qmk P).symm)) ?_
    rw [map_trans_quotient, map_trans_quotient, map_symm_quotient,
      Path.Homotopic.Quotient.trans_assoc]
    rfl
  show s ∈ wallStabiliser R.region (Piece.of (D.mapsTo_copy _ (hmem (1, 1))) (qmk P)) ↔ _
  constructor
  · intro hsK
    rcases exists_eq_inl s with ⟨-, g, rfl⟩ | ⟨g, rfl⟩
    · obtain ⟨p, q, rfl⟩ := (smul_torus_piece_iff (hy := hy) hκ hκc (fun _ => rfl) _ g).1
        ((inl_mem_wallStabiliser_iff R.region_smul R.bijective.1 hC₀.smallLoops g _).1 hsK)
      let l : Path (h (1, 1)) (h (1, 1)) :=
        ⟨⟨fun t => h (torusCurve p q (circlePath t)), by fun_prop⟩,
          by simp [torusCurve], by simp [torusCurve]⟩
      refine ⟨l, fun t => mem_range_self _, congrArg _ ?_⟩
      rw [hconj, torusLoop,
        mapOfEq_torusBaseClass_loop h' hy p q (l.map (D.copy false).continuous) fun t => rfl]
    · exfalso
      have e := (inl_mul_flipElem_mem_wallStabiliser_iff R.region_smul R.region_flip
        R.bijective.1 hC₀.smallLoops g _).1 hsK
      rw [D.flipPiece_of, Piece.smul_of, Piece.of_eq_of_iff] at e
      obtain ⟨η, hη, -⟩ := e
      let η' : Path (⟨D.flip (D.copy false (h (1, 1))),
          D.flip_mem_preimage (D.mapsTo_copy _ (hmem (1, 1)))⟩ :
            (D.doubledCut R.collar_mem_seam).surface) (κ (1, 1)) :=
        ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
          Subtype.ext η.target⟩
      obtain ⟨z, hz⟩ := (isPreconnected_range η'.continuous).subset_isClopen
        ⟨hκc, hκ.isOpen_range⟩ ⟨κ (1, 1), ⟨1, η'.target⟩, mem_range_self _⟩ (mem_range_self 0)
      have e := congrArg Subtype.val (hz.trans η'.source)
      exact Bool.false_ne_true
        (D.eq_of_copy_eq (b := false) (x := h z) (e.trans (D.flip_copy _ _)) (hoff z))
  · rintro ⟨l, hl, rfl⟩
    refine (inl_mem_wallStabiliser_iff R.region_smul R.bijective.1 hC₀.smallLoops _ _).2 ?_
    rw [hconj, Piece.smul_mk_eq_iff]
    refine ⟨FundamentalGroup.fromPath (qmk
      (⟨⟨fun t => ⟨D.copy false (l t), D.mapsTo_copy _ ?_⟩, by fun_prop⟩,
        Subtype.ext (congrArg (D.copy false) l.source),
        Subtype.ext (congrArg (D.copy false) l.target)⟩ :
          Path (⟨_, D.mapsTo_copy _ (hmem (1, 1))⟩ :
            (D.doubledCut R.collar_mem_seam).surface) _)), rfl⟩
    obtain ⟨w, hw⟩ := hl t
    exact hw ▸ hmem w

/-- **Walls that give one neighbour up to the group of the chamber** lie at one component and on
one side. -/
theorem eq_of_smul_wallNeighbour {σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    {u u' : R.cut.surface} (π : Path x (R.cut.collar (u, σ))) (hπ : ∀ t, π t ∈ piece R.cut x)
    (π' : Path x (R.cut.collar (u', σ'))) (hπ' : ∀ t, π' t ∈ piece R.cut x)
    (s : D.FlipGroup a₀) (hs : s • R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))))
    (heq : s • R.wallNeighbour hσ u (γ.trans π) = R.wallNeighbour hσ' u' (γ.trans π')) :
    σ = σ' ∧ (u' : X) ∈ connectedComponentIn R.cut.surface u := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  conv_lhs at hs => rw [← R.region_side_eq hx γ (sign_ne_zero hσ) π hπ]
  rw [← R.region_side_eq hx γ (sign_ne_zero hσ') π' hπ'] at hs
  rw [R.wallNeighbour_eq hσ, R.wallNeighbour_eq hσ'] at heq
  rw [D.copyPiece_of] at hs heq
  obtain ⟨y, hy, q, hyu, hside⟩ := R.exists_smul_side s
    (show D.copy false (u : X) ∈ (D.doubledCut R.collar_mem_seam).surface from
      D.mapsTo_copy _ u.2)
    (((qmk (γ.trans π)).trans (R.cut.out u σ).symm).map (D.copy false))
  have h1 := R.bijective.1 ((hside (sign_ne_zero hσ)).symm.trans hs)
  have h2 := R.bijective.1
    ((hside (neg_ne_zero.2 (sign_ne_zero hσ))).symm.trans heq)
  have key : ∀ e' : Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface,
      (D.doubledCut R.collar_mem_seam).side (sign_ne_zero hσ) (Piece.of hy q) =
        (D.doubledCut R.collar_mem_seam).side (sign_ne_zero hσ') e' →
      (D.doubledCut R.collar_mem_seam).side (neg_ne_zero.2 (sign_ne_zero hσ)) (Piece.of hy q) =
        (D.doubledCut R.collar_mem_seam).side (neg_ne_zero.2 (sign_ne_zero hσ')) e' →
      σ = σ' ∧ Piece.of hy q = e' := fun e' h1 h2 => by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> simp only [neg_neg] at h1 h2
    · exact ⟨rfl, (D.doubledCut R.collar_mem_seam).ends_injective hC₀.smallLoops h2 h1⟩
    · exact absurd ⟨h2, h1⟩ ((D.doubledCut R.collar_mem_seam).minus_ne_plus hC₀.smallLoops _ e')
    · exact absurd ⟨h1, h2⟩ ((D.doubledCut R.collar_mem_seam).minus_ne_plus hC₀.smallLoops _ e')
    · exact ⟨rfl, (D.doubledCut R.collar_mem_seam).ends_injective hC₀.smallLoops h1 h2⟩
  obtain ⟨hσσ, he⟩ := key _ h1 h2
  refine ⟨hσσ, ?_⟩
  obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 he
  rw [D.fold_copy] at hyu
  exact (isPreconnected_range (D.fold.continuous.comp η.continuous)).subset_connectedComponentIn
    ⟨0, (congrArg D.fold η.source).trans hyu⟩ (range_subset_iff.2 hη)
    ⟨1, (congrArg D.fold η.target).trans (D.fold_copy _ _)⟩

variable [T2Space X] [PathConnectedSpace X] in
/-- **Every neighbour lies behind a wall**, up to the group of the chamber, and any path to the
same component and side will do. -/
theorem exists_smul_wallNeighbour {w : W}
    (hw : T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ))) w) :
    ∃ (u : R.cut.surface) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (π : Path x (R.cut.collar (u, σ))) (_ : ∀ t, π t ∈ piece R.cut x),
      ∀ (u' : R.cut.surface) (π' : Path x (R.cut.collar (u', σ))),
        (∀ t, π' t ∈ piece R.cut x) → (u' : X) ∈ connectedComponentIn R.cut.surface u →
        ∃ s : D.FlipGroup a₀, s • R.region (D.copyPiece a₀
          (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
            Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
          (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))) ∧
          s • R.wallNeighbour hσ u' (γ.trans π') = w := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  set P₀ : Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ) :=
    D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))
  obtain ⟨Q, rfl⟩ := R.bijective.2 w
  obtain ⟨σ, hσ, e, he₀, heQ⟩ : ∃ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (e : Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface),
      (D.doubledCut R.collar_mem_seam).side (sign_ne_zero hσ) e = P₀ ∧
        (D.doubledCut R.collar_mem_seam).side (neg_ne_zero.2 (sign_ne_zero hσ)) e = Q := by
    rcases ((D.doubledCut R.collar_mem_seam).graph_adj_iff hC₀.smallLoops).1
      ((R.adj_iff _ _).2 hw) with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact ⟨-1, .inr rfl, e, h1, by simpa only [neg_neg] using h2⟩
    · exact ⟨1, .inl rfl, e, h2, h1⟩
  obtain ⟨g, E, hE⟩ := D.exists_copyPiece a₀ e
  obtain ⟨y, hy, q, rfl⟩ := E.exists_of
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : D.FlipGroup a₀, ∀ {a : ℝ} (ha : a ≠ 0),
      R.region ((D.doubledCut R.collar_mem_seam).side ha e) =
        s₁ • R.region ((D.doubledCut R.collar_mem_seam).side ha (D.copyPiece a₀ (Piece.of hy q) :
          Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface)) := by
    rcases hE with rfl | rfl
    · exact ⟨SemidirectProduct.inl g, fun ha => by rw [← R.region_smul, ← TwoSidedCut.smul_side]⟩
    · refine ⟨SemidirectProduct.inl g * D.flipElem a₀, fun ha => ?_⟩
      rw [mul_smul]
      refine (((congrArg _ (R.region_flip _).symm).trans ?_).symm)
      rw [← D.side_flipPiece a₀ R.collar_mem_seam ha, ← R.region_smul, ← TwoSidedCut.smul_side]
  -- the component reaches the piece
  obtain ⟨y', hy', q', hyy, hside⟩ := R.exists_smul_side s₁
    (show D.copy false y ∈ (D.doubledCut R.collar_mem_seam).surface from D.mapsTo_copy _ hy)
    (q.map (D.copy false))
  have h0 := R.bijective.1 (((hside (sign_ne_zero hσ)).symm.trans
    (hs₁ (sign_ne_zero hσ)).symm).trans (congrArg R.region he₀))
  rw [D.fold_copy] at hyy
  obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 (h0.symm.trans
    ((D.doubledCut R.collar_mem_seam).side_of (sign_ne_zero hσ) hy' q'))
  have hend : D.fold ((D.doubledCut R.collar_mem_seam).collar (⟨y', hy'⟩, σ)) =
      R.cut.collar (⟨y, hy⟩, σ) := by
    show D.fold (D.toCopy y' (R.cut.collar (⟨D.fold y', _⟩, σ))) = _
    rw [D.fold_toCopy]
    congr 3
  have hcut : R.cut.collar (⟨y, hy⟩, σ) ∈ cutSet R.cut.collar := by
    rintro ⟨p, hp, e'⟩
    rw [R.cut.isOpenEmbedding.injective e'] at hp
    rcases hσ with rfl | rfl <;> simp at hp
  obtain ⟨π, hπ, -⟩ := exists_pushed R.cut
    ((η.map D.fold.continuous).cast (D.fold_copy false x).symm hend.symm) hη hx hcut
  have hπQ := mem_piece_of_path (mem_connectedComponentIn hx) π hπ
  refine ⟨⟨y, hy⟩, σ, hσ, π, hπQ, fun u' π' hπ' hu' => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Path y (u' : X), ∀ t, ρ t ∈ R.cut.surface :=
    let h := (R.isPathConnected_component hy).joinedIn y (mem_connectedComponentIn hy) u' hu'
    ⟨h.somePath, fun t => connectedComponentIn_subset _ _ (h.somePath_mem t)⟩
  obtain ⟨k, hk⟩ := Canon.exists_loop_trans_eq (q.trans (qmk ρ))
    ((qmk (γ.trans π')).trans (R.cut.out u' σ).symm)
  have hmove : (D.copyPiece a₀ (Piece.of u'.2
      ((qmk (γ.trans π')).trans (R.cut.out u' σ).symm)) :
        Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface) =
      FundamentalGroup.map (D.copy false) (a₀ : X) k⁻¹ • D.copyPiece a₀ (Piece.of hy q) := by
    rw [← Piece.of_trans hy u'.2 q ρ hρ, D.copyPiece_of, D.copyPiece_of, Piece.smul_of,
      ← map_inv, inv_inv, ← hk, map_trans_quotient]
    rfl
  refine ⟨s₁ * (SemidirectProduct.inl (FundamentalGroup.map (D.copy false) (a₀ : X) k⁻¹))⁻¹,
    ?_, ?_⟩
  · conv_lhs => rw [← R.region_side_eq hx γ (sign_ne_zero hσ) π' hπ', hmove,
      TwoSidedCut.smul_side, R.region_smul, mul_smul, inv_smul_smul, ← hs₁, he₀]
  · rw [R.wallNeighbour_eq hσ, hmove, TwoSidedCut.smul_side, R.region_smul, mul_smul,
      inv_smul_smul, ← hs₁, heQ]

end ChamberTree

end Chambers

end LowDimensionalTopology

end
