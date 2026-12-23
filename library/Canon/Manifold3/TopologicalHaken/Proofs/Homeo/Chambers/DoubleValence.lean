/-
The map of the tree of the doubled cut of a least mirror surface.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubleTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.Valence

/-!
# The regions of the double and the vertices

Let the sets over the boundary be the fixed sets of the reflections.  The labels of a mirror
surface then give an equivariant map of the regions of the double to the vertices that turns the
flip into the involution.  For a least surface it takes the two ends of each wall to adjacent
vertices and the neighbours of each region to at least two.

## Main definitions

* `LowDimensionalTopology.Chambers.MirrorSurface.IsRegionMap`: such a map.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.exists_isRegionMap`: it exists.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsRegionMap.exists_ne`: two labels beside each region.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open Canon (Labelling Piece TwoSidedCut manifoldBoundary)
open Canon.TreeSplitting (NoInversion PreservesAdj)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {D : Doubling X M} {a₀ : D.seam} {V : Type*} [MulAction (FundamentalGroup M (D.base a₀)) V]
  [MulAction (FundamentalGroup X (a₀ : X)) V] {T : SimpleGraph V} {φ : TreeFlip D a₀ T}
  {hseam : D.seam = manifoldBoundary 3 X}
  {hcopy : ∀ (g : FundamentalGroup X (a₀ : X)) (v : V),
    g • v = FundamentalGroup.map (D.copy false) a₀ g • v}

namespace MirrorSurface

variable (S : MirrorSurface T (φ.fixedSets hseam hcopy)) {C : TwoSidedCut X}
  (hC : C.surface = S.surface)
  (hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam)

/-- A map of the regions of the double to the vertices that extends the labels of the regions of
the surface. -/
structure IsRegionMap
    (f : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ → V) : Prop where
  /-- It is equivariant. -/
  map_smul : ∀ (g : FundamentalGroup M (D.base a₀)) P, f (g • P) = g • f P
  /-- It extends the labels. -/
  map_copy : ∀ Q : Piece (a₀ : X) C.surfaceᶜ,
    f (D.copyPiece a₀ Q : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) = S.regionLabel C hC Q
  /-- The flip becomes the involution. -/
  map_flip : ∀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ),
    f (D.flipPiece a₀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) = φ.map (f P)

/-- **The map of the regions of the double.** -/
theorem exists_isRegionMap [LocallyPathConnectedSpace X]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) :
    ∃ f, S.IsRegionMap hC hCs f := by
  have : T2Space X := (T2Space.of_injective_continuous
    (fun x y h => by simpa [D.fold_copy] using congrArg D.fold h) (D.copy false).continuous)
  have hsub : C.surfaceᶜ ⊆ S.surfaceᶜ := compl_subset_compl.2 hC.symm.subset
  obtain ⟨L', hL₁, hL₂⟩ := φ.exists_doubleLabelling hloc hcopy C.isCompact.isClosed.isOpen_compl
    (S.label.restrict hsub) fun x hx hs p => S.label_mem x (hsub hx) (hseam ▸ hs) p
  refine ⟨Piece.lift L', fun g P => Piece.lift_smul L' g P, fun Q => ?_, fun P => ?_⟩
  · obtain ⟨x, hx, p, rfl⟩ := Q.exists_of
    rw [D.copyPiece_of]
    exact hL₁ x hx _ p
  · obtain ⟨y, hy, p, rfl⟩ := P.exists_of
    rw [D.flipPiece_of]
    exact hL₂ y hy _ p

namespace IsRegionMap

variable {S hC hCs} {f : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ → V}
  (hf : S.IsRegionMap hC hCs f) [PathConnectedSpace X] [CompactSpace X] [T2Space X]
  (hS : S.IsLeast)
include hf hS

/-- The ends of a wall go to adjacent vertices. -/
theorem adj (hadj : PreservesAdj (FundamentalGroup M (D.base a₀)) T)
    (e : Piece (D.base a₀) (D.doubledCut hCs).surface) :
    T.Adj (f ((D.doubledCut hCs).minus e)) (f ((D.doubledCut hCs).plus e)) := by
  obtain ⟨g, e₀, h⟩ := D.exists_copyPiece a₀ (A := C.surface) e
  have h₀ := S.regionLabel_adj C hC (hS.regionLabel_ne C hC e₀)
  have hside : ∀ {a : ℝ} (ha : a ≠ 0), f ((D.doubledCut hCs).side ha
      (D.copyPiece a₀ e₀ : Piece (D.base a₀) (D.doubledCut hCs).surface)) =
        S.regionLabel C hC (C.side ha e₀) := fun ha => by
    rw [D.side_copyPiece a₀ hCs ha]
    exact hf.map_copy _
  have hflip : ∀ {a : ℝ} (ha : a ≠ 0), f ((D.doubledCut hCs).side ha
      (D.flipPiece a₀ (D.copyPiece a₀ e₀) : Piece (D.base a₀) (D.doubledCut hCs).surface)) =
        φ.map (S.regionLabel C hC (C.side ha e₀)) := fun ha => by
    rw [D.side_flipPiece a₀ hCs ha, hf.map_flip]
    exact congrArg φ.map (hside ha)
  rcases h with h | h <;> subst h
  · show T.Adj (f ((D.doubledCut hCs).side _ _)) (f ((D.doubledCut hCs).side _ _))
    rw [TwoSidedCut.smul_side, TwoSidedCut.smul_side, hf.map_smul, hf.map_smul, hside, hside]
    exact hadj g h₀
  · show T.Adj (f ((D.doubledCut hCs).side _ _)) (f ((D.doubledCut hCs).side _ _))
    rw [TwoSidedCut.smul_side, TwoSidedCut.smul_side, hf.map_smul, hf.map_smul, hflip, hflip]
    exact hadj g (φ.map_adj _ _ h₀)

/-- **Beside every region of the double there are two labels.** -/
theorem exists_ne (hinv : NoInversion (FundamentalGroup M (D.base a₀)) T)
    (v : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ)
    (hv : ∃ e, (D.doubledCut hCs).minus e = v ∨ (D.doubledCut hCs).plus e = v) (w : V) :
    ∃ e, ((D.doubledCut hCs).minus e = v ∧ f ((D.doubledCut hCs).plus e) ≠ w) ∨
      ((D.doubledCut hCs).plus e = v ∧ f ((D.doubledCut hCs).minus e) ≠ w) := by
  by_contra! hno
  let P : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ → V → Prop := fun v w => ∀ e,
    ((D.doubledCut hCs).minus e = v → f ((D.doubledCut hCs).plus e) = w) ∧
      ((D.doubledCut hCs).plus e = v → f ((D.doubledCut hCs).minus e) = w)
  have hP : P v w := fun e => ⟨(hno e).1, (hno e).2⟩
  have hsmul : ∀ (g : FundamentalGroup M (D.base a₀)) v w, P v w → P (g • v) (g • w) :=
    fun g v w h e => by
      refine ⟨fun he => ?_, fun he => ?_⟩
      · have := (h (g⁻¹ • e)).1 (by rw [TwoSidedCut.minus_smul, he, inv_smul_smul])
        rw [← this, TwoSidedCut.plus_smul, hf.map_smul, smul_inv_smul]
      · have := (h (g⁻¹ • e)).2 (by rw [TwoSidedCut.plus_smul, he, inv_smul_smul])
        rw [← this, TwoSidedCut.minus_smul, hf.map_smul, smul_inv_smul]
  have hflip : ∀ (v : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) w,
      P v w → P (D.flipPiece a₀ v : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) (φ.map w) :=
    fun v w h e => by
      let e' : Piece (D.base a₀) (D.doubledCut hCs).surface := D.flipPiece a₀ (A := C.surface) e
      have hside : ∀ {a : ℝ} (ha : a ≠ 0), (D.doubledCut hCs).side ha e' =
          (D.flipPiece a₀
            ((D.doubledCut hCs).side ha e : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) :
            Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) := fun ha => D.side_flipPiece a₀ hCs ha e
      refine ⟨fun he => ?_, fun he => ?_⟩
      · have h1 : (D.doubledCut hCs).minus e' = v := (hside _).trans (by
          rw [show (D.doubledCut hCs).side _ e = _ from he]
          exact D.flipPiece_flipPiece a₀ v)
        have h2 := (h e').1 h1
        rw [show (D.doubledCut hCs).plus e' = _ from hside one_ne_zero, hf.map_flip] at h2
        rw [← h2, φ.map_map]
      · have h1 : (D.doubledCut hCs).plus e' = v := (hside _).trans (by
          rw [show (D.doubledCut hCs).side _ e = _ from he]
          exact D.flipPiece_flipPiece a₀ v)
        have h2 := (h e').2 h1
        rw [show (D.doubledCut hCs).minus e' = _ from hside (neg_ne_zero.2 one_ne_zero),
          hf.map_flip] at h2
        rw [← h2, φ.map_map]
  -- the copy of a region with a wall
  obtain ⟨R, w', ⟨e₀, hR⟩, hPR⟩ : ∃ (R : Piece (a₀ : X) C.surfaceᶜ) (w' : V),
      (∃ e₀, C.minus e₀ = R ∨ C.plus e₀ = R) ∧
        P (D.copyPiece a₀ R : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) w' := by
    obtain ⟨e, he⟩ := hv
    obtain ⟨g, e₀, h⟩ := D.exists_copyPiece a₀ (A := C.surface) e
    have main : ∀ {a : ℝ} (ha : a ≠ 0), (D.doubledCut hCs).side ha e = v →
        ∃ w', P (D.copyPiece a₀ (C.side ha e₀) : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) w' := by
      intro a ha hev
      rcases h with h | h <;> subst h
      · refine ⟨g⁻¹ • w, ?_⟩
        rw [← D.side_copyPiece a₀ hCs ha]
        rw [TwoSidedCut.smul_side] at hev
        have := hsmul g⁻¹ v w hP
        rwa [← hev, inv_smul_smul] at this
      · refine ⟨φ.map (g⁻¹ • w), ?_⟩
        rw [TwoSidedCut.smul_side, D.side_flipPiece a₀ hCs ha] at hev
        have h1 := hsmul g⁻¹ v w hP
        rw [← hev, inv_smul_smul] at h1
        have h2 := hflip _ _ h1
        rw [D.flipPiece_flipPiece, D.side_copyPiece a₀ hCs ha] at h2
        exact h2
    rcases he with he | he
    · obtain ⟨w', hw'⟩ := main _ he
      exact ⟨_, w', ⟨e₀, .inl rfl⟩, hw'⟩
    · obtain ⟨w', hw'⟩ := main _ he
      exact ⟨_, w', ⟨e₀, .inr rfl⟩, hw'⟩
  have hcp : ∀ {a : ℝ} (ha : a ≠ 0) e', (D.doubledCut hCs).side ha (D.copyPiece a₀ e' :
      Piece (D.base a₀) (D.doubledCut hCs).surface) = (D.copyPiece a₀ (C.side ha e') :
        Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) := fun ha e' => D.side_copyPiece a₀ hCs ha e'
  have hinvX : NoInversion (FundamentalGroup X (a₀ : X)) T := fun g u u' huu' h h' =>
    hinv (FundamentalGroup.map (D.copy false) a₀ g) huu' (by rw [← hcopy]; exact h)
      (by rw [← hcopy]; exact h')
  refine hS.false_of_one_label hinvX C hC R w' ⟨e₀, hR⟩ (fun e' => ⟨fun he => ?_, fun he => ?_⟩)
    fun x hx hb p hxR => ?_
  · have := (hPR (D.copyPiece a₀ e')).1 ((hcp _ e').trans (by rw [show C.side _ e' = _ from he]))
    rwa [show (D.doubledCut hCs).plus _ = _ from hcp one_ne_zero e', hf.map_copy] at this
  · have := (hPR (D.copyPiece a₀ e')).2 ((hcp _ e').trans (by rw [show C.side _ e' = _ from he]))
    rwa [show (D.doubledCut hCs).minus _ = _ from hcp (neg_ne_zero.2 one_ne_zero) e',
      hf.map_copy] at this
  · -- the reflection at a boundary point keeps the region, so the label beside it
    let xs : D.seam := ⟨x, hseam ▸ hb⟩
    have hkeep := D.flipPiece_copy_seam a₀ xs (A := C.surfaceᶜ) hx p
    have h1 := hsmul (D.crossing a₀ (a := xs) (p.map (D.copy false))) _ _ (hflip _ _ (hxR ▸ hPR))
    rw [hkeep, hxR] at h1
    show φ.mirror (a := xs) p w' = w'
    rcases hR with he | he
    · have hw := (hcp _ e₀).trans (congrArg (D.copyPiece a₀) he)
      have ha := (h1 (D.copyPiece a₀ e₀)).1 hw
      rw [(hPR (D.copyPiece a₀ e₀)).1 hw] at ha
      exact ha.symm
    · have hw := (hcp _ e₀).trans (congrArg (D.copyPiece a₀) he)
      have ha := (h1 (D.copyPiece a₀ e₀)).2 hw
      rw [(hPR (D.copyPiece a₀ e₀)).2 hw] at ha
      exact ha.symm

end IsRegionMap

end MirrorSurface

end LowDimensionalTopology.Chambers

end
