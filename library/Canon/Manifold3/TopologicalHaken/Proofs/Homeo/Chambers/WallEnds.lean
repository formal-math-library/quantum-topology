/-
The ends of the vertices at the walls of a least mirror surface.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubleSurface
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.EdgeStabiliser

/-!
# The walls of a least surface

A torus of the preimage of a least surface either is moved off itself by the flip or, over an
annulus, is turned over by it at a seam point.  So what fixes the two ends of a wall is a toral
end in the first case and an annular one in the second.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.exists_markedEnd_wall`: the end of a wall.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Canon (Piece TwoSidedCut Torus manifoldBoundary IsPi1Injective)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

namespace Chambers

omit [TopologicalSpace X] in
/-- A torus open in an injective set has an injective range. -/
theorem isPi1Injective_range_torus [T2Space M] {A : Set M} (hA : IsPi1Injective A)
    {h : C(Torus, M)} {κ : Torus → A} (hκ : IsOpenEmbedding κ) (hhκ : ∀ z, h z = κ z) :
    IsPi1Injective (range h) := by
  rw [show range h = A ∩ range h from (inter_eq_right.2 (range_subset_iff.2 fun z => by
    rw [hhκ]; exact (κ z).2)).symm]
  refine NormalSurfaces.TorusUniqueness.isPi1Injective_inter_of_isClopen hA ?_
  rw [show (Subtype.val ⁻¹' range h : Set A) = range κ by
    ext z
    exact ⟨fun ⟨w, hw⟩ => ⟨w, Subtype.ext ((hhκ w).symm.trans hw)⟩,
      fun ⟨w, hw⟩ => ⟨w, (hhκ w).trans (congrArg Subtype.val hw)⟩⟩]
  exact ⟨(isCompact_range hκ.continuous).isClosed, hκ.isOpen_range⟩

omit [TopologicalSpace X] in
/-- A torus open in an injective set is injective. -/
theorem injective_map_torus [T2Space M] {A : Set M} (hA : IsPi1Injective A) {h : C(Torus, M)}
    {κ : Torus → A} (hκ : IsOpenEmbedding κ) (hhκ : ∀ z, h z = κ z) :
    Injective (FundamentalGroup.map h 1) := by
  have he : IsEmbedding h := by
    rw [show ⇑h = Subtype.val ∘ κ from funext hhκ]
    exact IsEmbedding.subtypeVal.comp hκ.isEmbedding
  exact NormalSurfaces.TorusUniqueness.injective_map_of_isPi1Injective_range he
    (isPi1Injective_range_torus hA hκ hhκ) 1

variable [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [T2Space M] [SecondCountableTopology M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {V : Type*} {D : Doubling X M} {a₀ : D.seam}
  [MulAction (FundamentalGroup X (a₀ : X)) V] {T : SimpleGraph V} {B : BoundarySets (a₀ : X) V}
  {W : Type} [MulAction (D.FlipGroup a₀) W]

namespace MirrorSurface

variable {S : MirrorSurface T B} (hS : S.IsLeast)
  (hseam : D.seam = manifoldBoundary 3 X) (hbdM : manifoldBoundary 3 M = ∅)
  (hirrM : Manifold3.IsIrreducible M) (hirr : Canon.IsIrreducible X)
  (hor : Canon.IsOrientableManifold 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
  (hnc : ∀ x : manifoldBoundary 3 X, ¬ IsCyclic (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x).range)
  (hab : ∀ e : V × V, T.Adj e.1 e.2 → ∀ g g' : FundamentalGroup X (a₀ : X), g • e = e →
    g' • e = e → Commute g g')
include hS hseam hbdM hirrM hirr hor hbinj hnc hab

/-- **What fixes the ends of a wall is a marked end**: toral off the seam and annular at it. -/
theorem IsLeast.exists_markedEnd_wall {C : TwoSidedCut X} (hC : C.surface = S.surface)
    {hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam}
    {f : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ → W}
    (hfs : ∀ (g : FundamentalGroup M (D.base a₀)) P,
      f (g • P) = (SemidirectProduct.inl g : D.FlipGroup a₀) • f P)
    (hff : ∀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ),
      f (D.flipPiece a₀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) = D.flipElem a₀ • f P)
    (hinj : Injective f)
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (e : Piece (D.base a₀) (D.doubledCut hCs).surface) :
    ∃ m : MarkedEnd (D.FlipGroup a₀), m.Injective ∧ m.range = wallStabiliser f e ∧
      IsEvenEnd SemidirectProduct.rightHom m := by
  obtain ⟨-, hA⟩ := hS.exists_doubled_tori D hseam hbdM hirrM hirr hor hbinj hnc hab hC hCs
  obtain ⟨y, hy, p, rfl⟩ := e.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have hy₀ : D.fold y ∈ S.surface := hC.subset hy
  set a := connectedComponentIn S.surface (D.fold y)
  have haC : a ⊆ C.surface := (connectedComponentIn_subset _ _).trans hC.symm.subset
  obtain ⟨hacl, hrest⟩ := S.isSurface.isClosed_component (D.fold y)
  have hopen : IsOpen (Subtype.val ⁻¹' (D.fold ⁻¹' a) : Set (D.doubledCut hCs).surface) := by
    convert ((hrest.preimage D.fold.continuous).preimage (continuous_subtype_val
      (p := (· ∈ (D.doubledCut hCs).surface)))).isOpen_compl using 1
    ext z
    exact ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨hC.subset z.2, h'⟩⟩
  have hya : D.fold y ∈ a := mem_connectedComponentIn hy₀
  rcases hS.exists_annulus_or_torus hirr hor hbinj hab hy₀ with
    ⟨j, hj, hrange, hrim⟩ | ⟨hdis, ⟨τ⟩⟩
  · -- over an annulus
    obtain ⟨h, hh, hhr, hfold⟩ := D.exists_torus_preimage j hj (by rw [hseam]; exact hrim)
    rw [hrange] at hhr
    let κ : Torus → (D.doubledCut hCs).surface := fun z =>
      ⟨h z, haC (hhr.le (mem_range_self z))⟩
    have hκ : IsOpenEmbedding κ := by
      refine ⟨hh.codRestrict _ fun z => haC (hhr.le (mem_range_self z)), ?_⟩
      convert hopen using 1
      ext z
      exact ⟨fun ⟨w, hw⟩ => hhr.le ⟨w, congrArg Subtype.val hw⟩,
        fun hz => (hhr.ge hz).imp fun w hw => Subtype.ext hw⟩
    have hκc : IsClosed (range κ) := (isCompact_range hκ.continuous).isClosed
    have hflip : ∀ z w, D.flip (h (z, w)) = h (z, w⁻¹) :=
      D.flip_torus hh (hj := fun p => by rw [hseam]; exact hrim p) hfold
    have hs1 : D.fold (h 1) ∈ D.seam := by
      show D.fold (h (1, 1)) ∈ _
      rw [hfold, hseam]
      exact (hrim _).2 ((Doubling.circleHeight_eq_iff 1).2 (by simp))
    have h1 : h 1 = D.copy false (⟨D.fold (h 1), hs1⟩ : D.seam) := by
      show h 1 = D.copy false (D.fold (h 1))
      obtain ⟨b, x, hb⟩ := D.exists_copy (h 1)
      have hx : x ∈ D.seam := by rw [← D.fold_copy b x, hb]; exact hs1
      rw [← hb, D.fold_copy]
      exact D.copy_seam hx _ _
    have hm1 : D.copy false (⟨D.fold (h 1), hs1⟩ : D.seam) ∈ (D.doubledCut hCs).surface :=
      h1 ▸ (κ 1).2
    obtain ⟨z, hz⟩ := hhr.ge hya
    let η : Path y (D.copy false (⟨D.fold (h 1), hs1⟩ : D.seam)) :=
      ((PathConnectedSpace.somePath z 1).map h.continuous).cast hz.symm h1.symm
    rw [show Piece.of hy (qmk γ) = Piece.of hm1 (qmk (γ.trans η)) by
      rw [Path.Homotopic.Quotient.mk_trans]
      exact (Piece.of_trans hy hm1 (qmk γ) η fun t =>
        (κ (PathConnectedSpace.somePath z 1 t)).2).symm]
    exact exists_annularEnd_wall hfs hff hinj hloc hκ hκc (fun _ => rfl)
      (injective_map_torus hA hκ fun _ => rfl) h1 hm1 _ hflip
  · -- over a torus
    have hds : Disjoint a D.seam := hseam ▸ hdis
    obtain ⟨b, x, rfl⟩ := D.exists_copy y
    have hxa : x ∈ a := D.fold_copy b x ▸ hya
    let τ' : Torus ≃ₜ a := (Homeomorph.mulLeft (τ ⟨x, hxa⟩ : Torus)).trans τ.symm
    let h : C(Torus, M) := ⟨fun z => D.copy b (τ' z), by fun_prop⟩
    have hh : IsEmbedding h :=
      (((D.copy b).continuous.isClosedEmbedding fun x x' e => by
        simpa [D.fold_copy] using congrArg D.fold e).isEmbedding.comp
          IsEmbedding.subtypeVal).comp τ'.isEmbedding
    have hha : ∀ z, D.fold (h z) ∈ a := fun z => by
      show D.fold (D.copy b _) ∈ a
      rw [D.fold_copy]
      exact (τ' z).2
    let κ : Torus → (D.doubledCut hCs).surface := fun z => ⟨h z, haC (hha z)⟩
    have hκ : IsOpenEmbedding κ := by
      refine ⟨hh.codRestrict _ fun z => haC (hha z), ?_⟩
      convert hopen.inter (((D.isClosed_range_copy (!b)).preimage
        (continuous_subtype_val (p := (· ∈ (D.doubledCut hCs).surface)))).isOpen_compl) using 1
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨hha w, fun ⟨x', hx'⟩ => Bool.not_ne_self b
          (D.eq_of_copy_eq hx'.symm (disjoint_left.1 hds (τ' w).2)).symm⟩
      · rintro ⟨hza, hzb⟩
        obtain ⟨b', x', hz⟩ := D.exists_copy (z : M)
        obtain rfl : b' = b := by
          by_contra hne
          exact hzb ⟨x', by rw [← Bool.eq_not.2 hne]; exact hz⟩
        have hxa' : x' ∈ a := by
          have : D.fold (z : M) ∈ a := hza
          rwa [← hz, D.fold_copy] at this
        obtain ⟨w, hw⟩ := τ'.surjective ⟨x', hxa'⟩
        exact ⟨w, Subtype.ext (by
          show D.copy b' (τ' w : X) = z
          rw [hw, hz])⟩
    have h1 : h 1 = D.copy b x := by
      show D.copy b (τ' 1 : X) = _
      simp [τ']
    refine exists_toralEnd_wall hfs hff hinj hloc hκ (isCompact_range hκ.continuous).isClosed
      (fun _ => rfl) (injective_map_torus hA hκ fun _ => rfl) hy h1 γ fun z hz => ?_
    rw [D.flip_copy] at hz
    exact Bool.not_ne_self b (D.eq_of_copy_eq hz.symm (disjoint_left.1 hds (τ' z).2)).symm

end MirrorSurface

end Chambers

end LowDimensionalTopology

end
