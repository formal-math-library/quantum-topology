/-
Unions of discs with values, with other names of the open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.ZeroValues

/-!
# Renamed unions of discs

If unions of discs have the expected value under a system of discs, the same holds for other names
of their open boundaries and for other lists of the same discs.

## Main results

* `StatementNotions.OpenModuli.DiscCells.exists_relabel_left`: other names of the incoming
  boundaries.
* `StatementNotions.OpenModuli.DiscCells.exists_relabel_right`: other names of the outgoing
  boundaries.
* `StatementNotions.OpenModuli.DiscCells.exists_list_eq`: other lists.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold
open Function (Surjective)

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily TheoryCalabiYau

attribute [local instance] inhabitedExtendedSimplex

/-- Surfaces with other numbers of the open boundaries have the same filling systems. -/
theorem SurfaceFamily.IsSmoothEmbedding.exists_orderIso {L : Type u}
    {α α' β β' : OpenClosedBoundary L} {S : SurfaceFamily α β 0} {S' : SurfaceFamily α' β' 0}
    {φ : ExtendedSimplex 0 → S.carrier → S'.carrier} (hφ : IsSmoothEmbedding S S' φ)
    (hs : ∀ b, Surjective (φ b)) (σ : Fin α.numOpen ≃ Fin α'.numOpen)
    (τ : Fin β.numOpen ≃ Fin β'.numOpen) (h : ∀ b k z,
      (S'.collarStrip b (σ.sumCongr τ k)).toFun z = φ b ((S.collarStrip b k).toFun z)) :
    ∃ Φ : S.Fillings ≃o S'.Fillings, ∀ A, (Φ A).1 = hφ.isEmbeddingFamily.arcs '' A.1 := by
  obtain ⟨ψ, hψ, hψφ, -⟩ := hφ.exists_desc hφ (fun b y => .inl (hs b y)) (.refl S) (.refl S)
    fun b x y => (hφ.isEmbeddingFamily.injective b).eq_iff
  have hφψ (b y) : φ b (ψ b y) = y := by
    obtain ⟨x, rfl⟩ := hs b y
    rw [hψφ]
  have h1 (A : S.Fillings) : S'.IsFilling (hφ.isEmbeddingFamily.arcs '' A.1) :=
    A.2.image hφ.isEmbeddingFamily hs σ.symm τ.symm (fun k b z => by
      obtain ⟨k, rfl⟩ := σ.surjective k
      rw [Equiv.symm_apply_apply]
      exact h b (.inl k) z) fun k b z => by
      obtain ⟨k, rfl⟩ := τ.surjective k
      rw [Equiv.symm_apply_apply]
      exact h b (.inr k) z
  have h2 (A : S'.Fillings) : S.IsFilling (hψ.isEmbeddingFamily.arcs '' A.1) :=
    A.2.image hψ.isEmbeddingFamily (fun b x => ⟨_, hψφ b x⟩) σ τ
      (fun k b z => ((congrArg (ψ b) (h b (.inl k) z)).trans (hψφ b _)).symm)
      fun k b z => ((congrArg (ψ b) (h b (.inr k) z)).trans (hψφ b _)).symm
  exact ⟨.ofSurjective (.ofMapLEIff (fun A => ⟨_, h1 A⟩) fun _ _ => image_subset_image_iff
    (hφ.isEmbeddingFamily.bijective_arcs hs).1) fun A => ⟨⟨_, h2 A⟩, Subtype.ext
      ((hψ.isEmbeddingFamily.image_arcs_comp _ (.refl _) (fun b x => (hφψ b x).symm) _).trans
        (IsEmbeddingFamily.image_arcs_eq_self _ (fun _ _ => rfl) _))⟩, fun _ => rfl⟩

variable {L K : Type u} [Field K] [CharZero K] {d : ℤ}
  {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} {X X' Y Y' : Open K d L}

namespace DiscCells

/-- Unions of discs with **another surface** that differs from theirs by the names of the open
boundaries. -/
theorem exists_surface_eq (W : DiscCells D X Y)
    {S : SurfaceFamily (boundaryType X').1 (boundaryType Y').1 0}
    {φ : ExtendedSimplex 0 → W.surface.carrier → S.carrier} (hφ : IsSmoothEmbedding W.surface S φ)
    (hs : ∀ b, Surjective (φ b))
    (σ : Fin X.obj.boundary.numOpen ≃ Fin X'.obj.boundary.numOpen)
    (τ : Fin Y.obj.boundary.numOpen ≃ Fin Y'.obj.boundary.numOpen)
    (h : ∀ b k z, (S.collarStrip b (σ.sumCongr τ k)).toFun z =
      φ b ((W.surface.collarStrip b k).toFun z))
    {l : CellList (boundaryType X').1 (boundaryType Y').1}
    (hl : l.IsDiscs ((σ.sumCongr τ).permCongr W.surface.next.symm) W.free)
    (o : (orientationTheory L).Or S) {k : K} (hk : k ≠ 0)
    (hv : ∀ θ : W.surface.Fillings →o S.Fillings,
      (∀ A, (θ A).1 = hφ.isEmbeddingFamily.arcs '' A.1) →
        D.functor.map (ObjectProperty.homMk (chainClass K d l) : X' ⟶ Y') =
          k • (S.allFillings o).chains (α := boundaryType X') (β := boundaryType Y') K d
            ((homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 W.cell)) :
    ∃ W' : DiscCells D X' Y', W'.list = l ∧ W'.free = W.free ∧
      W'.surface.next = (σ.sumCongr τ).permCongr W.surface.next := by
  have h1 := W.isDiscs_surface.renumber hφ σ τ h hs
  obtain ⟨Φ, hΦ⟩ := hφ.exists_orderIso hs σ τ h
  let θ : W.surface.Fillings →o S.Fillings := Φ
  let c := k • (homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 W.cell
  refine ⟨{ list := l
            surface := S
            free := W.free
            orientation := o
            cell := c
            isDiscs_list := ?_
            isDiscs_surface := h1.next_eq ▸ h1
            isThick_surface := W.isThick_surface.renumber hφ σ τ h
            functor_map := (hv θ hΦ).trans (map_smul _ _ _).symm
            isCell_cell := fun dim A hdim hA => ?_ }, rfl, rfl, h1.next_eq⟩
  · rw [h1.next_eq]
    exact hl
  · obtain ⟨dim', hdim'⟩ := W.surface.exists_dim K
    obtain ⟨B, rfl⟩ := Φ.surjective A
    refine ((W.isCell_cell dim' B hdim' ?_).mapChains hdim' hdim (f := θ)
      (fun A B => Φ.le_iff_le.1) ?_).smul hk
    · refine (hφ.isEmbeddingFamily.bijective_arcs hs).1.image_injective
        ((hΦ B).symm.trans (hA.trans ?_))
      refine (image_leastArcs hφ.isEmbeddingFamily hs (σ.sumCongr τ).symm.surjective
        fun e b z => ?_).symm
      rw [← h, Equiv.apply_symm_apply]
    · exact Φ.surjective.range_eq ▸ isUpperSet_univ

/-- Unions of discs with **other names of the outgoing boundaries**. -/
theorem exists_relabel_right (W : DiscCells D X Y)
    (f : BoundaryIso Y.obj.boundary Y'.obj.boundary) : ∃ W' : DiscCells D X Y', W'.free = W.free ∧
      W'.surface.next = ((Equiv.refl _).sumCongr f.intervals).permCongr W.surface.next := by
  obtain ⟨T, hT⟩ := SurfaceFamily.exists_isStrip 0 f Y.property
  obtain ⟨S, i, j, h⟩ := exists_isComposite W.surface T
  obtain ⟨o, ho⟩ := (orientationTheory L).exists_glues h W.orientation
    ((orientationTheory L).one hT)
  have hl := W.isDiscs_list.reindex (.refl _) f
  obtain ⟨ε, hε⟩ := CellList.IsDiscs.exists_homMk_eq_comp_relabelHom (K := K) (d := d) (X := X) f
    W.isDiscs_list hl
  obtain ⟨W', -, h'⟩ := W.exists_surface_eq h.left.isSmoothEmbedding (hT.surjective_left h)
    (.refl _) f.intervals (hT.collarStrip_right h) hl o (k := ((ε : ℤ) : K))
    (ε.isUnit.map (Int.castRingHom K)).ne_zero fun θ hθ => by
      rw [hε, D.functor.map_smul]
      exact congrArg (((ε : ℤ) : K) • ·) (W.functor_map_comp_relabelHom hT h ho (.refl S)
        ((orientationTheory L).carries_refl o) θ fun A =>
          (hθ A).trans (IsEmbeddingFamily.image_arcs_eq_self _ (fun _ _ => rfl) _).symm)
  exact ⟨W', h'⟩

/-- Unions of discs with **other names of the incoming boundaries**. -/
theorem exists_relabel_left (W : DiscCells D X Y)
    (f : BoundaryIso X'.obj.boundary X.obj.boundary) : ∃ W' : DiscCells D X' Y, W'.free = W.free ∧
      W'.surface.next = (f.intervals.symm.sumCongr (Equiv.refl _)).permCongr W.surface.next := by
  obtain ⟨T, hT⟩ := SurfaceFamily.exists_isStrip 0 f X'.property
  obtain ⟨S, i, j, h⟩ := exists_isComposite T W.surface
  obtain ⟨o, ho⟩ := (orientationTheory L).exists_glues h ((orientationTheory L).one hT)
    W.orientation
  have hl := W.isDiscs_list.reindex f.symm (.refl _)
  obtain ⟨ε, hε⟩ := CellList.IsDiscs.exists_homMk_eq_relabelHom_comp (K := K) (d := d) (Z := Y) f
    hl (l' := W.list) (by
      have h1 := W.isDiscs_list
      rwa [← (f.intervals.sumCongr (Equiv.refl _)).permCongr.apply_symm_apply
        W.surface.next.symm] at h1)
  obtain ⟨W', -, h'⟩ := W.exists_surface_eq h.right.isSmoothEmbedding (hT.surjective_right h)
    f.intervals.symm (.refl _) (hT.collarStrip_left h) hl o (k := ((ε : ℤ) : K))
    (ε.isUnit.map (Int.castRingHom K)).ne_zero fun θ hθ => by
      rw [hε, D.functor.map_smul]
      exact congrArg (((ε : ℤ) : K) • ·) (W.functor_map_relabelHom_comp hT h ho (.refl S)
        ((orientationTheory L).carries_refl o) θ fun A =>
          (hθ A).trans (IsEmbeddingFamily.image_arcs_eq_self _ (fun _ _ => rfl) _).symm)
  exact ⟨W', h'⟩

/-- **Other lists** of the same discs. -/
theorem exists_list_eq (W : DiscCells D X Y) {l : CellList (boundaryType X).1 (boundaryType Y).1}
    (hl : l.IsDiscs W.surface.next.symm W.free) :
    ∃ W' : DiscCells D X Y, W'.list = l ∧ W'.free = W.free ∧ W'.surface.next = W.surface.next := by
  obtain ⟨-, ε, hε⟩ := hl.upToSign (K := K) (d := d) X.property Y.property W.isDiscs_list
  have h : (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y) =
    ((ε : ℤ) : K) • ObjectProperty.homMk (chainClass K d W.list) := InducedCategory.hom_ext hε
  let c := ((ε : ℤ) : K) • W.cell
  exact ⟨{ W with
    list := l
    cell := c
    isDiscs_list := hl
    functor_map := by
      rw [h, D.functor.map_smul, W.functor_map]
      exact (map_smul _ _ _).symm
    isCell_cell := fun dim A hdim hA => (W.isCell_cell dim A hdim hA).smul
      (ε.isUnit.map (Int.castRingHom K)).ne_zero }, rfl, rfl, rfl⟩

end DiscCells

end StatementNotions.OpenModuli

end
