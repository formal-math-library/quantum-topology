/-
Surfaces cut into strips and discs, and their values under a system of discs.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscLists
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.DiscUnions
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.GluedCells
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.PieceFillings
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripsDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Cells
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Functor

/-!
# Dissections

A dissection of a surface consists of strips and discs from which the surface is glued. If unions of
discs have the expected values under a system of discs, a dissection has a value too: it is a cell
over the filling system of the seams.

## Main definitions

* `StatementNotions.OpenModuli.DiscCells`: unions of discs with their values.
* `StatementNotions.OpenModuli.Dissection`: surfaces cut into strips and discs.
* `StatementNotions.OpenModuli.Dissection.filling`: the filling system of the seams.

## Main results

* `StatementNotions.OpenModuli.Dissection.exists_isCell`: the value of a dissection.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily

variable {L K : Type u} [Field K] [CharZero K] {d : ℤ}

variable (K) in
theorem SurfaceFamily.exists_dim {α β : OpenClosedBoundary L} (S : SurfaceFamily α β 0) :
    ∃ dim : ULift.{u} S.Fillings → ℕ, HasSphericalLinks K dim :=
  S.exists_hasSphericalLinks K { Equiv.ulift with map_rel_iff' := Iff.rfl }

/-- The boundary type of an object. -/
abbrev boundaryType (X : Open K d L) : OpenBoundary L := ⟨X.obj.boundary, X.property⟩

/-- A union of discs that has as value the value of a list of discs: a cell over the least filling
system. -/
structure DiscCells (D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d)
    (X Y : Open K d L) where
  /-- The list. -/
  list : CellList (boundaryType X).1 (boundaryType Y).1
  /-- The surface. -/
  surface : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0
  /-- The branes of the discs without open boundaries. -/
  free : Multiset L
  /-- The orientation. -/
  orientation : (orientationTheory L).Or surface
  /-- The cell. -/
  cell : (ofSSet (nerve (ULift.{u} surface.Fillings))).Chains K 0
  isDiscs_list : list.IsDiscs surface.next.symm free
  isDiscs_surface : surface.IsDiscs surface.next free
  isThick_surface : surface.IsThick
  functor_map : D.functor.map (ObjectProperty.homMk (chainClass K d list) : X ⟶ Y) =
    (surface.allFillings orientation).chains (α := boundaryType X) (β := boundaryType Y) K d cell
  isCell_cell : ∀ (dim : ULift.{u} surface.Fillings → ℕ) (A : surface.Fillings),
    HasSphericalLinks K dim → A.1 = surface.leastArcs → IsCell dim ⟨A⟩ cell

variable {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} {X Y : Open K d L}

namespace DiscCells

variable (W : DiscCells D X Y)

/-- The least filling system. -/
def least : W.surface.Fillings :=
  ⟨_, isFilling_leastArcs_of_components W.isDiscs_surface.simplyConnectedSpace⟩

theorem cell_ne_zero : W.cell ≠ 0 := by
  obtain ⟨dim, hdim⟩ := W.surface.exists_dim K
  exact (W.isCell_cell dim W.least hdim rfl).1

/-- Surfaces with the same data are isomorphic. -/
theorem exists_isSmoothIso {S : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0}
    (hS : S.IsThick) (h : S.IsDiscs W.surface.next W.free) : ∃ φ, IsSmoothIso S W.surface φ := by
  obtain ⟨φ, hφ, -⟩ := h.exists_isSmoothIso hS W.isThick_surface W.isDiscs_surface
    (x := Fin.elim0) (y := Fin.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
    fun k => k.elim0
  exact ⟨φ, hφ⟩

end DiscCells

/-- A surface that is cut into strips and discs. -/
structure Dissection (D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d)
    (S : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0) where
  /-- The boundary between strips and discs. -/
  middle : Open K d L
  /-- The strips. -/
  strips : DiscCells D X middle
  /-- The discs. -/
  discs : DiscCells D middle Y
  /-- The surface glued from them. -/
  glued : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0
  /-- The strips in this surface. -/
  left : ExtendedSimplex 0 → strips.surface.carrier → glued.carrier
  /-- The discs in this surface. -/
  right : ExtendedSimplex 0 → discs.surface.carrier → glued.carrier
  /-- The identification with the given surface. -/
  map : ExtendedSimplex 0 → glued.carrier → S.carrier
  areStripsDiscs : AreStripsDiscs strips.surface discs.surface
  isComposite : IsComposite strips.surface discs.surface glued left right
  isSmoothIso : IsSmoothIso glued S map

namespace Dissection

variable {S : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0} (p : Dissection D S)

/-- The chain of the strips followed by the discs. -/
def chain : X ⟶ Y := (ObjectProperty.homMk (chainClass K d p.strips.list) : X ⟶ p.middle) ≫
  ObjectProperty.homMk (chainClass K d p.discs.list)

/-- The strips have one filling system only. -/
theorem leastArcs_strips : p.strips.surface.leastArcs = univ :=
  leastArcs_eq_univ_of_next_next p.areStripsDiscs.left p.areStripsDiscs.next_next

theorem subsingleton_fillings : Subsingleton p.strips.surface.Fillings :=
  have h (A : p.strips.surface.Fillings) : A.1 = univ :=
    univ_subset_iff.1 (p.leastArcs_strips ▸ A.2.leastArcs_subset)
  ⟨fun A A' => Subtype.ext ((h A).trans (h A').symm)⟩

/-- The filling systems of the discs as filling systems of the glued surface. -/
def addStrips : p.discs.surface.Fillings →o p.glued.Fillings :=
  IsComposite.addStrips p.isComposite (p.leastArcs_strips ▸ p.strips.least.2)

/-- The filling systems of the discs are those that contain the seams. -/
theorem isUpperSet_range : (∀ A A', p.addStrips A ≤ p.addStrips A' → A ≤ A') ∧
    IsUpperSet (range p.addStrips) := by
  obtain ⟨A₀, Φ, -, hΦ⟩ := p.isComposite.exists_orderIso p.areStripsDiscs.left
    p.areStripsDiscs.right p.areStripsDiscs.next_next p.areStripsDiscs.next_ne fun s t hs ht => by
      have h := p.areStripsDiscs.stable s t (by rw [hs, hs]) ht
      rw [hs] at h
      obtain rfl := Sum.inl_injective h
      exact p.areStripsDiscs.next_ne _ ht
  have h (A) : p.addStrips A = (Φ A).1 := Subtype.ext (hΦ A).symm
  refine ⟨fun A A' h' => Φ.le_iff_le.1 ?_, ?_⟩
  · rwa [h, h] at h'
  · rintro _ B hB ⟨A, rfl⟩
    rw [h] at hB
    obtain ⟨A', hA'⟩ := Φ.surjective ⟨B, (Φ A).2.trans hB⟩
    exact ⟨A', (h A').trans (congrArg Subtype.val hA')⟩

/-- The filling system of the seams. -/
def filling : S.Fillings := p.isSmoothIso.fillings (p.addStrips p.discs.least)

/-- The cell over the seams. -/
def cell : (ofSSet (nerve (ULift.{u} p.glued.Fillings))).Chains K 0 :=
  (homOfSSet (nerveMap (OrderHom.uliftMap p.addStrips).monotone.functor)).mapChains K 0 p.discs.cell

theorem isCell_cell {dim : ULift.{u} p.glued.Fillings → ℕ} (hdim : HasSphericalLinks K dim) :
    IsCell dim ⟨p.addStrips p.discs.least⟩ p.cell := by
  obtain ⟨dim', h⟩ := p.discs.surface.exists_dim K
  exact (p.discs.isCell_cell dim' _ h rfl).mapChains h hdim p.isUpperSet_range.1
    p.isUpperSet_range.2

/-- The value of a dissection. -/
theorem exists_functor_map {o : (orientationTheory L).Or p.glued} (ho : (orientationTheory L).Glues
    p.left p.right p.strips.orientation p.discs.orientation o) :
    ∃ k : K, k ≠ 0 ∧ D.functor.map p.chain = k • (p.glued.allFillings o).chains
      (α := boundaryType X) (β := boundaryType Y) K d p.cell := by
  have := p.subsingleton_fillings
  obtain ⟨k, hk, h⟩ := IsComposite.exists_cross_chains (K := K) (d := d) p.isComposite
    (p.leastArcs_strips ▸ p.strips.least.2) ho p.strips.cell_ne_zero
  refine ⟨k, hk, ?_⟩
  rw [chain, D.functor.map_comp, p.strips.functor_map, p.discs.functor_map]
  exact h _

/-- **The value of a dissection** is a cell over the filling system of its seams. -/
theorem exists_isCell {t : ThickType (boundaryType X).1 (boundaryType Y).1}
    (p : Dissection D t.surface) (o : ∀ t : ThickType (boundaryType X).1 (boundaryType Y).1,
      (orientationTheory L).Or t.surface)
    {dim : ULift.{u} t.surface.Fillings → ℕ} (hdim : HasSphericalLinks K dim) :
    ∃ z, IsCell dim ⟨p.filling⟩ z ∧
      D.functor.map p.chain = (coverFillingFlags o).chains K d t z := by
  have hT := isSmooth_orientationTheory L
  obtain ⟨a, ha⟩ := (orientationTheory L).exists_glues p.isComposite p.strips.orientation
    p.discs.orientation
  obtain ⟨k, hk, h⟩ := p.exists_functor_map ha
  obtain ⟨b, hb⟩ := hT.exists_carries p.isSmoothIso a
  obtain ⟨l, rfl⟩ := exists_eq_ite hT b (o t)
  obtain ⟨dim', h'⟩ := p.glued.exists_dim K
  have hl : (((d * l).negOnePow : ℤ) : K) ≠ 0 :=
    ((d * l).negOnePow.isUnit.map (Int.castRingHom K)).ne_zero
  have h2 := (p.isCell_cell h').mapChains (f := (p.isSmoothIso.fillings : _ →o t.surface.Fillings))
    h' hdim (fun A B => p.isSmoothIso.fillings.le_iff_le.1)
    (p.isSmoothIso.fillings.surjective.range_eq ▸ isUpperSet_univ)
  refine ⟨_, h2.smul (mul_ne_zero hk hl), ?_⟩
  rw [h, p.isSmoothIso.chains_allFillings hT hb, chains_allFillings_ite, smul_smul, map_smul]
  exact congrArg _ (LinearMap.congr_fun (chains_coverFillingFlags o t).symm _)

end Dissection

end StatementNotions.OpenModuli

end
