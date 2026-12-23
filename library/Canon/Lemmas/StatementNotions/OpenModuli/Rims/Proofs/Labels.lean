/-
The functor of the system of discs respects the labels of free boundaries.
-/
import Canon.Lemmas.ChainFactorization.Cellular.FreeBranes.Chains
import Canon.Lemmas.StatementNotions.OpenModuli.PartRetraction
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Cells

/-!
# Labels of free boundaries

The surfaces whose free boundaries have labels in a given set form a union of components of the
moduli space.  A surface that is glued from two others belongs to it exactly if both of them do, so
the projection to the chains on these components respects gluing and unions.  The functor of the
system of discs respects it, since discs have no free boundaries besides those between their open
boundaries.

## Main definitions

* `StatementNotions.OpenModuli.labelPart`: the surfaces with labels in a set.

## Main results

* `StatementNotions.OpenModuli.respectsLabels`
-/

open CategoryTheory ChainFactorization Set Simplicial
open scoped Manifold

universe u

noncomputable section

namespace ChainFactorization.Disc

open CellList CellItem

variable {L : Type u} (g : Disc L) {v : L}

/-- The branes of a generating disc are those of its intervals. -/
theorem mem_branes_iff :
    v ∈ g.branes ↔ v ∈ (openBoundary g.source).branes ∪ (openBoundary g.target).branes := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
    by_cases hs : i < g.source.length
    · exact .inl (.inr ⟨⟨i, hs⟩, congrArg Prod.snd (g.source_getElem i hs)⟩)
    · have ht : i - g.source.length < g.target.length := by
        have := g.length_branes
        omega
      refine .inr (.inl ⟨⟨_, ht⟩, (congrArg Prod.fst (g.target_getElem _ ht)).trans ?_⟩)
      simp only [Nat.add_sub_cancel' (not_lt.1 hs)]
  · have h {w : L} {i : ℕ} (hi : i < g.branes.length) (e : w = g.branes[i]) : w ∈ g.branes :=
      e ▸ List.getElem_mem hi
    rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩))
    exacts [h _ (congrArg Prod.fst (g.source_getElem i i.2)),
      h _ (congrArg Prod.snd (g.source_getElem i i.2)),
      h _ (congrArg Prod.fst (g.target_getElem i i.2)),
      h _ (congrArg Prod.snd (g.target_getElem i i.2))]

theorem itemBranes_cell :
    itemBranes g.cell = (openBoundary g.source).branes ∪ (openBoundary g.target).branes := by
  ext v
  rw [← mem_branes_iff, mem_itemBranes]
  have h : (∃ i, (v, i) ∈ g.branes.zipIdx) ↔ v ∈ g.branes :=
    (exists_congr fun _ => List.mem_zipIdx_iff_getElem?).trans List.mem_iff_getElem?.symm
  simp [cell, mem_wordBranes, or_and_right, exists_or, h]

end ChainFactorization.Disc

namespace StatementNotions.OpenModuli

open SurfaceFamily TheoryCalabiYau DGSymmetricMonoidalCategory OrientedSimplicialSet

variable {L : Type u} (S : Set L)

section Surfaces

variable {α β γ α' β' : OpenClosedBoundary L} {n : ℕ}

/-- The surfaces whose free boundaries have labels in `S`. -/
def labelPart (α β : OpenClosedBoundary L) : ModuliPart α β where
  mem X := ∀ x, X.label x ∈ S
  mem_of_isSmoothIso {n _ _ _} h hY x :=
    let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    h.isSmoothEmbedding.2.2 b x ⟨_, (h.isEmbeddingFamily.mem_boundary_iff b).2 x.2⟩ rfl ▸ hY _
  mem_comap_iff _ _ := .rfl

/-- The labels of a surface that is covered by two others. -/
theorem labelPart_mem_iff {α'' β'' : OpenClosedBoundary L} {X : SurfaceFamily α β n}
    {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (hi : X.IsEmbedding Z i) (hj : Y.IsEmbedding Z j)
    (h : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)) :
    (labelPart S α'' β'').mem Z ↔ (labelPart S α β).mem X ∧ (labelPart S α' β').mem Y := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi' := fun x => hi.1.1.mem_boundary_iff b (x := x)
  have hj' := fun y => hj.1.1.mem_boundary_iff b (x := y)
  refine ⟨fun hZ => ⟨fun x => ?_, fun y => ?_⟩, fun ⟨hX, hY⟩ z => ?_⟩
  · exact hi.1.2.2 b x ⟨_, (hi' x).2 x.2⟩ rfl ▸ hZ _
  · exact hj.1.2.2 b y ⟨_, (hj' y).2 y.2⟩ rfl ▸ hZ _
  · rcases h b z with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact hi.1.2.2 b ⟨x, (hi' x).1 (hx ▸ z.2)⟩ z hx ▸ hX _
    · exact hj.1.2.2 b ⟨y, (hj' y).1 (hy ▸ z.2)⟩ z hy ▸ hY _

/-- Every free boundary runs from an open boundary. -/
def NoFreeCircles (X : SurfaceFamily α β n) : Prop :=
  ∀ x : (𝓡∂ 2).boundary X.carrier, ∃ e s, ConnectedComponents.mk x = X.side e s

theorem NoFreeCircles.comap {X : SurfaceFamily α β n} {m : ℕ} {θ : Fin (m + 1) → Fin (n + 1)}
    (h : NoFreeCircles X) : NoFreeCircles (X.comap θ) := fun x =>
  (h x).imp fun _ => .imp fun _ h => h.trans (congrFun (X.side_comap θ _) _).symm

variable {S} in
/-- The labels of a surface without free boundary circles. -/
theorem NoFreeCircles.labelPart_mem_iff {X : SurfaceFamily α β n} (h : NoFreeCircles X) :
    (labelPart S α β).mem X ↔ α.branes ∪ β.branes ⊆ S := by
  refine ⟨fun H => ?_, fun H x => ?_⟩
  · have key (e : Fin α.numOpen ⊕ Fin β.numOpen) (s : Bool) :
        e.elim (if s then α.tgt else α.src) (if s then β.tgt else β.src) ∈ S := by
      obtain ⟨z, x, -, -, hx⟩ := X.exists_mk_eq_side ((ExtendedSimplex.chart n).symm 0) e s
      exact label_eq_of_mk_eq_side hx ▸ H x
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩))
    exacts [key (.inl i) false, key (.inl i) true, key (.inr i) false, key (.inr i) true]
  · obtain ⟨e, s, hx⟩ := h x
    rw [label_eq_of_mk_eq_side hx]
    refine H ?_
    rcases e with i | i <;> cases s
    exacts [.inl (.inl ⟨i, rfl⟩), .inl (.inr ⟨i, rfl⟩), .inr (.inl ⟨i, rfl⟩), .inr (.inr ⟨i, rfl⟩)]

end Surfaces

section Fillings

variable {S} {α β γ α' β' : OpenBoundary L} {T : OrientationTheory L} {n : ℕ}

theorem labelPart_comp_iff (b : ((fillingFlags T).hom β γ).simplices _⦋n⦌)
    (a : ((fillingFlags T).hom α β).simplices _⦋n⦌) :
    ((labelPart S α.1 γ.1).fillingClasses T).mem (((fillingFlags T).comp α β γ).toFun n b a) ↔
      ((labelPart S β.1 γ.1).fillingClasses T).mem b ∧
        ((labelPart S α.1 β.1).fillingClasses T).mem a := by
  obtain ⟨x, rfl⟩ := flagClass_surjective a
  obtain ⟨y, rfl⟩ := flagClass_surjective b
  obtain ⟨z, i, j, h⟩ := FlaggedFamily.exists_isComposite x y
  rw [comp_flagClass h, flagClass_mem_fillingClasses_iff, flagClass_mem_fillingClasses_iff,
    flagClass_mem_fillingClasses_iff]
  exact (labelPart_mem_iff S h.1.left h.1.right h.1.mem_range).trans and_comm

theorem labelPart_union_iff (a : ((fillingFlags T).hom α α').simplices _⦋n⦌)
    (b : ((fillingFlags T).hom β β').simplices _⦋n⦌) :
    ((labelPart S (α.union β).1 (α'.union β').1).fillingClasses T).mem
        (((fillingFlags T).union α α' β β').toFun n a b) ↔
      ((labelPart S α.1 α'.1).fillingClasses T).mem a ∧
        ((labelPart S β.1 β'.1).fillingClasses T).mem b := by
  obtain ⟨x, rfl⟩ := flagClass_surjective a
  obtain ⟨y, rfl⟩ := flagClass_surjective b
  obtain ⟨z, i, j, h⟩ := FlaggedFamily.exists_isUnion x y
  rw [union_flagClass h, flagClass_mem_fillingClasses_iff, flagClass_mem_fillingClasses_iff,
    flagClass_mem_fillingClasses_iff]
  exact labelPart_mem_iff S h.1.1 h.1.2.1 h.1.2.2.1

end Fillings

section Functor

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {X Y Z X' Y' : Open K d L}

/-- The functor of the system of discs respects the labels of the morphism `φ`. -/
def RespectsLabels (φ : X ⟶ Y) : Prop :=
  (Universal.contraction L K d).discSystem.functor.map
      (ObjectProperty.homMk (branesProj K d S φ.hom) : X ⟶ Y) =
    ((labelPart S X.obj.boundary Y.obj.boundary).fillingClasses (α := boundaryType X)
      (β := boundaryType Y) (orientationTheory L)).proj K d
        ((Universal.contraction L K d).discSystem.functor.map φ)

variable {S}

theorem RespectsLabels.comp {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hφ : RespectsLabels S φ)
    (hψ : RespectsLabels S ψ) : RespectsLabels S (φ ≫ ψ) := by
  let D := (Universal.contraction L K d).discSystem
  have h : (ObjectProperty.homMk (branesProj K d S (φ ≫ ψ).hom) : X ⟶ Z) =
      (ObjectProperty.homMk (branesProj K d S φ.hom) : X ⟶ Y) ≫
        (ObjectProperty.homMk (branesProj K d S ψ.hom) : Y ⟶ Z) :=
    ObjectProperty.hom_ext _ (glueChain_branesProj φ.hom ψ.hom).symm
  have e (φ : X ⟶ Y) (ψ : Y ⟶ Z) : D.functor.map (φ ≫ ψ) = ((fillingFlags
      (orientationTheory L)).comp (boundaryType X) (boundaryType Y) (boundaryType Z)).cross K d
        (D.functor.map ψ) (D.functor.map φ) := D.value_comp φ ψ
  exact (congrArg D.functor.map h).trans ((e _ _).trans ((congrArg₂ (fun g f => ((fillingFlags
    (orientationTheory L)).comp _ _ _).cross K d g f) hψ hφ).trans
      ((Part.proj_cross_of_iff _ labelPart_comp_iff _ _).symm.trans (congrArg _ (e φ ψ).symm))))

theorem RespectsLabels.tensorHom {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (hφ : RespectsLabels S φ)
    (hψ : RespectsLabels S ψ) :
    RespectsLabels S (DGSymmetricMonoidalCategory.tensorHom φ ψ) := by
  let D := (Universal.contraction L K d).discSystem
  have h : (ObjectProperty.homMk (branesProj K d S
        (DGSymmetricMonoidalCategory.tensorHom φ ψ).hom) : tensorObj X X' ⟶ tensorObj Y Y') =
      DGSymmetricMonoidalCategory.tensorHom
        (ObjectProperty.homMk (branesProj K d S φ.hom) : X ⟶ Y)
        (ObjectProperty.homMk (branesProj K d S ψ.hom) : X' ⟶ Y') :=
    ObjectProperty.hom_ext _ (unionChains_branesProj φ.hom ψ.hom).symm
  have e (φ : X ⟶ Y) (ψ : X' ⟶ Y') : D.functor.map (DGSymmetricMonoidalCategory.tensorHom φ ψ) =
      ((fillingFlags (orientationTheory L)).union (boundaryType X) (boundaryType Y)
        (boundaryType X') (boundaryType Y')).cross K d (D.functor.map φ) (D.functor.map ψ) :=
    D.value_tensorHom φ ψ
  exact (congrArg D.functor.map h).trans ((e _ _).trans ((congrArg₂ (fun g f => ((fillingFlags
    (orientationTheory L)).union _ _ _ _).cross K d g f) hφ hψ).trans
      ((Part.proj_cross_of_iff _ labelPart_union_iff _ _).symm.trans (congrArg _ (e φ ψ).symm))))

/-- Morphisms whose values are chains of surfaces without free boundary circles. -/
theorem respectsLabels_chainClass {l : CellList X.obj.boundary Y.obj.boundary} (hl : l.IsNodal)
    (hb : itemBranes l = X.obj.boundary.branes ∪ Y.obj.boundary.branes)
    (h : (Universal.contraction L K d).discSystem.functor.map
      (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y) ∈ partChains K d
        (surfacePart (orientationTheory L) (α := boundaryType X) (β := boundaryType Y)
          (Q := NoFreeCircles) fun _ => NoFreeCircles.comap)) :
    RespectsLabels S (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y) := by
  let A := (labelPart S X.obj.boundary Y.obj.boundary).fillingClasses (α := boundaryType X)
    (β := boundaryType Y) (orientationTheory L)
  let F := DerivedExtension.mapLinear (Universal.contraction L K d).discSystem.functor X Y
  show F (ObjectProperty.homMk (branesProj K d S (chainClass K d l))) =
    A.proj K d (F (ObjectProperty.homMk (chainClass K d l)))
  by_cases hS : itemBranes l ⊆ S
  · rw [branesProj_chainClass hl hS]
    refine Cone.partChains_eq (f := .id) (g := A.proj K d) ?_ h
    rintro n _ ⟨x, hx, rfl⟩
    exact (Part.proj_chain (flagClass_mem_fillingClasses_iff.2
      (hx.labelPart_mem_iff.2 (hb ▸ hS)))).symm
  · rw [branesProj_chainClass_of_not hl hS]
    refine (map_zero F).trans (Cone.partChains_eq (f := 0) (g := A.proj K d) ?_ h)
    rintro n _ ⟨x, hx, rfl⟩
    exact (Part.proj_chain_of_not (mt flagClass_mem_fillingClasses_iff.1
      (mt hx.labelPart_mem_iff.1 (hb ▸ hS)))).symm

theorem respectsLabels_relabelHom (e : BoundaryIso X.obj.boundary Y.obj.boundary) :
    RespectsLabels S (relabelHom e : X ⟶ Y) := by
  let D := (Universal.contraction L K d).discSystem
  obtain ⟨s, hs, es⟩ := Universal.exists_strips_eq_vertex (T := orientationTheory L) (K := K)
    (d := d) (X := Universal.baseObj X) (Y := Universal.baseObj Y) e
  refine respectsLabels_chainClass (CellList.isNodal_relabelling _ _ e.closed e.intervals e.src_eq
    e.tgt_eq) ?_ ((congrArg (· ∈ partChains K d _) ((D.value_relabelHom e).trans es)).mpr
      (chain_mem_partChains ⟨s, fun x => ?_, rfl⟩))
  · rw [CellList.itemBranes_relabelling, eq_comm, union_eq_left]
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .inl ⟨e.intervals.symm j, by rw [← e.src_eq, Equiv.apply_symm_apply]⟩
    · exact .inr ⟨e.intervals.symm j, by rw [← e.tgt_eq, Equiv.apply_symm_apply]⟩
  · obtain ⟨k, z, hz⟩ := hs.1.2 ((ExtendedSimplex.chart 0).symm 0) x
    exact ⟨.inl k, _, mk_eq_side hz⟩

theorem respectsLabels_discCell (g : Disc L) :
    RespectsLabels S (discCell g : (openObject g.source : Open K d L) ⟶ openObject g.target) := by
  let D := (Universal.contraction L K d).discSystem
  refine respectsLabels_chainClass g.isNodal_cell g.itemBranes_cell
    ((congrArg (· ∈ partChains K d _) (D.functor_map_discCell g)).mpr
      (Submodule.smul_mem _ (g.weight : K) (disc_mem_surfacePart _ fun X hX _ x => ?_)))
  obtain ⟨e⟩ : Nonempty (Fin (openBoundary g.source).numOpen ⊕
      Fin (openBoundary g.target).numOpen) := by
    rcases g with ⟨P, hP⟩ | p | ⟨p, q⟩ | ⟨p, q⟩
    exacts [⟨.inr ⟨0, one_pos⟩⟩, ⟨.inr ⟨0, one_pos⟩⟩, ⟨.inl ⟨0, two_pos⟩⟩, ⟨.inr ⟨0, two_pos⟩⟩]
  have hx := PreconnectedSpace.connectedComponent_eq_univ x.1
  obtain ⟨k, -, hk⟩ := exists_side_eq_mk (b := (ExtendedSimplex.chart 0).symm 0)
    (z := middlePoint 0) (e := e) (x := x) (by
      rw [hx]
      exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace) (hx ▸ mem_univ _)
  exact ⟨k, _, hk.symm⟩

variable (S X Y) in
/-- The morphisms whose labels the functor of the system of discs respects. -/
def labelLocus : Submodule K (X ⟶ Y) :=
  LinearMap.eqLocus (DerivedExtension.mapLinear (Universal.contraction L K d).discSystem.functor X Y
    ∘ₗ (fullHom _ X Y).symm.toLinearMap ∘ₗ branesProj K d S ∘ₗ
      (fullHom _ X Y).toLinearMap)
    (((labelPart S X.obj.boundary Y.obj.boundary).fillingClasses (α := boundaryType X)
      (β := boundaryType Y) (orientationTheory L)).proj K d ∘ₗ
        DerivedExtension.mapLinear (Universal.contraction L K d).discSystem.functor X Y)

/-- **The functor of the system of discs respects labels.** -/
theorem respectsLabels (φ : X ⟶ Y) : RespectsLabels S φ := by
  let D := (Universal.contraction L K d).discSystem
  induction φ using Universal.open_induction with
  | zero X Y => exact zero_mem (labelLocus S X Y)
  | @add X Y _ _ h h' => exact (labelLocus S X Y).add_mem h h'
  | @smul X Y r _ h => exact Submodule.smul_mem (labelLocus S X Y) r h
  | comp h h' => exact h.comp h'
  | @perm a b σ =>
    exact respectsLabels_relabelHom (X := openObject a) (Y := openObject b) σ.boundaryIso
  | disc g a =>
    have h : discHom g a = appendInv a g.source ≫
        DGSymmetricMonoidalCategory.tensorHom (𝟙 (openObject a : Open K d L)) (discCell g) ≫
          appendHom a g.target := by
      rw [← appendHom_discHom, ← Category.assoc, appendInv_appendHom, Category.id_comp]
    rw [h, ← relabelHom_refl]
    exact (respectsLabels_relabelHom _).comp (((respectsLabels_relabelHom _).tensorHom
      (respectsLabels_discCell g)).comp (respectsLabels_relabelHom _))

end Functor

end StatementNotions.OpenModuli

end
