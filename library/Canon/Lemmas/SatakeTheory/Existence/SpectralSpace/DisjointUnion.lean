import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Disjoint unions of full simplicial subsets

An index on the vertices of a simplicial set that is constant along edges splits it into the full
simplicial subsets on the vertices with a given index.  When each of these has a strongly initial
vertex, the inclusion of the discrete simplicial set of these vertices is left anodyne.

## Main results

* `SatakeTheory.exists_glue_disjoint`: maps out of the pieces glue.
* `SatakeTheory.leftAnodyne_of_disjoint`: the inclusion of the initial vertices is left anodyne.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace SatakeTheory

variable {K E : SSet.{u}} {I : Type*}

/-- The vertices of a simplex have the index of its first vertex. -/
theorem index_vertexOf (idx : K _⦋0⦌ → I) (hidx : ∀ e : K _⦋1⦌, idx (K.δ 1 e) = idx (K.δ 0 e))
    {n : SimplexCategoryᵒᵖ} (x : K.obj n) (i : Fin (n.unop.len + 1)) :
    idx (vertexOf x i) = idx (vertexOf x 0) := by
  obtain ⟨e, h₁, h₀⟩ := exists_edge_vertexOf x (Fin.zero_le i)
  rw [← h₀, ← hidx e, h₁]

/-- A simplex lies in the piece of its first vertex. -/
theorem mem_piece (idx : K _⦋0⦌ → I) (hidx : ∀ e : K _⦋1⦌, idx (K.δ 1 e) = idx (K.δ 0 e))
    {n : SimplexCategoryᵒᵖ} (x : K.obj n) :
    x ∈ (fullSubcomplex K {v | idx v = idx (vertexOf x 0)}).obj n := fun v => by
  have h : K.map v.op x = vertexOf x (v.toOrderHom 0) := by
    refine congrArg (fun w : ⦋0⦌ ⟶ n.unop => K.map w.op x) ?_
    exact SimplexCategory.Hom.ext_zero_left _ _
  exact (congrArg idx h).trans (index_vertexOf idx hidx x _)

/-- Maps out of the pieces of a disjoint union glue. -/
theorem exists_glue_disjoint (idx : K _⦋0⦌ → I)
    (hidx : ∀ e : K _⦋1⦌, idx (K.δ 1 e) = idx (K.δ 0 e))
    (l : ∀ i, (fullSubcomplex K {v | idx v = i} : SSet.{u}) ⟶ E) :
    ∃ g : K ⟶ E, ∀ i, (fullSubcomplex K {v | idx v = i}).ι ≫ g = l i := by
  let f : ∀ {n : SimplexCategoryᵒᵖ}, K.obj n → E.obj n := fun {n} x =>
    (l (idx (vertexOf x 0))).app n ⟨x, mem_piece idx hidx x⟩
  have hf : ∀ {n : SimplexCategoryᵒᵖ} (i : I)
      (x : (fullSubcomplex K {v | idx v = i} : SSet.{u}).obj n), f x.1 = (l i).app n x := by
    rintro n i ⟨x, hx⟩
    obtain rfl : idx (vertexOf x 0) = i := hx _
    rfl
  refine ⟨{ app := fun n => ↾fun x => f x, naturality := fun n m θ => ?_ }, fun i => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    let y : (fullSubcomplex K {v | idx v = idx (vertexOf x 0)} : SSet.{u}).obj n :=
      ⟨x, mem_piece idx hidx x⟩
    exact (hf _ ((fullSubcomplex K _ : SSet.{u}).map θ y)).trans
      (NatTrans.naturality_apply (l _) θ y)
  · exact NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => hf i x)

/-- A map from a simplicial set without edges between different vertices that meets each piece of a
disjoint union in a strongly initial vertex is left anodyne. -/
theorem leftAnodyne_of_disjoint {D : SSet.{u}} (κ : D ⟶ K) (idx : K _⦋0⦌ → I)
    (hidx : ∀ e : K _⦋1⦌, idx (K.δ 1 e) = idx (K.δ 0 e)) (d : I → D _⦋0⦌)
    (hd : ∀ {E : SSet.{u}} (f g : D ⟶ E), (∀ i, f.app _ (d i) = g.app _ (d i)) → f = g)
    {a : I → K _⦋0⦌} (hκ : ∀ i, κ.app _ (d i) = a i) (ha : ∀ i, idx (a i) = i)
    (hi : ∀ i, IsStronglyInitial (X := (fullSubcomplex K {v | idx v = i} : SSet.{u}))
      ⟨a i, (vertex_mem_fullSubcomplex_iff _).2 (ha i)⟩) :
    SSet.leftAnodyne κ := by
  intro E B p hp
  refine ⟨fun {f g} sq => ?_⟩
  have hl : ∀ i, ∃ l : (fullSubcomplex K {v | idx v = i} : SSet.{u}) ⟶ E,
      l.app _ ⟨a i, (vertex_mem_fullSubcomplex_iff _).2 (ha i)⟩ = f.app _ (d i) ∧
        l ≫ p = (fullSubcomplex K {v | idx v = i}).ι ≫ g := fun i => by
    let v : (fullSubcomplex K {v | idx v = i} : SSet.{u}) _⦋0⦌ :=
      ⟨a i, (vertex_mem_fullSubcomplex_iff _).2 (ha i)⟩
    have sq' : CommSq (SSet.yonedaEquiv.symm (f.app _ (d i)) : (Δ[0] : SSet.{u}) ⟶ E)
        (SSet.yonedaEquiv.symm v) p ((fullSubcomplex K {v | idx v = i}).ι ≫ g) := ⟨by
      rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm
        ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) (d i)).trans
          (congrArg (g.app _) (hκ i)))⟩
    obtain ⟨⟨l, h₁, h₂⟩⟩ := ((hi i).leftAnodyne p hp).sq_hasLift sq' |>.exists_lift
    exact ⟨l, SSet.yonedaEquiv.symm.injective
      ((SSet.yonedaEquiv_symm_comp v l).symm.trans h₁), h₂⟩
  choose l hlf hlp using hl
  obtain ⟨L, hL⟩ := exists_glue_disjoint idx hidx l
  refine ⟨⟨⟨L, hd _ _ fun i => ?_, ?_⟩⟩⟩
  · rw [← hlf i, ← hL i]
    exact congrArg (L.app _) (hκ i)
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    let i := idx (vertexOf x 0)
    have h : (fullSubcomplex K {v | idx v = i}).ι ≫ L ≫ p =
        (fullSubcomplex K {v | idx v = i}).ι ≫ g := by
      rw [← Category.assoc, hL, hlp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) ⟨x, mem_piece idx hidx x⟩

end SatakeTheory
