import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ComponentEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CutPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderlyingEnMonoidal

/-!
# Cocartesian composite algebras are detected on the boundary of the unit cube

A point of the composite algebras at the index `([1], …, [1], [l])` is cocartesian as soon as its
restrictions collapsing one of the first directions are: the edge from the identity to a collapsed
cell factors through a cell with a vanishing index, and an edge into a value is an equivalence when
it is one at every unit cell.

## Main results

* `Canon.NerveSection.isAlgebra_top_of_boundary`
* `Canon.SymmetricMonoidalQuasicategory.isCocartesianObject_of_boundary`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ}

/-- Each component of an endomorphism of the unit cell is the identity or constant. -/
theorem SimplexCategory.eq_id_or_const_of_one (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    f = 𝟙 _ ∨ ∃ a, f = SimplexCategory.const _ _ a := by
  obtain ⟨g, rfl⟩ : ∃ g : Fin 2 →o Fin 2, SimplexCategory.Hom.mk g = f := ⟨f.toOrderHom, rfl⟩
  have h : g 0 ≤ g 1 := g.monotone (by decide)
  by_cases h' : g 0 = g 1
  · refine Or.inr ⟨g 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))⟩
    fin_cases x
    exacts [rfl, h'.symm]
  · refine Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_)))
    have h₀ : g 0 = 0 := by omega
    have h₁ : g 1 = 1 := by omega
    fin_cases x
    exacts [h₀, h₁]

namespace NerveSection

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- A section over the maps into the unit cell which is an algebra for the inert maps takes all
edges to equivalences when its restrictions along the collapses of one direction do so and the
values are detected at unit cells. -/
theorem isAlgebra_top_of_boundary {k : MultiSimplex n} (hk : k = one n)
    (hF : ∀ l, SSet.Quasicategory (F.obj l))
    (hcell : ∀ (l : MultiSimplex n) (w : (F.obj (op l)) _⦋1⦌), (∀ c : Cell l,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (MultiSimplex.cellMap c).op).app _ w))) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' w))
    (s : NerveSection (nerveMap (Over.forget k).op) F) (hs : s.PreservesCocartesian (inert n))
    (hcol : ∀ (b : Fin n) (a : Fin ((k b).len + 1)) (e : ComposableArrows (Over k)ᵒᵖ 1),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌)
        (e ⋙ (Over.map (Function.update (𝟙 k) b (SimplexCategory.const _ _ a))).op)))) :
    s.PreservesCocartesian ⊤ := by
  subst hk
  let Eq₁ {y y' : (Over (one n))ᵒᵖ} (f : y ⟶ y') : Prop :=
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue f))
  have hinert : ∀ {y y' : (Over (one n))ᵒᵖ} (f : y ⟶ y'), IsInert f.unop.left → Eq₁ f :=
    fun f hf ↦ hs (ComposableArrows.mk₁ f) (isStronglyCocartesian_forget_op _ _) hf
  -- arrows out of collapsed objects
  have hA : ∀ {y y' : (Over (one n))ᵒᵖ} (f : y ⟶ y') (b : Fin n) (a : Fin 2),
      y.unop.hom b = SimplexCategory.const _ _ a → Eq₁ f := fun {y y'} f b a ha ↦ by
    let c : one n ⟶ one n := Function.update (𝟙 (one n)) b (SimplexCategory.const _ _ a)
    have hc : y.unop.hom ≫ c = y.unop.hom := funext fun j ↦ by
      rw [Pi.comp_apply]
      by_cases hj : j = b
      · subst hj
        simp only [c, Function.update_self, ha]
        rfl
      · simp only [c, Function.update_of_ne hj]
        exact Category.comp_id _
    have hw : f.unop.left ≫ y.unop.hom = y'.unop.hom := Over.w f.unop
    have hc' : y'.unop.hom ≫ c = y'.unop.hom := by rw [← hw, Category.assoc, hc]
    have key : ∀ {l l' : MultiSimplex n} (p p₁ : l ⟶ one n) (p' p₁' : l' ⟶ one n) (r : l' ⟶ l)
        (w : r ≫ p₁ = p₁') (w' : r ≫ p = p'), p₁ = p → p₁' = p' →
        (ComposableArrows.mk₁ (Over.homMk r w : Over.mk p₁' ⟶ Over.mk p₁).op :
            ComposableArrows (Over (one n))ᵒᵖ 1) =
          ComposableArrows.mk₁ (Over.homMk r w' : Over.mk p' ⟶ Over.mk p).op := by
      rintro l l' p _ p' _ r w w' rfl rfl
      rfl
    refine NerveSection.isEquivalenceEdge_app_congr (s := s) ?_ (hcol b a (ComposableArrows.mk₁ f))
    refine Eq.trans ?_ (key y.unop.hom (y.unop.hom ≫ c) y'.unop.hom (y'.unop.hom ≫ c) f.unop.left
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) hw)) hw hc hc')
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  -- arrows from the identity into collapsed objects
  let ι : (Over (one n))ᵒᵖ := op (Over.mk (𝟙 (one n)))
  let from' : ∀ y : (Over (one n))ᵒᵖ, ι ⟶ y := fun y ↦
    (Over.homMk y.unop.hom (Category.comp_id _)).op
  have hB : ∀ (y : (Over (one n))ᵒᵖ) (b : Fin n) (a : Fin 2),
      y.unop.hom b = SimplexCategory.const _ _ a → Eq₁ (from' y) := fun y b a ha ↦ by
    let l : MultiSimplex n := fun j ↦ ⦋if j = b then 0 else 1⦌
    have hl : (l b).len = 0 := by simp [l]
    let r : y.unop.left ⟶ l := fun j ↦ SimplexCategory.Hom.mk
      ⟨fun x ↦ ⟨if j = b then 0 else ((y.unop.hom j).toOrderHom x).val, by
          have := ((y.unop.hom j).toOrderHom x).isLt
          simp only [l, SimplexCategory.len_mk] at this ⊢
          split_ifs <;> omega⟩,
        fun x x' h ↦ by
          have := (y.unop.hom j).toOrderHom.monotone h
          show (_ : ℕ) ≤ _
          dsimp only
          split_ifs <;> omega⟩
    let p : l ⟶ one n := fun j ↦ SimplexCategory.Hom.mk
      ⟨fun x ↦ ⟨if j = b then a.val else x.val, by
          have := x.isLt
          simp only [l, SimplexCategory.len_mk] at this ⊢
          split_ifs at this ⊢ <;> omega⟩,
        fun x x' h ↦ by
          show (_ : ℕ) ≤ _
          dsimp only
          split_ifs
          exacts [le_rfl, h]⟩
    have hrp : r ≫ p = y.unop.hom := funext fun j ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_))
    swap
    · by_cases hj : j = b
      · subst hj
        rw [ha]
        exact if_pos rfl
      · exact (if_neg hj).trans (if_neg hj)
    let z : (Over (one n))ᵒᵖ := op (Over.mk p)
    let g : z ⟶ y := (Over.homMk r hrp).op
    have hp : p b = SimplexCategory.const _ _ a := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (if_pos rfl)))
    have hz : Eq₁ (from' z) := hcell _ _ fun c ↦ (Nat.not_lt_zero _ ((c b).isLt.trans_eq hl)).elim
    have he : from' z ≫ g = from' y := Quiver.Hom.unop_inj (Over.OverMorphism.ext hrp)
    show Eq₁ (from' y)
    rw [← he]
    exact (isEquivalenceEdge_comp_iff_of_left hF s _ g hz).1 (hA g b a hp)
  -- arrows from the identity
  have hC : ∀ y, Eq₁ (from' y) := fun y ↦ hcell _ _ fun c ↦ by
    let y' : (Over (one n))ᵒᵖ := op (Over.mk (MultiSimplex.cellMap c ≫ y.unop.hom))
    let g : y ⟶ y' := (Over.homMk (MultiSimplex.cellMap c) rfl).op
    have hg : Eq₁ g := hinert g fun i j ↦ by
      show ((SimplexCategory.mkOfSucc (c i)).toOrderHom (Fin.succ (n := 1) j) : ℕ) = _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    refine (isEquivalenceEdge_comp_iff_of_right hF s (from' y) g hg).2 ?_
    have he : from' y ≫ g = from' y' := Quiver.Hom.unop_inj (Over.OverMorphism.ext rfl)
    show Eq₁ (from' y ≫ g)
    rw [he]
    by_cases h : ∃ b a, y'.unop.hom b = SimplexCategory.const _ _ a
    · obtain ⟨b, a, h⟩ := h
      exact hB y' b a h
    · have hid : y'.unop.hom = 𝟙 (one n) := funext fun b ↦
        (SimplexCategory.eq_id_or_const_of_one (y'.unop.hom b)).resolve_right fun ⟨a, ha⟩ ↦
          h ⟨b, a, ha⟩
      refine hinert _ ?_
      show IsInert y'.unop.hom
      rw [hid]
      exact fun i j ↦ rfl
  intro e _ _
  obtain ⟨y, y', f, rfl⟩ := e.mk₁_surjective
  have he : from' y ≫ f = from' y' := Quiver.Hom.unop_inj (Over.OverMorphism.ext (Over.w f.unop))
  refine (isEquivalenceEdge_comp_iff_of_left hF s (from' y) f (hC y)).2 ?_
  rw [he]
  exact hC y'

end NerveSection

namespace SymmetricMonoidalQuasicategory

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : SegalGamma}

/-- An edge of a value of the diagrams of powers is an equivalence when it is one at all unit
cells. -/
theorem isEquivalenceEdge_gridDiagram_of_cells (S : SymmetricMonoidalQuasicategory.{u})
    (m : SegalGamma) (l : MultiSimplex n) {w : (((S.gridDiagram n).obj m).obj (op l)) _⦋1⦌}
    (h : ∀ c : Cell l, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((((S.gridDiagram n).obj m).map (MultiSimplex.cellMap c).op).app _ w))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' w) := by
  obtain ⟨E, hE⟩ := exists_enMonoidal_of_segal (a := SegalGamma.mk m.card)
    (fun β : Fin m.card ↦ SegalGamma.proj m.card β) (fun _ _ ↦ S.isQuasicategory _)
    (S.segal_gridDiagram m.card) (S.underlyingEn n) rfl
  have key : ∀ (D : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}), E.diagram = D → ∀ (w : (D.obj (op l)) _⦋1⦌),
      (∀ c : Cell l, SSet.IsEquivalenceEdge_o
        (SSet.Edge.mk' ((D.map (MultiSimplex.cellMap c).op).app _ w))) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' w) := by
    rintro _ rfl w h
    exact E.isEquivalenceEdge_of_cells l h
  exact key _ hE w h

variable {v : MultiSimplex (n + 1)}

/-- At the unit cube a point is cocartesian when its restrictions collapsing a direction are. -/
theorem isCocartesianObject_of_boundary (hv : ∀ b : Fin n, v b.castSucc = ⦋1⦌)
    (x : ((S.moritaGamma n).obj (m, op v)) _⦋0⦌)
    (h : ∀ (b : Fin n) (a : Fin ((v b.castSucc).len + 1)),
      IsCocartesianObject (((S.moritaGamma n).map
        ((𝟙 m, Quiver.Hom.op (X := v) (Y := v)
          (Function.update (𝟙 v) b.castSucc (SimplexCategory.const _ _ a))) :
          (m, op v) ⟶ (m, op v))).app (op ⦋0⦌) x)) :
    IsCocartesianObject x := fun i ↦ by
  classical
  refine NerveSection.isAlgebra_top_of_boundary (funext hv) (fun _ ↦ S.isQuasicategory _)
    (fun l _ hw ↦ S.isEquivalenceEdge_gridDiagram_of_cells m l hw) _ (x.2.1 i 0) fun b a e ↦ ?_
  let g : v ⟶ v := Function.update (𝟙 v) b.castSucc (SimplexCategory.const _ _ a)
  have hlast : (g (Fin.last n)).toOrderHom i = i := by
    have : g (Fin.last n) = 𝟙 _ := Function.update_of_ne (Fin.castSucc_lt_last b).ne' _ _
    rw [this]
    rfl
  have hg : (firstIndices n).map g =
      Function.update (𝟙 ((firstIndices n).obj v)) b (SimplexCategory.const _ _ a) :=
    funext fun j ↦ by
      show g j.castSucc = _
      by_cases hj : j = b
      · subst hj
        exact (Function.update_self _ _ _).trans
          (Function.update_self (β := fun l ↦ (firstIndices n).obj v l ⟶ (firstIndices n).obj v l)
            j (SimplexCategory.const _ _ a) (𝟙 ((firstIndices n).obj v))).symm
      · exact (Function.update_of_ne (fun h ↦ hj (Fin.castSucc_inj.1 h)) _ _).trans
          (Function.update_of_ne (β := fun l ↦ (firstIndices n).obj v l ⟶ (firstIndices n).obj v l)
            hj (SimplexCategory.const _ _ a) (𝟙 ((firstIndices n).obj v))).symm
  have hx := h b a i e (isStronglyCocartesian_forget_op _ _) trivial
  have key : ∀ (φ : (S.gridDiagram n).obj m ⟶ (S.gridDiagram n).obj m)
      (p : Fin ((v (Fin.last n)).len + 1))
      (g' : (firstIndices n).obj v ⟶ (firstIndices n).obj v), φ = 𝟙 _ → p = i →
      g' = Function.update (𝟙 ((firstIndices n).obj v)) b (SimplexCategory.const _ _ a) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((((x.1.atVertex p 0).push φ).pullback (nerveMap (Over.map g').op)).app (m := op ⦋1⦌) e)) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((x.1.atVertex i 0).app (m := op ⦋1⦌)
        (e ⋙ (Over.map (Function.update (𝟙 ((firstIndices n).obj v)) b
          (SimplexCategory.const _ _ a))).op))) := by
    rintro φ p g' rfl rfl rfl hp
    exact hp
  refine key _ _ _ ((S.gridDiagram n).map_id m) hlast hg ?_
  exact SSet.isEquivalenceEdge_of_edge_eq
    (congrArg (fun t : NerveSection _ _ ↦ t.app (m := op ⦋1⦌) e)
      (atVertex_transport_eq x.1 ((S.gridDiagram n).map (𝟙 m)) g i 0)) hx

end SymmetricMonoidalQuasicategory

end Canon
