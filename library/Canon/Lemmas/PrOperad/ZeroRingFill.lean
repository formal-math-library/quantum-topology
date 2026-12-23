/-
Lifts to families of locally presentable linear categories over the zero ring.
-/
import Canon.Lemmas.PrOperad.ZeroRing

/-!
# Lifting maps over the zero ring

Over the zero ring a simplex of `PrTensor.PrOp k` is determined by its edges, and families and
morphisms over a chain of pointed finite sets fill a simplex.

* `PrTensor.PrOp.exists_lift`: a map on a simplicial subset with all vertices extends over any
  extension of its map to pointed finite sets.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat
open FactorizationHomology.Bridge

noncomputable section

namespace PrTensor.PrOp

variable {k : Type w} [CommRing k]

/-- The morphism of families of an edge. -/
def edgeArr (E : (PrOp.{w} k) _⦋1⦌) : Arr k :=
  (orderData E).arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2))

/-- The morphism between two vertices of a simplex is that of the edge between them. -/
theorem arr_eq_edgeArr {m : ℕ} (S : (PrOp.{w} k) _⦋m⦌) {i j : ULift.{w + 1} (Fin (m + 1))}
    (h : i ≤ j) :
    (orderData S).arr h =
      edgeArr ((PrOp.{w} k).map (SimplexCategory.mkOfLe i.down j.down h).op S) := by
  rw [edgeArr, orderData_map]
  rfl

/-- The arrow of pointed finite sets at an edge. -/
def edgeArrow {L : SSet.{w + 2}} (τ : L ⟶ NFin.{w + 2}) (e : L _⦋1⦌) : Arrow FinPtd.{w + 2} :=
  Arrow.mk ((τ.app _ e : ComposableArrows FinPtd.{w + 2} 1).map
    (homOfLE (Fin.zero_le (1 : Fin 2))))

/-- The morphism between two vertices of a chain is that of the edge between them. -/
theorem edgeArrow_map {L : SSet.{w + 2}} (τ : L ⟶ NFin.{w + 2}) {m : ℕ} (x : L _⦋m⦌)
    {i j : Fin (m + 1)} (h : i ≤ j) :
    edgeArrow τ (L.map (SimplexCategory.mkOfLe i j h).op x) =
      Arrow.mk ((τ.app _ x : ComposableArrows FinPtd.{w + 2} m).map (homOfLE h)) := by
  refine (congrArg (fun G : ComposableArrows FinPtd.{w + 2} 1 =>
    Arrow.mk (G.map (homOfLE (Fin.zero_le (1 : Fin 2)))))
    (NatTrans.naturality_apply τ (SimplexCategory.mkOfLe i j h).op x)).trans ?_
  rfl

omit [CommRing k] in
/-- Arrows equal to those of a chain compose as in the chain. -/
theorem comp_eq_of_arrow_mk_eq {D : Type*} [Category D] {m : ℕ} (G : ComposableArrows D m)
    {i j l : Fin (m + 1)} (h : i ≤ j) (h' : j ≤ l) {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z}
    {x : X ⟶ Z} (hu : Arrow.mk u = Arrow.mk (G.map (homOfLE h)))
    (hv : Arrow.mk v = Arrow.mk (G.map (homOfLE h')))
    (hx : Arrow.mk x = Arrow.mk (G.map (homOfLE (h.trans h')))) : x = u ≫ v := by
  obtain ⟨rfl, rfl, e₁⟩ := (Arrow.mk_eq_mk_iff _ _).1 hu
  obtain ⟨_, rfl, e₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 hv
  obtain ⟨_, _, e₃⟩ := (Arrow.mk_eq_mk_iff _ _).1 hx
  simp [e₁, e₂, e₃, ← G.map_comp]

variable [Subsingleton k]

/-- Morphisms of families at the edges, over the arrows of pointed finite sets and trivial at
degenerate edges, are those of a map. -/
theorem exists_map_of_edges {L : SSet.{w + 2}} (τ : L ⟶ NFin.{w + 2})
    (obj : L _⦋0⦌ → PrOp.Fam.{w} k) (A : L _⦋1⦌ → Arr k)
    (hsrc : ∀ e, (A e).src = obj (L.δ 1 e)) (htgt : ∀ e, (A e).tgt = obj (L.δ 0 e))
    (hid : ∀ a, A (L.σ 0 a) = ⟨obj a, obj a, 𝟙 _⟩)
    (hA : ∀ e, Fam.indexArrow (A e) = edgeArrow τ e) :
    ∃ F : L ⟶ PrOp.{w} k, F ≫ proj k = τ ∧ ∀ e, edgeArr (F.app _ e) = A e := by
  let v : ∀ {m : ℕ}, L _⦋m⦌ → Fin (m + 1) → L _⦋0⦌ := fun x i =>
    L.map (SimplexCategory.const ⦋0⦌ _ i).op x
  let ed : ∀ {m : ℕ} (x : L _⦋m⦌) (i j : Fin (m + 1)), i ≤ j → L _⦋1⦌ := fun x i j h =>
    L.map (SimplexCategory.mkOfLe i j h).op x
  have hv : ∀ {m : ℕ} (x : L _⦋m⦌) {i j : Fin (m + 1)} (h : i ≤ j),
      L.δ 1 (ed x i j h) = v x i ∧ L.δ 0 (ed x i j h) = v x j := by
    intro m x i j h
    constructor
    all_goals
      refine (Functor.map_comp_apply L _ _ x).symm.trans (congrArg (fun g => L.map g x) ?_)
      rw [← op_comp]
      congr 1
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))
  let hom : ∀ {m : ℕ} (x : L _⦋m⦌) (i j : Fin (m + 1)), i ≤ j → (obj (v x i) ⟶ obj (v x j)) :=
    fun x i j h => eqToHom ((hsrc _).trans (congrArg obj (hv x h).1)).symm ≫ (A (ed x i j h)).hom ≫
      eqToHom ((htgt _).trans (congrArg obj (hv x h).2))
  have homArr : ∀ {m : ℕ} (x : L _⦋m⦌) (i j : Fin (m + 1)) (h : i ≤ j),
      (⟨obj (v x i), obj (v x j), hom x i j h⟩ : Arr k) = A (ed x i j h) :=
    fun x i j h => Arr.mk_eqToHom_comp _ _ _
  clear_value hom
  have hfid : ∀ {m : ℕ} (x : L _⦋m⦌) (i : Fin (m + 1)), hom x i i le_rfl = 𝟙 _ := by
    intro m x i
    refine Arr.hom_eq_of_eq ((homArr x i i le_rfl).trans ((congrArg A ?_).trans (hid (v x i))))
    refine Eq.trans (congrArg (fun g : ⦋1⦌ ⟶ ⦋m⦌ => L.map g.op x) ?_)
      (Functor.map_comp_apply L _ _ x)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))
  have hindex : ∀ {m : ℕ} (x : L _⦋m⦌) (i j : Fin (m + 1)) (h : i ≤ j),
      Arrow.mk ((Fam.indexFunctor k).map (hom x i j h)) =
        Arrow.mk ((τ.app _ x : ComposableArrows FinPtd.{w + 2} m).map (homOfLE h)) :=
    fun x i j h => (congrArg Fam.indexArrow (homArr x i j h)).trans
      ((hA _).trans (edgeArrow_map τ x h))
  have hcomp : ∀ {m : ℕ} (x : L _⦋m⦌) {i j l} (h : i ≤ j) (h' : j ≤ l),
      Fam.Hom.index (hom x i l (h.trans h')) = Fam.Hom.index (hom x i j h ≫ hom x j l h') := by
    intro m x i j l h h'
    have key : (Fam.indexFunctor k).map (hom x i l (h.trans h')) =
        (Fam.indexFunctor k).map (hom x i j h ≫ hom x j l h') :=
      (comp_eq_of_arrow_mk_eq _ h h' (hindex x i j h) (hindex x j l h')
        (hindex x i l (h.trans h'))).trans ((Fam.indexFunctor k).map_comp _ _).symm
    exact key
  let app : ∀ {m : ℕ}, L _⦋m⦌ → (PrOp.{w} k) _⦋m⦌ := fun x =>
    OrderData.toFunctor (fill (fun i => obj (v x i)) (hom x) (hfid x) (hcomp x))
  have harr : ∀ {m : ℕ} (x : L _⦋m⦌) {i j : ULift.{w + 1} (Fin (m + 1))} (h : i ≤ j),
      (orderData (app x)).arr h = A (ed x i.down j.down h) := fun x i j h =>
    (congrArg (fun D : OrderData k _ => D.arr h) (OrderData.ofFunctor_toFunctor _)).trans
      (homArr x _ _ _)
  refine ⟨⟨fun d => ↾fun x => app (m := d.unop.len) x, fun d d' f => ?_⟩, ?_, fun e => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => simplex_ext fun i j h => ?_
    change (orderData (app (L.map f x))).arr h =
      (orderData ((PrOp.{w} k).map f.unop.op (app (m := d.unop.len) x))).arr h
    rw [harr, orderData_map]
    refine (congrArg A ?_).trans (harr (m := d.unop.len) x
      (i := ⟨f.unop.toOrderHom i.down⟩) (j := ⟨f.unop.toOrderHom j.down⟩)
      (f.unop.toOrderHom.monotone h)).symm
    refine (Functor.map_comp_apply L f _ x).symm.trans (congrArg (fun g => L.map g x) ?_)
    refine Quiver.Hom.unop_inj ?_
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨⟨m⟩⟩ := d
    refine CategoryTheory.Functor.ext (fun i => ((Arrow.mk_eq_mk_iff _ _).1
      ((mk_map_proj_app (app x) (le_refl i)).trans ((congrArg Fam.indexArrow (harr x _)).trans
        ((hA _).trans (edgeArrow_map τ x le_rfl))))).1) fun i j f => ?_
    rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _]
    exact ((Arrow.mk_eq_mk_iff _ _).1 ((mk_map_proj_app (app x) (leOfHom f)).trans
      ((congrArg Fam.indexArrow (harr x _)).trans
        ((hA _).trans (edgeArrow_map τ x (leOfHom f)))))).2.2
  · refine (harr e (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2))).trans (congrArg A ?_)
    change L.map (SimplexCategory.mkOfLe (0 : Fin 2) 1 _).op e = e
    rw [show SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le (1 : Fin 2)) = 𝟙 ⦋1⦌ from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl)),
      op_id, Functor.map_id_apply]

/-- Two maps with the same morphisms at the edges are equal. -/
theorem map_ext {L : SSet.{w + 2}} {F G : L ⟶ PrOp.{w} k}
    (h : ∀ e, edgeArr (F.app _ e) = edgeArr (G.app _ e)) : F = G := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨⟨m⟩⟩ := d
  refine simplex_ext fun i j hij => ?_
  rw [arr_eq_edgeArr, arr_eq_edgeArr, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact h _

/-- **Extension.**  A map on a simplicial set with all the vertices of `L` extends to `L` over
any extension of its map to pointed finite sets. -/
theorem exists_lift {K L : SSet.{w + 2}} (i : K ⟶ L)
    (hi₀ : Function.Bijective (i.app (op ⦋0⦌))) (hi₁ : Function.Injective (i.app (op ⦋1⦌)))
    (σ : K ⟶ PrOp.{w} k) (τ : L ⟶ NFin.{w + 2}) (hσ : σ ≫ proj k = i ≫ τ) :
    ∃ F : L ⟶ PrOp.{w} k, i ≫ F = σ ∧ F ≫ proj k = τ := by
  classical
  let v : L _⦋0⦌ → K _⦋0⦌ := Function.surjInv hi₀.2
  have hv : ∀ a, i.app _ (v a) = a := Function.surjInv_eq hi₀.2
  have hv' : ∀ a, v (i.app _ a) = a := fun a => hi₀.1 (hv _)
  let obj : L _⦋0⦌ → PrOp.Fam.{w} k := fun a => (orderData (σ.app _ (v a))).obj ⟨0⟩
  have hcard : ∀ a, FinPtd.of.{w + 2} (obj a).1 =
      (τ.app _ a : ComposableArrows FinPtd.{w + 2} 0).obj 0 := fun a =>
    (congrArg (fun G : ComposableArrows FinPtd.{w + 2} 0 => G.obj 0)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (v a)) hσ)).trans
      (congrArg (fun b => (τ.app _ b : ComposableArrows FinPtd.{w + 2} 0).obj 0) (hv a))
  have hend : ∀ (e : L _⦋1⦌) (l : Fin 2),
      (τ.app _ (L.δ l e) : ComposableArrows FinPtd.{w + 2} 0).obj 0 =
        (τ.app _ e : ComposableArrows FinPtd.{w + 2} 1).obj (l.succAbove 0) := fun e l =>
    congrArg (fun G : ComposableArrows FinPtd.{w + 2} 0 => G.obj 0)
      (NatTrans.naturality_apply τ (SimplexCategory.δ l).op e)
  have hex : ∀ e : L _⦋1⦌, ∃ A : Arr k, A.src = obj (L.δ 1 e) ∧ A.tgt = obj (L.δ 0 e) ∧
      Fam.indexArrow A = edgeArrow τ e ∧ ∀ e', i.app _ e' = e → A = edgeArr (σ.app _ e') := by
    intro e
    by_cases h : ∃ e', i.app _ e' = e
    · obtain ⟨e', rfl⟩ := h
      have key : ∀ l : Fin 2, (edgeArr (σ.app _ e') : Arr k) = edgeArr (σ.app _ e') ∧
          (orderData (σ.app _ e')).obj ⟨l.succAbove 0⟩ = obj (L.δ l (i.app _ e')) := fun l => by
        refine ⟨rfl, ?_⟩
        change _ = (orderData (σ.app _ (v (L.δ l (i.app _ e'))))).obj ⟨0⟩
        rw [← SSet.δ_naturality_apply i l e', hv', SSet.δ_naturality_apply σ l e']
        exact (congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 1)) => D.obj ⟨0⟩)
          (orderData_map (SimplexCategory.δ l) (σ.app _ e'))).symm
      refine ⟨edgeArr (σ.app _ e'), (key 1).2, (key 0).2, ?_, fun e'' he => by rw [hi₁ he]⟩
      refine (mk_map_proj_app (σ.app _ e') (Fin.zero_le (1 : Fin 2))).symm.trans ?_
      exact congrArg (fun φ => Arrow.mk ((φ.app (op ⦋1⦌) e' : ComposableArrows FinPtd.{w + 2} 1).map
        (homOfLE (Fin.zero_le (1 : Fin 2))))) hσ
    · have p := (hcard (L.δ 1 e)).trans (hend e 1)
      have q := (hcard (L.δ 0 e)).trans (hend e 0)
      obtain ⟨f, hf⟩ := Fam.exists_hom (obj (L.δ 1 e)) (obj (L.δ 0 e))
        (eqToHom p ≫ (τ.app _ e : ComposableArrows FinPtd.{w + 2} 1).map
          (homOfLE (Fin.zero_le (1 : Fin 2))) ≫ eqToHom q.symm)
      exact ⟨⟨_, _, f⟩, rfl, rfl, Arrow.ext p q hf, fun e' he => absurd ⟨e', he⟩ h⟩
  choose A hsrc htgt hA himage using hex
  have hid : ∀ a, A (L.σ 0 a) = ⟨obj a, obj a, 𝟙 _⟩ := fun a => by
    rw [himage _ (K.σ 0 (v a)) ((SSet.σ_naturality_apply i 0 (v a)).trans
      (congrArg (L.σ 0) (hv a))), SSet.σ_naturality_apply σ 0 (v a)]
    unfold edgeArr
    refine (congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 2)) => D.arr (i := ⟨0⟩) (j := ⟨1⟩)
      (Fin.zero_le (1 : Fin 2))) (orderData_map (SimplexCategory.σ (0 : Fin 1))
        (σ.app _ (v a)))).trans ?_
    exact congrArg (Arr.mk _ _) ((orderData (σ.app _ (v a))).map_refl ⟨0⟩)
  obtain ⟨F, hF, hFe⟩ := exists_map_of_edges τ obj A hsrc htgt hid hA
  exact ⟨F, map_ext fun e => (hFe _).trans (himage _ e rfl), hF⟩

end PrTensor.PrOp

end
