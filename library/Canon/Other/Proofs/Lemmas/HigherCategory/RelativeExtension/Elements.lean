import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Deformation
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# The simplices over the last object of a simplex

The simplices of a slice over `ρ`, and `ρ` itself, are simplices over the object of the last
vertex of `ρ`, naturally in the slice.

## Main definitions

* `Canon.RelativeExtension.joinEl`
* `Canon.RelativeExtension.topEl`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  (p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)) {P : X _⦋0⦌ → Prop} {n : ℕ}

theorem mk_congr {c : I} {m : SimplexCategoryᵒᵖ} {σ σ' : X.obj m} (e : σ = σ')
    (φ : (baseChain p σ).obj (Fin.last m.unop.len) ⟶ c)
    (φ' : (baseChain p σ').obj (Fin.last m.unop.len) ⟶ c)
    (h : φ = eqToHom (by rw [e]) ≫ φ') : mk p σ φ = mk p σ' φ' := by
  subst e
  rw [h, eqToHom_refl, Category.id_comp]

theorem exists_restrictHom_eq_eqToHom_of_fixed {a : SimplexCategory} (g : a ⟶ a)
    (hg : g ≫ g = g) (σ : X.obj (op a)) (hσ : X.map g.op σ = σ) :
    ∃ q, restrictHom p g.op σ = eqToHom q := by
  set b := baseChain p σ with hb
  have hb' : b.whiskerLeft g.toOrderHom.monotone.functor = b :=
    ((baseChain_map p g.op σ).symm.trans (congrArg (baseChain p) hσ)).trans hb.symm
  obtain ⟨q, hq⟩ : ∃ q, b.map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last a.len)))) =
      eqToHom q := by
    have key : ∀ (b' : ComposableArrows I a.len), b' = b →
        ∀ {i j : Fin (a.len + 1)} (f : i ⟶ j), (∃ q, b'.map f = eqToHom q) →
          ∃ q, b.map f = eqToHom q := by
      rintro _ rfl i j f h
      exact h
    refine key _ hb' _ ?_
    have key' : ∀ {i j : Fin (a.len + 1)} (f : i ⟶ j), i = j → ∃ q, b.map f = eqToHom q := by
      rintro i _ f rfl
      exact ⟨rfl, (congrArg b.map (Subsingleton.elim f (𝟙 i))).trans (b.map_id i)⟩
    refine key' _ ?_
    exact congrArg (fun f : a ⟶ a ↦ f.toOrderHom (Fin.last a.len)) hg
  exact ⟨_, (congrArg (eqToHom _ ≫ ·) hq).trans (eqToHom_trans _ _)⟩

theorem map_eq_self_of_fixed {c : I} {a : SimplexCategory} (g : a ⟶ a) (hg : g ≫ g = g)
    (x : (over p c : SSet.{u}).obj (op a)) (hx : X.map g.op (under x) = under x) :
    (over p c : SSet.{u}).map g.op x = x := by
  obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = mk p σ φ := ⟨_, _, eq_mk x⟩
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom_of_fixed p g hg σ hx
  exact (map_mk _ _ _).trans (mk_congr p hx _ _ (congrArg (· ≫ φ) hq))

/-- Simplices over an object agree if they lie over the same simplex and agree on a face through
the last vertex. -/
theorem ext_of_last {c : I} {a b : SimplexCategory} (g : b ⟶ a)
    (hg : g.toOrderHom (Fin.last b.len) = Fin.last a.len) {x y : (over p c : SSet.{u}).obj (op a)}
    (h : under x = under y)
    (h' : (over p c : SSet.{u}).map g.op x = (over p c : SSet.{u}).map g.op y) : x = y := by
  obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = mk p σ φ := ⟨_, _, eq_mk x⟩
  obtain ⟨σ', φ', rfl⟩ : ∃ σ φ, y = mk p σ φ := ⟨_, _, eq_mk y⟩
  obtain rfl : σ = σ' := h
  rw [map_mk, map_mk] at h'
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p g.op σ hg
  have key : ∀ {z w : (over p c : SSet.{u}).obj (op b)}, z = w →
      HEq (lastHom z) (lastHom w) := by rintro z _ rfl; rfl
  have e := key h'
  rw [lastHom_mk, lastHom_mk, hq] at e
  exact congrArg (mk p σ) ((cancel_epi (eqToHom q)).1 (eq_of_heq e))

variable {p} (ρ : X _⦋n⦌)

/-- The object of the last vertex of a simplex. -/
abbrev lastObj (p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)) (ρ : X _⦋n⦌) : I :=
  (baseChain p ρ).obj (Fin.last n)

variable (p) in
/-- A simplex over the object of its last vertex. -/
def topEl : (over p (lastObj p ρ) : SSet.{u}) _⦋n⦌ :=
  mk p ρ (𝟙 _)

theorem right_last (a : SimplexCategory) :
    (rightIncl n a).toOrderHom (Fin.last n) = Fin.last (joinObj n a).len :=
  Fin.ext (show a.len + 1 + n = a.len + n + 1 by omega)

variable {ρ} in
theorem lastObj_eq {a : SimplexCategoryᵒᵖ} (κ : (overSimplex P ρ : SSet.{u}).obj a) :
    (baseChain p κ.1).obj (Fin.last _) = lastObj p ρ := by
  conv_rhs => rw [lastObj, ← κ.2.1]
  refine Eq.trans ?_ (Functor.congr_obj (baseChain_map p (rightIncl n a.unop).op κ.1)
    (Fin.last n)).symm
  exact congrArg (baseChain p κ.1).obj (right_last a.unop).symm

variable (p P) in
/-- A simplex of a slice over the object of the last vertex. -/
def joinEl {a : SimplexCategoryᵒᵖ} (κ : (overSimplex P ρ : SSet.{u}).obj a) :
    (over p (lastObj p ρ) : SSet.{u}).obj (op (joinObj n a.unop)) :=
  mk p κ.1 (eqToHom (lastObj_eq κ))

theorem rightIncl_joinEl {a : SimplexCategoryᵒᵖ} (κ : (overSimplex P ρ : SSet.{u}).obj a) :
    (over p (lastObj p ρ) : SSet.{u}).map (rightIncl n a.unop).op (joinEl p P ρ κ) =
      topEl p ρ := by
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p (rightIncl n a.unop).op κ.1
    (right_last a.unop)
  refine (map_mk _ _ _).trans (mk_congr p κ.2.1 _ _ ?_)
  rw [Category.comp_id]
  exact (congrArg (· ≫ eqToHom _) hq).trans (eqToHom_trans _ _)

theorem map_joinEl {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b)
    (κ : (overSimplex P ρ : SSet.{u}).obj a) :
    (over p (lastObj p ρ) : SSet.{u}).map (joinMap n g.unop).op (joinEl p P ρ κ) =
      joinEl p P ρ ((overSimplex P ρ : SSet.{u}).map g κ) := by
  refine ext_of_last p (rightIncl n b.unop) (right_last b.unop) rfl ?_
  rw [← (over p (lastObj p ρ) : SSet.{u}).map_comp_apply, ← op_comp, rightIncl_comp,
    rightIncl_joinEl]
  exact (rightIncl_joinEl ρ _).symm

theorem collapseAt_idem (j : Fin n) : collapseAt j ≫ collapseAt j = collapseAt j :=
  hom_ext fun i ↦ by
    show (collapseAt j).toOrderHom ((collapseAt j).toOrderHom i) = _
    refine collapseAt_of_ne ?_
    by_cases h : i = j.succ
    · rw [h, collapseAt_succ]
      exact (Fin.castSucc_lt_succ (i := j)).ne
    · rwa [collapseAt_of_ne h]

theorem collapseAt_braid (i j : Fin n) : collapseAt i ≫ collapseAt j ≫ collapseAt i =
    collapseAt j ≫ collapseAt i ≫ collapseAt j :=
  hom_ext fun x ↦ by
    show (collapseAt i).toOrderHom ((collapseAt j).toOrderHom ((collapseAt i).toOrderHom x)) =
      (collapseAt j).toOrderHom ((collapseAt i).toOrderHom ((collapseAt j).toOrderHom x))
    have h : ∀ (k : Fin n) (y : Fin (n + 1)), ((collapseAt k).toOrderHom y : ℕ) =
        if (y : ℕ) = k + 1 then (k : ℕ) else y := fun k y ↦ by
      by_cases hy : y = k.succ
      · rw [hy, collapseAt_succ, if_pos (Fin.val_succ k), Fin.val_castSucc]
      · rw [collapseAt_of_ne hy, if_neg fun e ↦ hy (Fin.ext (e.trans (Fin.val_succ k).symm))]
    refine Fin.ext ?_
    simp only [h]
    split_ifs <;> omega

theorem rightMap_idem (j : Fin n) (a : SimplexCategory) :
    rightMap (collapseAt j) a ≫ rightMap (collapseAt j) a = rightMap (collapseAt j) a := by
  rw [rightMap_comp, collapseAt_idem]

theorem rightMap_braid (i j : Fin n) (a : SimplexCategory) :
    rightMap (collapseAt i) a ≫ rightMap (collapseAt j) a ≫ rightMap (collapseAt i) a =
      rightMap (collapseAt j) a ≫ rightMap (collapseAt i) a ≫ rightMap (collapseAt j) a := by
  rw [rightMap_comp, rightMap_comp, rightMap_comp, rightMap_comp, collapseAt_braid]

theorem map_rightMap_joinEl {a : SimplexCategoryᵒᵖ} (κ : (overSimplex P ρ : SSet.{u}).obj a)
    (j : Fin n) (h : X.map (rightMap (collapseAt j) a.unop).op κ.1 = κ.1) :
    (over p (lastObj p ρ) : SSet.{u}).map (rightMap (collapseAt j) a.unop).op (joinEl p P ρ κ) =
      joinEl p P ρ κ :=
  map_eq_self_of_fixed p _ (rightMap_idem j a.unop) _ h

theorem map_collapseAt_topEl (j : Fin n) (h : X.map (collapseAt j).op ρ = ρ) :
    (over p (lastObj p ρ) : SSet.{u}).map (collapseAt j).op (topEl p ρ) = topEl p ρ :=
  map_eq_self_of_fixed p _ (collapseAt_idem j) _ h

/-- A simplex of a slice fixed by a collapse lies over a simplex fixed by it. -/
theorem map_collapseAt_of_fixed {a : SimplexCategoryᵒᵖ} (κ : (overSimplex P ρ : SSet.{u}).obj a)
    (j : Fin n) (h : X.map (rightMap (collapseAt j) a.unop).op κ.1 = κ.1) :
    X.map (collapseAt j).op ρ = ρ := by
  refine (congrArg (X.map (collapseAt j).op) κ.2.1.symm).trans ?_
  refine (map_op_map_op (collapseAt j) (rightIncl n a.unop) κ.1).trans ?_
  rw [← rightIncl_rightMap]
  refine (map_op_map_op (rightIncl n a.unop) (rightMap (collapseAt j) a.unop) κ.1).symm.trans ?_
  rw [h]
  exact κ.2.1

end Canon.RelativeExtension
