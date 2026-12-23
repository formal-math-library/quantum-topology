import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Attach
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.InnerExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Products.Basic

/-!
# Extending sections across a cut simplex

Let `c` be a vertex of `Δ[b]`. The chains of a category times `Δ[b]` lying on one side of `c`,
together with any subcomplex of a further simplex of parameters, generate all chains under inner
horns: a chain crossing `c` pairs with the one that visits `c` at the crossing. So sections of a
diagram of quasicategories over these extend to the whole product.

## Main results

* `Canon.NerveSection.exists_extension_cut`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd)
open scoped CategoryTheory.Prod

universe u

namespace Canon.NerveSection

variable {D : Type} [SmallCategory D] {b q : ℕ}

/-- The monotone map underlying a simplex of a standard simplex, as a functor. -/
abbrev simplexFunctor {k : SimplexCategoryᵒᵖ} (y : (Δ[b] : SSet.{0}).obj k) :
    Fin (k.unop.len + 1) ⥤ Fin (b + 1) :=
  (SSet.stdSimplex.objEquiv y).toOrderHom.monotone.functor

/-- The simplex of a standard simplex given by a functor between the linear orders. -/
abbrev functorSimplex {k : SimplexCategoryᵒᵖ} (y : Fin (k.unop.len + 1) ⥤ Fin (b + 1)) :
    (Δ[b] : SSet.{0}).obj k :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (a := k.unop) (b := ⦋b⦌)
    ⟨y.obj, y.monotone⟩)

/-- The nerve of a product with two linear orders, as a product with two simplices. -/
def cutProductTo : nerve ((D × Fin (b + 1)) × Fin (q + 1)) ⟶
    (nerve D ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0}) where
  app k := ↾fun x ↦
    (((show ComposableArrows _ k.unop.len from x) ⋙
        CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _,
      functorSimplex ((show ComposableArrows _ k.unop.len from x) ⋙
        CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _)),
      functorSimplex ((show ComposableArrows _ k.unop.len from x) ⋙
        CategoryTheory.Prod.snd _ _))

/-- The product with two simplices, as the nerve of a product with two linear orders. -/
def cutProductOf : (nerve D ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0}) ⟶
    nerve ((D × Fin (b + 1)) × Fin (q + 1)) where
  app k := ↾fun z ↦
    ((show ComposableArrows D k.unop.len from z.1.1).prod' (simplexFunctor z.1.2)).prod'
      (simplexFunctor z.2)

theorem cutProductTo_app_cutProductOf {k : SimplexCategoryᵒᵖ}
    (z : ((nerve D ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0})).obj k) :
    cutProductTo.app k (cutProductOf.app k z) = z := by
  obtain ⟨⟨x, y⟩, w⟩ := z
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rfl
  · refine SSet.stdSimplex.objEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · refine SSet.stdSimplex.objEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The chains lying on one side of a vertex. -/
def cutPart (D : Type) [SmallCategory D] {b : ℕ} (c : Fin (b + 1)) :
    (nerve D ⊗ (Δ[b] : SSet.{0})).Subcomplex where
  obj k := {z | (∀ i : Fin (k.unop.len + 1), (simplexFunctor z.2).obj i ≤ c) ∨
    ∀ i : Fin (k.unop.len + 1), c ≤ (simplexFunctor z.2).obj i}
  map g _ hz := hz.imp (fun h i ↦ h (g.unop.toOrderHom i)) fun h i ↦ h (g.unop.toOrderHom i)

open Classical in
/-- The arrow moving an object before the cut to the cut. -/
noncomputable def toCut (c : Fin (b + 1)) (x : (D × Fin (b + 1)) × Fin (q + 1)) :
    Arrow ((D × Fin (b + 1)) × Fin (q + 1)) :=
  if h : x.1.2 ≤ c then
    Arrow.mk (Y := ((x.1.1, c), x.2)) ((𝟙 x.1.1 ×ₘ homOfLE h) ×ₘ 𝟙 x.2)
  else Arrow.mk (𝟙 x)

/-- Chains crossing the cut pair by visiting it. -/
theorem data_cut (c : Fin (b + 1)) (K : (Δ[q] : SSet.{0}).Subcomplex) :
    NerveReflection.Data (fun x : (D × Fin (b + 1)) × Fin (q + 1) ↦ c ≤ x.1.2) (toCut c)
      (((cutPart D c).unionProd K).preimage (cutProductTo (D := D) (b := b) (q := q))) ⊤ where
  mem_of_hom f h := h.trans f.1.2.le
  exists_reflection {y z} hy hz f := by
    have hy' : y.1.2 ≤ c := (not_le.1 hy).le
    refine ⟨((y.1.1, c), y.2), (𝟙 y.1.1 ×ₘ homOfLE hy') ×ₘ 𝟙 y.2, ⟨le_rfl, fun w hw ↦ ?_⟩,
      dif_pos hy'⟩
    refine ⟨fun g g' h ↦ Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) (Subsingleton.elim _ _),
      fun g ↦ ⟨(g.1.1 ×ₘ homOfLE hw) ×ₘ g.2, Prod.ext (Prod.ext (Category.id_comp _)
        (Subsingleton.elim _ _)) (Subsingleton.elim _ _)⟩⟩
    have := congrArg (fun t ↦ t.1.1) h
    exact ((Category.id_comp _).symm.trans this).trans (Category.id_comp _)
  exists_entry k x _ _ hx := by
    let X : ComposableArrows ((D × Fin (b + 1)) × Fin (q + 1)) k := x
    have h₁ : ¬∀ i, c ≤ (X.obj i).1.2 := fun h ↦ hx (Or.inr ⟨Or.inr h, trivial⟩)
    have h₂ : ¬∀ i, (X.obj i).1.2 ≤ c := fun h ↦ hx (Or.inr ⟨Or.inl h, trivial⟩)
    push Not at h₁ h₂
    obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    have hex : ∃ l, c ≤ (X.obj l).1.2 := ⟨j, hj.le⟩
    classical
    let a := Fin.find (fun l ↦ c ≤ (X.obj l).1.2) hex
    have ha : c ≤ (X.obj a).1.2 := Fin.find_spec hex
    have ha₀ : a ≠ 0 := fun h ↦ by
      rw [h] at ha
      exact (lt_of_le_of_lt (le_trans ha (X.map (homOfLE (Fin.zero_le i))).1.2.le) hi).false
    refine ⟨a.pred ha₀, Fin.find_min hex (Fin.castSucc_pred_lt ha₀), ?_⟩
    rwa [Fin.succ_pred]
  entry_lt k x p _ _ hx hp e := by
    let X : ComposableArrows ((D × Fin (b + 1)) × Fin (q + 1)) k := x
    by_contra hk
    refine hx (Or.inr ⟨Or.inl fun i ↦ ?_, trivial⟩)
    have hlast : p.succ = Fin.last k := Fin.ext (by simp; omega)
    have hc : (X.obj p.succ).1.2 = c := by
      have := congrArg (fun f : Arrow _ ↦ f.right.1.2) e
      rw [toCut, dif_pos (not_le.1 hp.1).le] at this
      exact this
    exact ((X.map (homOfLE ((Fin.le_last i).trans hlast.ge))).1.2.le).trans hc.le
  omit_notMem k x p hxnd _ hx hi := by
    let X : ComposableArrows ((D × Fin (b + 1)) × Fin (q + 1)) (k + 1) := x
    have hy : ¬c ≤ (X.obj p.castSucc.castSucc).1.2 := hi.entry.1
    have e := hi.step
    rw [toCut, dif_pos (not_le.1 hy).le] at e
    have hc : (X.obj p.castSucc.succ).1.2 = c :=
      congrArg (fun f : Arrow _ ↦ f.right.1.2) e
    have hj : (X.obj p.castSucc.succ).2 = (X.obj p.castSucc.castSucc).2 :=
      congrArg (fun f : Arrow _ ↦ f.right.2) e
    rintro (h | ⟨h, -⟩)
    · refine hx (Or.inl ⟨trivial, ?_⟩)
      have hθ : ((cutProductTo (D := D) (b := b) (q := q)).app _ x).2 =
          (Δ[q] : SSet.{0}).σ p.castSucc ((Δ[q] : SSet.{0}).δ p.castSucc.succ
            ((cutProductTo (D := D) (b := b) (q := q)).app _ x).2) := by
        refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ ?_)))
        change (X.obj i).2 = (X.obj (p.castSucc.succ.succAbove (p.castSucc.predAbove i))).2
        by_cases hip : i = p.castSucc.succ
        · subst hip
          rw [Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
          exact hj
        · rw [Fin.succ_succAbove_predAbove hip]
      rw [hθ]
      exact K.map _ h.2
    rcases h with h | h
    · refine hx (Or.inr ⟨Or.inl fun i ↦ ?_, trivial⟩)
      by_cases hip : i = p.castSucc.succ
      · exact (hip ▸ hc).le
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hip
        exact h j
    · refine hy ?_
      have := h p.castSucc
      change c ≤ (X.obj (p.castSucc.succ.succAbove p.castSucc)).1.2 at this
      rwa [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at this
  insert_mem _ _ _ _ _ _ _ := trivial

variable {I : Type} [SmallCategory I] {p : nerve D ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- A section of a diagram of quasicategories on the chains of a category times a simplex which lie
on one side of a vertex, and on a subcomplex of a further simplex of parameters, extends. -/
theorem exists_extension_cut (hF : ∀ i, SSet.Quasicategory (F.obj i)) (c : Fin (b + 1))
    (K : (Δ[q] : SSet.{0}).Subcomplex)
    (s : NerveSection (((cutPart D c).unionProd K).ι ≫
      fst (nerve D ⊗ (Δ[b] : SSet.{0})) (Δ[q] : SSet.{0}) ≫ fst _ _ ≫ p) F) :
    ∃ t : NerveSection (fst (nerve D ⊗ (Δ[b] : SSet.{0})) (Δ[q] : SSet.{0}) ≫ fst _ _ ≫ p) F,
      ∀ {k} (z : ((cutPart D c).unionProd K : SSet).obj k), t.app z.1 = s.app z := by
  let e : nerve ((D × Fin (b + 1)) × Fin (q + 1)) ⟶
      (nerve D ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0}) := cutProductTo
  let φ : (((cutPart D c).unionProd K).preimage e : SSet) ⟶
      ((cutPart D c).unionProd K : SSet) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ e) (by
      rintro k _ ⟨x, rfl⟩
      exact x.2)
  obtain ⟨t, ht⟩ := exists_extension_reflection
    (p := e ≫ fst (nerve D ⊗ (Δ[b] : SSet.{0})) (Δ[q] : SSet.{0}) ≫ fst _ _ ≫ p)
    hF (data_cut c K) le_top (s.pullback φ)
  let ψ : (nerve D ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0}) ⟶
      ((⊤ : (nerve ((D × Fin (b + 1)) × Fin (q + 1))).Subcomplex) : SSet) :=
    cutProductOf ≫ (SSet.Subcomplex.topIso _).inv
  refine ⟨t.pullback ψ, fun {k} z ↦ ?_⟩
  refine eq_of_heq ((heq_of_eq (ht ⟨cutProductOf.app k z.1,
    by exact (Set.mem_of_eq_of_mem (cutProductTo_app_cutProductOf z.1) z.2 :
      cutProductTo.app k (cutProductOf.app k z.1) ∈ _)⟩)).trans ?_)
  exact app_congr_heq s (Subtype.ext (cutProductTo_app_cutProductOf z.1))

end Canon.NerveSection
