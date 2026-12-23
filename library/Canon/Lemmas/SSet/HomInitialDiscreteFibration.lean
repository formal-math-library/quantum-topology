import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.SSet.HomSpaceEdge

/-!
# Initial vertices over a discrete left fibration to the nerve of a category

Let `q : Q ⟶ nerve D` be a discrete left fibration over the nerve of a category: every simplex
of the nerve has exactly one lift with a prescribed first vertex.  For vertices `x`, `t` of `Q`
the mapping space `Map(x, t)` is then the discrete simplicial set on the morphisms of `D` whose
lift starting at `x` ends at `t`.  Hence `x` is initial for mapping spaces (`SSet.IsHomInitial`)
exactly when, for every vertex `t`, there is exactly one such morphism, and this is the condition
for `x` to be strongly initial (`InfinityCat.IsStronglyInitial`), which asks for extensions along
the boundaries of simplices.

## Main results

* `SSet.homSpace_hom_subsingleton_of_isDiscreteLeftFibration`: a map into `Map(x, t)` is unique
  when all edges from `x` to `t` lie over one edge of the nerve.
* `SSet.isHomInitial_iff_of_isDiscreteLeftFibration`: the criterion by morphisms.
* `SSet.isHomInitial_iff_isStronglyInitial_of_isDiscreteLeftFibration`: the two notions of an
  initial vertex agree over the nerve of a category.
-/

universe v u

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite InfinityCat

variable {D : Type u} [Category.{v} D] {Q : SSet.{max u v}} {q : Q ⟶ nerve D}

/-- Over a discrete left fibration to the nerve of a category, a map into the mapping space
`Map(x, t)` is unique when all edges from `x` to `t` have the same image. -/
theorem homSpace_hom_subsingleton_of_isDiscreteLeftFibration (hq : IsDiscreteLeftFibration q)
    {x t : Q _⦋0⦌} (huniq : ∀ E E' : Edge x t, q.app _ E.edge = q.app _ E'.edge)
    {Z : SSet.{max u v}} (k k' : Z ⟶ homSpace Q x t) : k = k' := by
  apply homSpaceCylinder_injective
  have hbase : homSpaceCylinder k ≫ q = homSpaceCylinder k' ≫ q := by
    apply nerve_hom_ext_of_edges
    rintro ⟨s, e⟩
    obtain ⟨i, rfl⟩ := stdSimplex.objMk₁_surjective s
    have edge : ∀ κ : Z ⟶ homSpace Q x t, ∃ E : Edge x t,
        E.edge = (homSpaceCylinder κ).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, e) := fun κ =>
      ⟨Edge.mk ((homSpaceCylinder κ).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, e))
        (by
          rw [SimplicialObject.δ_def, ← show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
            SimplexCategory.δ 1 from SimplexCategory.Hom.ext_zero_left _ _ rfl]
          exact homSpaceCylinder_app_objMk₁_one_vertex κ e 0)
        (by
          rw [SimplicialObject.δ_def, ← show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 =
            SimplexCategory.δ 0 from SimplexCategory.Hom.ext_zero_left _ _ rfl]
          exact homSpaceCylinder_app_objMk₁_one_vertex κ e 1), rfl⟩
    fin_cases i
    · exact congrArg (q.app _)
        ((homSpaceCylinder_app_one k e).trans (homSpaceCylinder_app_one k' e).symm)
    · obtain ⟨E, hE⟩ := edge k
      obtain ⟨E', hE'⟩ := edge k'
      exact (congrArg (q.app _) hE).symm.trans ((huniq E E').trans (congrArg (q.app _) hE'))
    · exact congrArg (q.app _)
        ((homSpaceCylinder_app_zero k e).trans (homSpaceCylinder_app_zero k' e).symm)
  apply NatTrans.ext
  funext n
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  refine ConcreteCategory.hom_ext _ _ fun σ => ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, (vertexOf σ 0).1 = stdSimplex.obj₀Equiv.symm i :=
    ⟨stdSimplex.obj₀Equiv (vertexOf σ 0).1, (Equiv.symm_apply_apply _ _).symm⟩
  have hσ : vertexOf σ 0 = (stdSimplex.obj₀Equiv.symm i, (vertexOf σ 0).2) :=
    Prod.ext hi rfl
  have hv : ∀ κ : Z ⟶ homSpace Q x t,
      vertexOf ((homSpaceCylinder κ).app _ σ) 0 = if i = 0 then x else t := fun κ =>
    (vertexOf_app (homSpaceCylinder κ) σ 0).trans
      ((congrArg ((homSpaceCylinder κ).app _) hσ).trans (homSpaceCylinder_app_vertex κ i _))
  exact hq.eq_of_app_eq
    (congrArg (fun φ : (Δ[1] ⊗ Z : SSet.{max u v}) ⟶ nerve D => φ.app _ σ) hbase)
    ((hv k).trans (hv k').symm)

/-- Over a discrete left fibration `q` to the nerve of a category, a vertex `x` over an object
`a` is initial for mapping spaces exactly when, for every vertex `t` over an object `b`, there is
exactly one morphism `a ⟶ b` whose lift starting at `x` ends at `t`. -/
theorem isHomInitial_iff_of_isDiscreteLeftFibration (hq : IsDiscreteLeftFibration q)
    (x : Q _⦋0⦌) (a : D) (hx : q.app _ x = nerveEquiv.symm a) :
    IsHomInitial Q x ↔ ∀ (t : Q _⦋0⦌) (b : D), q.app _ t = nerveEquiv.symm b →
      ∃! f : a ⟶ b, ∃ e : Q _⦋1⦌,
        q.app _ e = ComposableArrows.mk₁ f ∧ Q.δ 1 e = x ∧ Q.δ 0 e = t := by
  have hend : ∀ {t : Q _⦋0⦌} {b : D} (E : Edge x t), q.app _ t = nerveEquiv.symm b →
      ∃ f : a ⟶ b, q.app _ E.edge = ComposableArrows.mk₁ f := fun E ht =>
    exists_eq_mk₁ (q.app _ E.edge)
      ((δ_naturality_apply q 1 E.edge).symm.trans ((congrArg (q.app _) E.src_eq).trans hx))
      ((δ_naturality_apply q 0 E.edge).symm.trans ((congrArg (q.app _) E.tgt_eq).trans ht))
  have hvert : ∀ {t : Q _⦋0⦌} (E : Edge x t), ∃ κ : (Δ[0] : SSet.{max u v}) ⟶ homSpace Q x t,
      homSpaceCylinder κ = fst _ _ ≫ yonedaEquiv.symm E.edge := fun E =>
    exists_homSpaceCylinder_eq _
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one _))
  constructor
  · intro hinit t b ht
    have h := hinit t
    obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit h
    obtain ⟨E⟩ := nonempty_edge_of_homSpace _ _ _ v
    obtain ⟨f, hf⟩ := hend E ht
    refine ⟨f, ⟨E.edge, hf, E.src_eq, E.tgt_eq⟩, ?_⟩
    rintro f' ⟨e', hf', h1', h0'⟩
    obtain ⟨κ, hκ⟩ := hvert E
    obtain ⟨κ', hκ'⟩ := hvert (Edge.mk e' h1' h0')
    obtain ⟨ee⟩ := nonempty_edge_of_trivialFibrations_toUnit h (yonedaEquiv κ') (yonedaEquiv κ)
    obtain ⟨Dg, ⟨cA⟩, ⟨cB⟩⟩ := exists_compStruct_homSpaceEdge ee
    rw [homSpaceEdge_eq_of_homSpaceCylinder κ E hκ] at cA
    rw [homSpaceEdge_eq_of_homSpaceCylinder κ' (Edge.mk e' h1' h0') hκ'] at cB
    have eA := nerve.homEquiv_comp (cA.map q)
    have eB := nerve.homEquiv_comp (cB.map q)
    rw [Edge.map_id] at eA eB
    have hc : nerve.homEquiv ((Edge.mk e' h1' h0').map q) = nerve.homEquiv (E.map q) :=
      (((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (nerve.homEquiv_id _).symm)).trans
        eB).trans (eA.symm.trans ((congrArg (· ≫ _) (nerve.homEquiv_id _)).trans
          (Category.id_comp _)))
    have key : ∀ {s s' : Q _⦋0⦌} (F : Edge s s'),
        ComposableArrows.mk₁ (nerve.homEquiv (F.map q)) = q.app _ F.edge := fun F =>
      (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
    exact mk₁_injective
      (hf'.symm.trans
        ((((key _).symm.trans (congrArg ComposableArrows.mk₁ hc)).trans (key _)).trans hf))
  · intro H t
    obtain ⟨f, ⟨e, hf, h1, h0⟩, huniq⟩ :=
      H t (nerveEquiv (q.app _ t)) (Equiv.symm_apply_apply _ _).symm
    have hall : ∀ E E' : Edge x t, q.app _ E.edge = q.app _ E'.edge := fun E E' => by
      obtain ⟨g, hg⟩ := hend E (Equiv.symm_apply_apply _ _).symm
      obtain ⟨g', hg'⟩ := hend E' (Equiv.symm_apply_apply _ _).symm
      rw [hg, hg', huniq g ⟨E.edge, hg, E.src_eq, E.tgt_eq⟩,
        huniq g' ⟨E'.edge, hg', E'.src_eq, E'.tgt_eq⟩]
    exact trivialFibrations_toUnit_of_isTerminal_obj
      (IsTerminal.ofUniqueHom (fun Z => (exists_homSpaceCylinder_eq
          (fst _ Z ≫ yonedaEquiv.symm (Edge.mk e h1 h0).edge)
          (by
            rw [lift_fst_assoc, const_comp]
            exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
          (by
            rw [lift_fst_assoc, const_comp]
            exact congrArg const (Edge.yonedaEquiv_symm_app_one _))).choose)
        (fun _ _ => homSpace_hom_subsingleton_of_isDiscreteLeftFibration hq hall _ _))

/-- Over a discrete left fibration to the nerve of a category, a vertex is initial for mapping
spaces exactly when it is strongly initial. -/
theorem isHomInitial_iff_isStronglyInitial_of_isDiscreteLeftFibration
    (hq : IsDiscreteLeftFibration q) (x : Q _⦋0⦌) : IsHomInitial Q x ↔ IsStronglyInitial x :=
  (isHomInitial_iff_of_isDiscreteLeftFibration hq x (nerveEquiv (q.app _ x))
      (Equiv.symm_apply_apply _ _).symm).trans
    (hq.isStronglyInitial_iff x (nerveEquiv (q.app _ x)) (Equiv.symm_apply_apply _ _).symm).symm

end SSet
