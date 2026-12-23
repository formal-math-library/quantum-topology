import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

namespace LocallyConstant

variable {T : Type*} [TopologicalSpace T] {G : Type*} [Group G] (M : Type*) [AddCommGroup M]
  [DistribMulAction G M]

/-- For a right action `act σ` of `G` on `T` and a `G`-module `M`, the *equivariant* locally
constant maps `s : T → M`, `s(t · σ) = σ⁻¹ · s(t)`: the sections of `F_M` over `V` for
`T = V ×_X Y`.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, 'Extensions of sheaves', prose, citing
Milne 1980 III 1.2 (p. 142).
Catalogue: nt-con-locally-constant-sheaf-f-m-associated-to-a-g-module-on-a-gal. -/
def equivariantAddSubgroup (act : G → T → T) : AddSubgroup (LocallyConstant T M) where
  carrier := {s | ∀ σ t, s (act σ t) = σ⁻¹ • s t}
  add_mem' {a b} ha hb σ t := by
    simp only [Set.mem_ofPred_eq] at ha hb
    simp only [coe_add, Pi.add_apply, ha σ t, hb σ t, smul_add]
  zero_mem' σ t := by simp only [coe_zero, Pi.zero_apply, smul_zero]
  neg_mem' {a} ha σ t := by
    simp only [Set.mem_ofPred_eq] at ha
    simp only [coe_neg, Pi.neg_apply, ha σ t, smul_neg]

/-- Membership in `equivariantAddSubgroup M act` is the equivariance condition
`s(t · σ) = σ⁻¹ · s(t)` for all `σ` and `t`.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, 'Extensions of sheaves', prose, citing
Milne 1980 III 1.2 (p. 142).
Catalogue: nt-con-locally-constant-sheaf-f-m-associated-to-a-g-module-on-a-gal. -/
@[simp]
theorem mem_equivariantAddSubgroup (act : G → T → T) (s : LocallyConstant T M) :
    s ∈ equivariantAddSubgroup M act ↔ ∀ σ t, s (act σ t) = σ⁻¹ • s t :=
  Iff.rfl

end LocallyConstant

namespace AlgebraicGeometry.Scheme

variable {X Y U : Scheme.{u}}

/-- The sheaf `ℤ_U := j_! ℤ` on `X_et` for an étale `j : U ⟶ X`: the extension by zero of the
constant sheaf `ℤ` on `U_et`.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, 'Extensions of sheaves', prose (p. 142).
Catalogue: nt-con-the-sheaf-u-f-for-an-tale-map-f-u-x. -/
noncomputable def Hom.etaleExtensionByZeroInt (j : U ⟶ X) [Etale j]
    [HasWeakSheafify (smallEtaleTopology U) AddCommGrpCat.{u}]
    [HasWeakSheafify (smallEtaleTopology X) AddCommGrpCat.{u}]
    [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P] :
    Sheaf (smallEtaleTopology X) AddCommGrpCat.{u} :=
  (j.etaleExtensionByZero AddCommGrpCat.{u}).obj
    ((constantSheaf (smallEtaleTopology U) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))

variable (p : Y ⟶ X) {G : Type*} [Group G] (ρ : Gᵐᵒᵖ →* Aut (Over.mk p))

/-- The right action `(v, y) · σ = (v, y · σ)` of `G` on `V ×_X Y` through the action `ρ` on `Y`.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, 'Extensions of sheaves', prose, citing
Milne 1980 III 1.2 (p. 142).
Catalogue: nt-con-locally-constant-sheaf-f-m-associated-to-a-g-module-on-a-gal. -/
noncomputable def Hom.etalePullbackAct (V : X.Etale) (σ : G) :
    pullback V.hom p ⟶ pullback V.hom p :=
  pullback.map V.hom p V.hom p (𝟙 _) (ρ (.op σ)).hom.left (𝟙 X)
    (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Category.id_comp])
    ((Category.comp_id p).trans (Over.w (ρ (.op σ)).hom).symm)

/-- The map `W ×_X Y ⟶ V ×_X Y` induced by a map `f : W ⟶ V` of étale `X`-schemes.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, 'Extensions of sheaves', prose, citing
Milne 1980 III 1.2 (p. 142).
Catalogue: nt-con-locally-constant-sheaf-f-m-associated-to-a-g-module-on-a-gal. -/
noncomputable def Hom.etalePullbackMap {V W : X.Etale} (f : W ⟶ V) :
    pullback W.hom p ⟶ pullback V.hom p :=
  pullback.map W.hom p V.hom p f.left (𝟙 Y) (𝟙 X)
    ((Category.comp_id _).trans (MorphismProperty.Over.w f).symm)
    (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp])

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf `V ↦ {s : V ×_X Y → M locally constant | s(y · σ) = σ⁻¹ · s(y)}` on `X_et`,
i.e. `(p_* M_Y)^G`, for a right action `ρ` of `G` on `Y` over `X` and a `G`-module `M`.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, 'Extensions of sheaves', prose, citing
Milne 1980 III 1.2 (p. 142).
Catalogue: nt-con-locally-constant-sheaf-f-m-associated-to-a-g-module-on-a-gal. -/
noncomputable def Hom.galoisModulePresheaf (M : Type u) [AddCommGroup M] [DistribMulAction G M] :
    X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (LocallyConstant.equivariantAddSubgroup M
    fun σ t ↦ p.etalePullbackAct ρ V.unop σ t)
  map {V W} f := AddCommGrpCat.ofHom <|
    ((LocallyConstant.comapAddMonoidHom (p.etalePullbackMap f.unop).base.hom).comp
      (AddSubgroup.subtype _)).codRestrict _ fun s ↦ by
      refine (LocallyConstant.mem_equivariantAddSubgroup _ _ _).2 fun σ t ↦ ?_
      have h : p.etalePullbackAct ρ W.unop σ ≫ p.etalePullbackMap f.unop =
          p.etalePullbackMap f.unop ≫ p.etalePullbackAct ρ V.unop σ := by
        apply pullback.hom_ext <;>
          simp only [Functor.id_obj, Functor.const_obj_obj, etalePullbackAct, etalePullbackMap,
            Category.assoc, limit.lift_π, PullbackCone.mk_π_app, limit.lift_π_assoc, cospan_left,
            cospan_right, Category.comp_id]
      have hs := (LocallyConstant.mem_equivariantAddSubgroup _ _ _).1 s.2 σ
        (p.etalePullbackMap f.unop t)
      change s.1 (p.etalePullbackMap f.unop (p.etalePullbackAct ρ W.unop σ t)) =
        σ⁻¹ • s.1 (p.etalePullbackMap f.unop t)
      rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, hs]
  map_id V := by
    have h : p.etalePullbackMap (𝟙 V.unop) = 𝟙 _ := by
      apply pullback.hom_ext
      · simp only [Functor.id_obj, Functor.const_obj_obj, etalePullbackMap, limit.lift_π,
          PullbackCone.mk_π_app, Category.id_comp]
        exact Category.comp_id _
      · simp only [Functor.id_obj, Functor.const_obj_obj, etalePullbackMap, limit.lift_π,
          PullbackCone.mk_π_app, Category.comp_id, Category.id_comp]
    refine AddCommGrpCat.ext fun s ↦ Subtype.ext (LocallyConstant.ext fun t ↦ ?_)
    change s.1 (p.etalePullbackMap (𝟙 V.unop) t) = s.1 t
    rw [h]
    rfl
  map_comp {V W Z} f g := by
    have h : p.etalePullbackMap (g.unop ≫ f.unop) =
        p.etalePullbackMap g.unop ≫ p.etalePullbackMap f.unop := by
      apply pullback.hom_ext
      · simp only [Functor.id_obj, Functor.const_obj_obj, etalePullbackMap, limit.lift_π,
          PullbackCone.mk_π_app, Category.assoc, limit.lift_π_assoc, cospan_left]
        rfl
      · simp only [Functor.id_obj, Functor.const_obj_obj, etalePullbackMap, limit.lift_π,
          PullbackCone.mk_π_app, Category.comp_id, Category.assoc]
    refine AddCommGrpCat.ext fun s ↦ Subtype.ext (LocallyConstant.ext fun t ↦ ?_)
    change s.1 (p.etalePullbackMap (g.unop ≫ f.unop) t) =
      s.1 (p.etalePullbackMap f.unop (p.etalePullbackMap g.unop t))
    rw [h, Scheme.Hom.comp_apply]

/-- The *locally constant sheaf `F_M`* on `X_et` of a `G`-module `M`, for `p : Y ⟶ X` with a right
action `ρ` of `G` by `X`-automorphisms (a Galois covering with group `G` in the source): the
sheafification of `V ↦ {s : V ×_X Y → M locally constant | s(y · σ) = σ⁻¹ · s(y)}`, a presheaf
which is already a sheaf; for `p` Galois, `Γ(Y, F_M) = M` as `G`-modules when `Y` is connected.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, 'Extensions of sheaves', prose, citing
Milne 1980 III 1.2 (p. 142).
Catalogue: nt-con-locally-constant-sheaf-f-m-associated-to-a-g-module-on-a-gal. -/
noncomputable def Hom.galoisModuleSheaf (M : Type u) [AddCommGroup M] [DistribMulAction G M]
    [HasWeakSheafify (smallEtaleTopology X) AddCommGrpCat.{u}] :
    Sheaf (smallEtaleTopology X) AddCommGrpCat.{u} :=
  (presheafToSheaf _ _).obj (p.galoisModulePresheaf ρ M)

end AlgebraicGeometry.Scheme
