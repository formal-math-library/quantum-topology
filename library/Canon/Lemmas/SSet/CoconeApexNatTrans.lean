import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Natural endomorphisms of the identity at the apex of a colimit cocone

Let `α` be a natural transformation from the identity functor of a category `C` to itself (for
instance multiplication by a central scalar on a category of modules), and let `p : K ⟶ nerve C`
be a diagram, indexed by an arbitrary simplicial set, at whose vertices `α` is the identity.
Then `α` is the identity at the apex of every colimit cocone of `p`, in the sense of
`SSet.IsColimitCocone`.

The homotopy `nerve C ⊗ Δ¹ ⟶ nerve C` of `α` moves a cocone `c` of `p` along `α`; it is constant
along `p`, so it gives an edge from `c` to `c` in the cocone space, over the edge of `α` at the
apex.  As `c` is initial for mapping spaces, this edge and the degenerate edge at `c` have the
same image in `nerve C`.

## Main results

* `SSet.whiskerRight_comp_nerveHomotopy_eq_fst`: the homotopy of `α` is constant along `p`.
* `SSet.app_coconeApex_eq_id`: `α` is the identity at the apex of a colimit cocone of `p`.
* `SSet.smul_eq_zero_coconeApex`: in the nerve of the category of modules over a commutative
  ring, the apex of a colimit cocone of a diagram of modules killed by a scalar `r` is killed by
  `r` (take for `α` the multiplication by `1 + r`).
* `SSet.add_self_eq_zero_coconeApex`: the case `r = 2`, stated as `m + m = 0`.
-/

universe u

namespace SSet

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

variable {C : Type u} [SmallCategory C] {K : SSet.{u}}

/-- The nerve of the identity functor is the identity. -/
theorem nerveMap_id_eq (C : Type u) [SmallCategory C] : nerveMap (𝟭 C) = 𝟙 (nerve C) := by
  ext n σ
  rfl

/-- The homotopy of a natural endomorphism `α` of the identity functor is constant along a
diagram `p` at whose vertices `α` is the identity. -/
theorem whiskerRight_comp_nerveHomotopy_eq_fst (α : 𝟭 C ⟶ 𝟭 C) (p : K ⟶ nerve C)
    (hα : ∀ k : K _⦋0⦌, α.app (nerveEquiv (p.app _ k)) = 𝟙 _) :
    p ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α = fst _ _ ≫ p := by
  refine InfinityCat.cylinder_hom_ext ?_ ?_ fun k => ?_
  · rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy, nerveMap_id_eq, Category.comp_id,
      ι₀_fst_assoc]
  · rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy, nerveMap_id_eq, Category.comp_id,
      ι₁_fst_assoc]
  · rw [← InfinityCat.component_eq_app_σ, ← InfinityCat.component_eq_app_σ,
      InfinityCat.component_fst_comp]
    have h1 : lift (const k) (𝟙 Δ[1]) ≫ p ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α =
        lift (const (nerveEquiv.symm (nerveEquiv (p.app _ k)))) (𝟙 Δ[1]) ≫
          InfinityCat.nerveHomotopy α := by
      rw [← Category.assoc, lift_whiskerRight, const_comp]
      exact congrArg (fun v : (nerve C) _⦋0⦌ =>
        lift (const v) (𝟙 (Δ[1] : SSet.{u})) ≫ InfinityCat.nerveHomotopy α)
        (Equiv.symm_apply_apply nerveEquiv _).symm
    rw [h1, InfinityCat.component_nerveHomotopy, hα]
    exact (nerve.σ_zero_nerveEquiv_symm _).symm.trans
      (congrArg ((nerve C).σ 0) (Equiv.symm_apply_apply _ _))

/-- The map `Δ^i ⊗ (K ⊗ Δ¹) ⟶ (Δ^i ⊗ (K ⊗ Δ⁰)) ⊗ Δ¹` that moves the last coordinate out. -/
noncomputable def coconeShear (A K : SSet.{u}) :
    A ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ (A ⊗ (K ⊗ (Δ[0] : SSet.{u}))) ⊗ Δ[1] :=
  lift (A ◁ (K ◁ (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0])))
    (snd _ _ ≫ snd _ _)

/-- The shear is natural in the first factor. -/
@[reassoc]
theorem whiskerRight_comp_coconeShear {A B : SSet.{u}} (g : A ⟶ B) (K : SSet.{u}) :
    g ▷ (K ⊗ (Δ[1] : SSet.{u})) ≫ coconeShear B K =
      coconeShear A K ≫ (g ▷ (K ⊗ (Δ[0] : SSet.{u}))) ▷ Δ[1] := by
  ext n x <;> rfl

/-- Restricting a doubly curried map along a map of the last factor. -/
theorem uncurry_uncurry_comp_curry_curry {A B Z Z' X : SSet.{u}} (g : Z' ⟶ Z)
    (H : A ⊗ (B ⊗ Z) ⟶ X) : uncurry (uncurry (g ≫ curry (curry H))) = A ◁ (B ◁ g) ≫ H := by
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]

/-- **A natural endomorphism of the identity is the identity at the apex of a colimit cocone**
of a diagram at whose vertices it is the identity. -/
theorem app_coconeApex_eq_id (α : 𝟭 C ⟶ 𝟭 C) (p : K ⟶ nerve C)
    (hα : ∀ k : K _⦋0⦌, α.app (nerveEquiv (p.app _ k)) = 𝟙 _)
    (c : (coconeSpace p) _⦋0⦌) (hc : IsColimitCocone c) :
    α.app (nerveEquiv (coconeApex c)) = 𝟙 _ := by
  obtain ⟨e0, e1⟩ := uncurry_uncurry_fst_ends p (yonedaEquiv.symm c)
  have hsnd : yonedaEquiv.symm c ≫ pullback.snd _ _ =
      (const (coconeApex c) : (Δ[0] : SSet.{u}) ⟶ nerve C) := by
    rw [yonedaEquiv_symm_zero, const_comp]
    rfl
  rw [hsnd] at e1
  -- the cocone `c` moved along `α`
  have c0 : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[1]) ≫
      coconeShear Δ[1] K ≫ uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)) ▷ Δ[1] ≫
        InfinityCat.nerveHomotopy α = snd Δ[0] (K ⊗ Δ[1]) ≫ fst K Δ[1] ≫ p := by
    rw [whiskerRight_comp_coconeShear_assoc, ← comp_whiskerRight_assoc, e0,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      whiskerRight_comp_nerveHomotopy_eq_fst α p hα]
    rfl
  have c1 : (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[1]) ≫
      coconeShear Δ[1] K ≫ uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)) ▷ Δ[1] ≫
        InfinityCat.nerveHomotopy α = snd Δ[0] (K ⊗ Δ[1]) ≫ snd K Δ[1] ≫
          lift (const (coconeApex c)) (𝟙 Δ[1]) ≫ InfinityCat.nerveHomotopy α := by
    rw [whiskerRight_comp_coconeShear_assoc, ← comp_whiskerRight_assoc, e1]
    rfl
  -- the edge of the cocone space from `c` to `c` over the edge of `α` at the apex
  obtain ⟨E, hEfst, hEsnd⟩ : ∃ E : (Δ[1] : SSet.{u}) ⟶ coconeSpace p,
      E ≫ pullback.fst _ _ = curry (curry (coconeShear Δ[1] K ≫
        uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)) ▷ Δ[1] ≫
          InfinityCat.nerveHomotopy α)) ∧
      E ≫ pullback.snd _ _ =
        lift (const (coconeApex c)) (𝟙 Δ[1]) ≫ InfinityCat.nerveHomotopy α :=
    ⟨pullback.lift _ _ ((coconeSpace_condition_iff p _ _).2 ⟨c0, c1⟩),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hsh : ∀ i : Fin 2, (Δ[1] : SSet.{u}) ◁ (K ◁
      (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫ coconeShear Δ[1] K =
        lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) := fun i => by
    ext n x <;> rfl
  have hE : ∀ i : Fin 2, (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ E =
      yonedaEquiv.symm c := fun i => by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hEfst]
      apply uncurry_injective
      apply uncurry_injective
      refine (uncurry_uncurry_comp_curry_curry _ _).trans ?_
      rw [← Category.assoc, hsh]
      fin_cases i
      · exact (ι₀_comp_assoc _ _).trans (by
          rw [InfinityCat.ι₀_nerveHomotopy, nerveMap_id_eq]
          exact Category.comp_id _)
      · exact (ι₁_comp_assoc _ _).trans (by
          rw [InfinityCat.ι₁_nerveHomotopy, nerveMap_id_eq]
          exact Category.comp_id _)
    · rw [Category.assoc, hEsnd, hsnd]
      have h2 : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          lift (const (coconeApex c)) (𝟙 Δ[1]) =
            (const (coconeApex c) : (Δ[0] : SSet.{u}) ⟶ nerve C) ≫
              lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) := by
        ext n x <;> rfl
      rw [← Category.assoc, h2, Category.assoc]
      fin_cases i
      · exact (congrArg (const (coconeApex c) ≫ ·) (InfinityCat.ι₀_nerveHomotopy α)).trans (by
          rw [nerveMap_id_eq, Category.comp_id])
      · exact (congrArg (const (coconeApex c) ≫ ·) (InfinityCat.ι₁_nerveHomotopy α)).trans (by
          rw [nerveMap_id_eq, Category.comp_id])
  have hv : ∀ i : Fin 2, E.app _ (stdSimplex.obj₀Equiv.symm i) = c := fun i =>
    ((congrArg (E.app _) (InfinityCat.const_app_vertex _ _)).symm.trans
      (congrArg (fun F : (Δ[0] : SSet.{u}) ⟶ coconeSpace p =>
        F.app _ (stdSimplex.obj₀Equiv.symm 0)) (hE i))).trans (by
          rw [yonedaEquiv_symm_zero]
          exact InfinityCat.const_app_vertex _ _)
  let Ed : Edge c c := Edge.mk (E.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
    ((δ_naturality_apply E _ _).symm.trans
      ((congrArg (E.app _) InfinityCat.stdSimplex_δ_one_id).trans (hv 0)))
    ((δ_naturality_apply E _ _).symm.trans
      ((congrArg (E.app _) InfinityCat.stdSimplex_δ_zero_id).trans (hv 1)))
  have key := map_edge_eq_of_trivialFibrations_toUnit_homSpace (hc c) (pullback.snd _ _) Ed
    (Edge.id c)
  have hid : nerve.homEquiv ((Edge.id c).map (pullback.snd _ _ : coconeSpace p ⟶ nerve C)) =
      𝟙 _ :=
    (congrArg nerve.homEquiv (Edge.map_id c _)).trans (nerve.homEquiv_id _)
  have hedge : (Ed.map (pullback.snd _ _ : coconeSpace p ⟶ nerve C)).edge =
      ComposableArrows.mk₁ (α.app (nerveEquiv (coconeApex c))) := by
    have h3 : yonedaEquiv (lift (const (coconeApex c)) (𝟙 Δ[1]) ≫ InfinityCat.nerveHomotopy α) =
        ComposableArrows.mk₁ (α.app (nerveEquiv (coconeApex c))) :=
      (congrArg (fun v : (nerve C) _⦋0⦌ => yonedaEquiv (lift (const v) (𝟙 (Δ[1] : SSet.{u})) ≫
        InfinityCat.nerveHomotopy α)) (Equiv.symm_apply_apply nerveEquiv (coconeApex c)).symm).trans
          (InfinityCat.component_nerveHomotopy α _)
    exact (congrArg (fun F : (Δ[1] : SSet.{u}) ⟶ nerve C =>
      F.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hEsnd).trans h3
  exact (InfinityCat.mk₁_injective
    (((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans hedge)).symm.trans
      (key.trans hid)

section Module

variable {R : Type u} [CommRing R]

/-- Multiplication by a scalar `r`, as a natural endomorphism of the identity functor of the
category of `R`-modules (in its small version). -/
noncomputable def smulNatTrans (r : R) :
    𝟭 (AsSmall.{u + 1} (ModuleCat.{u} R)) ⟶ 𝟭 (AsSmall.{u + 1} (ModuleCat.{u} R)) where
  app M := AsSmall.up.{u, u + 1, u + 1}.map (r • 𝟙 (AsSmall.down.{u, u + 1, u + 1}.obj M))
  naturality M N f := by
    change AsSmall.up.{u, u + 1, u + 1}.map (AsSmall.down.{u, u + 1, u + 1}.map f) ≫
        AsSmall.up.{u, u + 1, u + 1}.map (r • 𝟙 (AsSmall.down.{u, u + 1, u + 1}.obj N)) =
      AsSmall.up.{u, u + 1, u + 1}.map (r • 𝟙 (AsSmall.down.{u, u + 1, u + 1}.obj M)) ≫
        AsSmall.up.{u, u + 1, u + 1}.map (AsSmall.down.{u, u + 1, u + 1}.map f)
    rw [← Functor.map_comp, ← Functor.map_comp, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp]

/-- The value of multiplication by `r` on an element of a module. -/
theorem smulNatTrans_app_hom_apply (r : R) (M : AsSmall.{u + 1} (ModuleCat.{u} R))
    (m : (AsSmall.down.{u, u + 1, u + 1}.obj M : ModuleCat.{u} R)) :
    (AsSmall.down.{u, u + 1, u + 1}.map ((smulNatTrans r).app M)).hom m = r • m := by
  change (ModuleCat.Hom.hom (r • 𝟙 (AsSmall.down.{u, u + 1, u + 1}.obj M))) m = r • m
  simp

/-- Multiplication by `1 + r` is the identity of a module exactly when `r` kills the module. -/
theorem smulNatTrans_app_eq_id_iff (r : R) (M : AsSmall.{u + 1} (ModuleCat.{u} R)) :
    (smulNatTrans (1 + r)).app M = 𝟙 M ↔
      ∀ m : (AsSmall.down.{u, u + 1, u + 1}.obj M : ModuleCat.{u} R), r • m = 0 := by
  constructor
  · intro h m
    have h' := smulNatTrans_app_hom_apply (1 + r) M m
    rw [h, add_smul, one_smul] at h'
    exact add_eq_left.1 h'.symm
  · intro h
    apply ULift.ext
    change (1 + r) • 𝟙 (AsSmall.down.{u, u + 1, u + 1}.obj M) =
      𝟙 (AsSmall.down.{u, u + 1, u + 1}.obj M)
    ext m
    simp [add_smul, h]

/-- In the nerve of the category of modules over a commutative ring, the modules killed by a
scalar `r` are closed under colimits indexed by arbitrary simplicial sets: the apex of a
colimit cocone of a diagram of modules killed by `r` is killed by `r`. -/
theorem smul_eq_zero_coconeApex (r : R) {K : SSet.{u + 1}}
    (p : K ⟶ nerve (AsSmall.{u + 1} (ModuleCat.{u} R)))
    (hp : ∀ (k : K _⦋0⦌)
      (m : (AsSmall.down.{u, u + 1, u + 1}.obj (nerveEquiv (p.app _ k)) : ModuleCat.{u} R)),
      r • m = 0)
    (c : (coconeSpace p) _⦋0⦌) (hc : IsColimitCocone c)
    (m : (AsSmall.down.{u, u + 1, u + 1}.obj (nerveEquiv (coconeApex c)) : ModuleCat.{u} R)) :
    r • m = 0 :=
  (smulNatTrans_app_eq_id_iff r _).1 (app_coconeApex_eq_id (smulNatTrans (1 + r)) p
    (fun k => (smulNatTrans_app_eq_id_iff r _).2 (hp k)) c hc) m

/-- In the nerve of the category of modules over a commutative ring, the modules in which
`m + m = 0` for all `m` are closed under colimits indexed by arbitrary simplicial sets. -/
theorem add_self_eq_zero_coconeApex {K : SSet.{u + 1}}
    (p : K ⟶ nerve (AsSmall.{u + 1} (ModuleCat.{u} R)))
    (hp : ∀ (k : K _⦋0⦌)
      (m : (AsSmall.down.{u, u + 1, u + 1}.obj (nerveEquiv (p.app _ k)) : ModuleCat.{u} R)),
      m + m = 0)
    (c : (coconeSpace p) _⦋0⦌) (hc : IsColimitCocone c)
    (m : (AsSmall.down.{u, u + 1, u + 1}.obj (nerveEquiv (coconeApex c)) : ModuleCat.{u} R)) :
    m + m = 0 :=
  (two_smul R m).symm.trans (smul_eq_zero_coconeApex (2 : R) p
    (fun k m => (two_smul R m).trans (hp k m)) c hc m)

end Module

end SSet
