import Canon.Lemmas.TensorCat.UnitaryRestrict
import Canon.Lemmas.TensorCat.VecG.DaggerModels
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Lemmas.TensorCat.VecG.Unitary

/-!
# Actions of graded vector spaces that are compatible with the daggers in all but one respect

* `TensorCat.VecG.weightedDagger`: the weighted adjoint as a dagger; with it the tensor product
  has unitary constraints and does not commute with the daggers.
* `TensorCat.VecG.SignedShift.functor`: the identity of signed vector spaces, with structure maps
  moved along the scalars `1`, `2` of the two degrees; along it the regular action keeps a unitary
  unit constraint and loses the unitary associativity constraint.
-/

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory groupCohomology

/-- The weighted adjoint as a dagger of graded vector spaces. -/
@[instance_reducible]
noncomputable def weightedDagger {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ) :
    DaggerCategory (VecG ℂ ω) where
  dagger {X Y} :=
    { toFun := weightedAdjoint (X := X) (Y := Y)
      map_add' := weightedAdjoint_add
      map_smul' := weightedAdjoint_smul }
  dagger_comp := weightedAdjoint_comp
  dagger_dagger := weightedAdjoint_weightedAdjoint

namespace SignedShift

/-- Vector spaces graded by the group of signs. -/
abbrev Signs : Type 1 := VecG ℂ (1 : mulCocycles₃ ℤˣ ℂˣ)

/-- The scalars `1` in degree `1` and `2` in degree `-1`, a natural automorphism of the identity
functor. -/
noncomputable def degreeTwo : 𝟭 Signs ≅ 𝟭 Signs :=
  NatIso.ofComponents
    (fun X => monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X)
      (fun i => if X.deg i = 1 then 1 else Units.mk0 2 two_ne_zero))
    (fun {X Y} f => by
      apply VecG.hom_ext
      intro i j
      change mat (f ≫ mono (Equiv.refl Y.ι) (Obj.DegPreserving.refl Y)
          (fun i => ((if Y.deg i = 1 then 1 else Units.mk0 2 two_ne_zero : ℂˣ) : ℂ))) i j =
        mat (mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X)
          (fun i => ((if X.deg i = 1 then 1 else Units.mk0 2 two_ne_zero : ℂˣ) : ℂ)) ≫ f) i j
      rw [mat_comp_mono, mat_mono_comp]
      by_cases h : X.deg i = Y.deg j
      · rw [h]; exact mul_comm _ _
      · simp [mat_eq_zero f h])

/-- The identity functor, to carry the monoidal structure moved along `degreeTwo`. -/
def functor : Signs ⥤ Signs :=
  𝟭 Signs

/-- The structure maps of the identity moved along `degreeTwo`. -/
@[reducible]
noncomputable def monoidal : functor.Monoidal :=
  Functor.Monoidal.transport (F := 𝟭 Signs) degreeTwo

attribute [local instance] monoidal

/-- The regular action along the shifted structure commutes with the daggers and has a unitary unit
constraint. -/
theorem actionHom_and_unit_laws :
    (∀ (c c' : Signs) (m m' : RestrictAlong functor Signs) (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g) ∧
    ∀ m : RestrictAlong functor Signs,
      dagger (λₗ[Signs] m).hom = (λₗ[Signs] m).inv := by
  refine ⟨fun c c' m m' f g => RestrictAlong.dagger_actionHom (fun _ _ _ => rfl)
    (fun f g => adjoint_tensorHom f g) f g, fun m => ?_⟩
  refine RestrictAlong.dagger_actionUnitIso ?_ (fun f g => adjoint_tensorHom f g)
    (fun X => IsUnitaryFusion.dagger_leftUnitor X) m
  have hε : Functor.LaxMonoidal.ε functor = 𝟙 (𝟙_ Signs) := by
    refine (Functor.Monoidal.transport_ε (F := 𝟭 Signs) degreeTwo).trans ?_
    apply VecG.hom_ext
    intro i j
    norm_num [degreeTwo, monoIso_hom, mat_mono_apply, unit_deg]
  have hη : Functor.OplaxMonoidal.η functor = 𝟙 (𝟙_ Signs) := by
    refine (Functor.Monoidal.transport_η (F := 𝟭 Signs) degreeTwo).trans ?_
    apply VecG.hom_ext
    intro i j
    norm_num [degreeTwo, monoIso_inv, mat_mono_apply, unit_deg, mat_id_apply]; exact (if_congr Iff.rfl rfl rfl)
  rw [hε, hη]
  exact DaggerCategory.dagger_id _

end SignedShift

end TensorCat.VecG
