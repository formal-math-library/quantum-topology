/-
The spin topological quantum field theory of a symmetric monoidal functor.
-/
import Canon.Lemmas.Bordism.SpinP1.Proofs.Zigzag
import Canon.Lemmas.FurtherTheory.GraphTheory.ZigzagTrace
import Canon.Lemmas.SpinTQFT.Functor.OfTheory
import Canon.Lemmas.TensorCat.SVecPairing

/-!
# Spin topological quantum field theories are symmetric monoidal functors

A spin topological quantum field theory is the same as a symmetric monoidal functor from the
category of spin surfaces with `p₁`-structure to super vector spaces.  That such a functor takes
reversal of orientation to duality follows from the zigzag identity of the bent cylinders.

## Main definitions

* `BordismB.SpinP1TQFT.ofFunctor F`: the theory of a symmetric monoidal functor.
* `BordismB.SpinP1TQFT.toFunctorOfFunctorIso F`: its functor is `F`, as a monoidal functor.

## Main results

* `BordismB.SpinP1TQFT.isPerfPair_evaluation`: the pairing of a bent cylinder is perfect.
* `BordismB.SpinP1TQFT.ofFunctor_toFunctor`: the theory of the functor of a theory is the theory.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal
open BordismB.SpinP1Surface (homMk homMk_eq_iff)
open BordismB.SpinP1Bordism (isMappingCylinder_relabelIn_cylinder)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace BordismB

namespace SpinP1TQFT

variable (F : SpinP1Surface ⥤ SVec.1) [F.Braided]

/-- The isomorphism of a functor for a disjoint union with given structures. -/
def unionIso (S S' : SpinP1Surface) (σ α) (h : S.IsSum S' σ α) :
    F.obj S ⊗ F.obj S' ≅ F.obj (S.union S' σ α) :=
  Functor.Monoidal.μIso F S S' ≪≫ eqToIso (congrArg F.obj h.eq_sum.symm)

/-- The pairing of the bent cylinder is non-degenerate on one side. -/
theorem injective_pairing {S : SpinP1Surface} {q} (hb : IsBentProduct S.spin q) :
    Function.Injective (TensorProduct.curry (μ F S.reverse S ≫
      F.map (homMk (SpinP1Bordism.evaluation hb)) ≫ η F).hom.hom.hom).flip :=
  (injective_iff_map_eq_zero _).2 fun _ hx =>
    SVec.eq_zero_of_zigzag (FurtherTheory.GraphTheory.map_zigzag F _ _ (SpinP1Surface.zigzag hb))
      fun y => LinearMap.congr_fun hx y

theorem finrank_le_finrank_reverse (S : SpinP1Surface) :
    Module.finrank ℂ (F.obj S).V ≤ Module.finrank ℂ (F.obj S.reverse).V := by
  obtain ⟨_, hb⟩ := exists_isBentProduct S.spin
  exact (LinearMap.finrank_le_finrank_of_injective (injective_pairing F hb)).trans
    Subspace.dual_finrank_eq.le

/-- A surface and the reversed surface have spaces of the same dimension. -/
theorem finrank_reverse (S : SpinP1Surface) :
    Module.finrank ℂ (F.obj S.reverse).V = Module.finrank ℂ (F.obj S).V :=
  ((finrank_le_finrank_reverse F S.reverse).trans_eq (FDRep.isoToLinearEquiv
    (F.mapIso (SpinP1Surface.isoOfDiffeo _ S.carries_reverse_reverse))).finrank_eq).antisymm
      (finrank_le_finrank_reverse F S)

/-- **The pairing of the bent cylinder is perfect.** -/
theorem isPerfPair_evaluation {S : SpinP1Surface} {q} (hb : IsBentProduct S.spin q) :
    LinearMap.IsPerfPair (TensorProduct.curry (μ F S.reverse S ≫
      F.map (homMk (SpinP1Bordism.evaluation hb)) ≫ η F).hom.hom.hom) :=
  have h := injective_pairing F hb
  (LinearMap.IsPerfPair.of_bijective _ ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_reverse F S).symm.trans Subspace.dual_finrank_eq.symm)).1 h⟩).flip

/-- The theory of a symmetric monoidal functor. -/
def ofFunctor : SpinP1TQFT where
  space S := (F.obj S).V
  finiteDimensional S := inferInstance
  parity S := (SVec.parity (F.obj S)).hom.hom.hom
  map W := (F.map (homMk W)).hom.hom.hom
  tensor S S' σ α h := FDRep.isoToLinearEquiv (unionIso F S S' σ α h)
  unit := FDRep.isoToLinearEquiv (Functor.Monoidal.εIso F).symm
  parity_parity S x := congrArg (fun f : F.obj S ⟶ F.obj S => f.hom.hom.hom x)
    (SVec.parity_comp_parity _)
  parity_empty x := by
    have h : SVec.parity (F.obj (𝟙_ SpinP1Surface)) = 𝟙 _ := by
      rw [← cancel_epi (ε F), ← SVec.parity_naturality, SVec.parity_unit, Category.id_comp,
        Category.comp_id]
    exact congrArg (fun f : F.obj (𝟙_ SpinP1Surface) ⟶ F.obj (𝟙_ SpinP1Surface) =>
      f.hom.hom.hom x) h
  map_parity W x := SVec.hom_parity_apply _ x
  tensor_parity S S' σ α h x y := SVec.hom_parity_apply (unionIso F S S' σ α h).hom (x ⊗ₜ[ℂ] y)
  map_congr W W' h := congrArg (fun f => (F.map f).hom.hom.hom) (homMk_eq_iff.2 h)
  map_gluing W₁ W₂ X j₁ j₂ h := congrArg (fun f : F.obj _ ⟶ F.obj _ => f.hom.hom.hom)
    ((congrArg F.map h.homMk_eq).trans (F.map_comp _ _))
  map_cylinder S := ⟨SpinP1Bordism.cylinder S, SpinP1Bordism.isMappingCylinder_cylinder S,
    congrArg (fun f : F.obj S ⟶ F.obj S => f.hom.hom.hom) (F.map_id S)⟩
  map_sum W W' σ₀ α₀ h₀ σ₁ α₁ h₁ X hX x y := by
    obtain rfl := h₀.spin_eq
    obtain rfl := h₀.p1Structure_eq
    obtain rfl := h₁.spin_eq
    obtain rfl := h₁.p1Structure_eq
    exact congrArg (fun f : F.obj _ ⊗ F.obj _ ⟶ F.obj _ => f.hom.hom.hom (x ⊗ₜ[ℂ] y))
      ((congrArg (μ F _ _ ≫ F.map ·) hX.homMk_eq).trans (μ_natural F (homMk W) (homMk W')).symm)
  map_associator S S' S'' σ α h σ' α' h' τ β k τ' β' k' := by
    obtain rfl := h.spin_eq
    obtain rfl := h.p1Structure_eq
    obtain rfl := h'.spin_eq
    obtain rfl := h'.p1Structure_eq
    obtain rfl := k.spin_eq
    obtain rfl := k.p1Structure_eq
    obtain rfl := k'.spin_eq
    obtain rfl := k'.p1Structure_eq
    exact ⟨_, isMappingCylinder_relabelIn_cylinder _ (S.carries_sumAssoc S' S'').isPullback,
      fun x y z => congrArg (fun f : (F.obj S ⊗ F.obj S') ⊗ F.obj S'' ⟶ F.obj _ =>
        f.hom.hom.hom ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) (Functor.LaxMonoidal.associativity F S S' S'')⟩
  map_leftUnitor S σ α h := by
    obtain rfl := h.spin_eq
    obtain rfl := h.p1Structure_eq
    refine ⟨_, isMappingCylinder_relabelIn_cylinder _ S.carries_emptySum.isPullback,
      fun v x => ?_⟩
    refine Eq.trans ?_ (congrArg (fun f : 𝟙_ SVec.1 ⊗ F.obj S ⟶ F.obj S => f.hom.hom.hom
      ((η F).hom.hom.hom v ⊗ₜ[ℂ] x)) (Functor.LaxMonoidal.left_unitality F S)).symm
    exact congrArg (fun w => (F.map (λ_ S).hom).hom.hom.hom ((μ F _ S).hom.hom.hom (w ⊗ₜ[ℂ] x)))
      (congrArg (fun f : F.obj (𝟙_ _) ⟶ F.obj (𝟙_ _) => f.hom.hom.hom v)
        (Functor.Monoidal.η_ε F)).symm
  map_rightUnitor S σ α h := by
    obtain rfl := h.spin_eq
    obtain rfl := h.p1Structure_eq
    refine ⟨_, isMappingCylinder_relabelIn_cylinder _ S.carries_sumEmpty.isPullback,
      fun x v => ?_⟩
    refine Eq.trans ?_ (congrArg (fun f : F.obj S ⊗ 𝟙_ SVec.1 ⟶ F.obj S => f.hom.hom.hom
      (x ⊗ₜ[ℂ] (η F).hom.hom.hom v)) (Functor.LaxMonoidal.right_unitality F S)).symm
    exact congrArg (fun w => (F.map (ρ_ S).hom).hom.hom.hom ((μ F S _).hom.hom.hom (x ⊗ₜ[ℂ] w)))
      (congrArg (fun f : F.obj (𝟙_ _) ⟶ F.obj (𝟙_ _) => f.hom.hom.hom v)
        (Functor.Monoidal.η_ε F)).symm
  map_braiding S S' σ α h σ' α' h' := by
    obtain rfl := h.spin_eq
    obtain rfl := h.p1Structure_eq
    obtain rfl := h'.spin_eq
    obtain rfl := h'.p1Structure_eq
    refine ⟨_, isMappingCylinder_relabelIn_cylinder _ (S.carries_sumComm S').isPullback,
      fun a b x y hx hy => ?_⟩
    refine (congrArg (fun f : F.obj S ⊗ F.obj S' ⟶ F.obj (S'.sum S) => f.hom.hom.hom
      (x ⊗ₜ[ℂ] y)) (Functor.LaxBraided.braided S S')).trans ?_
    refine (congrArg (μ F S' S).hom.hom.hom (SVec.braiding_hom_tmul_of_parity
      (Module.End.mem_eigenspace_iff.1 hx) (Module.End.mem_eigenspace_iff.1 hy))).trans ?_
    exact map_smul (μ F S' S).hom.hom.hom _ _
  isPerfPair_pairing S := by
    obtain ⟨_, hb⟩ := exists_isBentProduct S.spin
    exact ⟨_, _, _, _, S.reverse.isSum_sum S, SpinP1Bordism.evaluation hb,
      SpinP1Bordism.isEvaluation_evaluation hb, isPerfPair_evaluation F hb⟩

/-- The functor of the theory of `F` is `F`. -/
def toFunctorOfFunctorIso : (ofFunctor F).toFunctor ≅ F :=
  NatIso.ofComponents (fun S => SVec.isoOfEven (X := (ofFunctor F).toFunctor.obj S)
    (LinearEquiv.refl ℂ (F.obj S).V) ((ofFunctor F).parity_toFunctor S)) fun f => by
      obtain ⟨W, rfl⟩ := SpinP1Surface.homMk_surjective f
      exact SVec.hom_ext fun _ => rfl

instance : NatTrans.IsMonoidal (toFunctorOfFunctorIso F).hom where
  unit := SVec.hom_ext fun _ => rfl
  tensor _ _ := SVec.tensor_hom_ext fun _ _ => rfl

/-- The theory of the functor of `Z` is `Z`. -/
theorem ofFunctor_toFunctor (Z : SpinP1TQFT) : ofFunctor Z.toFunctor = Z := by
  have hp : (ofFunctor Z.toFunctor).parity = Z.parity :=
    funext fun S => LinearMap.ext (Z.parity_toFunctor S)
  have ht : (ofFunctor Z.toFunctor).tensor = Z.tensor := by
    funext S S' σ α h
    obtain rfl := h.spin_eq
    obtain rfl := h.p1Structure_eq
    exact LinearEquiv.ext fun _ => rfl
  have hu : (ofFunctor Z.toFunctor).unit = Z.unit := LinearEquiv.ext fun _ => rfl
  cases Z
  exact (mk.injEq ..).mpr ⟨rfl, .rfl, .rfl, heq_of_eq hp, .rfl, heq_of_eq ht, heq_of_eq hu⟩

end SpinP1TQFT

end BordismB
