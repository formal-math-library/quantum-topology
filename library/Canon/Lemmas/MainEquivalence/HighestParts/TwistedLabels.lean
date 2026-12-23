import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeParts
import Canon.Lemmas.MainEquivalence.HighestParts.TwistedParts
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellMatrix
import Canon.Lemmas.MainEquivalence.ParabolicComodules.HighestWeights

/-!
# Representations of a Levi subgroup as highest parts, up to one highest part

Let `M` be the Levi subgroup of a dominant one-parameter group `l` of a reductive group.  The
character of `M` of a function that cuts out the open cell is the highest part of an irreducible
representation.  Up to its powers, all representations of `M` of one weight are highest parts of
representations of the group in one degree.

## Main results

* `MainEquivalence.HighestPart.isIso_of_injective`: the highest part of an irreducible
  representation is irreducible.
* `MainEquivalence.HighestPart.exists_functor_obj_iso_characterObj`: the character is a highest
  part.
* `MainEquivalence.HighestPart.exists_twists`: the representations of `M`.
-/

open CategoryTheory MonoidalCategory HopfAlgebra FDComod SatakeTheory.Parabolic
open scoped TensorProduct

noncomputable section

universe u

attribute [local instance] actModule

/-- The line of the trivial character. -/
def FDComod.characterObjOne {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] {x : A}
    (hx : IsGroupLikeElem k x) (h : x = 1) : characterObj x hx ≅ 𝟙_ _ :=
  isoOfLinearEquiv (M := characterObj x hx) (N := 𝟙_ (FDComod k A)) (LinearEquiv.refl k k)
    (LinearMap.ext fun c : k => congrArg (c ⊗ₜ[k] ·) h.symm)

namespace MainEquivalence

/-- A representation in degree `w` has the degree `w`. -/
theorem hasWeight_ofDegree {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (w : ℤ)
    (V : FDComod.{u, u} k H) :
    HasWeight (degreeCocharacter k H) w (corestrictObj (ofDegree k H w) V) := fun (v : V) => by
  have h := act_weightFunctional_mem (degreeCocharacter k H) (corestrictObj (ofDegree k H w) V) w v
  rw [act_corestrictObj, weightFunctional_degreeCocharacter, if_pos rfl, act_counit] at h
  exact mem_weightSpace.1 h

/-- Irreducible representations in one degree. -/
theorem simple_ofDegree {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (w : ℤ)
    (V : FDComod.{u, u} k H) [Simple V] : Simple (corestrictObj (ofDegree k H w) V) :=
  LanglandsSatake.simple_corestrictObj_of_injective _ (Function.LeftInverse.injective
    (g := graphHom (BialgHom.id k H) 1) fun a => graphHom_one_ofDegree a) V

/-- The weight of a function of one weight that is a character of the Levi subgroup. -/
theorem IsLeviDatum.apply_eq_single {k H X A L : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
    {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum φ l π ι ρ ζ) {d : H}
    {μ : X} (hμ : φ d = AddMonoidAlgebra.single μ 1) :
    ζ (ι (π d)) = AddMonoidAlgebra.single (l μ) 1 :=
  (DFunLike.congr_fun hD.comp_comp_eq d).trans <|
    (congrArg (AddMonoidAlgebra.mapDomainBialgHom k l) hμ).trans AddMonoidAlgebra.mapDomain_single

namespace HighestPart

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A}
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} {T : BorelTorus k H X} (hH : IsReductive k H)
  (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))

include hH hD

/-- **The highest part of an irreducible representation is irreducible**: a subrepresentation that
is not zero is everything. -/
theorem isIso_of_injective {V : (levelRepresentations _).FullSubcategory} [Simple V.obj]
    {N : FDComod.{u, u} k L} [Nontrivial N] {s : N ⟶ D.functor.obj V}
    (hs : Function.Injective (Hom.toLinearMap s)) : IsIso s := by
  have := hD.finiteType
  have := hD.connectedSpace
  have := (isSemisimpleModule_iff_isActSemisimple _).2
    ((hD.isReductive hH).isActSemisimple (D.functor.obj V))
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (actLinearMapOfHom s) hs LinearMap.id
  have := full hH hD D
  obtain ⟨q, hq⟩ := D.functor.map_surjective (homOfActLinearMap r ≫ s)
  obtain ⟨y, hy⟩ := exists_ne (0 : N)
  let i : D.functor.obj V →ₗ[k] V.obj := Hom.toLinearMap (D.incl.app V)
  have hi : Function.Injective i := D.injective V
  have hqy : Hom.toLinearMap q.hom (i (Hom.toLinearMap s y)) = i (Hom.toLinearMap s y) := by
    have h := LinearMap.congr_fun (congrArg Hom.toLinearMap (D.incl.naturality q))
      (Hom.toLinearMap s y)
    rw [hq] at h
    exact h.symm.trans (congrArg (fun y => i (Hom.toLinearMap s y)) (LinearMap.congr_fun hr y))
  have hq₁ : q = 𝟙 V := by
    by_contra h
    have := isIso_of_hom_simple (f := q.hom - 𝟙 V.obj)
      (sub_ne_zero.2 fun h' => h (ObjectProperty.hom_ext _ h'))
    refine hy (hs (hi (((isIso_iff_bijective_toLinearMap (q.hom - 𝟙 V.obj)).1 inferInstance).1 ?_)))
    rw [map_zero, map_zero, map_zero]
    exact sub_eq_zero.2 hqy
  exact ⟨homOfActLinearMap r, hom_ext (LinearMap.ext fun c => LinearMap.congr_fun hr c),
    by rw [← hq, hq₁, D.functor.map_id]⟩

variable {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)}
  (hd : IsCellFunction T.torus l d g) {μ : X} (hμ : T.torus d = AddMonoidAlgebra.single μ 1)
  (hg : IsGroupLikeElem k (ι (π d)))

include hl hd hμ

/-- **The powers of the character of a cell function are highest parts** of irreducible
representations. -/
theorem exists_functor_obj_iso_characterObj {V : FDComod.{u, u} k H} [Simple V] {n : ℕ} {v : V}
    (h₀ : v ≠ 0)
    (hv : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor V
      (V.coact v) = v ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l)) {w : ℤ}
    (hw : n * l μ = w) {x : L} (hx : IsGroupLikeElem k x) (hxn : ι (π d) ^ n = x) :
    ∃ hV₀ : levelRepresentations _ (corestrictObj (ofDegree k H w) V),
      Nonempty (D.functor.obj ⟨_, hV₀⟩ ≅ characterObj x hx) := by
  have hV := hd.isHighestWeight hH T hl hμ h₀ hv
  have hlw : l (n • μ) = w := by rw [map_nsmul, nsmul_eq_mul, hw]
  have hV₀ : levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)
      (corestrictObj (ofDegree k H w) V) := by
    have h := hasWeightsLE_comp_iff.2 fun χ hχ => of_not_not fun h =>
      hχ.not_ge ((apply_le_of_isHighestWeight hH T hl hV h).trans hlw.le)
    exact fun n hn => (Submodule.eq_bot_iff _).2 fun v hv =>
      ((act_weightFunctional_eq _ V (mem_weightSpace_levelCocharacter.1 hv) _).trans
        (if_pos rfl)).symm.trans ((congrArg (TensorProduct.rid k V)
          (h _ (lt_add_of_pos_left _ hn) v)).trans (map_zero _))
  have := simple_ofDegree w V
  refine ⟨hV₀, ?_⟩
  have key : (ι.comp π).toCoalgHom.toLinearMap.lTensor V (V.coact v) = v ⊗ₜ x := by
    let κ : ParabolicFunctions T.torus l →ₐc[k] L := quotientHom (ι.comp π)
      ((attractorIdeal_le_fixedIdeal _ _).trans hD.ker_comp_eq.ge)
    have h : (ι.comp π).toCoalgHom.toLinearMap =
      κ.toCoalgHom.toLinearMap ∘ₗ (Ideal.Quotient.mkₐ k _).toLinearMap := rfl
    rw [h, LinearMap.lTensor_comp_apply, hv, LinearMap.lTensor_tmul, ← hxn, GroupLike.val_pow,
      ← hd.mk_eq]
    exact congrArg (v ⊗ₜ[k] ·) (map_pow κ _ n)
  let W := D.functor.obj ⟨_, hV₀⟩
  let i : W →ₗ[k] V := Hom.toLinearMap (D.incl.app ⟨_, hV₀⟩)
  obtain ⟨y, hy⟩ : v ∈ LinearMap.range i := by
    refine (D.range_eq ⟨_, hV₀⟩).ge (mem_weightSpace_levelCocharacter.2 ?_)
    have h : ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus).toCoalgHom.toLinearMap =
      ζ.toCoalgHom.toLinearMap ∘ₗ (ι.comp π).toCoalgHom.toLinearMap := hD.comp_comp_eq ▸ rfl
    rw [zero_add, mem_weightSpace, h, LinearMap.lTensor_comp_apply, key, LinearMap.lTensor_tmul]
    refine congrArg (v ⊗ₜ[k] ·) ((congrArg ζ hxn.symm).trans ((map_pow ζ _ n).trans ?_))
    rw [hD.apply_eq_single hμ, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, hw]
  have hyW : W.coact y = y ⊗ₜ x := by
    have h (t : V ⊗[k] H) : (graphHom (ι.comp π) 1).toCoalgHom.toLinearMap.lTensor V
        ((ofDegree k H w).toLinearMap.lTensor V t) =
          (ι.comp π).toCoalgHom.toLinearMap.lTensor V t := by
      rw [← LinearMap.lTensor_comp_apply]
      exact congrArg (fun f : H →ₗ[k] L => f.lTensor V t)
        (LinearMap.ext fun a => graphHom_one_ofDegree a)
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := L) i (D.injective ⟨_, hV₀⟩) ?_
    refine (Hom.comm_apply (D.incl.app ⟨_, hV₀⟩) y).symm.trans ((h _).trans ?_)
    rw [LinearMap.rTensor_tmul, hy]
    exact (congrArg (fun v => (ι.comp π).toCoalgHom.toLinearMap.lTensor V (V.coact v)) hy).trans key
  let s : characterObj x hx ⟶ W := ofHom (M := characterObj x hx) (N := W)
    (LinearMap.toSpanSingleton k W y) (LinearMap.ext_ring (by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply_one, hyW]
      exact (congrArg (· ⊗ₜ[k] x) (one_smul k y)).symm))
  have hs : Function.Injective (Hom.toLinearMap s) :=
    smul_left_injective k fun h => h₀ (by rw [← hy, h, map_zero])
  have : Nontrivial (characterObj x hx) := inferInstanceAs (Nontrivial k)
  have := isIso_of_injective hH hD D hs
  exact ⟨(asIso s).symm⟩

/-- **The representations of a Levi subgroup are highest parts** of representations of the group in
one degree, up to powers of a character that is a highest part. -/
theorem exists_twists : ∃ (V₀ : (levelRepresentations _).FullSubcategory)
      (_ : D.functor.obj V₀ ≅ characterObj _ hg) (K : ℕ → FDComod.{u, u} k L) (_ : K 0 ≅ 𝟙_ _)
      (_ : ∀ n, K (n + 1) ⊗ D.functor.obj V₀ ≅ K n),
      HasWeight (degreeCocharacter k H) (l μ) V₀.obj ∧ Simple V₀.obj ∧
        (∀ n, (tensorLeft (K n)).Full) ∧ ∀ {b U}, HasWeight ζ b U → ∃ (n : ℕ) (U' : _),
          HasWeight (degreeCocharacter k H) (b + n * l μ) U'.obj ∧
            Nonempty (K n ⊗ D.functor.obj U' ≅ U) := by
  obtain ⟨V, _, v, h₀, hv, -⟩ := hd.exists_simple_isHighestWeight hH T hl hμ 1
  obtain ⟨hV₀, ⟨e⟩⟩ := exists_functor_obj_iso_characterObj hH hl hD D hd hμ h₀ hv
    ((congrArg (· * l μ) Nat.cast_one).trans (one_mul _)) hg (pow_one _)
  set χ := ι (π d)
  have hζ : ζ χ = AddMonoidAlgebra.single (l μ) 1 := hD.apply_eq_single hμ
  let K (n : ℕ) := characterObj (antipode k χ ^ n) hg.antipode.pow
  have h₁ (n : ℕ) : antipode k χ ^ n * χ ^ n = 1 := by
    rw [← mul_pow, hg.antipode_mul_cancel, one_pow]
  let u (n : ℕ) : K n ⊗ characterObj (χ ^ n) hg.pow ≅ 𝟙_ _ :=
    characterObjMul _ _ ≪≫ characterObjOne _ (h₁ n)
  refine ⟨⟨_, hV₀⟩, e, K, characterObjOne _ (pow_zero _), fun n => whiskerLeftIso (K (n + 1)) e ≪≫
    characterObjMul _ _ ≪≫ eqToIso ?_, hasWeight_ofDegree _ _, simple_ofDegree _ V, fun n => ?_,
      fun {b U} hU => ?_⟩
  · congr 1
    rw [pow_succ, mul_assoc, hg.antipode_mul_cancel, mul_one]
  · have := isEquivalence_tensorLeft_of_tensorIso (u n) (β_ _ _ ≪≫ u n)
    infer_instance
  · obtain ⟨n, V', hV', ⟨i⟩⟩ := exists_ofDegree_iso_tensorObj hH hD D hd hg hζ
      (eq_top_iff.2 fun v _ => mem_weightSpace.2 (hU v))
    exact ⟨n, ⟨_, hV'⟩, hasWeight_ofDegree _ _,
      ⟨whiskerLeftIso (K n) (i ≪≫ β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (u n) U ≪≫ λ_ U⟩⟩

end HighestPart

end MainEquivalence

end
