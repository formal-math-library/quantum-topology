import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.MainEquivalence.Deformations.CoadjointDerivation
import Canon.Lemmas.MainEquivalence.Groups.CentralTorus
import Canon.Lemmas.MainEquivalence.Groups.Lifts
import Canon.Lemmas.MainEquivalence.LeviWeights.CentralWeights
import Canon.MainEquivalence.ParabolicLevel

/-!
# Weights of central one-parameter groups as derivations

The weights of a central one-parameter group on the representations of an affine group form a
natural derivation.  If the group is connected and reductive, the centre of its Lie algebra acts by
combinations of such derivations.

## Main results

* `SatakeTheory.MainEquivalence.exists_weightDerivation`: the derivation of a one-parameter group.
* `SatakeTheory.MainEquivalence.exists_weightDerivations`: the centre of the Lie algebra.
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra DerivedGeometry MainEquivalence FDComod
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The differential of a cocharacter of a torus. -/
theorem torusLie_cocharacter {X : Type*} [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (f : X →+ ℤ) (l : ℤ →+ k) :
    torusLie ((AddMonoidAlgebra.mapDomainBialgHom k f).comp φ) l = torusLie φ (l.comp f) := by
  refine PointDerivation.ext fun a => ?_
  rw [toForm_torusLie, toForm_torusLie, BialgHom.comp_apply]
  induction φ a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x r =>
    rw [AddMonoidAlgebra.mapDomainBialgHom_single, characterForm_single, characterForm_single,
      AddMonoidHom.comp_apply]

/-- The tangent vectors of a central one-parameter group act by maps of representations. -/
theorem lieAction_torusLie_mem_homSubmodule {ζ : H →ₐc[k] AddMonoidAlgebra k ℤ}
    (hζ : IsCentralCocharacter ζ) (l : ℤ →+ k) (U : FDComod k H) :
    U.lieAction (torusLie ζ l) ∈ homSubmodule U U := by
  classical
  refine mem_homSubmodule_of_forall_act_comm _ fun θ => LinearMap.ext fun v => ?_
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight ζ U v
  have h (n : ℤ) : act θ U (f n) ∈ weightSpace ζ U n := by
    have h1 := LinearMap.congr_fun (act_comm θ (ofHom (M := U) (N := U) _
      (act_weightFunctional_mem_homSubmodule hζ n U))) (f n)
    change act (weightFunctional ζ n) U (act θ U (f n)) =
      act θ U (act (weightFunctional ζ n) U (f n)) at h1
    rw [act_weightFunctional_eq ζ U (hf n), if_pos rfl] at h1
    exact h1 ▸ act_weightFunctional_mem ζ U n _
  simp only [Finsupp.sum, map_sum, LinearMap.comp_apply, lieAction_torusLie_of_mem _ (hf _),
    lieAction_torusLie_of_mem _ (h _), map_smul]

/-- **The weights of a central one-parameter group** are a natural derivation. -/
theorem exists_weightDerivation {ζ : H →ₐc[k] AddMonoidAlgebra k ℤ}
    (hζ : IsCentralCocharacter ζ) (l : ℤ →+ k) :
    ∃ w : NaturalDerivation (𝟭 (FDComod.{u, u} k H)) (𝟙_ _), ∀ U, ∃ f : U ⟶ U,
      Hom.toLinearMap f = U.lieAction (torusLie ζ l) ∧ w.app U = f ≫ (ρ_ U).inv := by
  let a (U : FDComod.{u, u} k H) : U ⟶ U := ofHom _ (lieAction_torusLie_mem_homSubmodule hζ l U)
  refine ⟨⟨fun U => a U ≫ (ρ_ U).inv, fun {V M} f => ?_, fun V M => ?_⟩, fun U => ⟨a U, rfl, rfl⟩⟩
  · have h : f ≫ a M = a V ≫ f := hom_ext (LinearMap.ext fun v =>
      (lieAction_comm_of_mem_homSubmodule _ _ f.2 _ v).symm)
    change f ≫ a M ≫ (ρ_ M).inv = (a V ≫ (ρ_ V).inv) ≫ f ▷ 𝟙_ _
    rw [Category.assoc, ← rightUnitor_inv_naturality, ← Category.assoc, h, Category.assoc]
  · change 𝟙 (V ⊗ M) ≫ _ = _ ≫ 𝟙 (V ⊗ M) ▷ _
    rw [Category.id_comp, id_whiskerRight, Category.comp_id]
    have hr (U : FDComod.{u, u} k H) (u : U) : TensorProduct.rid k U
        ((LinearMap.id : Module.Dual k k).lTensor U (Hom.toLinearMap (a U ≫ (ρ_ U).inv) u)) =
          U.lieAction (torusLie ζ l) u := by
      rw [LinearMap.lTensor_id]
      exact (TensorProduct.rid k U).apply_symm_apply _
    refine hom_ext (TensorProduct.ext' fun v m => (TensorProduct.rid k (V ⊗[k] M)).injective ?_)
    have h := rid_lTensor_leibniz (a V ≫ (ρ_ V).inv) (a M ≫ (ρ_ M).inv)
      (LinearMap.id : Module.Dual k k) v m
    rw [hr, hr, LinearMap.lTensor_id] at h
    exact ((TensorProduct.rid k _).apply_symm_apply _).trans
      ((LinearMap.congr_fun (lieAction_tensorObj V M _) (v ⊗ₜ[k] m)).trans h.symm)

/-- The integral linear forms on a finitely generated group span its maps to a field. -/
theorem exists_linearForms (k : Type*) [Field k] [CharZero k] (A : Type*) [AddCommGroup A]
    [Module.Finite ℤ A] : ∃ (r : ℕ) (l : Fin r → A →+ ℤ), ∀ v : A →+ k, ∃ c : Fin r → k,
      v = ∑ i, c i • (Int.castAddHom k).comp (l i) := by
  let F := A ⧸ Submodule.torsion ℤ A
  let b := Module.finBasis ℤ F
  refine ⟨_, fun i => (b.coord i ∘ₗ (Submodule.torsion ℤ A).mkQ).toAddMonoidHom, fun v => ?_⟩
  let g : F →ₗ[ℤ] k := (Submodule.torsion ℤ A).liftQ v.toIntLinearMap fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    have h := congrArg v ha
    rw [map_zero, Submonoid.smul_def, map_zsmul, smul_eq_zero] at h
    exact h.resolve_left (nonZeroDivisors.coe_ne_zero a)
  refine ⟨fun i => g (b i), AddMonoidHom.ext fun x => ?_⟩
  have h := congrArg g (b.sum_repr ((Submodule.torsion ℤ A).mkQ x))
  rw [map_sum] at h
  rw [AddMonoidHom.finsetSum_apply]
  exact h.symm.trans (Finset.sum_congr rfl fun i _ => (map_zsmul g _ _).trans
    ((zsmul_eq_mul _ _).trans (mul_comm _ _)))

/-- **The centre of the Lie algebra** of a connected reductive group acts by combinations of
natural derivations that are the weights of central one-parameter groups. -/
theorem exists_weightDerivations {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) :
    ∃ (r : ℕ) (ζ : Fin r → H →ₐc[k] AddMonoidAlgebra k ℤ)
      (w : Fin r → NaturalDerivation (𝟭 (FDComod.{u, u} k H)) (𝟙_ _)),
      (∀ i, IsCentralCocharacter (ζ i)) ∧
        (∀ i n U, HasWeight (ζ i) n U → (w i).app U = n • (ρ_ U).inv) ∧
        ∀ ξ : PointDerivation k H, (∀ ξ' : PointDerivation k H, ⁅ξ, ξ'⁆ = 0) →
          ∃ c : Fin r → k, ∀ (U : FDComod.{u, u} k H) (v : U),
            ∑ i, c i • TensorProduct.rid k U (FDComod.Hom.toLinearMap ((w i).app U) v) =
              U.lieAction ξ v := by
  obtain ⟨X, _, _, _, ⟨P⟩⟩ := hH.exists_pinning
  let f := (AddSubgroup.closure P.simpleRoots).subtype
  have hf : P.simpleRoots ⊆ Set.range f := fun x hx => ⟨⟨x, AddSubgroup.subset_closure hx⟩, rfl⟩
  have : Module.Finite ℤ (X ⧸ f.range) :=
    .of_surjective (QuotientAddGroup.mk' f.range).toIntLinearMap (QuotientAddGroup.mk'_surjective _)
  obtain ⟨r, l, hl⟩ := exists_linearForms k (X ⧸ f.range)
  let ζ (i : Fin r) : H →ₐc[k] AddMonoidAlgebra k ℤ :=
    (AddMonoidAlgebra.mapDomainBialgHom k (l i)).comp (IsIsogeny.kernelHom P f)
  have hζ (i) : IsCentralCocharacter (ζ i) := fun R u m =>
    commute_kernelHom hH hf R (pointsPrecomp (AddMonoidAlgebra.mapDomainBialgHom k (l i)) R u) m
  choose w a ha hw using fun i => exists_weightDerivation (hζ i) (Int.castAddHom k)
  refine ⟨r, ζ, w, hζ, fun i n U hU => ?_, fun ξ hξ => ?_⟩
  · have h : a i U = n • 𝟙 U := hom_ext (LinearMap.ext fun u =>
      (LinearMap.congr_fun (ha i U) u).trans ((lieAction_torusLie_of_mem U
        (mem_weightSpace.2 (hU u)) _).trans (Int.cast_smul_eq_zsmul k n u)))
    rw [hw, h, Preadditive.zsmul_comp, Category.id_comp]
  · obtain ⟨v, rfl⟩ := hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective
      P.isMaximalTorus fun l => by rw [← lie_skew, hξ, neg_zero]
    have hv : AddSubgroup.closure P.simpleRoots ≤ v.ker := by
      refine (AddSubgroup.closure_le _).2 fun x hx => ?_
      have h := P.toBorelTorus.mem_weightSpace_iff_forall_lie.1 (P.rootVector_mem x) v
      rw [← torusLieHom_apply, hξ] at h
      exact (smul_eq_zero.1 h.symm).resolve_right ((P.rootVector_ne_zero_iff x).2 hx)
    obtain ⟨c, hc⟩ := hl (QuotientAddGroup.lift f.range v (by
      rintro _ ⟨x, rfl⟩
      exact hv x.2))
    have hζ' (i) : torusLie (ζ i) (Int.castAddHom k) = torusLieHom P.torus
        (((Int.castAddHom k).comp (l i)).comp (QuotientAddGroup.mk' f.range)) :=
      (torusLie_cocharacter (IsIsogeny.kernelHom P f) (l i) (Int.castAddHom k)).trans
        (torusLie_mapDomainBialgHom_comp (QuotientAddGroup.mk' f.range) P.torus _)
    have hv' : torusLieHom P.torus v = ∑ i, c i • torusLie (ζ i) (Int.castAddHom k) := by
      have h : v = ∑ i, c i • ((Int.castAddHom k).comp (l i)).comp (QuotientAddGroup.mk' f.range) :=
        AddMonoidHom.ext fun x => (DFunLike.congr_fun hc (x : X ⧸ f.range)).trans (by
          simp only [AddMonoidHom.finsetSum_apply]
          rfl)
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hζ']
    refine ⟨c, fun U u => ?_⟩
    rw [hv', map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, ← ha, hw]
    exact congrArg (c i • ·) ((TensorProduct.rid k U).apply_symm_apply _)

end SatakeTheory.MainEquivalence
