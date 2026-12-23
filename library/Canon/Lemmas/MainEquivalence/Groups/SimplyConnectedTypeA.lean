import Canon.Lemmas.MainEquivalence.Groups.FundamentalWeights
import Canon.Lemmas.MainEquivalence.Groups.IsogenyKernel
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear

/-!
# Simply connected groups of type `A`

A pinned reductive group of type `A` whose coroots generate the cocharacters of the torus is the
special linear group, with the diagonal matrices as its torus.

## Main results

* `MainEquivalence.IsIsogeny.bijective_hom`: isogenies that are isomorphisms of tori.
* `MainEquivalence.existsUnique_monoidHom_coordinate`: points of the diagonal torus.
* `MainEquivalence.exists_equiv_specialLinear`: the isomorphism.
-/

noncomputable section

open HopfAlgebra HopfAlgebra.SpecialLinearFunctions Module
open Multiplicative (ofAdd)

universe u

namespace MainEquivalence

/-- An isogeny that is an isomorphism of maximal tori is an isomorphism. -/
theorem IsIsogeny.bijective_hom {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [ConnectedSpace (PrimeSpectrum H₁)]
    [CommRing H₂] [HopfAlgebra k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {X₁ X₂ : Type u}
    [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂]
    [Module.Finite ℤ X₂] {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁}
    {f : X₂ →+ X₁} (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f)
    (hf : Function.Surjective f) : Function.Bijective φ := by
  have : Algebra.Smooth k H₁ := h₁.1
  refine ⟨h.injective_hom h₁ h₂, fun a => ?_⟩
  obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) a
  refine (iSup_le fun η => ?_ : FDComod.coeffSpan M ≤ LinearMap.range
    (φ : H₂ →ₐ[k] H₁).toLinearMap) hM
  rintro _ ⟨x, rfl⟩
  refine h.coeffMap_mem_range h₁ h₂ M (top_le_iff.1 ?_) η x
  rw [← FDComod.iSup_weightSpace P₁.torus M]
  refine iSup_le fun χ => ?_
  obtain ⟨α, rfl⟩ := hf χ
  exact le_iSup (fun α => FDComod.weightSpace P₁.torus M (f α)) α

variable {m : ℕ}

/-- A character of the diagonal torus is zero if the simple coroots are zero on it. -/
theorem eq_zero_of_coroot {l : Dual ℤ (sumZero (ULift.{u} (Fin (m + 1))))}
    (hl : ∀ i, l ((specialLinear _).coroot (simplePair i)) = 0) : l = 0 := by
  have h (b : Fin (m + 1)) : l (coordinateDifference ⟨b⟩ ⟨0⟩) = 0 := by
    induction b using Fin.induction with
    | zero => exact (congrArg l (Subtype.ext (sub_self _))).trans (map_zero l)
    | succ i ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg, ← hl i, specialLinear_coroot]
      exact congrArg l (Subtype.ext (by simp [coordinateDifference, simplePair]))
  rw [eq_sum_coordinate ⟨0⟩ l]
  exact Finset.sum_eq_zero fun b _ => by rw [h b.down, zero_smul]

/-- **The points of the diagonal torus** are the tuples with product one. -/
theorem existsUnique_monoidHom_coordinate {Y : Type*} [CommGroup Y] {u : Fin (m + 1) → Y}
    (hu : ∏ i, u i = 1) : ∃! t : Multiplicative (Dual ℤ (sumZero (ULift.{u} (Fin (m + 1))))) →* Y,
      ∀ i, t (ofAdd (coordinate ⟨i⟩)) = u i := by
  let c (b : Fin (m + 1)) := (LinearMap.applyₗ (R := ℤ) (M₂ := ℤ)
    (coordinateDifference (ULift.up.{u} b) ⟨0⟩)).toAddMonoidHom
  refine existsUnique_of_exists_of_unique
    ⟨∏ b, (zpowersHom Y (u b)).comp (c b).toMultiplicative, fun i => ?_⟩
    fun t t' ht ht' => MonoidHom.ext fun x => ?_
  · have h (b : Fin (m + 1)) : ((zpowersHom Y (u b)).comp (c b).toMultiplicative)
        (ofAdd (coordinate ⟨i⟩)) = (if i = b then u b else 1) / if i = 0 then u b else 1 := by
      have hc : c b (coordinate ⟨i⟩) = (if i = b then 1 else 0) - if i = 0 then 1 else 0 := by
        simp [c, coordinate, coordinateDifference, Pi.single_apply, ULift.ext_iff]
      change u b ^ c b (coordinate ⟨i⟩) = _
      rw [hc, zpow_sub, div_eq_mul_inv]
      split_ifs <;> simp
    rw [MonoidHom.finsetProd_apply, Finset.prod_congr rfl fun b _ => h b, Finset.prod_div_distrib]
    split_ifs <;> simp [hu]
  · have h (t : Multiplicative (Dual ℤ (sumZero (ULift.{u} (Fin (m + 1))))) →* Y) : t x =
        ∏ b, t (ofAdd (coordinate b)) ^ x.toAdd (coordinateDifference b ⟨0⟩) := by
      conv_lhs => rw [← ofAdd_toAdd x, eq_sum_coordinate ⟨0⟩ x.toAdd]
      simp [ofAdd_sum, ofAdd_zsmul]
    rw [h, h]
    exact Finset.prod_congr rfl fun b _ => by rw [ht b.down, ht' b.down]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {α : Fin m → Λ}

/-- **Simply connected groups of type `A`** are special linear groups. -/
theorem exists_equiv_specialLinear [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    (hα : IsTypeA P α) (hP : AddSubgroup.closure P.positiveCoroots = ⊤) :
    ∃ (e : SpecialLinearFunctions k (m + 1) ≃ₐc[k] H) (χ : Fin (m + 1) → Λ),
      (∀ i j, P.torus (e (entry k (m + 1) i j)) =
        Matrix.diagonal (fun i => AddMonoidAlgebra.single (χ i) (1 : k)) i j) ∧
      (∀ i : Fin m, χ i.castSucc - χ i.succ = α i) ∧
      ∀ f : Fin (m + 1) → kˣ, ∏ i, f i = 1 →
        ∃! t : Multiplicative Λ →* kˣ, ∀ i, t (ofAdd (χ i)) = f i := by
  have := isDomain_specialLinearFunctions k m
  have : Algebra.Smooth k H := hG.1
  let R := specialLinear (ULift.{u} (Fin (m + 1)))
  let b := specialLinearBase.{u} m
  let F := specialLinearRootDecomposition k m
  let P' := F.toPinning F.minimal_isTorus_ker b
  have hb : P'.HasBasedRootDatum R b := F.hasBasedRootDatum_toPinning _ b
  have hs : P'.simpleRoots = Set.range fun i => R.root (simplePair i) := by
    have h : (b.support : Set (DistinctPair (ULift.{u} (Fin (m + 1))))) = Set.range simplePair := by
      simp [b, specialLinearBase]
    rw [← hb.image_support, h, ← Set.range_comp]
    rfl
  -- the isomorphism of the characters that matches the fundamental weights
  obtain ⟨ω, hω⟩ := exists_basis_isCoroot hG hP hα.injective hα.range_eq
  let f := ω.equivFun.symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => LinearMap.applyₗ (R := ℤ) (M₂ := ℤ) (R.coroot (simplePair i))
  have hf (i x) : ω.coord i (f x) = x (R.coroot (simplePair i)) :=
    congrFun (ω.equivFun.apply_symm_apply _) i
  have hroot (i) : f (R.root (simplePair i)) = α i := ω.ext_elem fun j => by
    refine (hf j _).trans ?_
    rw [specialLinear_root, specialLinear_coroot]
    exact (simplePair_apply i j).trans (hα.coroot_apply i j _ (hω j)).symm
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx =>
    eq_zero_of_coroot fun i => by rw [← hf, hx, map_zero]
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ω.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨∑ j ∈ Finset.Iic i.castSucc, coordinate ⟨j⟩, ω.ext_elem fun l => (hf l _).trans ?_⟩
    rw [specialLinear_coroot]
    obtain h | rfl | h := lt_trichotomy l i
    · simp [coordinate, coordinateDifference, simplePair, Pi.single_apply, h, h.le, h.ne']
    · simp [coordinate, coordinateDifference, simplePair, Pi.single_apply]
    · simp [coordinate, coordinateDifference, simplePair, Pi.single_apply, h.not_ge, h.not_gt, h.ne]
  -- it comes from an isomorphism of the groups
  obtain ⟨φ, hφ⟩ := exists_isIsogeny (P₁ := P) (P₂ := P') (f := f.toAddMonoidHom) hG
    (F.isReductive b) hinj
    (by
      rw [AddMonoidHom.range_eq_top.2 hsurj]
      infer_instance)
    (by
      rw [hs, ← Set.range_comp, ← hα.range_eq]
      exact congrArg Set.range (funext hroot))
    (by
      rw [hs]
      rintro _ ⟨i, rfl⟩ c hc
      rw [show f.toAddMonoidHom (R.root (simplePair i)) = α i from hroot i] at hc
      convert hb.isCoroot (simplePair i)
      rw [hc.unique P.toBorelTorus (hω i)]
      exact AddMonoidHom.ext (hf i))
  refine ⟨.ofBijective φ (hφ.bijective_hom hG (F.isReductive b) hsurj),
    fun i => f (coordinate ⟨i⟩), fun i j => ?_, fun i => (map_sub f _ _).symm.trans (hroot i),
    fun u hu => ?_⟩
  · refine (hφ.torus_apply (entry k (m + 1) i j)).trans ?_
    rw [show P'.torus (entry k (m + 1) i j) = _ from diagonalTorus_entry k m i j]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  · let E := (AddEquiv.ofBijective f.toAddMonoidHom ⟨hinj, hsurj⟩).toMultiplicative
    have h (t : Multiplicative _ →* kˣ) (i) : E.monoidHomCongrLeftEquiv t
        (ofAdd (f (coordinate ⟨i⟩))) = t (ofAdd (coordinate ⟨i⟩)) :=
      congrArg t (E.symm_apply_apply (ofAdd (coordinate ⟨i⟩)))
    refine E.monoidHomCongrLeftEquiv.bijective.existsUnique_iff.2 ?_
    simpa only [h] using existsUnique_monoidHom_coordinate hu

end MainEquivalence

end
