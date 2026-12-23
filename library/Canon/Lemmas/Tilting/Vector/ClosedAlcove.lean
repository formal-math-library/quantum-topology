/-
The multiplicities of the simple objects in the class of a tilting module whose Weyl factors lie
in the closed Weyl alcove.
-/
import Canon.Lemmas.RootSystem.Walls.Basic
import Canon.Lemmas.RootSystem.Walls.Unique
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.Tilting.Spine.WeylFactors

/-!
# Tilting modules with Weyl factors in the closed alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ζ` a complex unit with `ζ ^ 2` of order
`ℓ`, such that the Weyl alcove at `ℓ` contains the weight `0`.  The closed alcove consists of the
dominant weights `κ` with `κ + ρ` not above the upper wall of the alcove.  No two weights of it
are linked, so an indecomposable tilting module whose Weyl factors all lie in the closed alcove
has a single factor.  Hence a tilting module `M` whose Weyl factors lie in the closed alcove is
a direct sum of Weyl modules, and the multiplicity in its class of the simple object of a
highest weight `z` of the alcove is the number of factors `Δ(z)` of `M`:

* `Tilting.finrank_hom_quotient_eq_weylMultiplicity`: this statement in the quotient of the
  tilting modules by the negligible morphisms;
* `Tilting.quantumGroupCategory.finrank_hom_eq_weylMultiplicity`: in the category of the quantum
  group;
* `Tilting.quantumGroupCategory.fusionCoeff_eq_tensorMultiplicity`: the fusion coefficients of
  two weights `x` and `y` of the alcove are the tensor product multiplicities of the Lie algebra
  when the weights of the simple factors of the tensor product of the simple modules of highest
  weights `x` and `y` lie in the closed alcove.
-/

universe v

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂˣ)

/-- Let `T` be an indecomposable tilting module of highest weight `x` whose Weyl factors lie in
the closed Weyl alcove at the order of `ζ ^ 2`.  Then the Weyl module of `x` is its only factor. -/
theorem weylMultiplicity_character_eq_ite_of_forall_corootPairing_le (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2))) {x : I → ℤ}
    {T : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ ζ)}
    (hT : IsIndecomposableTilting C ζ x T)
    (hcl : ∀ κ, C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0 →
      C.corootPairing (C.alcoveRoot (orderOf (ζ ^ 2))) (κ + C.rho) ≤
        C.alcoveLevel (orderOf (ζ ^ 2))) (κ : I → ℤ) :
    C.weylMultiplicity (RestrictedUq.character T.ρ) κ = if x = κ then 1 else 0 := by
  obtain ⟨s, rfl⟩ := exists_zpow_index_eq C hC.1 ζ
  obtain ⟨hone, hfac⟩ := weylMultiplicity_character_of_isIndecomposableTilting C _ hC.1 hT
  split_ifs with hxκ
  · rw [← hxκ, hone]
  · by_contra hκ
    have hns : ∀ y, C.weylMultiplicity (RestrictedUq.character T.ρ) y ≠ 0 →
        C.NotSeparatedAt (orderOf ((s ^ C.index) ^ 2)) 0 y := fun y hy =>
      hC.notSeparatedAt_of_corootPairing_le h0
        (fun i => Int.le_add_one ((hfac y hy).1 i)) (hcl y hy)
    have hx : C.weylMultiplicity (RestrictedUq.character T.ρ) x ≠ 0 := by
      rw [hone]
      exact one_ne_zero
    exact hxκ (hC.eq_of_notSeparatedAt_of_isLinkedAt C h0 (hC.isRegularAt_of_mem_alcove C h0)
      (hns x hx) (hns κ hκ)
      (isLinkedAt_of_weylMultiplicity_character_ne_zero C s hC.1 hT hκ)).symm

section Quotient

variable [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal]

/-- **Tilting modules with Weyl factors in the closed alcove.**  Let `M` be a tilting module
whose Weyl factors lie in the closed Weyl alcove and `z` a weight of the alcove.  In the quotient
of the tilting modules by the negligible morphisms, the dimension of the space of morphisms from
the class of the indecomposable tilting module of highest weight `z` to the class of `M` is the
number of factors `Δ(z)` of `M`. -/
theorem finrank_hom_quotient_eq_weylMultiplicity (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2))) {z : I → ℤ}
    (hz : z ∈ C.alcove (orderOf (ζ ^ 2))) (Tz M : (isTilting C ζ).FullSubcategory)
    (hTz : IsIndecomposableTilting C ζ z Tz.obj)
    (hcl : ∀ κ, C.weylMultiplicity (RestrictedUq.character M.obj.ρ) κ ≠ 0 →
      C.corootPairing (C.alcoveRoot (orderOf (ζ ^ 2))) (κ + C.rho) ≤
        C.alcoveLevel (orderOf (ζ ^ 2))) :
    (Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj M) : ℤ) =
      C.weylMultiplicity (RestrictedUq.character M.obj.ρ) z := by
  obtain ⟨-, -, hfus, hex, hinj, -⟩ :=
    isFusion_quotient_negligible_of_forall_dim_ne_zero_iff C ζ
      (C.finite_alcove (orderOf (ζ ^ 2))) (fun x hx => C.isDominant_of_mem_alcove hx)
      fun x hx => ⟨by
        obtain ⟨T, hT⟩ :=
          exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC.1 hx
        exact ⟨⟨T, hT.1⟩, hT⟩, fun T hT =>
          (dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ h0 hx T hT).1⟩
  obtain ⟨M, hM⟩ := M
  refine isTilting_induction_of_isFiniteType C ζ hC.1
    (fun M => ∀ hM : isTilting C ζ M,
      (∀ κ, C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0 →
        C.corootPairing (C.alcoveRoot (orderOf (ζ ^ 2))) (κ + C.rho) ≤
          C.alcoveLevel (orderOf (ζ ^ 2))) →
      (Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj ⟨M, hM⟩) : ℤ) =
        C.weylMultiplicity (RestrictedUq.character M.ρ) z) ?_ ?_ ?_ ?_ M hM hM hcl
  · -- the zero module
    intro M hsub hM _
    rw [finrank_hom_quotient_of_subsingleton C ζ Tz ⟨M, hM⟩ hsub,
      RestrictedUq.character_of_subsingleton, C.weylMultiplicity_zero]
    rfl
  · -- an indecomposable tilting module
    intro x M hx hM hcl
    have hxd := isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 hx
    rw [weylMultiplicity_character_eq_ite_of_forall_corootPairing_le C ζ hC h0 hx hcl,
      finrank_hom_quotient_of_isIndecomposableTilting C ζ hfus (fun x hx => (hex x hx).2) hinj hz
        Tz ⟨M, hM⟩ hTz hx fun hxa =>
          ((dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ h0 hxd ⟨M, hM⟩ hx).2 hxa).1]
    split_ifs <;> rfl
  · -- a direct sum
    intro M N hPM hPN hMN hcl
    obtain ⟨hM, hN⟩ := isTilting_of_prod C ζ hC.1 hMN
    rw [finrank_hom_quotient_prod C ζ Tz ⟨M, hM⟩ ⟨N, hN⟩ ⟨_, hMN⟩ ⟨Iso.refl _⟩]
    push_cast
    rw [hPM hM fun κ hκ => hcl κ
        (weylMultiplicity_character_ne_zero_of_iso_prod C ζ hC.1 hMN (Iso.refl _) hκ),
      hPN hN fun κ hκ => hcl κ
        (weylMultiplicity_character_ne_zero_of_iso_prod C ζ hC.1 hMN
          (Hopf.FDRep.prodCommIso M N) hκ), ← C.weylMultiplicity_add]
    exact congrArg (C.weylMultiplicity · z) (RestrictedUq.character_prodRep M.ρ N.ρ).symm
  · -- an isomorphic module
    rintro M N ⟨e⟩ hPM hN hcl
    have hch : RestrictedUq.character M.ρ = RestrictedUq.character N.ρ :=
      RestrictedUq.character_eq_of_isRepHom (Hopf.FDRep.linearEquivOfIso e)
        (Hopf.FDRep.isRepHom_linearEquivOfIso e)
    have hM : isTilting C ζ M := isTilting_of_iso C ζ e.symm hN
    rw [← finrank_hom_quotient_congr C ζ Tz ⟨M, hM⟩ ⟨N, hN⟩ ⟨e⟩, ← hch]
    rw [← hch] at hcl
    exact hPM hM hcl

end Quotient

/-- The statement of `Tilting.finrank_hom_quotient_eq_weylMultiplicity` for a class `P` of
representations equal to the class of tilting modules and a tensor ideal `J` of the full
subcategory on `P` whose members are the morphisms negligible for the quantum trace. -/
theorem finrank_hom_quotientFunctor_of_eq_isTilting (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2)))
    (P : ObjectProperty (Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ ζ)))
    [P.IsMonoidal] (hP : P = isTilting C ζ) (J : TensorIdeal ℂ P.FullSubcategory)
    (hJ : ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) ℂ ζ C.twoRho) (f ≫ g).hom.1 = 0)
    {z : I → ℤ} (hz : z ∈ C.alcove (orderOf (ζ ^ 2))) (Tz M : P.FullSubcategory)
    (hTz : IsIndecomposableTilting C ζ z Tz.obj)
    (hcl : ∀ κ, C.weylMultiplicity (RestrictedUq.character M.obj.ρ) κ ≠ 0 →
      C.corootPairing (C.alcoveRoot (orderOf (ζ ^ 2))) (κ + C.rho) ≤
        C.alcoveLevel (orderOf (ζ ^ 2))) :
    (Module.finrank ℂ (J.quotientFunctor.obj Tz ⟶ J.quotientFunctor.obj M) : ℤ) =
      C.weylMultiplicity (RestrictedUq.character M.obj.ρ) z := by
  subst hP
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC.1 h⟩
  obtain rfl := eq_negligible_of_forall_mem_iff_trace_comp_eq_zero C ζ J hJ
  exact finrank_hom_quotient_eq_weylMultiplicity C ζ hC h0 hz Tz M hTz hcl

/-- Let `M` be a tilting module whose Weyl factors lie in the closed Weyl alcove and `z` a weight
of the alcove.  In the category of the quantum group the dimension of the space of morphisms from
the class of the indecomposable tilting module of highest weight `z` to the class of `M` is the
number of factors `Δ(z)` of `M`. -/
theorem quantumGroupCategory.finrank_hom_eq_weylMultiplicity (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2))) {z : I → ℤ}
    (hz : z ∈ C.alcove (orderOf (ζ ^ 2)))
    (Tz M : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hTz : IsIndecomposableTilting C ζ z Tz.obj)
    (hcl : ∀ κ, C.weylMultiplicity (RestrictedUq.character M.obj.ρ) κ ≠ 0 →
      C.corootPairing (C.alcoveRoot (orderOf (ζ ^ 2))) (κ + C.rho) ≤
        C.alcoveLevel (orderOf (ζ ^ 2))) :
    (Module.finrank ℂ ((quantumGroupCategory.functor C ζ).obj Tz ⟶
        (quantumGroupCategory.functor C ζ).obj M) : ℤ) =
      C.weylMultiplicity (RestrictedUq.character M.obj.ρ) z :=
  finrank_hom_quotientFunctor_of_eq_isTilting C ζ hC h0 (quantumGroupCategory.tilting C ζ)
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C ζ hC.1)
    (quantumGroupCategory.negligible C ζ)
    (fun _ _ f => quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero C ζ hC.1 f)
    hz Tz M hTz hcl

/-- **Fusion coefficients below the upper wall.**  Let `x`, `y` and `z` be weights of the Weyl
alcove at the order of `ζ ^ 2`, and suppose that the highest weights of the simple factors of the
tensor product of the simple modules of highest weights `x` and `y` of the Lie algebra lie in the
closed alcove.  Then the multiplicity of the simple object of highest weight `z` in the tensor
product of those of highest weights `x` and `y` is the multiplicity of the simple module of
highest weight `z` in the tensor product of the simple modules of the Lie algebra. -/
theorem quantumGroupCategory.fusionCoeff_eq_tensorMultiplicity (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2))) {x y z : I → ℤ}
    (hx : x ∈ C.alcove (orderOf (ζ ^ 2))) (hy : y ∈ C.alcove (orderOf (ζ ^ 2)))
    (hz : z ∈ C.alcove (orderOf (ζ ^ 2)))
    (hcl : ∀ κ, C.tensorMultiplicity x y κ ≠ 0 →
      C.corootPairing (C.alcoveRoot (orderOf (ζ ^ 2))) (κ + C.rho) ≤
        C.alcoveLevel (orderOf (ζ ^ 2)))
    {Tx Ty Tz : (quantumGroupCategory.tilting C ζ).FullSubcategory}
    (hTx : IsIndecomposableTilting C ζ x Tx.obj) (hTy : IsIndecomposableTilting C ζ y Ty.obj)
    (hTz : IsIndecomposableTilting C ζ z Tz.obj) :
    (TensorCat.fusionCoeff ℂ ((quantumGroupCategory.functor C ζ).obj Tx)
      ((quantumGroupCategory.functor C ζ).obj Ty)
      ((quantumGroupCategory.functor C ζ).obj Tz) : ℤ) = C.tensorMultiplicity x y z := by
  have hch : RestrictedUq.character (Tx ⊗ Ty).obj.ρ = C.weylCharacter x * C.weylCharacter y := by
    rw [← character_of_isIndecomposableTilting_of_mem_alcove C hC ζ hx hTx,
      ← character_of_isIndecomposableTilting_of_mem_alcove C hC ζ hy hTy]
    exact character_tensorObj C ζ Tx.obj Ty.obj hTx.1.1 hTy.1.1
  have hmul : ∀ κ, C.weylMultiplicity (RestrictedUq.character (Tx ⊗ Ty).obj.ρ) κ =
      C.tensorMultiplicity x y κ := fun κ => by
    rw [hch, C.weylMultiplicity_weylCharacter_mul hC.1 (C.isDominant_of_mem_alcove hx)
      (C.isDominant_of_mem_alcove hy)]
  exact (quantumGroupCategory.finrank_hom_eq_weylMultiplicity C ζ hC h0 hz Tz (Tx ⊗ Ty) hTz
    fun κ hκ => hcl κ (hmul κ ▸ hκ)).trans (hmul z)

end Tilting
