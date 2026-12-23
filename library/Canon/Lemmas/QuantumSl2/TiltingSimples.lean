/-
The simple objects, the rank and the Frobenius–Perron dimensions of the quotient of the tilting
modules of quantum `sl₂` by the negligible morphisms.
-/
import Canon.Lemmas.QuantumSl2.TiltingWeylSeq
import Canon.Lemmas.QuantumSl2.TiltingRibbon
import Canon.Lemmas.QuantumSl2.Integrality

/-!
# The simple objects of the quotient of the tilting modules

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ ≥ 2`, and let `W_0, …, W_{ℓ-1}` be
the images of the Weyl modules with their divided powers in the quotient of the tilting modules
of quantum `sl₂` by the negligible morphisms.  The object `W_n`, `n < ℓ`, is zero exactly for
`n = ℓ - 1`, the endomorphisms of the `W_n` are scalars, every object is a finite direct sum of
`W_0, …, W_{ℓ-2}`, and `V ⊗ W_{ℓ-2} ≅ W_{ℓ-3}`.  The category has `ℓ - 1` classes of simple
objects, its Frobenius–Perron dimension is `ℓ / (2 sin² (π / ℓ))`, and it is weakly integral
exactly for `ℓ = 2, 3, 4, 6`.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB Limits

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

variable {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

/-- For `n < ℓ` the object `W_n` is a zero object exactly for `n = ℓ - 1`. -/
theorem isZero_weylSeq_iff {n : ℕ} (hn : n < ℓ) : IsZero (weylSeq hℓ hs n) ↔ n + 1 = ℓ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    have := simple_weylSeq hℓ hs n (by omega)
    exact Simple.not_isZero (weylSeq hℓ hs n) h
  · have h1 := isZero_weylSeq hℓ hs
    rwa [show ℓ - 1 = n by omega] at h1

/-- Every endomorphism of a member of the sequence `weylSeq` is a scalar. -/
theorem end_weylSeq (n : ℕ) (f : weylSeq hℓ hs n ⟶ weylSeq hℓ hs n) :
    ∃ c : k, f = c • 𝟙 (weylSeq hℓ hs n) := by
  have key : ∀ {m : ℕ}, m < ℓ → ∀ g : weylSeq hℓ hs m ⟶ weylSeq hℓ hs m,
      ∃ c : k, g = c • 𝟙 (weylSeq hℓ hs m) := by
    intro m hm g
    have e := toFundamentalQuotient_obj_weylSeq hℓ hs m
    obtain ⟨c, hc⟩ := FundamentalQuotient.end_weylSeq hℓ hs hm
      (eqToHom e.symm ≫ (toFundamentalQuotient hℓ hs).map g ≫ eqToHom e)
    refine ⟨c, (toFundamentalQuotient hℓ hs).map_injective ?_⟩
    have h1 := congrArg (fun x => eqToHom e ≫ x ≫ eqToHom e.symm) hc
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp, Linear.smul_comp, Linear.comp_smul] at h1
    rw [h1, Functor.map_smul, CategoryTheory.Functor.map_id]
  by_cases hn : n < ℓ
  · exact key hn f
  · obtain ⟨e⟩ := nonempty_weylSeq_zero_iso hℓ hs
    have hn' : weylSeq hℓ hs n = 𝟙_ (VerlindeCat s) := dif_neg hn
    let i : weylSeq hℓ hs n ≅ weylSeq hℓ hs 0 := eqToIso hn' ≪≫ e.symm
    obtain ⟨c, hc⟩ := key (show 0 < ℓ by omega) (i.inv ≫ f ≫ i.hom)
    refine ⟨c, ?_⟩
    have h1 := congrArg (fun x => i.hom ≫ x ≫ i.inv) hc
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h1
    exact h1

/-- Every object is a finite direct sum of the objects `W_0, …, W_{ℓ-2}`: its identity is a finite
sum of morphisms that factor through them. -/
theorem exists_sum_comp_eq_id (A : VerlindeCat s) :
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (u : ∀ j, A ⟶ weylSeq hℓ hs (n j))
      (v : ∀ j, weylSeq hℓ hs (n j) ⟶ A),
      (∀ j, n j + 1 < ℓ) ∧ ∑ j, u j ≫ v j = 𝟙 A := by
  obtain ⟨J, _, n, h, u, v, hn, huv⟩ := TiltingCat.isWeylCovered hℓ hs A.as
  have e : ∀ j, weylSeq hℓ hs (n j) =
      (functor s).obj ⟨LusztigModule.weyl (s ^ 2) (n j), h j⟩ :=
    fun j => weylSeq_eq hℓ hs (by have := hn j; omega) (h j)
  refine ⟨J, inferInstance, n, fun j => (functor s).map (u j) ≫ eqToHom (e j).symm,
    fun j => eqToHom (e j) ≫ (functor s).map (v j), hn, ?_⟩
  have h1 : ∀ j, ((functor s).map (u j) ≫ eqToHom (e j).symm) ≫
      eqToHom (e j) ≫ (functor s).map (v j) = (functor s).map (u j ≫ v j) := fun j => by
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp]
  change ∑ j, ((functor s).map (u j) ≫ eqToHom (e j).symm) ≫
    eqToHom (e j) ≫ (functor s).map (v j) = 𝟙 A
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  apply (toFundamentalQuotient hℓ hs).map_injective
  rw [Functor.map_sum]
  exact huv

/-- The truncated fusion rule `V ⊗ W_{ℓ-2} ≅ W_{ℓ-3}`: the summand `W_{ℓ-1}` of the tensor
product is a zero object. -/
theorem nonempty_fundamental_tensor_weylSeq_iso_of_add_three_eq {n : ℕ} (hn : n + 3 = ℓ) :
    Nonempty (fundamental s ⊗ weylSeq hℓ hs (n + 1) ≅ weylSeq hℓ hs n) := by
  obtain ⟨e⟩ := nonempty_fundamental_tensor_weylSeq_iso hℓ hs (show n + 2 < ℓ by omega)
  have hz : IsZero (weylSeq hℓ hs (n + 2)) :=
    (isZero_weylSeq_iff hℓ hs (show n + 2 < ℓ by omega)).2 (by omega)
  exact ⟨e ≪≫ (isoZeroBiprod hz).symm⟩

include hℓ hs in
/-- The quotient of the tilting modules by the negligible morphisms has `ℓ - 1` isomorphism
classes of simple objects. -/
theorem rank_eq : TensorCat.rank (VerlindeCat s) = ℓ - 1 := by
  let S : Fin (ℓ - 1) → VerlindeCat s := fun i => weylSeq hℓ hs i
  have hS : ∀ i, Simple (S i) := fun i => simple_weylSeq hℓ hs i (by omega)
  have h := TensorCat.SimpleClass.card_eq_of_complete S
    (fun i j h => Fin.ext (eq_of_nonempty_weylSeq_iso hℓ hs i j (by omega) (by omega) h))
    (fun X hX => by
      obtain ⟨n, hn, ⟨e⟩⟩ := exists_weylSeq_iso_of_simple hℓ hs X hX
      exact ⟨⟨n, by omega⟩, ⟨e⟩⟩)
  rw [TensorCat.rank, h, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `s = e^{πi/16}`, so that `q = s ^ 2 = e^{πi/8}` and `q ^ 2` is a primitive eighth root of
unity, the quotient of the tilting modules by the negligible morphisms has `7` isomorphism
classes of simple objects. -/
theorem rank_eq_seven :
    TensorCat.rank (VerlindeCat (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 32))
      (Complex.exp_ne_zero _))) = 7 := by
  refine rank_eq (ℓ := 8) (by norm_num) ?_
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : (Complex.exp (2 * Real.pi * Complex.I / 32)) ^ 4 =
      Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Units.val_mk0, e]
  exact h

/-- For `ℓ = 4` the fundamental object has Frobenius–Perron dimension `√2`. -/
theorem FPdim_fundamental_of_four (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    TensorCat.FPdim (fundamental s) = √2 := by
  rw [FPdim_fundamental (by norm_num) hs, Nat.cast_ofNat, Real.cos_pi_div_four]
  ring

/-- For `ℓ = 6` the fundamental object has Frobenius–Perron dimension `√3`. -/
theorem FPdim_fundamental_of_six (hs : IsPrimitiveRoot ((s : k) ^ 4) 6) :
    TensorCat.FPdim (fundamental s) = √3 := by
  rw [FPdim_fundamental (by norm_num) hs, Nat.cast_ofNat, Real.cos_pi_div_six]
  ring

include hℓ hs in
/-- The Frobenius–Perron dimension of the quotient of the tilting modules by the negligible
morphisms is `ℓ / (2 sin² (π / ℓ))`. -/
theorem FPdimCat_eq [IsAlgClosed k] [TensorCat.IsFusion k (VerlindeCat s)] :
    TensorCat.FPdimCat k (VerlindeCat s) = ℓ / (2 * Real.sin (Real.pi / ℓ) ^ 2) := by
  have := FundamentalQuotient.isFusion hℓ hs
  rw [(isBraidedEquivalent hℓ hs).isTensorEquivalent.FPdimCat_eq]
  exact FundamentalQuotient.FPdimCat_eq hℓ hs

include hℓ hs in
/-- The quotient of the tilting modules by the negligible morphisms is weakly integral exactly
for `ℓ = 2, 3, 4, 6`. -/
theorem isWeaklyIntegral_iff [IsAlgClosed k] :
    TensorCat.IsWeaklyIntegral k (VerlindeCat s) ↔ ℓ ∈ ({2, 3, 4, 6} : Set ℕ) :=
  (isBraidedEquivalent hℓ hs).isTensorEquivalent.isWeaklyIntegral_iff.trans
    (FundamentalQuotient.isWeaklyIntegral_iff hℓ hs)

/-- When `s ^ 8 + s ^ 4 + 1 = 0` the tensor square of the fundamental object is the unit object:
the three-dimensional summand of `V ⊗ V` has quantum dimension `[3]_q = 0` and is negligible. -/
theorem nonempty_fundamental_tensor_fundamental_iso_unit (s : kˣ)
    (h : (s : k) ^ 8 + (s : k) ^ 4 + 1 = 0) :
    Nonempty (fundamental s ⊗ fundamental s ≅ 𝟙_ (VerlindeCat s)) := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  set d : k := ((s ^ 2 : kˣ) : k) + (((s ^ 2)⁻¹ : kˣ) : k) with hd
  have hd2 : d ^ 2 = 1 := by
    rw [hd, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
    linear_combination h
  have hneg := isNegligible_id_sub_ev_comp_coev (s ^ 2) hd2
  have h1 : (tiltingNegligibleIdeal s).quotientFunctor.map
        (TiltingCat.cap (s ^ 2) ≫ ((-d) • TiltingCat.cup (s ^ 2))) =
      (tiltingNegligibleIdeal s).quotientFunctor.map
        (𝟙 (TiltingCat.fundamental (s ^ 2) ⊗ TiltingCat.fundamental (s ^ 2))) := by
    rw [TensorIdeal.quotientFunctor_map_eq_iff]
    intro g
    have h2 : IsNegligible ((-1 : k) •
        (𝟙 (stdModule (s ^ 2) ⊗ stdModule (s ^ 2)) - d • (ev (s ^ 2) ≫ coev (s ^ 2)))) :=
      hneg.smul (-1)
    have h3 : (-ev (s ^ 2)) ≫ ((-d) • coev (s ^ 2)) -
        𝟙 (stdModule (s ^ 2) ⊗ stdModule (s ^ 2)) = (-1 : k) •
          (𝟙 (stdModule (s ^ 2) ⊗ stdModule (s ^ 2)) - d • (ev (s ^ 2) ≫ coev (s ^ 2))) := by
      rw [Linear.comp_smul, Preadditive.neg_comp]
      module
    have h5 := h2 g.hom.1
    rw [← h3] at h5
    exact h5
  have h4 : ((-d) • TiltingCat.cup (s ^ 2)) ≫ TiltingCat.cap (s ^ 2) =
      𝟙 (𝟙_ (TiltingCat (s ^ 2))) := by
    rw [Linear.smul_comp, TiltingCat.cup_comp_cap, smul_smul]
    have h6 : -d * (-((s ^ 2 : kˣ) : k) - ((s ^ 2 : kˣ) : k)⁻¹) = 1 := by
      rw [← hd2, hd, Units.val_inv_eq_inv_val]
      ring
    rw [h6, one_smul]
  have e : (tiltingNegligibleIdeal s).quotientFunctor.obj
        (TiltingCat.fundamental (s ^ 2) ⊗ TiltingCat.fundamental (s ^ 2)) ≅
      (tiltingNegligibleIdeal s).quotientFunctor.obj (𝟙_ (TiltingCat (s ^ 2))) :=
    { hom := (tiltingNegligibleIdeal s).quotientFunctor.map (TiltingCat.cap (s ^ 2))
      inv := (tiltingNegligibleIdeal s).quotientFunctor.map ((-d) • TiltingCat.cup (s ^ 2))
      hom_inv_id := by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id]
      inv_hom_id := by rw [← Functor.map_comp, h4, CategoryTheory.Functor.map_id] }
  exact ⟨e⟩

end VerlindeCat

end QuantumSl2
