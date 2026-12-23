/-
The simple objects of the quotient of the tilting modules of quantum `sl₂` by the negligible
morphisms: the images of the Weyl modules with their divided powers.
-/
import Canon.Lemmas.QuantumSl2.TiltingComparison
import Canon.Lemmas.QuantumSl2.TiltingFundamental
import Canon.Lemmas.QuantumSl2.FusionData
import Canon.Lemmas.TensorCat.QuotientBiproduct
import Canon.Lemmas.TensorCat.Equivalence.Integral
import Canon.Lemmas.BraidRep.Transfer

/-!
# The images of the Weyl modules with their divided powers

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ ≥ 2`.  The Weyl modules
`V_0, …, V_{ℓ-1}` with the divided powers `E ^ r / [r]!`, `F ^ r / [r]!` are tilting modules;
their images `W_0, …, W_{ℓ-1}` in the quotient by the negligible morphisms go, under the
comparison functor, to the images of the Weyl modules in the quotient of the category generated
by the fundamental module.  The comparison functor is an equivalence, so the facts about the
latter pass to the former.

* `QuantumSl2.VerlindeCat.weylSeq`: the sequence `W_0, W_1, …, W_{ℓ-1}`, continued by the unit
  object.
* `QuantumSl2.VerlindeCat.simple_weylSeq`, `QuantumSl2.VerlindeCat.isZero_weylSeq`,
  `QuantumSl2.VerlindeCat.exists_weylSeq_iso_of_simple`,
  `QuantumSl2.VerlindeCat.eq_of_nonempty_weylSeq_iso`: the objects `W_0, …, W_{ℓ-2}` are simple
  and pairwise non-isomorphic, every simple object is isomorphic to one of them, and `W_{ℓ-1}`
  is zero.
* `QuantumSl2.VerlindeCat.nonempty_fundamental_tensor_weylSeq_iso`: the fusion rule
  `V ⊗ W_{n+1} ≅ W_{n+2} ⊕ W_n`.
* `QuantumSl2.VerlindeCat.FPdim_weylSeq`, `QuantumSl2.VerlindeCat.FPdim_fundamental`: the
  Frobenius–Perron dimension of `W_n` is `sin ((n + 1) π / ℓ) / sin (π / ℓ)`.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB Limits

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

/-- The quotient of the tilting modules by the negligible morphisms has binary biproducts. -/
instance hasBinaryBiproducts (s : kˣ) : HasBinaryBiproducts (VerlindeCat s) :=
  TensorIdeal.Quotient.hasBinaryBiproducts (tiltingNegligibleIdeal s)

variable {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

/-- The sequence `W_0, W_1, …, W_{ℓ-1}` of the images of the Weyl modules with their divided
powers, continued by the unit object. -/
noncomputable def weylSeq (n : ℕ) : VerlindeCat s :=
  if hn : n < ℓ then
    (VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, isTilting_weyl hℓ hs hn⟩
  else 𝟙_ _

/-- The member `n < ℓ` of the sequence `weylSeq` is the image of the Weyl module `V_n` with its
divided powers. -/
theorem weylSeq_eq {n : ℕ} (hn : n < ℓ) (h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n)) :
    weylSeq hℓ hs n = (VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, h⟩ :=
  dif_pos hn

/-- The comparison functor takes the image of a Weyl module with its divided powers to the image
of the Weyl module. -/
theorem toFundamentalQuotient_obj_weylSeq (n : ℕ) :
    (toFundamentalQuotient hℓ hs).obj (weylSeq hℓ hs n) = FundamentalQuotient.weylSeq hℓ hs n := by
  unfold weylSeq FundamentalQuotient.weylSeq
  split_ifs <;> rfl

/-- The comparison functor takes the fundamental object to the fundamental object. -/
theorem toFundamentalQuotient_obj_fundamental :
    (toFundamentalQuotient hℓ hs).obj (fundamental s) = FundamentalQuotient.fundamental s :=
  rfl

/-- The comparison functor takes the unit object to the unit object. -/
theorem toFundamentalQuotient_obj_tensorUnit :
    (toFundamentalQuotient hℓ hs).obj (𝟙_ (VerlindeCat s)) = 𝟙_ (FundamentalQuotient s) :=
  rfl

/-- The members `W_n`, `n + 1 < ℓ`, of the sequence `weylSeq` are simple. -/
theorem simple_weylSeq (n : ℕ) (hn : n + 1 < ℓ) : Simple (weylSeq hℓ hs n) := by
  rw [← BraidRep.simple_map_iff (toFundamentalQuotient hℓ hs), toFundamentalQuotient_obj_weylSeq]
  exact FundamentalQuotient.simple_weylSeq hℓ hs n hn

/-- The member `W_{ℓ-1}` of the sequence `weylSeq` is a zero object. -/
theorem isZero_weylSeq : IsZero (weylSeq hℓ hs (ℓ - 1)) := by
  refine IsZero.of_full_of_faithful_of_isZero (toFundamentalQuotient hℓ hs) _ ?_
  rw [toFundamentalQuotient_obj_weylSeq]
  exact FundamentalQuotient.isZero_weylSeq hℓ hs

/-- The member `W_0` of the sequence `weylSeq` is the unit object. -/
theorem nonempty_weylSeq_zero_iso : Nonempty (weylSeq hℓ hs 0 ≅ 𝟙_ (VerlindeCat s)) := by
  obtain ⟨e⟩ := FundamentalQuotient.nonempty_weylSeq_zero_iso hℓ hs
  exact ⟨(toFundamentalQuotient hℓ hs).preimageIso
      (eqToIso (toFundamentalQuotient_obj_weylSeq hℓ hs 0) ≪≫ e)⟩

/-- The member `W_1` of the sequence `weylSeq` is the fundamental object. -/
theorem nonempty_fundamental_iso_weylSeq_one : Nonempty (fundamental s ≅ weylSeq hℓ hs 1) := by
  obtain ⟨e0⟩ := FundamentalQuotient.nonempty_weylSeq_zero_iso hℓ hs
  obtain ⟨e1⟩ := FundamentalQuotient.nonempty_weylSeq_zero_tensor_iso hℓ hs
  exact ⟨(toFundamentalQuotient hℓ hs).preimageIso ((λ_ (FundamentalQuotient.fundamental s)).symm ≪≫
    whiskerRightIso e0.symm (FundamentalQuotient.fundamental s) ≪≫ e1 ≪≫
    eqToIso (toFundamentalQuotient_obj_weylSeq hℓ hs 1).symm)⟩

/-- Two members `W_m`, `W_n` with `m + 1 < ℓ`, `n + 1 < ℓ` of the sequence `weylSeq` are
isomorphic only if `m = n`. -/
theorem eq_of_nonempty_weylSeq_iso (m n : ℕ) (hm : m + 1 < ℓ) (hn : n + 1 < ℓ)
    (h : Nonempty (weylSeq hℓ hs m ≅ weylSeq hℓ hs n)) : m = n := by
  obtain ⟨e⟩ := h
  exact FundamentalQuotient.eq_of_nonempty_weylSeq_iso hℓ hs m n hm hn
    ⟨eqToIso (toFundamentalQuotient_obj_weylSeq hℓ hs m).symm ≪≫
        (toFundamentalQuotient hℓ hs).mapIso e ≪≫
      eqToIso (toFundamentalQuotient_obj_weylSeq hℓ hs n)⟩

/-- Every simple object is isomorphic to a member `W_n`, `n + 1 < ℓ`, of the sequence
`weylSeq`. -/
theorem exists_weylSeq_iso_of_simple (X : VerlindeCat s) (hX : Simple X) :
    ∃ n, n + 1 < ℓ ∧ Nonempty (X ≅ weylSeq hℓ hs n) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := FundamentalQuotient.exists_weylSeq_iso_of_simple hℓ hs
    ((toFundamentalQuotient hℓ hs).obj X)
    ((BraidRep.simple_map_iff (toFundamentalQuotient hℓ hs) X).2 hX)
  exact ⟨n, hn, ⟨(toFundamentalQuotient hℓ hs).preimageIso
    (e ≪≫ eqToIso (toFundamentalQuotient_obj_weylSeq hℓ hs n).symm)⟩⟩

/-- There are no non-zero morphisms between two different members of the sequence `weylSeq`. -/
theorem hom_weylSeq_eq_zero {n m : ℕ} (hnm : n ≠ m) (hn : n < ℓ) (hm : m < ℓ)
    (f : weylSeq hℓ hs n ⟶ weylSeq hℓ hs m) : f = 0 := by
  have h := FundamentalQuotient.hom_weylSeq_eq_zero hℓ hs hnm hn hm
    (eqToHom (toFundamentalQuotient_obj_weylSeq hℓ hs n).symm ≫
        (toFundamentalQuotient hℓ hs).map f ≫
      eqToHom (toFundamentalQuotient_obj_weylSeq hℓ hs m))
  have h2 := congrArg (fun g => eqToHom (toFundamentalQuotient_obj_weylSeq hℓ hs n) ≫ g ≫
    eqToHom (toFundamentalQuotient_obj_weylSeq hℓ hs m).symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp, comp_zero, zero_comp] at h2
  exact (toFundamentalQuotient hℓ hs).map_injective (h2.trans (Functor.map_zero _ _ _).symm)

/-- The fusion rule with the fundamental object on the left: for `n + 2 < ℓ` the tensor product
of the fundamental object with `W_{n+1}` is the direct sum of `W_{n+2}` and `W_n`. -/
theorem nonempty_fundamental_tensor_weylSeq_iso {n : ℕ} (hn : n + 2 < ℓ) :
    Nonempty (fundamental s ⊗ weylSeq hℓ hs (n + 1) ≅
      weylSeq hℓ hs (n + 2) ⊞ weylSeq hℓ hs n) := by
  obtain ⟨e⟩ := FundamentalQuotient.nonempty_fundamental_tensor_weylSeq_iso hℓ hs hn
  have : PreservesBinaryBiproduct (weylSeq hℓ hs (n + 2)) (weylSeq hℓ hs n)
      (toFundamentalQuotient hℓ hs) := preservesBinaryBiproduct_of_preservesBiproduct _ _ _
  exact ⟨(toFundamentalQuotient hℓ hs).preimageIso
    ((Functor.Monoidal.μIso (toFundamentalQuotient hℓ hs) _ _).symm ≪≫
      whiskerLeftIso _ (eqToIso (toFundamentalQuotient_obj_weylSeq hℓ hs (n + 1))) ≪≫ e ≪≫
      biprod.mapIso (eqToIso (toFundamentalQuotient_obj_weylSeq hℓ hs (n + 2)).symm)
        (eqToIso (toFundamentalQuotient_obj_weylSeq hℓ hs n).symm) ≪≫
      ((toFundamentalQuotient hℓ hs).mapBiprod _ _).symm)⟩

include hℓ hs in
/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the quotient of the
tilting modules by the negligible morphisms is a fusion category. -/
theorem isFusion : TensorCat.IsFusion k (VerlindeCat s) :=
  have := FundamentalQuotient.isFusion hℓ hs
  (isBraidedEquivalent hℓ hs).isTensorEquivalent.symm.isFusion

/-- The Frobenius–Perron dimension of the member `W_n`, `n < ℓ`, of the sequence `weylSeq` is
`sin ((n + 1) π / ℓ) / sin (π / ℓ)`. -/
theorem FPdim_weylSeq {n : ℕ} (hn : n < ℓ) :
    TensorCat.FPdim (weylSeq hℓ hs n) =
      Real.sin ((n + 1 : ℕ) * Real.pi / ℓ) / Real.sin (Real.pi / ℓ) := by
  have := FundamentalQuotient.isFusion hℓ hs
  have := isFusion hℓ hs
  have h := FundamentalQuotient.isFundamentalSummand_weylModule_of_lt hℓ hs hn
  rw [← FundamentalQuotient.FPdim_weyl hℓ hs hn h, ← FundamentalQuotient.weylSeq_eq hℓ hs hn h,
    ← toFundamentalQuotient_obj_weylSeq hℓ hs n]
  exact (TensorCat.FrobeniusPerron.FPdim_map_obj k k (toFundamentalQuotient hℓ hs) _).symm

include hℓ hs in
/-- The Frobenius–Perron dimension of the fundamental object is `2 cos (π / ℓ)`. -/
theorem FPdim_fundamental :
    TensorCat.FPdim (fundamental s) = 2 * Real.cos (Real.pi / ℓ) := by
  have := FundamentalQuotient.isFusion hℓ hs
  have := isFusion hℓ hs
  have h := FundamentalQuotient.isFundamentalSummand_weylModule_of_lt hℓ hs (show 1 < ℓ by omega)
  obtain ⟨e⟩ := FundamentalQuotient.nonempty_weyl_one_iso (s := s) h
  rw [← FundamentalQuotient.FPdim_weyl_one hℓ hs h, TensorCat.FrobeniusPerron.FPdim_eq_of_iso e,
    ← toFundamentalQuotient_obj_fundamental hℓ hs]
  exact (TensorCat.FrobeniusPerron.FPdim_map_obj k k (toFundamentalQuotient hℓ hs) _).symm

end VerlindeCat

end QuantumSl2
