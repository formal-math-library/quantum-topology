/-
The invertible simple object of the quotient of the tilting modules of quantum `sl₂` by the
negligible morphisms.
-/
import Canon.Lemmas.QuantumSl2.TiltingSimples
import Canon.Lemmas.TensorCat.KrullSchmidt

/-!
# The invertible simple object of the quotient of the tilting modules

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ = m + 2`, and let `W_0, …, W_m` be
the images of the Weyl modules with their divided powers in the quotient of the tilting modules
of quantum `sl₂` by the negligible morphisms.  The last of them is invertible: tensoring with
`W_m` reverses the sequence, `W_m ⊗ W_j ≅ W_{m-j}` for `j ≤ m`, and in particular
`W_m ⊗ W_m ≅ 𝟙`.

* `TensorCat.nonempty_iso_of_biprod_iso`: cancellation of a summand with scalar endomorphisms.
* `QuantumSl2.VerlindeCat.nonempty_weylSeq_tensor_weylSeq_iso_of_add_eq`:
  `W_m ⊗ W_j ≅ W_i` for `i + j = m`.
* `QuantumSl2.VerlindeCat.nonempty_weylSeq_tensor_self_iso_unit`: `W_m ⊗ W_m ≅ 𝟙`.
* `QuantumSl2.VerlindeCat.nonempty_weylSeq_two_tensor_self_iso_of_five`: for `ℓ = 5` the object
  `X = W_2` satisfies `X ⊗ X ≅ X ⊕ 𝟙`.
-/

namespace TensorCat

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- **Cancellation of a summand.** Let `A ⊞ T ≅ S ⊞ B` with `T ≅ S`, where `S` is not zero, has
no non-zero morphism to `B`, and all of its non-zero endomorphisms are isomorphisms.  Then
`A ≅ B`. -/
theorem nonempty_iso_of_biprod_iso {A T S B : C} (Φ : A ⊞ T ≅ S ⊞ B) (e : T ≅ S)
    (hS : ¬ IsZero S) (hSB : ∀ f : S ⟶ B, f = 0) (hSS : ∀ f : S ⟶ S, f ≠ 0 → IsIso f) :
    Nonempty (A ≅ B) := by
  have hg : IsIso ((biprod.inr ≫ Φ.hom) ≫ biprod.fst : T ⟶ S) := by
    have hne : e.inv ≫ (biprod.inr ≫ Φ.hom) ≫ biprod.fst ≠ 0 := by
      intro h0
      have h1 : (biprod.inr ≫ Φ.hom) ≫ biprod.fst = (0 : T ⟶ S) := by
        have h := congrArg (fun x => e.hom ≫ x) h0
        simpa using h
      have h2 : (biprod.inr ≫ Φ.hom) ≫ biprod.snd = (0 : T ⟶ B) := by
        have h := congrArg (fun x => e.hom ≫ x) (hSB (e.inv ≫ (biprod.inr ≫ Φ.hom) ≫ biprod.snd))
        simpa using h
      have h3 : (biprod.inr : T ⟶ A ⊞ T) ≫ Φ.hom = 0 := by
        apply biprod.hom_ext
        · rw [h1, zero_comp]
        · rw [h2, zero_comp]
      have h4 : (biprod.inr : T ⟶ A ⊞ T) = 0 := by
        have h := congrArg (fun x => x ≫ Φ.inv) h3
        simpa using h
      have h5 : 𝟙 T = 0 := by
        rw [← biprod.inr_snd (X := A) (Y := T), h4, zero_comp]
      refine hS ((IsZero.iff_id_eq_zero S).2 ?_)
      have h := congrArg (fun x => e.inv ≫ x ≫ e.hom) h5
      simpa using h
    have := hSS _ hne
    have hgg : (biprod.inr ≫ Φ.hom) ≫ biprod.fst =
        e.hom ≫ e.inv ≫ (biprod.inr ≫ Φ.hom) ≫ biprod.fst := by
      rw [Iso.hom_inv_id_assoc]
    rw [hgg]
    infer_instance
  exact nonempty_iso_of_isIso_component
    (biprod.inr ≫ Φ.hom) (Φ.inv ≫ biprod.snd) (biprod.inl ≫ Φ.hom) (Φ.inv ≫ biprod.fst)
    biprod.inl biprod.fst biprod.inr biprod.snd
    (by simp) (by simp)
    (by
      have h := congrArg (fun x => Φ.inv ≫ x ≫ Φ.hom) (biprod.total (X := A) (Y := T))
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
        Iso.inv_hom_id] at h
      rw [add_comm, Category.assoc, Category.assoc]
      exact h)
    (by simp) (by simp) biprod.total hg

end TensorCat

namespace QuantumSl2

open CategoryTheory MonoidalCategory Limits

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

variable {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

/-- Tensoring with the last simple object reverses the sequence of the simple objects: when
`q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ = m + 2`, one has `W_m ⊗ W_j ≅ W_i`
for `i + j = m`. -/
theorem nonempty_weylSeq_tensor_weylSeq_iso_of_add_eq {m : ℕ} (hm : m + 2 = ℓ) (j : ℕ) :
    ∀ i : ℕ, i + j = m →
      Nonempty (weylSeq hℓ hs m ⊗ weylSeq hℓ hs j ≅ weylSeq hℓ hs i) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i hij
    obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso hℓ hs
    obtain ⟨e1⟩ := nonempty_fundamental_iso_weylSeq_one hℓ hs
    rcases j with _ | _ | j
    · obtain rfl : i = m := by omega
      exact ⟨whiskerLeftIso _ e0 ≪≫ ρ_ _⟩
    · obtain rfl : m = i + 1 := by omega
      obtain ⟨e⟩ := nonempty_fundamental_tensor_weylSeq_iso_of_add_three_eq hℓ hs (n := i)
        (by omega)
      exact ⟨whiskerLeftIso _ e1.symm ≪≫ β_ _ _ ≪≫ e⟩
    · obtain ⟨p1⟩ := ih (j + 1) (by omega) (i + 1) (by omega)
      obtain ⟨p0⟩ := ih j (by omega) (i + 2) (by omega)
      obtain ⟨f1⟩ := nonempty_fundamental_tensor_weylSeq_iso hℓ hs (n := j) (by omega)
      obtain ⟨f2⟩ := nonempty_fundamental_tensor_weylSeq_iso hℓ hs (n := i) (by omega)
      have : PreservesBinaryBiproduct (weylSeq hℓ hs (j + 2)) (weylSeq hℓ hs j)
          (tensorLeft (weylSeq hℓ hs m)) := preservesBinaryBiproduct_of_preservesBiproduct _ _ _
      let Φ : (weylSeq hℓ hs m ⊗ weylSeq hℓ hs (j + 2)) ⊞ (weylSeq hℓ hs m ⊗ weylSeq hℓ hs j) ≅
          weylSeq hℓ hs (i + 2) ⊞ weylSeq hℓ hs i :=
        ((tensorLeft (weylSeq hℓ hs m)).mapBiprod _ _).symm ≪≫ whiskerLeftIso _ f1.symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ p1 ≪≫ f2
      refine TensorCat.nonempty_iso_of_biprod_iso Φ p0 (fun h => ?_)
        (fun f => hom_weylSeq_eq_zero hℓ hs (by omega) (by omega) (by omega) f) (fun f hf => ?_)
      · have h3 := (isZero_weylSeq_iff hℓ hs (n := i + 2) (by omega)).1 h
        omega
      · obtain ⟨c, rfl⟩ := end_weylSeq hℓ hs (i + 2) f
        have hc : c ≠ 0 := by
          rintro rfl
          exact hf (zero_smul _ _)
        exact ⟨⟨c⁻¹ • 𝟙 _, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩⟩

/-- The last simple object is invertible: when `q ^ 2 = s ^ 4` is a primitive root of unity of
order `ℓ = m + 2`, one has `W_m ⊗ W_m ≅ 𝟙`. -/
theorem nonempty_weylSeq_tensor_self_iso_unit {m : ℕ} (hm : m + 2 = ℓ) :
    Nonempty (weylSeq hℓ hs m ⊗ weylSeq hℓ hs m ≅ 𝟙_ (VerlindeCat s)) := by
  obtain ⟨e⟩ := nonempty_weylSeq_tensor_weylSeq_iso_of_add_eq hℓ hs hm m 0 (by omega)
  obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso hℓ hs
  exact ⟨e ≪≫ e0⟩

/-- The Yang–Lee fusion rule: when `q ^ 2 = s ^ 4` is a primitive fifth root of unity, the simple
object `X = W_2` satisfies `X ⊗ X ≅ X ⊕ 𝟙`. -/
theorem nonempty_weylSeq_two_tensor_self_iso_of_five (h2 : 2 ≤ 5)
    (h5 : IsPrimitiveRoot ((s : k) ^ 4) 5) :
    Nonempty (weylSeq h2 h5 2 ⊗ weylSeq h2 h5 2 ≅ weylSeq h2 h5 2 ⊞ 𝟙_ (VerlindeCat s)) := by
  obtain ⟨a⟩ := nonempty_weylSeq_tensor_weylSeq_iso_of_add_eq h2 h5 (m := 3) rfl 1 2 rfl
  obtain ⟨b⟩ := nonempty_weylSeq_tensor_self_iso_unit h2 h5 (m := 3) rfl
  obtain ⟨e1⟩ := nonempty_fundamental_iso_weylSeq_one h2 h5
  obtain ⟨f⟩ := nonempty_fundamental_tensor_weylSeq_iso h2 h5 (n := 1) (by omega)
  have : PreservesBinaryBiproduct (weylSeq h2 h5 3) (weylSeq h2 h5 1)
      (tensorLeft (weylSeq h2 h5 3)) := preservesBinaryBiproduct_of_preservesBiproduct _ _ _
  exact ⟨whiskerRightIso a.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso e1.symm _ ≪≫ f) ≪≫
    (tensorLeft (weylSeq h2 h5 3)).mapBiprod _ _ ≪≫ biprod.mapIso b a ≪≫ biprod.braiding _ _⟩

end VerlindeCat

end QuantumSl2
