/-
The quotient of the idempotent completion of the Temperley–Lieb category at the loop value
`2 cos (π / (k + 2))` and the Verlinde category of quantum `sl₂` at `q = e ^ (π i / (k + 2))`.
-/
import Canon.Lemmas.QuantumSl2.VerlindeFusion
import Canon.Lemmas.QuantumSl2.WeylObject
import Canon.Lemmas.Semisimple.DecompositionFunctor
import Canon.Lemmas.Semisimple.TensorDecomposition
import Canon.Lemmas.TemperleyLieb.FusionFunctor
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.QuantumSl2.WeylObject
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Jones–Wenzl objects and the objects `V_a` of the Verlinde category

Let `k ≥ 1`, `δ = 2 cos (π / (k + 2))` and `q = e ^ (π i / (k + 2))`, and let `s` be a square
root of `q`. In the idempotent completion of the Temperley–Lieb category with loop value `δ`
divided by its negligible morphisms, the objects `f_0, …, f_k` of the Jones–Wenzl idempotents
form a Hom-orthogonal family of objects with scalar endomorphisms, of which every object is a
finite direct sum. The images `V_0, …, V_k` of the Weyl modules form such a family in the
Verlinde category of quantum `sl₂` at `q = s ^ 2`. Hence there is a full and faithful linear
functor from the first category to the second that takes `f_a` to `V_a`
(`CategoryTheory.Semisimple.exists_fullyFaithful_of_families`). Since the two families have
the same fusion rules it takes `f_a ⊗ f_b` to an object isomorphic to `V_a ⊗ V_b`, and since the
tensor products are additive in each variable it takes the tensor product of any two objects to
an object isomorphic to the tensor product of their images
(`CategoryTheory.Semisimple.Decomposition.nonempty_iso_tensor`).

* `CategoryTheory.Semisimple.bijective_algebraMap_end_of_scalar`: the endomorphism ring of a
  nonzero object with scalar endomorphisms is the ground field.
* `CategoryTheory.Semisimple.nonempty_map_iso_of_finrank_hom_eq`: a full and faithful linear
  functor takes an object to a given finite direct sum with the same multiplicities.
* `TemperleyLiebB.exists_functor_verlindeCat`: the functor.
-/

namespace CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {I : Type u₃} {X : I → C} {Y : I → D}

/-- The endomorphism ring of a nonzero object all of whose endomorphisms are scalar multiples of
the identity is the ground field. -/
theorem bijective_algebraMap_end_of_scalar {Z : C} (h0 : 𝟙 Z ≠ 0)
    (hZ : ∀ f : Z ⟶ Z, ∃ c : k, f = c • 𝟙 Z) : Function.Bijective (algebraMap k (End Z)) := by
  refine ⟨fun c c' h => TensorCat.smul_id_injective k h0 ?_, fun f => ?_⟩
  · simpa only [TensorCat.algebraMap_end_apply] using h
  · obtain ⟨c, hc⟩ := hZ f
    exact ⟨c, (TensorCat.algebraMap_end_apply Z c).trans hc.symm⟩

/-- Let `F` be a full and faithful linear functor that takes the members `X i` of a family to
objects isomorphic to the members `Y i` of a Hom-orthogonal family of nonzero objects with
scalar endomorphisms. If `F A` and `B` are finite direct sums of members of `Y`, and the space
of morphisms from `X i` to `A` has the dimension of the space of morphisms from `Y i` to `B` for
every `i`, then `F A` is isomorphic to `B`. -/
theorem nonempty_map_iso_of_finrank_hom_eq (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (e : ∀ i, Nonempty (F.obj (X i) ≅ Y i)) (oY : HomOrthogonal Y)
    (hY : ∀ i (f : Y i ⟶ Y i), ∃ c : k, f = c • 𝟙 (Y i)) (h0 : ∀ i, 𝟙 (Y i) ≠ 0) {A : C} {B : D}
    (dA : Decomposition Y (F.obj A)) (dB : Decomposition Y B)
    (h : ∀ i, Module.finrank k (X i ⟶ A) = Module.finrank k (Y i ⟶ B)) :
    Nonempty (F.obj A ≅ B) := by
  refine dA.nonempty_iso_of_finrank_hom_eq dB oY hY h0 fun i => ?_
  obtain ⟨ei⟩ := e i
  rw [← h i, ← (Linear.homCongr k ei (Iso.refl (F.obj A))).finrank_eq]
  exact (LinearEquiv.ofBijective (F.mapLinearMap k)
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

end CategoryTheory.Semisimple

namespace TemperleyLiebB

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory

/-- For a square root `s` of `e ^ (π i / (k + 2))` the fourth power of `s` is a primitive root of
unity of order `k + 2`. -/
theorem isPrimitiveRoot_pow_four_of_sq_eq (k : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((k : ℂ) + 2))) :
    IsPrimitiveRoot ((s : ℂ) ^ 4) (k + 2) := by
  have h4 : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / ((k + 2 : ℕ) : ℂ)) := by
    rw [show (s : ℂ) ^ 4 = ((s : ℂ) ^ 2) ^ 2 by ring, hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h4]
  exact Complex.isPrimitiveRoot_exp (k + 2) (by omega)

/-- **The Jones–Wenzl objects correspond to the objects `V_a` of the Verlinde category.** Let
`k ≥ 1`, let `δ = 2 cos (π / (k + 2))` and let `s` be a square root of `e ^ (π i / (k + 2))`.
There is a full and faithful linear functor from the idempotent completion of the
Temperley–Lieb category with loop value `δ` divided by its negligible morphisms to the Verlinde
category of quantum `sl₂` at `q = s ^ 2` that takes the object `f_a` of the Jones–Wenzl
idempotent on `a ≤ k` strands to an object isomorphic to `V_a`, which is defined because the
quantum integers `[1], …, [a]` at `q` do not vanish, and the tensor product of two objects to an
object isomorphic to the tensor product of their images. -/
theorem exists_functor_verlindeCat (k : ℕ) (hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((k : ℂ) + 2))) :
    ∃ (F : Quotient (karoubiNegligibleRel ℂ
          ((2 * Real.cos (Real.pi / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) ⥤ QuantumSl2.VerlindeCat s)
        (_ : F.Additive), F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
      (∀ a : ℕ, a ≤ k →
        ∃ h : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0,
          Nonempty (F.obj ((Quotient.functor (karoubiNegligibleRel ℂ _)).obj (jwKaroubi ℂ _ a)) ≅
            QuantumSl2.VerlindeCat.weyl s a h)) ∧
      ∀ P P' : Idempotents.Karoubi (TLCat ℂ _),
        Nonempty (F.obj ((Quotient.functor (karoubiNegligibleRel ℂ _)).obj (karoubiTensor P P')) ≅
          F.obj ((Quotient.functor (karoubiNegligibleRel ℂ _)).obj P) ⊗
            F.obj ((Quotient.functor (karoubiNegligibleRel ℂ _)).obj P')) := by
  have hΔ : ∀ l : ℕ, l < k + 1 → (Polynomial.Chebyshev.S ℂ l).eval
      ((2 * Real.cos (Real.pi / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := fun l hl =>
    ChebyshevValues.eval_S_complex_ne_zero (k + 2) l (by omega)
  have hS : (Polynomial.Chebyshev.S ℂ ((k + 1 : ℕ) : ℤ)).eval
      ((2 * Real.cos (Real.pi / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) = 0 :=
    eval_S_two_mul_cos_pi_div_eq_zero (k + 2) (by omega)
  obtain ⟨o, hsc, h0, hdec⟩ := karoubiQuotient_schur ℂ _ (k + 1) hΔ hS
  have hzero := isZero_functor_obj_jwKaroubi ℂ _ (k + 1) hΔ hS
  have hℓ : 2 ≤ k + 2 := by omega
  have hp := isPrimitiveRoot_pow_four_of_sq_eq k s hs
  have oY := QuantumSl2.VerlindeCat.homOrthogonal_weylSeq hℓ hp k rfl
  have hY := fun (i : Fin (k + 1)) f => QuantumSl2.VerlindeCat.end_weylSeq hℓ hp i f
  have hY0 := QuantumSl2.VerlindeCat.id_weylSeq_ne_zero hℓ hp k rfl
  obtain ⟨F, hFa, hFl, hFf, hFff, hF⟩ := exists_fullyFaithful_of_families (k := ℂ)
    (fun i : Fin (k + 1) => QuantumSl2.VerlindeCat.weylSeq hℓ hp i) o
    (fun i => bijective_algebraMap_end_of_scalar (h0 i) (hsc i)) oY
    (fun i => bijective_algebraMap_end_of_scalar (hY0 i) (hY i)) hdec
  refine ⟨F, hFa, hFl, hFf, hFff, fun a ha => ?_, fun P P' => ?_⟩
  · refine ⟨QuantumSl2.qInt_sq_ne_zero_of_lt hℓ hp (show a < k + 2 by omega), ?_⟩
    rw [QuantumSl2.VerlindeCat.weyl_eq_weylSeq hℓ hp (show a < k + 2 by omega)]
    exact hF ⟨a, by omega⟩
  · refine Decomposition.nonempty_iso_tensor F (fun A => fusionLeft A.as)
      (fun B => fusionRight B.as) (fun _ _ => rfl) (fun i i' => ?_) (hdec _).some (hdec _).some
    obtain ⟨ei⟩ := hF i
    obtain ⟨ei'⟩ := hF i'
    obtain ⟨dA⟩ := QuantumSl2.VerlindeCat.nonempty_decomposition_weylSeq hℓ hp k rfl
      (F.obj ((Quotient.functor (karoubiNegligibleRel ℂ _)).obj
        (karoubiTensor (jwKaroubi ℂ _ i) (jwKaroubi ℂ _ i'))))
    obtain ⟨dB⟩ := QuantumSl2.VerlindeCat.nonempty_decomposition_weylSeq hℓ hp k rfl
      (QuantumSl2.VerlindeCat.weylSeq hℓ hp i ⊗ QuantumSl2.VerlindeCat.weylSeq hℓ hp i')
    obtain ⟨e⟩ := nonempty_map_iso_of_finrank_hom_eq (k := ℂ) F hF oY hY hY0 dA dB fun c => by
      rw [(fusion_rules_of_schur k hk hΔ o hsc h0 hdec hzero i i' (by omega) (by omega)).2 c
          (by omega),
        QuantumSl2.VerlindeCat.finrank_hom_weylSeq_tensor' hℓ hp k rfl i i' c (by omega)
          (by omega) (by omega)]
    exact ⟨e ≪≫ (ei ⊗ᵢ ei').symm⟩

end TemperleyLiebB
