import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarNorm
import Mathlib.Analysis.Seminorm

/-!
# Semisimple C*-categories by objects with scalar endomorphisms

Let `D` be a `ℂ`-linear category with finite biproducts and a proper dagger in which every
object is a finite biproduct of objects `S` with `End S = ℂ`. A non-zero morphism between such
objects is an isomorphism, so `D` is semisimple and locally finite abelian; if moreover the
dagger is C*-positive, `D` has C*-norms.

## Main results

* `TensorCat.isIso_of_ne_zero_of_scalar_end`: the Schur lemma for a proper dagger.
* `TensorCat.isLocallyFinite_of_scalar_biproducts`, `TensorCat.isSemisimple_of_scalar_biproducts`.
* `TensorCat.exists_cstarSeminorm`: the C*-norms as seminorms.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Filter Topology

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- With a proper dagger, a non-zero morphism between objects with scalar endomorphisms is an
isomorphism. -/
theorem isIso_of_ne_zero_of_scalar_end
    (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0) {S T : D}
    (hS : Function.Bijective (algebraMap ℂ (End S)))
    (hT : Function.Bijective (algebraMap ℂ (End T))) (f : S ⟶ T) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨c, hc⟩ := exists_smul_id_eq hS (f ≫ dagger f)
  obtain ⟨e, he⟩ := exists_smul_id_eq hT (dagger f ≫ f)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    have := hproper (dagger f) (by rw [dagger_dagger]; exact hc.symm)
    exact hf (by rw [← dagger_dagger f, this, map_zero])
  have h : c • f = e • f := by
    calc c • f = (c • 𝟙 S) ≫ f := by rw [Linear.smul_comp, Category.id_comp]
      _ = f ≫ (e • 𝟙 T) := by rw [hc, he, Category.assoc]
      _ = e • f := by rw [Linear.comp_smul, Category.comp_id]
  have hce : c = e := by
    by_contra hne
    have h' : (c - e) • f = 0 := by rw [sub_smul, h, sub_self]
    apply hf
    rw [← one_smul ℂ f, ← inv_mul_cancel₀ (sub_ne_zero.2 hne), mul_smul, h', smul_zero]
  refine ⟨⟨c⁻¹ • dagger f, ?_, ?_⟩⟩
  · rw [Linear.comp_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rw [Linear.smul_comp, ← he, ← hce, smul_smul, inv_mul_cancel₀ hc0, one_smul]

variable (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
  (hdec : ∀ X : D, ∃ (n : ℕ) (S : Fin n → D) (b : Bicone S),
    (∀ i, Function.Bijective (algebraMap ℂ (End (S i)))) ∧ Nonempty b.IsBilimit ∧
      Nonempty (X ≅ b.pt))

include hproper hdec

/-- With a proper dagger, a category with finite biproducts whose objects are finite biproducts
of objects with scalar endomorphisms is locally finite abelian. -/
theorem isLocallyFinite_of_scalar_biproducts [HasFiniteBiproducts D] : IsLocallyFinite ℂ D :=
  SemisimpleAbelian.isLocallyFinite_of_schur ℂ
    (fun S : D => Function.Bijective (algebraMap ℂ (End S)))
    (fun hS hT f hf => isIso_of_ne_zero_of_scalar_end hproper hS hT f hf)
    (fun S T hS hT => by
      by_cases h : ∀ f : S ⟶ T, f = 0
      · exact ⟨⟨∅, eq_top_iff.2 fun f _ => by simp [h f]⟩⟩
      · obtain ⟨f, hf⟩ := not_forall.1 h
        have := isIso_of_ne_zero_of_scalar_end hproper hS hT f hf
        refine Module.Finite.of_surjective (LinearMap.toSpanSingleton ℂ (S ⟶ T) f) fun g => ?_
        obtain ⟨c, hc⟩ := exists_smul_id_eq hS (g ≫ inv f)
        refine ⟨c, ?_⟩
        rw [LinearMap.toSpanSingleton_apply]
        have h1 := congrArg (fun x => x ≫ f) hc
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Linear.smul_comp,
          Category.id_comp] at h1
        exact h1)
    hdec

/-- With a proper dagger, a category whose objects are finite biproducts of objects with scalar
endomorphisms is semisimple. -/
theorem isSemisimple_of_scalar_biproducts : IsSemisimple D :=
  SemisimpleAbelian.isSemisimple_of_schur D
    (fun S : D => Function.Bijective (algebraMap ℂ (End S)))
    (fun hS hT f hf => isIso_of_ne_zero_of_scalar_end hproper hS hT f hf) hdec

omit hproper hdec

/-- A semisimple locally finite category with the two positivity laws has complete seminorms,
definite, submultiplicative and with the C*-identity. -/
theorem exists_cstarSeminorm [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] :
    ∃ N : ∀ X Y : D, Seminorm ℂ (X ⟶ Y),
      (∀ (X Y : D) (f : X ⟶ Y), N X Y f = 0 → f = 0) ∧
        (∀ (X Y : D) (u : ℕ → (X ⟶ Y)),
          (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N X Y (u p - u q) < ε) →
            ∃ f, Tendsto (fun n => N X Y (u n - f)) atTop (𝓝 0)) ∧
        (∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
        ∀ (X Y : D) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2 := by
  obtain ⟨N, hnn, hdef, hadd, hsmul, hmul, -, hstar, hcomp⟩ := exists_cstarNorm (D := D)
  refine ⟨fun X Y => Seminorm.of (N X Y) (hadd X Y) (hsmul X Y), fun X Y f => (hdef X Y f).1,
    fun X Y u hu => ?_, hmul, hstar⟩
  obtain ⟨f, hf⟩ := hcomp X Y u hu
  refine ⟨f, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n₀, h⟩ := hf ε hε
  exact ⟨n₀, fun n hn => by
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.2 ⟨lt_of_lt_of_le (neg_neg_of_pos hε) (hnn X Y _), h n hn⟩⟩

end TensorCat
