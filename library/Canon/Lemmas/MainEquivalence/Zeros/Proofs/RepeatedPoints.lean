import Canon.Lemmas.MainEquivalence.Reducible.Proofs.OneLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Repeated points

The points of a tuple can be repeated, together with a fixed point. The products of the values of a
class at the repeated points are products of powers of its values at the points.

## Main result

* `SatakeTheory.MainEquivalence.exists_repeatedPoints`: repeated points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Two tuples of points are one, for each decomposition of the labels. -/
theorem exists_comp_tuplesDiagonal {ι κ τ : Type u} {φ : ι → τ} {ψ : κ → τ}
    (h : Function.Bijective (Sum.elim φ ψ)) {W : Prestack k} (f : W ⟶ tuplesDeRham X ι)
    (g : W ⟶ tuplesDeRham X κ) : ∃ s : W ⟶ tuplesDeRham X τ,
      s ≫ tuplesDiagonal X φ = f ∧ s ≫ tuplesDiagonal X ψ = g := by
  have sq := isPullback_tuplesDiagonal_of_bijective X h
  let l := sq.lift (Hom.points f) (Hom.points g)
    ((Hom.points_proj f).trans (Hom.points_proj g).symm)
  have hl : l ≫ (tuplesDeRham X τ).proj = W.proj := by
    rw [← Hom.points_proj (tuplesDiagonal X φ), ← Category.assoc, sq.lift_fst, Hom.points_proj]
  refine ⟨ObjectProperty.homMk (Over.homMk l hl), ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_fst _ _ _))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ _))

variable [CharZero k]

/-- Tuples with points that are repeated and with a fixed point, which is repeated too. -/
theorem exists_repeatedPoints (x : point k ⟶ schemeDeRham X) (n : ℕ) {ι : Type u} [Fintype ι]
    (b : ι → ℕ) : ∃ (κ : Type u) (_ : Fintype κ) (s : tuplesDeRham X ι ⟶ tuplesDeRham X κ),
      Fintype.card κ = n + ∑ i, b i ∧ ∀ {T B : Prestack k} (σ : prod T (schemeDeRham X) ⟶ B)
        (c : SheafClasses B), pullbackClass (prod.map (𝟙 T) s) (valuesClass σ fun _ => c) =
          pullbackClass (prod.fst T _) (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) c ^ n) *
            valuesClass σ fun i => c ^ b i := by
  let μ := ULift.{u} (Fin n)
  let ν := Σ i, ULift.{u} (Fin (b i))
  obtain ⟨z, -, hz, -⟩ := exists_withConstant_entryPoint (ι := PUnit.{u + 1}) x
  obtain ⟨s, h₁, h₂⟩ := exists_comp_tuplesDiagonal (X := X) (φ := (Sum.inl : μ → μ ⊕ ν))
    (ψ := Sum.inr) (by rw [Sum.elim_inl_inr]; exact Function.bijective_id)
    (toPoint (tuplesDeRham X ι) ≫ z ≫ tuplesDiagonal X fun _ => PUnit.unit)
    (tuplesDiagonal X Sigma.fst)
  refine ⟨μ ⊕ ν, inferInstance, s, by simp [μ, ν], fun {T B} σ c => ?_⟩
  have hx (i : μ) : s ≫ entryPoint X (Sum.inl i) = toPoint _ ≫ x := by
    rw [← tuplesDiagonal_comp_entryPoint, ← Category.assoc, h₁, Category.assoc, Category.assoc,
      tuplesDiagonal_comp_entryPoint, hz]
  have hy (i : ν) : s ≫ entryPoint X (Sum.inr i) = entryPoint X i.1 := by
    rw [← tuplesDiagonal_comp_entryPoint, ← Category.assoc, h₂, tuplesDiagonal_comp_entryPoint]
  have key (j : μ ⊕ ν) {y : tuplesDeRham X ι ⟶ schemeDeRham X} (h : s ≫ entryPoint X j = y) :
      pullbackClass (prod.map (𝟙 T) s) (pullbackClass (prod.map (𝟙 T) (entryPoint X j) ≫ σ) c) =
        pullbackClass (prod.map (𝟙 T) y ≫ σ) c := by
    rw [pullbackClass_pullbackClass, ← Category.assoc, Prestack.prod.map_map, Category.id_comp, h]
  have h₀ : prod.map (𝟙 T) (toPoint (tuplesDeRham X ι) ≫ x) =
      prod.fst T (tuplesDeRham X ι) ≫ prod.lift (𝟙 T) (toPoint T ≫ x) := by
    refine prod.hom_ext ?_ ?_
    · rw [Prestack.prod.map_fst, Category.assoc, Prestack.prod.lift_fst]
    · rw [Prestack.prod.map_snd, Category.assoc, Prestack.prod.lift_snd, ← Category.assoc,
        ← Category.assoc, toPoint_ext (_ ≫ toPoint _)]
  rw [valuesClass, map_prod, Fintype.prod_sum_type, valuesClass]
  congr 1
  · rw [Fintype.prod_congr _ _ fun i => key (.inl i) (hx i), Finset.prod_const, map_pow,
      pullbackClass_pullbackClass, ← Category.assoc, ← h₀]
    simp [μ]
  · rw [Fintype.prod_congr _ _ fun i => key (.inr i) (hy i), Fintype.prod_sigma]
    refine Fintype.prod_congr _ _ fun i => ?_
    change ∏ _y : ULift.{u} (Fin (b i)), pullbackClass (prod.map (𝟙 T) (entryPoint X i) ≫ σ) c = _
    rw [Finset.prod_const, map_pow, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]

end SatakeTheory.MainEquivalence

end
