import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.StageOperators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.StageValues

/-!
# Crystals whose sections over a chart are fractions

Let the sections of a crystal over a chart be fractions of maps from crystals of operators with
poles of bounded order, and let these maps be the maps from powers of colours with poles.  Then the
coefficients of the sections are spanned by products of those of the sections of a torsor over the
chart.

## Main results

* `SatakeTheory.CoarseFunctor.hasChartValues_productValues`: products in an isomorphic module.
* `SatakeTheory.CoarseFunctor.hasChartValues_of_powers`: the coefficients of the sections.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat PowerSeries LaurentSeries
  TensorProduct MonoidalCategory BraidRep

noncomputable section

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Z W : Prestack k} {w : W ⟶ Z} {z : point k ⟶ Z}
  {y : point k ⟶ W} (hy : y ≫ w = z) {P₀ A : StableHomotopy (isStableCategory_qcoh Z)}
  {Q : StableHomotopy (isStableCategory_qcoh (point k))} {d : ℕ}

section Products

variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
  {c : (ι → ℕ) → (unitObject (point k) ⟶ (hoPull z).obj P₀)}
  {r : (ι → Fin d) → ((hoPull z).obj A ⟶ Q)} {M : Type*} [AddCommGroup M] [Module R M]
  (t : M ≃+ (unitObject (point k) ⟶ Q)) {α : R →+* End Q}

/-- Coefficients spanned by products in an isomorphic module. -/
theorem hasChartValues_productValues {E : ι → Submodule R (Fin d × ℕ → R)}
    (ht : ∀ (a : R) m, t (a • m) = t m ≫ α a)
    (h : (Function.Injective fun (v : (hoPull w).obj P₀ ⟶ (hoPull w).obj A) (p : ι → Fin d × ℕ) =>
        c (fun i => (p i).2) ≫ fibreMapOn (hoPullComp hy) v ≫ r fun i => (p i).1) ∧
      (Set.range fun (v : (hoPull w).obj P₀ ⟶ (hoPull w).obj A) (p : ι → Fin d × ℕ) =>
        c (fun i => (p i).2) ≫ fibreMapOn (hoPullComp hy) v ≫ r fun i => (p i).1) =
          (t ∘ ·) '' (tupleSpan M E : Set _)) :
    HasChartValues hy c r (productValues α E) := by
  let _ := Module.compHom (unitObject (point k) ⟶ Q) α
  let τ : M →ₗ[R] (unitObject (point k) ⟶ Q) := { t with map_smul' := ht }
  have hτ : (t ∘ ·) '' (tupleSpan M E : Set ((ι → Fin d × ℕ) → M)) =
      (tupleSpan (unitObject (point k) ⟶ Q) E : Set _) := by
    rw [← map_compLeft_tupleSpan (g := τ) t.surjective E]
    rfl
  have he (e : (ι → ℕ) × (ι → Fin d) → (unitObject (point k) ⟶ Q)) (v) :
      (fun (p : ι → Fin d × ℕ) => c (fun i => (p i).2) ≫ fibreMapOn (hoPullComp hy) v ≫
        r fun i => (p i).1) = (fun p => e (Prod.snd ∘ p, Prod.fst ∘ p)) ↔
          chartValues hy c r v = e :=
    ⟨fun h => funext fun p => congrFun h fun i => (p.2 i, p.1 i), fun h => funext fun p =>
      congrFun h (Prod.snd ∘ p, Prod.fst ∘ p)⟩
  refine ⟨fun v v' hv => h.1 ((he _ v).2 hv), Set.ext fun e => ?_⟩
  exact (exists_congr fun v => (he e v).symm).trans (iff_of_eq (congrArg (_ ∈ ·) (h.2.trans hτ)))

end Products

variable {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {𝒟 : Type*}
  [Category* 𝒟] [MonoidalCategory 𝒟] [Preadditive 𝒟] [MonoidalPreadditive 𝒟] [Linear k 𝒟]
  {P : PolarColours k H 𝒟} {V : FDComod.{u, u} k H} {β : Module.Basis (Fin d) k V} {N : 𝒟}
  {α : R →+* End N} {B : Subalgebra k k⸨X⸩} {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)}
  {C : ℕ → StableHomotopy (isStableCategory_qcoh Z)} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Sections over a chart as fractions of maps from powers** of colours with poles. -/
theorem hasChartValues_of_powers {n : ℕ → ℕ} {l : ℕ} (τ : Fin l ≃ ι)
    (hN : ∀ j, letI := Module.compHom (𝟙_ 𝒟 ⟶ N) α
      Function.Injective (P.powCoeffs β (n j) l N) ∧ (P.powCoeffs β (n j) l N).range =
        (tupleSpan (𝟙_ 𝒟 ⟶ N) fun _ : Fin l => sectionCoeffs (V.coeff β) T (n j)).toAddSubgroup)
    {σ : ∀ j, C j ⟶ P₀} (hσ : ∀ j, IsIso ((hoPull w).map (σ j)))
    (hA : ∀ v : (hoPull w).obj P₀ ⟶ (hoPull w).obj A, ∃ (j : ℕ) (f : C j ⟶ A),
      (hoPull w).map (σ j) ≫ v = (hoPull w).map f)
    {c₀ : (ι → ℕ) → (unitObject (point k) ⟶ (hoPull z).obj P₀)}
    {c : ∀ j, (ι → ℕ) → (unitObject (point k) ⟶ (hoPull z).obj (C j))} {u : ℕ → ι → k⟦X⟧ˣ}
    (hc : ∀ j q, c j q ≫ (hoPull z).map (σ j) =
      ∑ p ∈ Fintype.piFinset fun i => Finset.range (q i + 1),
        (∏ i, coeff (q i - p i) ((u j i)⁻¹ : k⟦X⟧ˣ).1) • c₀ p)
    {r : (ι → Fin d) → ((hoPull z).obj A ⟶ Q)} (t : (𝟙_ 𝒟 ⟶ N) ≃+ (unitObject (point k) ⟶ Q))
    {α' : R →ₐ[k] End Q} (ht : ∀ (a : R) m, t (m ≫ α a) = t m ≫ α' a)
    (e : ∀ j, (C j ⟶ A) ≃ (tensorPow (P.obj V (n j)) l ⟶ N))
    (he : ∀ j (f : C j ⟶ A) (p : ι → Fin d × ℕ),
      c j (fun i => (p i).2) ≫ (hoPull z).map f ≫ r (fun i => (p i).1) =
        t (unitPow l (fun a => P.coef V (n j) ((p (τ a)).2 - n j) (β.coord (p (τ a)).1)) ≫ e j f))
    {E : ι → Submodule R (Fin d × ℕ → R)}
    (hE : ∀ i, Monotone (fun j => (stageCoeffs (V.coeff β) T (n j)).map
      (rowMap R (seriesRow (map (algebraMap k R) (u j i))))) ∧
        ⨆ j, (stageCoeffs (V.coeff β) T (n j)).map
          (rowMap R (seriesRow (map (algebraMap k R) (u j i)))) = E i) :
    HasChartValues hy c₀ r (productValues α'.toRingHom E) := by
  let _ := Module.compHom (𝟙_ 𝒟 ⟶ N) α
  have h j := injective_and_range_of_powCoeffs P β (hN j).1 (congrArg SetLike.coe (hN j).2) (e j) τ
    t (he j)
  refine hasChartValues_productValues hy t ht ?_
  obtain rfl : _ = E := funext fun i => (hE i).2
  refine injective_and_range_of_operators (hoPullComp hy) hσ hA hc r t (fun a m => ?_)
    (fun j => (h j).1) (fun j => (h j).2) fun j j' hj i => (hE i).1 hj
  refine (ht (algebraMap k R a) m).trans ?_
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (a • ·) (Category.comp_id _))

end SatakeTheory.CoarseFunctor

end
