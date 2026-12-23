import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartFractions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerValues

/-!
# Coefficients of maps from tensor powers of colours with poles

Maps from a tensor power of a colour with poles of bounded order are given by families of
coefficients.  The coefficients of lower degree vanish, so the others, numbered from the lowest
degree on, suffice.

## Main results

* `SatakeTheory.CoarseFunctor.injective_and_range_of_powCoeffs`
-/

universe w v u

open CategoryTheory MonoidalCategory BraidRep LaurentSeries TensorProduct

noncomputable section

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

/-- Products of families in other positions. -/
theorem map_tupleSpan_funLeft {R P Q M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [Fintype κ] (σ : κ ≃ ι) (s : P → Q) (E : Submodule R (Q → R)) :
    (tupleSpan M fun _ : κ => E).map (LinearMap.funLeft R M fun (p : ι → P) a => s (p (σ a))) =
      tupleSpan M fun _ : ι => E.map (LinearMap.funLeft R R s) := by
  rw [tupleSpan, Submodule.map_span]
  refine congrArg _ (Set.ext fun f => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨e, he, m, rfl⟩, rfl⟩
    refine ⟨fun i => e (σ.symm i) ∘ s, fun i => ⟨_, he _, rfl⟩, m, funext fun p => ?_⟩
    have h : ∏ a, e a (s (p (σ a))) = ∏ i, e (σ.symm i) (s (p i)) :=
      Fintype.prod_equiv σ _ _ fun a => by simp
    exact congrArg (· • m) h
  · rintro ⟨e, he, m, rfl⟩
    choose e' he' h using he
    refine ⟨_, ⟨fun a => e' (σ a), fun a => he' _, m, rfl⟩, funext fun p => ?_⟩
    have h : ∏ a, e' (σ a) (s (p (σ a))) = ∏ i, e i (p i) :=
      Fintype.prod_equiv σ _ _ fun a => congrFun (h (σ a)) (p (σ a))
    exact congrArg (· • m) h

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {D : Type v} [Category.{w} D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]

/-- A product of maps from the unit is zero if one of them is. -/
theorem unitPow_eq_zero {A : D} {l : ℕ} {a : Fin l → (𝟙_ D ⟶ A)} {i : Fin l} (h : a i = 0) :
    unitPow l a = 0 := by
  induction l with
  | zero => exact i.elim0
  | succ l ih =>
    have key : a 0 ⊗ₘ unitPow l (Fin.tail a) = 0 := by
      refine Fin.cases (fun h => ?_) (fun i h => ?_) i h
      · rw [h, MonoidalPreadditive.zero_tensor]
      · rw [ih (a := Fin.tail a) h, MonoidalPreadditive.tensor_zero]
    exact (congrArg ((λ_ (𝟙_ D)).inv ≫ ·) key).trans Limits.comp_zero

variable [Linear k D] (P : PolarColours k H D) {d : ℕ} {V : FDComod.{u, u} k H}
  (β : Module.Basis (Fin d) k V) {n l : ℕ} {N : D} [Module R (𝟙_ D ⟶ N)] {B : Subalgebra k k⸨X⸩}
  {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)}
  {𝒯 𝒟 : Type*} [Category* 𝒯] [Category* 𝒟] [Preadditive 𝒟] {F : 𝒯 ⥤ 𝒟} {K A : 𝒯} {O Q : 𝒟}
  {ι : Type*} [Fintype ι]

/-- **Maps from a tensor power of a colour with poles** of order at most `n` are given by their
coefficients of degree at least `-n`, which are the families spanned by products. -/
theorem injective_and_range_of_powCoeffs (h : Function.Injective (P.powCoeffs β n l N))
    (h' : Set.range (P.powCoeffs β n l N) =
      tupleSpan (𝟙_ D ⟶ N) fun _ : Fin l => sectionCoeffs (V.coeff β) T n)
    (e : (K ⟶ A) ≃ (tensorPow (P.obj V n) l ⟶ N)) (σ : Fin l ≃ ι)
    {c : (ι → ℕ) → (O ⟶ F.obj K)} {r : (ι → Fin d) → (F.obj A ⟶ Q)}
    (t : (𝟙_ D ⟶ N) ≃+ (O ⟶ Q))
    (he : ∀ (f : K ⟶ A) (p : ι → Fin d × ℕ),
      c (fun i => (p i).2) ≫ F.map f ≫ r (fun i => (p i).1) =
        t (unitPow l (fun a => P.coef V n ((p (σ a)).2 - n) (β.coord (p (σ a)).1)) ≫ e f)) :
    (Function.Injective fun (f : K ⟶ A) (p : ι → Fin d × ℕ) =>
      c (fun i => (p i).2) ≫ F.map f ≫ r fun i => (p i).1) ∧
    (Set.range fun (f : K ⟶ A) (p : ι → Fin d × ℕ) =>
      c (fun i => (p i).2) ≫ F.map f ≫ r fun i => (p i).1) = (t ∘ ·) ''
        (tupleSpan (𝟙_ D ⟶ N) fun _ : ι => stageCoeffs (V.coeff β) T n : Set _) := by
  let ρ := LinearMap.funLeft R (𝟙_ D ⟶ N) fun (p : ι → Fin d × ℕ) a =>
    ((p (σ a)).1, ((p (σ a)).2 : ℤ) - n)
  have hf : (fun (f : K ⟶ A) (p : ι → Fin d × ℕ) =>
      c (fun i => (p i).2) ≫ F.map f ≫ r fun i => (p i).1) =
        (t ∘ ·) ∘ (ρ ∘ P.powCoeffs β n l N) ∘ e := funext fun f => funext fun p => he f p
  have hρ : Function.Injective (ρ ∘ P.powCoeffs β n l N) := fun g g' hg => h (funext fun p => by
    by_cases hp : ∀ a, (-n : ℤ) ≤ (p a).2
    · let q : ι → Fin d × ℕ := fun i => ((p (σ.symm i)).1, ((p (σ.symm i)).2 + n).toNat)
      have hq : (fun a => ((q (σ a)).1, ((q (σ a)).2 : ℤ) - n)) = p := funext fun a =>
        Prod.ext (by simp [q]) (by have := hp a; simp [q]; omega)
      exact hq ▸ congrFun hg q
    · push Not at hp
      obtain ⟨a, ha⟩ := hp
      have h₀ (g) : P.powCoeffs β n l N g p = 0 := (congrArg (· ≫ g) (unitPow_eq_zero (i := a)
        (by rw [P.coef_eq_zero V n ha]; rfl))).trans Limits.zero_comp
      rw [h₀, h₀])
  rw [hf]
  refine ⟨t.injective.comp_left.comp (hρ.comp e.injective), ?_⟩
  rw [Set.range_comp, e.surjective.range_comp, Set.range_comp, h', ← Submodule.map_coe]
  exact congrArg (fun E : Submodule R ((ι → Fin d × ℕ) → (𝟙_ D ⟶ N)) =>
    (fun f : (ι → Fin d × ℕ) → (𝟙_ D ⟶ N) => t ∘ f) '' E)
    (map_tupleSpan_funLeft σ (fun q : Fin d × ℕ => (q.1, (q.2 : ℤ) - n)) _)

end SatakeTheory.CoarseFunctor

end
