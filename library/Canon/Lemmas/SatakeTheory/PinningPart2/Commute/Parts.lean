import Canon.LanglandsStatement.SupportedExt
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.Stable

/-!
# Operators that make cup pairs on the parts of an object

Let an object `O'` be the sum of parts `O n`. An operator on families of classes out of `O'` that
makes cup pairs with them on each part respects relations by a class of the target between paired
classes.

## Main results

* `SatakeTheory.AreCupPairs`: cup pairs in all degrees.
* `SatakeTheory.gradedComp_eq_of_parts`
-/

noncomputable section

universe w w' t t' v v' u u'

open CategoryTheory Limits DerivedCategory CategoryTheory.Abelian Finset LanglandsSatake
  LanglandsStatement
open scoped DirectSum

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]

/-- Two families of classes are cup pairs in all degrees, and the second vanishes below the degree
of the pairs. -/
def AreCupPairs {O A M : C} (p : O ⟶ A) {s t : ℤ}
    (χ : ShiftedHom ((singleFunctor C 0).obj A) ((singleFunctor C 0).obj O) s →+
      ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj O) t) (a : ℕ)
    (z z' : ∀ q, Ext.{w} O M q) : Prop :=
  (∀ q, IsCupPair ((singleFunctor C 0).map p) χ (a : ℤ) (z q).hom (z' (q + a)).hom) ∧
    ∀ q, q < a → z' q = 0

/-- The classes in all degrees of two classes of integral degrees, the second of which is zero with
the first, are cup pairs if they are in the degree of the first. -/
theorem areCupPairs_of_intExt {O A M : C} {p : O ⟶ A} {s t : ℤ}
    {χ : ShiftedHom ((singleFunctor C 0).obj A) ((singleFunctor C 0).obj O) s →+
      ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj O) t} {a : ℕ} {d d' : ℤ}
    (hd : d' = d + a) (v : IntExt O M d) (v' : IntExt O M d')
    (h : ∀ (q : ℕ) (hq : (q : ℤ) = d) (hq' : ((q + a : ℕ) : ℤ) = d'),
      IsCupPair ((singleFunctor C 0).map p) χ (a : ℤ) (v ⟨q, hq⟩).hom (v' ⟨q + a, hq'⟩).hom)
    (h0 : v = 0 → v' = 0) {z z' : ∀ q, Ext.{w} O M q}
    (hz : ∀ q, z q = if hq : (q : ℤ) = d then v ⟨q, hq⟩ else 0)
    (hz' : ∀ q, z' q = if hq : (q : ℤ) = d' then v' ⟨q, hq⟩ else 0) :
    AreCupPairs p χ a z z' := by
  subst hd
  refine ⟨fun q => ?_, fun q hqa => ?_⟩
  · rw [hz, hz']
    by_cases hq : (q : ℤ) = d
    · rw [dif_pos hq, dif_pos (show ((q + a : ℕ) : ℤ) = d + a by omega)]
      exact h q hq _
    · rw [dif_neg hq, dif_neg (show ¬((q + a : ℕ) : ℤ) = d + a by omega), Ext.zero_hom,
        Ext.zero_hom]
      exact IsCupPair.zero (Nat.cast_add q a)
  · rw [hz']
    by_cases hq : (q : ℤ) = d + a
    · rw [dif_pos hq, h0 (funext fun m => by have := m.2; omega)]
      rfl
    · rw [dif_neg hq]

/-- A linear map that makes cup pairs on the summands of a direct sum makes them everywhere. -/
theorem areCupPairs_of_lof {R : Type*} [CommRing R] [Linear R C] {ι : Type*} [DecidableEq ι]
    {β : ι → Type*} [∀ i, AddCommGroup (β i)] [∀ i, Module R (β i)] {O A M O' : C} (i : O ⟶ O')
    {p : O ⟶ A} {s t : ℤ}
    {χ : ShiftedHom ((singleFunctor C 0).obj A) ((singleFunctor C 0).obj O) s →+
      ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj O) t} {a : ℕ}
    (L : (⨁ i, β i) →ₗ[R] ∀ q, Ext.{w} O' M q) (T : (⨁ i, β i) →ₗ[R] (⨁ i, β i))
    (h : ∀ j b, AreCupPairs p χ a (gradedPre i (L (DirectSum.lof R ι β j b)))
      (gradedPre i (L (T (DirectSum.lof R ι β j b))))) (z : ⨁ i, β i) :
    AreCupPairs p χ a (gradedPre i (L z)) (gradedPre i (L (T z))) := by
  induction z using DirectSum.induction_on with
  | zero =>
    simp only [map_zero]
    refine ⟨fun q => ?_, fun q _ => Ext.comp_zero _ _ _ _ _⟩
    simp only [gradedPre, Pi.zero_apply, Ext.comp_zero, Ext.zero_hom]
    exact IsCupPair.zero (Nat.cast_add q a)
  | of i b => exact h i b
  | add z z' hz hz' =>
    simp only [map_add]
    refine ⟨fun q => ?_, fun q hq => ?_⟩
    · simp only [gradedPre, Pi.add_apply, Ext.comp_add, Ext.add_hom]
      exact (hz.1 q).add (hz'.1 q)
    · exact (Ext.comp_add _ _ _ _).trans ((congrArg₂ (· + ·) (hz.2 q hq) (hz'.2 q hq)).trans
        (add_zero _))

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasExt.{w'} C']
  [HasDerivedCategory.{t'} C']
  (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R : DerivedCategory C' ⥤ DerivedCategory C} (adj : F.mapDerivedCategory ⊣ R)
  {M O' : C} {K : C'} (ψ : ∀ i, Ext.{w'} (F.obj M) K i) (τ : Ext.{w'} K K 2) {a : ℕ}
  {O A : ℕ → C} {i : ∀ n, O n ⟶ O'} {r : ∀ n, O' ⟶ O n} {S : Finset ℕ} {p : ∀ n, O n ⟶ A n}
  {s t : ℕ → ℤ}

include adj in
/-- **Operators that make cup pairs on the parts of an object respect relations by a class of the
target between paired classes.** -/
theorem gradedComp_eq_of_parts (hS : ∑ n ∈ S, r n ≫ i n = 𝟙 O') (hst : ∀ n, s n + (a : ℤ) = t n)
    {H : Type*} (L : H → ∀ q, Ext.{w} O' M q) (T : H → H)
    (hp : ∀ n, ∃ χ :
        ShiftedHom ((singleFunctor C 0).obj (A n)) ((singleFunctor C 0).obj (O n)) (s n) →+
          ShiftedHom ((singleFunctor C 0).obj (O n)) ((singleFunctor C 0).obj (O n)) (t n),
      ∀ z, AreCupPairs (p n) χ a (gradedPre (i n) (L z)) (gradedPre (i n) (L (T z))))
    (huniq : ∀ (n : ℕ) (m : ℤ) (g : ShiftedHom ((singleFunctor C 0).obj (A n))
      (R.obj ((singleFunctor C' 0).obj K)) m), (singleFunctor C 0).map (p n) ≫ g = 0 → g = 0)
    (hdet : ∀ (n : ℕ) (m : ℤ) (y : ShiftedHom ((singleFunctor C 0).obj (O n))
        (R.obj ((singleFunctor C' 0).obj K)) m),
      (∀ (l : ℤ) (w : ShiftedHom (R.obj ((singleFunctor C' 0).obj K))
        ((singleFunctor C 0).obj (O n)) l) (e : l + m = t n), y.comp w e = 0) → y = 0)
    {y y' : H} (he : gradedComp (gradedComp (gradedMap F (L y)) ψ) (gradedSingle τ) =
      gradedComp (gradedMap F (L y')) ψ) :
    gradedComp (gradedComp (gradedMap F (L (T y))) ψ) (gradedSingle τ) =
      gradedComp (gradedMap F (L (T y'))) ψ := by
  have hpre : ∀ n z, gradedComp (gradedMap F (gradedPre (i n) (L z))) ψ =
      gradedPre (F.map (i n)) (gradedComp (gradedMap F (L z)) ψ) := fun n z => by
    rw [← gradedPre_gradedComp, gradedMap_gradedPre]
  have hpart : ∀ n, gradedPre (F.map (i n))
        (gradedComp (gradedComp (gradedMap F (L (T y))) ψ) (gradedSingle τ)) =
      gradedPre (F.map (i n)) (gradedComp (gradedMap F (L (T y'))) ψ) := fun n => by
    obtain ⟨χ, h⟩ := hp n
    rw [← gradedPre_gradedComp, ← hpre, ← hpre]
    refine gradedComp_eq_of_cupPairs F adj ψ τ (hst n) (huniq n) (hdet n) _ _ _ _ (h y).1 (h y').1
      (h y).2 (h y').2 ?_
    rw [hpre, hpre, gradedPre_gradedComp, he]
  funext m
  have hsum : ∑ n ∈ S, F.map (r n) ≫ F.map (i n) = 𝟙 (F.obj O') := by
    simp only [← Functor.map_comp, ← Functor.map_sum, hS, F.map_id]
  rw [← sum_mk₀_comp_eq _ _ hsum (gradedComp _ (gradedSingle τ) m),
    ← sum_mk₀_comp_eq _ _ hsum (gradedComp (gradedMap F _) ψ m)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀_assoc]
  exact congrArg (fun w => (Ext.mk₀ _).comp w (zero_add m)) (congrFun (hpart n) m)

end SatakeTheory

end
