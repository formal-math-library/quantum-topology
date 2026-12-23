import Canon.Lemmas.Supplements.WebsterWilliamson.NormalisedSystems
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FlatLevels
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The members of a constructible complex

Let `O` be the ring of integers of an extension of the field of `ℓ`-adic numbers. A constructible
complex is a normalised bounded complex of flat modules over the rings `ℤ / ℓ ^ m`. Its members are
isomorphic to bounded complexes of flat modules over the rings `O / ℓ ^ m`.

## Main result

* `Supplements.Towers.exists_flat_of_isNormalised`
-/

open CategoryTheory Limits Opposite DerivedCategory WebsterWilliamson
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements.Towers

/-- If the map from `R P` to the complex `P` is a quasi-isomorphism, then `P` is isomorphic to a
complex of the objects that `R` gives. -/
theorem exists_of_isInvertible {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {R D : A ⥤ A} [D.Additive] [R.Additive] {τ : 𝟭 A ⟶ D} {adj : R ⊣ D} {P : CochainComplex A ℤ}
    (hP : IsInvertible τ adj P) {Φ : ObjectProperty A} (h : ∀ i, Φ (R.obj (P.X i))) :
    ∃ P' : CochainComplex A ℤ, (∀ n, P.IsStrictlyGE n → P'.IsStrictlyGE n) ∧
      (∀ n, P.IsStrictlyLE n → P'.IsStrictlyLE n) ∧ (∀ i, Φ (P'.X i)) ∧
        Nonempty (Q.obj P' ≅ Q.obj P) :=
  have : QuasiIso (counitMap τ adj P) := hP
  ⟨(R.mapHomologicalComplex _).obj P, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, h,
    ⟨asIso (Q.map (counitMap τ adj P))⟩⟩

/-- The condition for the powers of a number, with coefficients. -/
theorem killsMultiples_of_hasRoots {R C : Type*} [CommRing R] [Category* C] [Abelian C] [Linear R C]
    {c i j : ℕ} {V : C} (h : HasRoots c i j V) : KillsMultiples (R := R) (c ^ i) (c ^ j) V :=
  fun X x hx ↦ by
    simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hx ⊢
    exact h x hx

open ModuleSystem

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The members of the reduction of a system of flat modules over the rings `ℤ / ℓ ^ m` are flat
over the rings `O / ℓ ^ m`. -/
theorem killsMultiples_reduction {V : Adic.ModuleSystem S F E} (hV : flatModule S F E V) {m : ℕ}
    {x y : IntegerRing E} (hxy : x * y = (ℓ : IntegerRing E) ^ m) :
    KillsMultiples x y ((member S F E m).obj ((reduction S F E).obj V)) := by
  obtain _ | m := m
  · have h := ((reduction S F E).obj V).property 0
    rw [pow_zero, one_smul] at h
    exact fun X u _ ↦ ⟨X, 𝟙 X, inferInstance, 0, ((IsZero.iff_id_eq_zero _).2 h).eq_of_tgt _ _⟩
  have hV' (i j n : ℕ) (h : i + j = n) : KillsMultiples (R := IntegerRing E) (ℓ ^ i) (ℓ ^ j)
      ((member S F E n).obj V) := by
    subst h
    exact killsMultiples_of_hasRoots (hasRoots_member hV i j)
  obtain ⟨_, h₀, hπ⟩ := exact_reductionπ (m + 1) V
  have hπ' : ∃ w, (ShortComplex.mk ((ℓ : IntegerRing E) ^ (m + 1) • 𝟙 _)
      ((reductionπ S F E (m + 1)).app V) w).Exact := by
    simpa only [natCast_pow_smul_id] using ⟨h₀, hπ⟩
  refine killsMultiples_of_exact (c := (ℓ : IntegerRing E)) hxy hπ'.choose_spec
    (killsMultiples_of_pow (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
      (Nat.le_add_left 2 m) ?_ ?_ ?_ ?_)
  · rw [natCast_pow_smul_id]
    exact V.property (m + 2)
  · simpa using hV' 1 (m + 1) (m + 2) (add_comm 1 (m + 1))
  · simpa using hV' (m + 1) 1 (m + 2) rfl
  · rw [← mul_assoc, hxy, ← pow_succ]

/-- A normalised complex of flat modules over the rings `ℤ / ℓ ^ m` is isomorphic to a complex of
flat modules over the rings `O / ℓ ^ m`. -/
theorem exists_flat_of_isNormalised {P : CochainComplex (Adic.ModuleSystem S F E) ℤ}
    (hP : ∀ i, flatModule S F E (P.X i)) (h : IsNormalised P) :
    ∃ P' : CochainComplex (Adic.ModuleSystem S F E) ℤ, (∀ n, P.IsStrictlyGE n → P'.IsStrictlyGE n) ∧
      (∀ n, P.IsStrictlyLE n → P'.IsStrictlyLE n) ∧ (∀ i m (x y : IntegerRing E), x * y = ℓ ^ m →
        KillsMultiples x y ((member S F E m).obj (P'.X i))) ∧ Nonempty (Q.obj P' ≅ Q.obj P) :=
  exists_of_isInvertible (isNormalised_iff.1 h)
    (Φ := fun V ↦ ∀ m (x y : IntegerRing E), x * y = ℓ ^ m →
      KillsMultiples x y ((member S F E m).obj V))
    fun i _ _ _ ↦ killsMultiples_reduction (hP i)

end Supplements.Towers
