import Canon.Lemmas.TensorCat.PointedBraided.SelfBraiding
import Canon.Lemmas.MetricGroup.Examples
import Canon.Algebra.QuadraticForm.MetricGroup

/-!
# The Müger centre of a pointed braided fusion category

For a braided fusion category with group of simple objects `G` and self-braiding scalars
`q : G → kˣ`, an object is transparent as soon as it centralizes every simple object, so the
Müger centre is trivial exactly when the polar of `q` has trivial radical.  The scalars form a
quadratic form on the finite abelian group `G`, whose non-degeneracy is then triviality of the
Müger centre, and the same as bijectivity of `g ↦ b (g, ·)` onto the characters of `G`.

* `TensorCat.mugerCenter_of_forall_simple`: centralizing all simple objects is enough.
* `TensorCat.IsGroupOfSimples.hasTrivialMugerCenter_iff_radical`: the criterion on `G`.
* `TensorCat.IsGroupOfSimples.exists_quadraticMap`: the quadratic form of `C` on the additive
  group of `G`.
* `TensorCat.IsGroupOfSimples.hasTrivialMugerCenter_iff_polarNondegenerate`: the criterion for a
  quadratic form on any additively written copy of `G`.
* `QuadraticMap.polarNondegenerate_iff_bijective_units`: trivial radical and bijectivity agree.
-/

universe t t' w v u

/-- On a finite group, with values in the units of a field, the polar form is injective exactly
when it is bijective onto the homomorphisms to the units. -/
theorem QuadraticMap.polarNondegenerate_iff_bijective_units {A : Type t} [AddCommGroup A]
    [Finite A] {k : Type w} [Field k] (Q : QuadraticMap ℤ A (Additive kˣ)) :
    Q.PolarNondegenerate ↔ Function.Bijective Q.polarBilin :=
  ⟨fun h => MetricGroupExamples.bijective_of_injective h, fun h => h.1⟩

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- In a semisimple locally finite braided monoidal linear category an object that centralizes
every simple object is transparent. -/
theorem mugerCenter_of_forall_simple (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
    [IsLocallyFinite k C] [IsSemisimple C] {X : C}
    (h : ∀ S : C, Simple S → Centralize X S) : mugerCenter C X := by
  rw [mugerCenter_iff]
  intro Y
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  exact ((Centralize.of_isBilimit hb fun j => (h (S j) (hS j)).symm).of_iso_left e.symm).symm

namespace IsGroupOfSimples

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] {G : Type t} [Group G]
  {x : G → C} {q : G → kˣ}

/-- Two simple objects centralize each other exactly when the polar of the self-braiding scalars
is `1` at their classes. -/
theorem centralize_iff_polar_eq_one (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) (g h : G) :
    Centralize (x g) (x h) ↔ q (g * h) = q g * q h := by
  rw [TensorCat.centralize_iff, hx.doubleBraiding_eq_polar hq g h]
  constructor
  · intro e
    exact div_eq_one.1 (Units.ext (hx.smul_id_tensor_injective (k := k) g h
      (e.trans (one_smul k _).symm)))
  · intro e
    rw [e, div_self', Units.val_one, one_smul]

/-- The simple object of class `g` is transparent exactly when `g` lies in the radical. -/
theorem mugerCenter_iff_radical (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) (g : G) :
    mugerCenter C (x g) ↔ ∀ h, q (g * h) = q g * q h := by
  constructor
  · exact fun hg h => (hx.centralize_iff_polar_eq_one hq g h).1 ((mugerCenter_iff C).1 hg _)
  · intro hg
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    refine mugerCenter_of_forall_simple k fun S hS => ?_
    obtain ⟨h, ⟨i⟩⟩ := hx.exists_iso S hS
    exact ((hx.centralize_iff_polar_eq_one hq g h).2 (hg h)).of_iso_right i.symm

/-- The Müger centre is trivial exactly when the polar of the self-braiding scalars has trivial
radical. -/
theorem hasTrivialMugerCenter_iff_radical (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) :
    HasTrivialMugerCenter C ↔ ∀ g, (∀ h, q (g * h) = q g * q h) → g = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := hx.simple_unit
  obtain ⟨i⟩ := hx.unit_iso hx.simple_unit
  rw [hasTrivialMugerCenter_iff_forall_simple k]
  constructor
  · intro hC g hg
    obtain ⟨e⟩ := hC (x g) (hx.simple g) ((hx.mugerCenter_iff_radical hq g).2 hg)
    exact hx.eq_of_iso (e ≪≫ i.symm)
  · intro hG X hX hT
    obtain ⟨g, ⟨e⟩⟩ := hx.exists_iso X hX
    have hg : mugerCenter C (x g) := centralizer_of_iso e hT
    obtain rfl := hG g ((hx.mugerCenter_iff_radical hq g).1 hg)
    exact ⟨e ≪≫ i⟩

variable {A : Type t'} [AddCommGroup A] {x' : Multiplicative A → C}

/-- For a quadratic form on an additively written group of simple objects whose values are the
self-braiding scalars, triviality of the Müger centre is non-degeneracy of the form. -/
theorem hasTrivialMugerCenter_iff_polarNondegenerate (hx : IsGroupOfSimples x')
    (Q : QuadraticMap ℤ A (Additive kˣ))
    (hQ : ∀ g : Multiplicative A, (β_ (x' g) (x' g)).hom =
      ((Q g.toAdd).toMul : k) • 𝟙 (x' g ⊗ x' g)) :
    HasTrivialMugerCenter C ↔ Q.PolarNondegenerate := by
  rw [hx.hasTrivialMugerCenter_iff_radical (q := fun g => (Q g.toAdd).toMul) hQ,
    QuadraticMap.PolarNondegenerate, injective_iff_map_eq_zero]
  have key : ∀ a b : A, Q.polarBilin a b = 0 ↔
      (Q (a + b)).toMul = (Q a).toMul * (Q b).toMul := fun a b => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, sub_sub, sub_eq_zero]
    exact Iff.rfl
  constructor
  · intro h a ha
    exact Multiplicative.ofAdd.injective (h (Multiplicative.ofAdd a) fun b => (key a b.toAdd).1
      (by rw [ha, LinearMap.zero_apply]))
  · intro h g hg
    exact Multiplicative.toAdd.injective (h g.toAdd (LinearMap.ext fun b =>
      (key _ b).2 (hg (Multiplicative.ofAdd b))))

/-- The self-braiding scalars of the simple objects form a quadratic form on the additively
written group of their classes, giving the scalar of every simple object of the class. -/
theorem exists_quadraticMap (hx : IsGroupOfSimples x') :
    ∃ Q : QuadraticMap ℤ A (Additive kˣ), ∀ (g : Multiplicative A) (X : C),
      Nonempty (X ≅ x' g) → (β_ X X).hom = ((Q g.toAdd).toMul : k) • 𝟙 (X ⊗ X) := by
  obtain ⟨q, hq'⟩ := hx.exists_units_braiding_self (k := k)
  have hq := fun g => hq' g _ ⟨Iso.refl _⟩
  refine ⟨QuadraticMap.ofMul (fun a => q (Multiplicative.ofAdd a))
    (fun a => hx.selfBraiding_inv hq (Multiplicative.ofAdd a))
    (fun a b c => hx.polar_mul_left hq (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
      (Multiplicative.ofAdd c)), fun g X e => hq' g X e⟩

end IsGroupOfSimples

end TensorCat
