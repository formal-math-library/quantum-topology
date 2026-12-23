/-
The sums over the good matchings of the band of the annulus, in a seed.
-/
import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.Cluster.SemifieldGroupRing
import Canon.Lemmas.MarkedSurface.BandGraph.AnnulusBand
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Tactic.Ring

/-!
# Sums over the band of the annulus

The sums over the three good matchings for any weights, and seeds of rank two with any coefficient
tuple in the tropical semifield of two generators.
-/

noncomputable section

namespace MarkedSurface.AnnulusBand

open ClusterAlgebra Cluster MvPolynomial
open scoped Classical

attribute [local instance] CoefficientSemifield.isDomain_groupRing

variable {n m : ℕ} {s : Fin n → Fin 3 → Fin 2 ⊕ Fin m}
  (h : (⟨n, m, s⟩ : Σ n m : ℕ, Fin n → Fin 3 → Fin 2 ⊕ Fin m) = ⟨2, 2, sides⟩)
  {c : CrossingPath s 2} (hc : c.IsClosed)

include h hc

/-- A product over the tiles of a height set is one over their arcs. -/
theorem prod_image_label {M : Type*} [CommMonoid M] (J : Finset (Fin 2)) (f : Fin 2 → M) :
    ∏ j ∈ J, f (c.label j) = ∏ i ∈ J.image c.label, f i :=
  (Finset.prod_image fun _ _ _ _ e => (exists_data h hc ℚ).1.1 e).symm

/-- Both arcs are crossed once. -/
theorem prod_label {M : Type*} [CommMonoid M] (f : Fin 2 → M) :
    ∏ j, f (c.label j) = f 0 * f 1 :=
  ((exists_data h hc ℚ).1.prod_comp f).trans (Fin.prod_univ_two f)

/-- A sum over the good matchings by the arcs of their height sets over the minimal matching and
by their weights. -/
theorem sum_values {Pmin : Finset c.SnakeEdge} (hP : c.IsMinimalMatching Pmin)
    {J : Finset c.SnakeEdge → Finset (Fin 2)}
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) {A M : Type*} [CommGroupWithZero A]
    [AddCommMonoid M] (w : Fin 2 → A) (g : Finset (Fin 2) → A → M) :
    ∑ Q ∈ c.goodMatchings, g ((J Q).image c.label) (c.goodWeight hc w Q) =
      g ∅ (w 0 ^ 2) + (g {1} 1 + g Finset.univ (w 1 ^ 2)) := by
  obtain ⟨-, Q, hinj, hgood, hmin, hlow, hw⟩ := exists_data h hc A
  obtain rfl := (hmin _).1 hP
  have e : c.goodMatchings = Finset.univ.image Q := Finset.ext fun P => by
    simp [hgood, eq_comm]
  have hv : ∀ i, (J (Q i)).image c.label = height i := fun i =>
    (hlow i _).1 (hJ _ ((hgood _).2 ⟨i, rfl⟩))
  rw [e, Finset.sum_image hinj.injOn, Fin.sum_univ_three, hv, hv, hv, hw, hw, hw, add_assoc]
  rfl

omit h hc in
/-- The tiles of given arcs, for distinct matchings. -/
theorem image_tiles {α : Type*} {Q : Fin 3 → α} (hQ : Function.Injective Q)
    (hb : Function.Surjective c.label) (H : Fin 3 → Finset (Fin 2)) (i : Fin 3)
    {J : Finset (Fin 2)} (hJ : ∀ j, j ∈ J ↔ ∃ i', Q i = Q i' ∧ c.label j ∈ H i') :
    J.image c.label = H i := by
  ext a
  obtain ⟨j, rfl⟩ := hb a
  simp only [Finset.mem_image, hJ]
  constructor
  · rintro ⟨j', ⟨i', e, hj⟩, e'⟩
    rwa [← e', hQ e]
  · exact fun hj => ⟨j, ⟨i, rfl, hj⟩, rfl⟩

/-- The minimal matching and the height sets exist. -/
theorem exists_heights : ∃ (Pmin : Finset c.SnakeEdge) (J : Finset c.SnakeEdge → Finset (Fin 2)),
    c.IsMinimalMatching Pmin ∧ ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q) := by
  obtain ⟨hb, Q, hinj, hgood, hmin, hlow, -⟩ := exists_data h hc ℚ
  refine ⟨Q 0, fun P => Finset.univ.filter fun j => ∃ i, P = Q i ∧ c.label j ∈ height i,
    (hmin _).2 rfl, fun P hP => ?_⟩
  obtain ⟨i, rfl⟩ := (hgood P).1 hP
  exact (hlow i _).2 (image_tiles (c := c) hinj hb.2 height i fun j => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and])

/-- A product over the other tiles is one over the other arcs. -/
theorem prod_compl_label {M : Type*} [CommMonoid M] (J : Finset (Fin 2)) (f : Fin 2 → M) :
    ∏ j ∈ Jᶜ, f (c.label j) = ∏ i ∈ (J.image c.label)ᶜ, f i := by
  obtain ⟨hinj, hsur⟩ := (exists_data h hc ℚ).1
  rw [prod_image_label h hc]
  refine congrArg (fun K => ∏ i ∈ K, f i) (Finset.ext fun a => ?_)
  obtain ⟨j, rfl⟩ := hsur a
  simp [hinj.eq_iff]

omit h hc

/-- The semifield of two generators. -/
abbrev P := TropicalSemifield (Fin 2)

/-- The field of rational functions in two variables over its group ring. -/
abbrev F := AmbientField P (Fin 2)

/-- The seed of the two arcs with the coefficient tuple `y`. -/
def seed (y : Fin 2 → P) : SemifieldSeed P F (Fin 2) where
  x := AmbientField.var
  y := y
  B := !![0, -2; 2, 0]
  algebraicIndependent := (algebraicIndependent_X (Fin 2) (MonoidAlgebra ℤ P)).map'
    (f := IsScalarTower.toAlgHom (MonoidAlgebra ℤ P) _ F) (IsFractionRing.injective _ F)
  generates := by
    refine eq_top_iff.2 fun z _ => ?_
    have hX : ∀ a : MvPolynomial (Fin 2) (MonoidAlgebra ℤ P), algebraMap _ F a ∈
        Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪
          Set.range AmbientField.var) := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C r => exact Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ha =>
        rw [map_mul]
        exact mul_mem ha (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    obtain ⟨a, b, -, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) (MonoidAlgebra ℤ P)) z
    exact div_mem (hX a) (hX b)
  skewSymmetrizable := ⟨1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩

/-- Neither variable is zero. -/
theorem x_ne_zero (y : Fin 2 → P) (i : Fin 2) : (seed y).x i ≠ 0 :=
  (seed y).algebraicIndependent.ne_zero i

/-- The term without variables of a polynomial in the two variables is determined by its value. -/
theorem constant_eq (y : Fin 2 → P) {a b : MvPolynomial (Fin 2) (MonoidAlgebra ℤ P)}
    (e : aeval (seed y).x a = aeval (seed y).x b) : constantCoeff a = constantCoeff b :=
  congrArg constantCoeff ((seed y).algebraicIndependent e)

/-- In a sum `p x₀² + (q + r x₁²)` the coefficient `q` is determined by the value. -/
theorem middle_eq (y : Fin 2 → P) {p q r p' q' r' : P}
    (e : SemifieldSeed.coeff p * (seed y).x 0 ^ 2 +
        (SemifieldSeed.coeff q * 1 + SemifieldSeed.coeff r * (seed y).x 1 ^ 2) =
      SemifieldSeed.coeff p' * (seed y).x 0 ^ 2 +
        (SemifieldSeed.coeff q' * 1 + SemifieldSeed.coeff r' * (seed y).x 1 ^ 2)) : q = q' := by
  have k := constant_eq y
    (a := C (MonoidAlgebra.of ℤ P p) * X 0 ^ 2 +
      (C (MonoidAlgebra.of ℤ P q) * 1 + C (MonoidAlgebra.of ℤ P r) * X 1 ^ 2))
    (b := C (MonoidAlgebra.of ℤ P p') * X 0 ^ 2 +
      (C (MonoidAlgebra.of ℤ P q') * 1 + C (MonoidAlgebra.of ℤ P r') * X 1 ^ 2))
    (by simpa [SemifieldSeed.coeff] using e)
  simp at k
  exact MonoidAlgebra.of_injective k

/-- The linear equation of the core has a solution. -/
theorem exists_solution (y : Fin 2 → P) (r : F) : ∃ z : F,
    SemifieldSeed.coeff (y 0 * y 1 + (y 1 + 1)) * ((seed y).x 0 * (seed y).x 1) * z = r :=
  ⟨_, mul_div_cancel₀ r (mul_ne_zero (((Group.isUnit _).map SemifieldSeed.coeff).ne_zero)
    (mul_ne_zero (x_ne_zero y 0) (x_ne_zero y 1)))⟩

/-- The two generators of the semifield. -/
def gens : Fin 2 → P := fun i => TropicalSemifield.gen i

/-- A single negative coefficient. -/
def negGen : Fin 2 → P := ![(TropicalSemifield.gen 0)⁻¹, 1]

/-- The auxiliary sums for principal coefficients are one. -/
theorem gens_add : gens 0 * gens 1 + (gens 1 + 1) = 1 ∧ gens 0 * gens 1 + (gens 0 + 1) = 1 ∧
    (1 : P) + (1 + 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    apply Tropical.untrop_injective <;>
    simp [gens, TropicalSemifield.gen, Pi.mulSingle, Function.update]

/-- The generators differ from each other and from one. -/
theorem gens_ne : gens 1 ≠ 1 ∧ gens 0 ≠ gens 1 := by
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := congrArg Tropical.untrop (congrFun e 1) <;>
    simp [gens, TropicalSemifield.gen, Pi.mulSingle, Function.update] at this

/-- The auxiliary sum of the negative coefficient is not one. -/
theorem negGen_add : negGen 0 * negGen 1 + (negGen 1 + 1) ≠ 1 := fun e => by
  have := congrArg Tropical.untrop (congrFun e 0)
  simp [negGen, TropicalSemifield.gen, Pi.mulSingle, Function.update] at this

end MarkedSurface.AnnulusBand

end
