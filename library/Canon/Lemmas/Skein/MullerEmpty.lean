/-
The skein algebra of the empty marked surface.
-/
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.RingTheory.SkewFieldOfFractions

/-!
# The skein algebra of the empty surface

On the empty surface the only tangle is the empty one, and there is no skein triple, no trivial
loop and no trivial arc.  The skein algebra of the empty surface is therefore the ground ring;
over a field it is its own skew field of fractions.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- On the empty surface every tangle is the empty tangle. -/
theorem eq_empty_of_isEmpty [IsEmpty S] (T : StatedTangle I P Unit) :
    T = StatedTangle.empty I P Unit :=
  Subtype.ext (Subsingleton.elim _ _)

variable (R : Type*) [CommRing R] (q : Rˣ)

/-- The skein algebra of the empty surface is the ground ring: there is a bijective homomorphism
of algebras from it to the ground ring. -/
theorem exists_algHom_bijective_of_isEmpty [IsEmpty S] :
    ∃ φ : MullerSkein o P R q →ₐ[R] R, Function.Bijective φ := by
  obtain ⟨F, hF⟩ := exists_lift o P R q (M := R) (fun _ => 1) (fun _ _ _ => rfl)
    (fun _ _ _ ⟨φ, _⟩ => isEmptyElim (φ 0).1) (fun _ _ ⟨φ, _⟩ => isEmptyElim (φ 0).1)
    (fun _ _ ⟨_, _, _, a, _, j, _⟩ => isEmptyElim (a j (0, 0)).1)
  have hmk : ∀ T : StatedTangle I P Unit, mk o P R q T = 1 := fun T => by
    rw [eq_empty_of_isEmpty P T, one_def]
  have hx : ∀ x : MullerSkein o P R q, x = F x • (1 : MullerSkein o P R q) := fun x => by
    refine induction_on o P R q (p := fun x => x = F x • (1 : MullerSkein o P R q)) x
      (fun T => ?_) ?_ (fun x y hx hy => ?_) fun r x hx => ?_
    · rw [hF, one_smul, hmk]
    · rw [map_zero, zero_smul]
    · rw [map_add, add_smul, ← hx, ← hy]
    · rw [map_smul, smul_assoc, ← hx]
  have hone : F 1 = 1 := by rw [one_def, hF]
  have hmul : ∀ x y, F (x * y) = F x * F y := fun x y => by
    conv_lhs => rw [hx x, hx y]
    rw [smul_mul_smul_comm, mul_one, map_smul, hone, smul_eq_mul, mul_one]
  refine ⟨AlgHom.ofLinearMap F hone hmul, fun x y h => ?_, fun r => ⟨r • 1, ?_⟩⟩
  · have h' : F x = F y := h
    rw [hx x, hx y, h']
  · change F (r • 1) = r
    rw [map_smul, hone, smul_eq_mul, mul_one]

/-- Over a field, the skein algebra of the empty surface has a skew field of fractions, the
ground field. -/
theorem exists_isSkewFieldOfFractions_of_isEmpty [IsEmpty S] (K : Type*) [Field K] (q : Kˣ) :
    ∃ φ : MullerSkein o P K q →ₐ[K] K, IsSkewFieldOfFractions φ.toRingHom := by
  obtain ⟨φ, hφ⟩ := exists_algHom_bijective_of_isEmpty o P K q
  refine ⟨φ, hφ.1, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hφ.2 x
  refine ⟨a, 1, fun h => ?_, ?_⟩
  · have h1 : φ 1 = φ 0 := by rw [h]
    rw [map_one, map_zero] at h1
    exact one_ne_zero h1
  · change φ a = φ a * (φ 1)⁻¹
    rw [map_one, inv_one, mul_one]

end Skein.MullerSkein
