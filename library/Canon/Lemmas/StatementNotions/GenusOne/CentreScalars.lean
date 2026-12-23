/-
The l-centre of a quantum group acts by scalars near a commuting pair.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CentreGenerators
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The `l`-centre acts by scalars

A homomorphism of the quantum group of `G` at a root of unity of order `l` may have scalar values on
the functions of `G` and on the elements `K_(l y)` of the torus.  Then all of the `l`-centre acts by
scalars, and a map of the `l`-centre to a local ring that has the right values on the functions and
the right residues on the torus is this action.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.apply_algebraMap_eq`: the scalars.
-/

open ChainFactorization IsLocalRing QuantumGroup

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q} {hq : G.IsFrobeniusOrder q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}

/-- In a local algebra over `ℂ`, an element that has the same square as a unit and the same residue
is equal to it. -/
theorem eq_of_mul_self_eq_of_sub_mem {S : Type*} [CommRing S] [IsLocalRing S] [Algebra ℂ S] {a : S}
    {u : Sˣ} (h : a * a = u * u) (h' : a - u ∈ maximalIdeal S) : a = u := by
  have h2 : IsUnit (2 * (u : S)) := by
    have h2 := (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ S)
    rw [map_ofNat] at h2
    exact h2.mul u.isUnit
  have h1 : IsUnit (a + u) := by
    by_contra h1
    refine (mem_maximalIdeal _).1 ?_ h2
    have h3 := sub_mem ((mem_maximalIdeal _).2 h1) h'
    rwa [add_sub_sub_cancel, ← two_mul] at h3
  refine sub_eq_zero.1 (h1.mul_left_eq_zero.1 ?_)
  linear_combination h

/-- **The `l`-centre acts by scalars** through a homomorphism of the quantum group whose values on
the functions of `G` and on the central torus are scalars.  A map of the `l`-centre to a local ring
with these values on the functions and these residues on the torus is this action. -/
theorem HalfRMatrix.IsClassicalMap.apply_algebraMap_eq (hj : P.IsClassicalMap hq j)
    (hj' : Function.Injective j) (hP : P.IsRMatrix) {S B : Type*} [CommRing S] [IsLocalRing S]
    [Algebra ℂ S] [Ring B] [Algebra ℂ B] [Algebra S B] [IsScalarTower ℂ S B]
    (hinj : Function.Injective (algebraMap S B))
    {l : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B} {x : ClassicalFunctions G →ₐ[ℂ] S}
    (hx : ∀ f, l (j f) = algebraMap S B (x f)) {c : Multiplicative Λ →* Sˣ}
    (hc : ∀ y, l (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      algebraMap S B (c (.ofAdd y)))
    {Z : Type*} [CommRing Z] [Algebra ℂ Z] [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : (IsScalarTower.toAlgHom ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range =
      powerPart G q) {ζ : Z →ₐ[ℂ] S}
    (hζ : ∀ z f, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z = j f → ζ z = x f)
    (hζ' : ∀ z y, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.K ℂ _ q (orderOf q • y) → ζ z - c (.ofAdd y) ∈ maximalIdeal S)
    (z : Z) : l (algebraMap Z _ z) = algebraMap S B (ζ z) := by
  classical
  obtain ⟨φ₀, hφ₀, -⟩ := CommutingPairs.exists_triangularFrame G
  have hadj := hj.powerPart_eq_adjoin hj' hP
  have hmem {u} (hu : u ∈ powerPart G q) :
      ∃ z, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z = u := by
    rwa [← hZ'] at hu
  choose k hk using fun y : Λ ↦ hmem (u := Uq.latticeSpecialization.K ℂ _ q (orderOf q • y))
    (hadj ▸ Algebra.subset_adjoin (.inr ⟨y, rfl⟩))
  have hadd (y y' : Λ) : k (y + y') = k y * k y' := hZ (by
    rw [map_mul, hk, hk, hk, smul_add, Uq.latticeSpecialization.K_mul_K])
  -- the values on the torus, for dominant weights
  have h1 {y : Λ} (hy : ∀ i, 0 ≤ G.coroot i y) : ζ (k y) = c (.ofAdd y) := by
    refine eq_of_mul_self_eq_of_sub_mem ?_ (hζ' _ _ (hk y))
    obtain ⟨f, hf, -⟩ := hj.exists_eq_K hφ₀ hP hy
    have h2 : algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) (k y * k y) = j f := by
      rw [← hadd, hk, hf, ← two_smul ℕ y, smul_comm]
    rw [← map_mul, hζ _ _ h2]
    refine hinj ?_
    rw [← hx, map_mul, ← hc, ← map_mul, ← h2, map_mul, hk]
  -- and for all weights
  have h2 (y : Λ) : ζ (k y) = c (.ofAdd y) := by
    obtain ⟨d, hd, hd'⟩ := exists_dominant_add (G := G) y
    have h3 := h1 hd'
    rw [hadd, map_mul, h1 hd, ofAdd_add, map_mul, Units.val_mul] at h3
    exact (c (.ofAdd d)).isUnit.mul_left_cancel h3
  let T : Subalgebra ℂ Z := AlgHom.equalizer
    (l.comp (IsScalarTower.toAlgHom ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)))
    ((IsScalarTower.toAlgHom ℂ S B).comp ζ)
  have hT : powerPart G q ≤
      T.map (IsScalarTower.toAlgHom ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)) := by
    rw [hadj, Algebra.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨y, rfl⟩)
    · obtain ⟨z', hz'⟩ := hmem (u := j f) (hadj ▸ Algebra.subset_adjoin (.inl ⟨f, rfl⟩))
      refine ⟨z', ?_, hz'⟩
      change l (algebraMap Z _ z') = algebraMap S B (ζ z')
      rw [hz', hx, hζ _ _ hz']
    · refine ⟨k y, ?_, hk y⟩
      change l (algebraMap Z _ (k y)) = algebraMap S B (ζ (k y))
      rw [hk, hc, h2]
  have h3 : algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z ∈ powerPart G q := by
    rw [← hZ']
    exact ⟨z, rfl⟩
  obtain ⟨z', hz', h⟩ := hT h3
  rw [← hZ h]
  exact hz'

end StatementNotions.GenusOne
