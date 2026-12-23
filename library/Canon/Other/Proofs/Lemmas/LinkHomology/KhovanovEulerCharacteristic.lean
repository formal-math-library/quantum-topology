import Canon.Other.Proofs.LinkHomology.Khovanov.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovChains
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The graded Euler characteristic as a sum over generators and over states

If boundaries are cycles, the graded Euler characteristic of Khovanov homology over a Noetherian
domain, with ranks for dimensions, is the signed count of the generators by quantum degree, hence
a sum over the states of the diagram.
-/

noncomputable section

namespace Canon.LinkHomology

open LaurentPolynomial UnorientedDiagram

variable {D : LinkDiagram}

/-- The bidegrees in which the diagram has generators. -/
def generatorDegrees (D : LinkDiagram) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun g : KhovanovGenerator D.toUnorientedDiagram =>
    (g.homologicalDegree, g.quantumDegree)

section Domain

variable (k : Type*) [CommRing k]

theorem khovanovChains_eq_bot {i j : ℤ} (h : (i, j) ∉ generatorDegrees D) :
    khovanovChains k D i j = ⊥ :=
  supportedChains_eq_bot _ _ _ fun g hg =>
    h (Finset.mem_image.2 ⟨g, Finset.mem_univ _, by rw [hg.1, hg.2]⟩)

variable [IsDomain k] [IsNoetherianRing k]

theorem finrank_khovanovHomology_eq_zero {i j : ℤ} (h : (i, j) ∉ generatorDegrees D) :
    Module.finrank k (khovanovHomology k D i j) = 0 := by
  have h₁ : Module.finrank k (khovanovCycles k D i j) = 0 := by
    have h₂ : khovanovCycles k D i j ≤ khovanovChains k D i j := inf_le_left
    rw [khovanovChains_eq_bot k h] at h₂
    rw [le_bot_iff.1 h₂, finrank_bot]
  exact Nat.eq_zero_of_le_zero (le_of_le_of_eq (Submodule.finrank_quotient_le _) h₁)

/-- If boundaries are cycles, the graded Euler characteristic counts the generators with sign. -/
theorem finsum_finrank_eq_sum_generators
    (h : ∀ i j, khovanovBoundaries k D i j ≤ khovanovCycles k D i j) :
    (∑ᶠ ij : ℤ × ℤ, C ((ij.1.negOnePow : ℤ) *
        Module.finrank k (khovanovHomology k D ij.1 ij.2)) * T ij.2 : ℤ[T;T⁻¹]) = ∑ g :
            KhovanovGenerator D.toUnorientedDiagram,
      C ((g.homologicalDegree.negOnePow : ℤˣ) : ℤ) * T g.quantumDegree := by
  classical
  set S := generatorDegrees D with hS
  set b : ℤ × ℤ → ℤ[T;T⁻¹] := fun ij => C ((ij.1.negOnePow : ℤ) *
    Module.finrank k (khovanovBoundaries k D (ij.1 + 1) ij.2)) * T ij.2 with hb
  set F : ℤ × ℤ → ℤ[T;T⁻¹] := fun ij => C ((ij.1.negOnePow : ℤ) *
    Module.finrank k (khovanovChains k D ij.1 ij.2)) * T ij.2 with hF
  have hFS : Function.support F ⊆ S := fun ij hij => by
    by_contra hn
    obtain ⟨i, j⟩ := ij
    have hbot := khovanovChains_eq_bot k (i := i) (j := j) (by simpa [hS] using hn)
    have h0 : Module.finrank k (khovanovChains k D i j) = 0 := by rw [hbot, finrank_bot]
    exact hij (by simp [hF, h0])
  have hbS : Function.support b ⊆ S := fun ij hij => by
    by_contra hn
    obtain ⟨i, j⟩ := ij
    have hbot := khovanovChains_eq_bot k (i := i) (j := j) (by simpa [hS] using hn)
    have h0 : Module.finrank k (khovanovBoundaries k D (i + 1) j) = 0 := by
      rw [khovanovBoundaries, add_sub_cancel_right, hbot, Submodule.map_bot, finrank_bot]
    exact hij (by simp [hb, h0])
  let shift : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.subRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)
  have hterm : ∀ ij : ℤ × ℤ, C ((ij.1.negOnePow : ℤ) *
      Module.finrank k (khovanovHomology k D ij.1 ij.2)) * T ij.2 = F ij - b ij + b (shift ij) := by
    rintro ⟨i, j⟩
    have h₁ := finrank_khovanovHomology_add k D i j (h i j)
    have h₂ := finrank_khovanovCycles_add k D i j
    simp only [hF, hb, shift, Equiv.prodCongr_apply, Prod.map_apply, Equiv.subRight_apply,
      Equiv.refl_apply, Int.negOnePow_sub, Int.negOnePow_one]
    rw [← sub_mul, ← add_mul, ← map_sub, ← map_add]
    congr 2
    rw [← h₂, ← h₁, sub_add_cancel i 1]
    push_cast
    ring_nf
  have hFfin := S.finite_toSet.subset hFS
  have hbfin := S.finite_toSet.subset hbS
  have hshift : (Function.support fun ij => b (shift ij)).Finite :=
    (hbfin.preimage shift.injective.injOn).subset fun _ h => h
  have hFb : (Function.support fun ij => F ij - b ij).Finite :=
    (hFfin.union hbfin).subset (Function.support_sub F b)
  rw [finsum_congr hterm, finsum_add_distrib hFb hshift, finsum_sub_distrib hFfin hbfin,
    finsum_comp_equiv shift, sub_add_cancel, finsum_eq_sum_of_support_subset F hFS]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := fun g : KhovanovGenerator D.toUnorientedDiagram =>
      (g.homologicalDegree, g.quantumDegree)) fun g _ =>
        Finset.mem_image_of_mem _ (Finset.mem_univ g)]
  refine Finset.sum_congr rfl fun ij _ => ?_
  obtain ⟨i, j⟩ := ij
  have hcard : Module.finrank k (khovanovChains k D i j) = (Finset.univ.filter
      fun g : KhovanovGenerator D.toUnorientedDiagram =>
        g.homologicalDegree = i ∧ g.quantumDegree = j).card :=
    finrank_supportedChains k _ _
  simp only [hF, hcard]
  simp only [map_mul, map_natCast]
  rw [Finset.sum_congr rfl (g := fun _ => C ((i.negOnePow : ℤˣ) : ℤ) * T j) fun g hg => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ (Finset.mem_filter.1 hg).2
    rfl]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Prod.mk.injEq]
  ring

end Domain

section Field

variable (k : Type*) [Field k]

/-- The Khovanov polynomial at `t = -1` is the graded Euler characteristic. -/
theorem eval₂_khovanovPolynomial (D : LinkDiagram) :
    eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (khovanovPolynomial k D) = khovanovEulerChar k D := by
  have hfin : (Function.support fun ij : ℤ × ℤ => (C (C (Module.finrank k
      (khovanovHomology k D ij.1 ij.2) : ℤ) * T ij.2) * T ij.1 :
        LaurentPolynomial ℤ[T;T⁻¹])).Finite := by
    refine (generatorDegrees D).finite_toSet.subset fun ij hij => ?_
    by_contra h
    exact hij (by simp [finrank_khovanovHomology_eq_zero k h])
  unfold khovanovPolynomial khovanovEulerChar
  rw [map_finsum (eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1)) hfin]
  refine finsum_congr fun ij => ?_
  obtain ⟨i, j⟩ := ij
  have hu : (((-1 : ℤ[T;T⁻¹]ˣ) ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = C ((i.negOnePow : ℤˣ) : ℤ) := by
    rcases Int.even_or_odd i with hi | hi
    · simp [hi.neg_one_zpow, Int.negOnePow_even i hi]
    · simp [hi.neg_one_zpow, Int.negOnePow_odd i hi]
  rw [eval₂_C_mul_T, RingHom.id_apply, hu, map_mul]
  ring

/-- Over a field the graded Euler characteristic counts the generators with sign. -/
theorem khovanovEulerChar_eq_sum_generators
    (h : ∀ i j, khovanovBoundaries k D i j ≤ khovanovCycles k D i j) :
    khovanovEulerChar k D = ∑ g : KhovanovGenerator D.toUnorientedDiagram,
      C ((g.homologicalDegree.negOnePow : ℤˣ) : ℤ) * T g.quantumDegree :=
  finsum_finrank_eq_sum_generators k h

end Field

/-- The signed count of the generators, state by state. -/
theorem sum_generators_eq_sum_states (D : LinkDiagram) :
    (∑ g : KhovanovGenerator D.toUnorientedDiagram,
      C ((g.homologicalDegree.negOnePow : ℤˣ) : ℤ) * T g.quantumDegree) =
      ∑ B : Finset (Fin D.numCrossings),
        C ((((B.card : ℤ) - D.numNegative).negOnePow : ℤˣ) : ℤ) *
          T ((B.card : ℤ) + D.numPositive - 2 * D.numNegative) *
            (T 1 + T (-1)) ^ D.stateCircles B := by
  refine (Fintype.sum_equiv (KhovanovGenerator.equivSigma D.toUnorientedDiagram) _
    (fun p : Σ B : Finset (Fin D.numCrossings), (D.Circle B → KhovanovLabel) =>
      (C ((((p.1.card : ℤ) - D.numNegative).negOnePow : ℤˣ) : ℤ) *
        T ((∑ c, (p.2 c).degree) + p.1.card + D.numPositive - 2 * D.numNegative) : ℤ[T;T⁻¹]))
    fun g => rfl).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun B _ => ?_
  dsimp only
  have hT : ∀ l : D.Circle B → KhovanovLabel,
      (T (∑ c, (l c).degree) : ℤ[T;T⁻¹]) = ∏ c, T (l c).degree := fun l => by
    induction (Finset.univ : Finset (D.Circle B)) using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, T_add, ih]
  rw [Finset.sum_congr rfl (g := fun l => C ((((B.card : ℤ) - D.numNegative).negOnePow : ℤˣ) : ℤ) *
      T ((B.card : ℤ) + D.numPositive - 2 * D.numNegative) * ∏ c, T (l c).degree)
    fun l _ => by
      rw [← hT, mul_assoc, ← T_add]
      congr 2
      ring, ← Finset.mul_sum, sum_labels (fun a => (T a.degree : ℤ[T;T⁻¹])), card_circle]
  rfl

end Canon.LinkHomology
