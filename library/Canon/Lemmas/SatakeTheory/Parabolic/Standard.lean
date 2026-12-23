import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive
import Canon.Lemmas.SatakeTheory.Parabolic.Connected
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Mathlib.RingTheory.Localization.Module

/-!
# Standard parabolic subgroups

Let `G` be a connected affine algebraic group with a root decomposition for a torus `T`.  The
attractor of a cocharacter `l` of `T` depends only on the set of roots on which `l` is non-negative
and contains the Borel subgroup of every base on whose positive roots `l` is non-negative; there is
always such a base.  So the attractors of the dominant cocharacters are the standard parabolic
subgroups, and the attractor of a cocharacter that is positive on the positive roots is the Borel
subgroup.

## Main results

* `SatakeTheory.Parabolic.exists_face`: dominant cocharacters vanishing on given simple roots.
* `SatakeTheory.Parabolic.attractorIdeal_eq_iff`: the attractors of two cocharacters agree.
* `SatakeTheory.Parabolic.attractorIdeal_le_borelIdeal_iff`: containing a Borel subgroup.
* `SatakeTheory.Parabolic.attractorIdeal_le_borel_iff`: the standard parabolic subgroups of a
  connected reductive group.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra RootPairing

namespace SatakeTheory.Parabolic

section Base

variable {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι X Y}

/-- Every cocharacter is non-negative on the positive roots of some base. -/
theorem exists_base_nonneg [Finite ι] [R.IsReduced] (l : X →+ ℤ) :
    ∃ b : R.Base, ∀ i, b.IsPos i → 0 ≤ l (R.root i) := by
  have hneg : ∀ i, l (R.root (R.reflectionPerm i i)) = -l (R.root i) := fun i => by
    rw [root_reflectionPerm, reflection_apply_self, map_neg]
  obtain ⟨b, hb⟩ := exists_base_isPos_of_closed (P := R) (S := {i | 0 < l (R.root i)})
    (fun i hi j hj m hm => by
      simp only [Set.mem_ofPred_eq] at hi hj ⊢
      rw [hm, map_add]
      exact add_pos hi hj)
    fun i hi => by
      simp only [Set.mem_ofPred_eq] at hi ⊢
      rw [hneg]
      omega
  refine ⟨b, fun i hi => not_lt.1 fun h => ?_⟩
  have h' := hb (R.reflectionPerm i i) (show 0 < l _ by rw [hneg]; omega)
  have h0 : b.height (R.reflectionPerm i i) = -b.height i := b.height_reflectionPerm_self i
  rw [Base.isPos_iff] at hi h'
  omega

/-- For every base there is a cocharacter that is positive on the positive roots and negative on the
others. -/
theorem exists_regular [Finite ι] (b : R.Base) :
    ∃ m : X →+ ℤ, ∀ i, (b.IsPos i ↔ 0 < m (R.root i)) ∧ m (R.root i) ≠ 0 := by
  refine ⟨(R.toLinearMap.flip (∑ᶠ (i) (_ : b.IsPos i), R.coroot i)).toAddMonoidHom, fun i => ?_⟩
  have h := b.toLinearMap_root_sum_posCoroot i
  have h0 := b.height_ne_zero i
  rw [Base.isPos_iff, LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, h]
  omega

/-- Linearly independent elements of a lattice have linear forms with given values, up to a positive
factor. -/
theorem exists_form_of_linearIndependent {X κ : Type*} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {v : κ → X} (hv : LinearIndependent ℤ v) (f : κ → ℤ) :
    ∃ (n : ℤ) (l : X →+ ℤ), 0 < n ∧ ∀ i, l (v i) = n * f i := by
  let b := Module.Free.chooseBasis ℤ X
  let T : X →ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ X → ℚ) :=
    LinearMap.pi fun j => (Algebra.linearMap ℤ ℚ) ∘ₗ b.coord j
  have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => b.ext_elem fun j => by
    have := congrFun hx j
    simpa [T] using this
  have hw : LinearIndependent ℚ (T ∘ v) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (hv.map' T hT)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination ℚ (T ∘ v)) (LinearMap.ker_eq_bot.2 hw)
  let ψ : (Module.Free.ChooseBasisIndex ℤ X → ℚ) →ₗ[ℚ] ℚ :=
    Finsupp.linearCombination ℚ (fun i => (f i : ℚ)) ∘ₗ L
  have hψ : ∀ i, ψ (T (v i)) = f i := fun i => by
    have := LinearMap.congr_fun hL (Finsupp.single i 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      Function.comp_apply, LinearMap.id_apply] at this
    simp [ψ, this]
  obtain ⟨⟨N, hN⟩, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun j => ψ (Pi.single j 1)
  choose c hc using hc
  refine ⟨N * N, (N • ∑ j, c j • b.coord j).toAddMonoidHom, mul_self_pos.2
    (nonZeroDivisors.ne_zero hN), fun i => ?_⟩
  have h1 : T (v i) = ∑ j, (b.coord j (v i) : ℚ) • Pi.single j (1 : ℚ) := by
    rw [pi_eq_sum_univ' (T (v i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [T]
  have h2 := hψ i
  rw [h1, map_sum] at h2
  have h3 : ((∑ j, c j * b.coord j (v i) : ℤ) : ℚ) = N * f i := by
    rw [← h2, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (c j : ℚ) = N * ψ (Pi.single j 1) := by simpa using hc j
    rw [map_smul, smul_eq_mul, h]
    ring
  have h4 : ∑ j, c j * b.coord j (v i) = N * f i := by exact_mod_cast h3
  simp [mul_assoc, ← h4]

/-- Every set of simple roots is the set of simple roots on which some dominant cocharacter
vanishes. -/
theorem exists_face [Module.Free ℤ X] [Module.Finite ℤ X] (b : R.Base) (J : Set ι) :
    ∃ l : X →+ ℤ, ∀ i ∈ b.support, 0 ≤ l (R.root i) ∧ (l (R.root i) = 0 ↔ i ∈ J) := by
  classical
  obtain ⟨n, l, hn, hl⟩ := exists_form_of_linearIndependent (v := fun i : b.support => R.root i)
    b.linearIndepOn_root fun i => if i.1 ∈ J then 0 else 1
  refine ⟨l, fun i hi => ?_⟩
  rw [hl ⟨i, hi⟩]
  split_ifs with h
  · simp [h]
  · simp [h, hn.le, hn.ne']

end Base

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X]

section Decomposition

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type*} {Y : Type u} [Finite ι] [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R) (l m : X →+ ℤ)

/-- The attractor of a cocharacter is generated by the torus and the roots on which the cocharacter
is non-negative. -/
theorem attractorIdeal_eq_generatedIdeal_torusRootSpan :
    attractorIdeal (innerAction φ) l =
      generatedIdeal (F.torusRootSpan {i | 0 ≤ l (R.root i)}) := by
  rw [attractorIdeal_eq_generatedIdeal, toSubmodule_idealLie_attractor F]

include F in
/-- Two cocharacters have the same attractor exactly when they are non-negative on the same
roots. -/
theorem attractorIdeal_eq_iff :
    attractorIdeal (innerAction φ) l = attractorIdeal (innerAction φ) m ↔
      ∀ i, 0 ≤ l (R.root i) ↔ 0 ≤ m (R.root i) := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · have h' := toSubmodule_idealLie_attractor F m
    simp only [← h, toSubmodule_idealLie_attractor F l] at h'
    have := F.rootVec_mem_torusRootSpan_iff (S := {i | 0 ≤ l (R.root i)}) (i := i)
    rw [h', F.rootVec_mem_torusRootSpan_iff] at this
    exact this.symm
  · rw [attractorIdeal_eq_generatedIdeal_torusRootSpan F,
      attractorIdeal_eq_generatedIdeal_torusRootSpan F]
    simp only [h]

/-- The attractor of a cocharacter contains the Borel subgroup of a base exactly when the
cocharacter is non-negative on the positive roots. -/
theorem attractorIdeal_le_borelIdeal_iff (b : R.Base) :
    attractorIdeal (innerAction φ) l ≤ F.borelIdeal b ↔ ∀ i, b.IsPos i → 0 ≤ l (R.root i) := by
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · have h1 : F.rootVec i ∈ (idealLie k (attractorIdeal (innerAction φ) l)).toSubmodule :=
      fun a ha => (F.mem_borelSubalgebra_iff_forall_borelIdeal b).1
        (F.rootVec_mem_borelSubalgebra_iff b |>.2 hi) a (h ha)
    rw [toSubmodule_idealLie_attractor F, F.rootVec_mem_torusRootSpan_iff] at h1
    exact h1
  · rw [attractorIdeal_eq_generatedIdeal_torusRootSpan F]
    exact generatedIdeal_anti (F.torusRootSpan_mono h)

/-- The attractor of a cocharacter that is positive exactly on the positive roots is the Borel
subgroup. -/
theorem attractorIdeal_eq_borelIdeal {b : R.Base} (hl : ∀ i, b.IsPos i ↔ 0 ≤ l (R.root i)) :
    attractorIdeal (innerAction φ) l = F.borelIdeal b := by
  rw [attractorIdeal_eq_generatedIdeal_torusRootSpan F]
  simp only [← hl]
  rfl

end Decomposition

/-- **The standard parabolic subgroups**: the attractor of a cocharacter in a connected reductive
group contains the Borel subgroup exactly when the cocharacter is dominant. -/
theorem attractorIdeal_le_borel_iff [Module.Finite ℤ X] (hH : IsReductive k H)
    (P : BorelTorus k H X) (l : X →+ ℤ) :
    attractorIdeal (innerAction P.torus) l ≤ P.borel ↔ P.IsDominant l := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  rw [hb, attractorIdeal_le_borelIdeal_iff F, BorelTorus.IsDominant, F.positiveRoots_eq hb]
  simp

end SatakeTheory.Parabolic
