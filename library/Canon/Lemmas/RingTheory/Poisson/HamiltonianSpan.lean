/-
Hamiltonian vectors of an algebra with weight functions.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The Hamiltonian vectors at a point of a Poisson algebra with weight functions

Let `P` be a Poisson algebra generated, as such, by elements `x i`, `y i` and units `z i` with
inverses `w i`, such that the `z i` commute, each `x j` and `y j` is a weight vector for the
bracket with each `z i`, and `{x i, y i} = c i (z i - w i)` with `c i` non-zero.  Every bracket
monomial in the `x` and `y` is then a weight vector, so at each point the Hamiltonian vector of
any element is that of an element of each subspace that contains the `x` and `y` and is closed
under the bracket.

## Main results

* `PoissonAlgebra.exists_mem_apply_bracket_eq`: the statement above.
-/

namespace PoissonAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (P : PoissonAlgebra R A)

/-- The iterated brackets of the members of a set. -/
inductive IsBracketMonomial (S : Set A) : A → Prop
  /-- A member of the set. -/
  | of {a : A} : a ∈ S → IsBracketMonomial S a
  /-- The bracket of two iterated brackets. -/
  | bracket {a b : A} : IsBracketMonomial S a → IsBracketMonomial S b →
      IsBracketMonomial S (P.bracket a b)

/-- The bracket is antisymmetric. -/
private theorem bracket_swap (a b : A) : P.bracket a b = -P.bracket b a := by
  have h := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self] at h
  linear_combination h

/-- The bracket with a constant is zero. -/
private theorem bracket_algebraMap (a : A) (r : R) : P.bracket a (algebraMap R A r) = 0 := by
  have h := P.leibniz a 1 1
  simp only [mul_one, one_mul, left_eq_add] at h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

/-- The Leibniz rule in the first entry. -/
private theorem bracket_mul_left (a b c : A) :
    P.bracket (a * b) c = P.bracket a c * b + a * P.bracket b c := by
  rw [bracket_swap P (a * b), P.leibniz, bracket_swap P c a, bracket_swap P c b]
  ring

/-- The bracket with an inverse. -/
private theorem bracket_inverse (a : A) {z w : A} (h : z * w = 1) :
    P.bracket a w = -(w * w * P.bracket a z) := by
  have h1 := P.leibniz a z w
  rw [h, ← map_one (algebraMap R A), bracket_algebraMap] at h1
  linear_combination (-P.bracket a w) * h - w * h1

/-- The bracket of two weight vectors of a function `z` is one, the weights adding up. -/
theorem bracket_weight_add {z f g : A} {a b : R} (hf : P.bracket z f = a • (z * f))
    (hg : P.bracket z g = b • (z * g)) :
    P.bracket z (P.bracket f g) = (a + b) • (z * P.bracket f g) := by
  rw [P.jacobi, hf, hg, map_smul, map_smul, LinearMap.smul_apply, bracket_mul_left, P.leibniz, hg,
    bracket_swap P f z, hf]
  simp only [Algebra.smul_def, map_add]
  ring

/-- If the brackets of the members of a set lie in the subalgebra that it generates, so do those
of all members of this subalgebra. -/
theorem bracket_mem_adjoin {G : Set A}
    (hG : ∀ a ∈ G, ∀ b ∈ G, P.bracket a b ∈ Algebra.adjoin R G) {a b : A}
    (ha : a ∈ Algebra.adjoin R G) (hb : b ∈ Algebra.adjoin R G) :
    P.bracket a b ∈ Algebra.adjoin R G := by
  have key : ∀ u, (∀ v ∈ G, P.bracket u v ∈ Algebra.adjoin R G) →
      ∀ v ∈ Algebra.adjoin R G, P.bracket u v ∈ Algebra.adjoin R G := by
    intro u hu v hv
    induction hv using Algebra.adjoin_induction with
    | mem v hv => exact hu v hv
    | algebraMap r => rw [bracket_algebraMap]; exact zero_mem _
    | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | mul p q hp hq hp' hq' =>
      rw [P.leibniz]
      exact add_mem (mul_mem hp' hq) (mul_mem hp hq')
  refine key a (fun v hv => ?_) b hb
  rw [bracket_swap P a v]
  exact neg_mem (key v (fun u hu => hG v hv u hu) a ha)

end PoissonAlgebra

namespace PoissonAlgebra

variable {A I : Type*} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A)

/-- **At a point every Hamiltonian vector is that of a member of a bracket-closed subspace that
contains the `x` and `y`.** -/
theorem exists_mem_apply_bracket_eq (x y z w : I → A) (hzw : ∀ i, z i * w i = 1)
    (hxz : ∀ i j, ∃ a : ℂ, P.bracket (x j) (z i) = a • (z i * x j))
    (hyz : ∀ i j, ∃ a : ℂ, P.bracket (y j) (z i) = a • (z i * y j))
    (hzz : ∀ i j, P.bracket (z i) (z j) = 0) (c : I → ℂ) (hc : ∀ i, c i ≠ 0)
    (hxy : ∀ i, P.bracket (x i) (y i) = c i • (z i - w i))
    (hgen : ∀ B : Subalgebra ℂ A, (∀ f ∈ B, ∀ g ∈ B, P.bracket f g ∈ B) → (∀ i, x i ∈ B) →
      (∀ i, y i ∈ B) → (∀ i, z i ∈ B) → (∀ i, w i ∈ B) → B = ⊤)
    (χ : A →ₐ[ℂ] ℂ) (h : A) {T : Submodule ℂ A} (hx : ∀ i, x i ∈ T) (hy : ∀ i, y i ∈ T)
    (hT : ∀ f ∈ T, ∀ g ∈ T, P.bracket f g ∈ T) :
    ∃ g ∈ T, ∀ b, χ (P.bracket h b) = χ (P.bracket g b) := by
  have hmemT : ∀ {g}, P.IsBracketMonomial (Set.range x ∪ Set.range y) g → g ∈ T := by
    intro g hg
    induction hg with
    | of ha =>
      rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hx i
      · exact hy i
    | bracket _ _ iha ihb => exact hT _ iha _ ihb
  have hweight : ∀ {g}, P.IsBracketMonomial (Set.range x ∪ Set.range y) g → ∀ i, ∃ a : ℂ,
      P.bracket (z i) g = a • (z i * g) := by
    intro g hg i
    induction hg with
    | of ha =>
      rcases ha with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨a, ha⟩ := hxz i j
        exact ⟨-a, by rw [bracket_swap P, ha, neg_smul]⟩
      · obtain ⟨a, ha⟩ := hyz i j
        exact ⟨-a, by rw [bracket_swap P, ha, neg_smul]⟩
    | bracket _ _ iha ihb =>
      obtain ⟨a, ha⟩ := iha
      obtain ⟨b, hb⟩ := ihb
      exact ⟨a + b, P.bracket_weight_add ha hb⟩
  let G : Set A := {g | P.IsBracketMonomial (Set.range x ∪ Set.range y) g} ∪
    (Set.range z ∪ Set.range w)
  have hw : ∀ a i, P.bracket a (w i) = -(w i * w i * P.bracket a (z i)) := fun a i =>
    P.bracket_inverse a (hzw i)
  have hwz : ∀ i j, P.bracket (z i) (w j) = 0 := fun i j => by
    rw [hw, hzz, mul_zero, neg_zero]
  have hww : ∀ i j, P.bracket (w i) (w j) = 0 := fun i j => by
    rw [hw, bracket_swap P (w i), hwz, neg_zero, mul_zero, neg_zero]
  have hGmem : ∀ g ∈ G, g ∈ Algebra.adjoin ℂ G := fun g hg => Algebra.subset_adjoin hg
  have hzg : ∀ {g}, P.IsBracketMonomial (Set.range x ∪ Set.range y) g → ∀ i,
      P.bracket g (z i) ∈ Algebra.adjoin ℂ G ∧ P.bracket g (w i) ∈ Algebra.adjoin ℂ G := by
    intro g hg i
    obtain ⟨a, ha⟩ := hweight hg i
    have h1 : P.bracket g (z i) ∈ Algebra.adjoin ℂ G := by
      rw [bracket_swap P, ha]
      exact neg_mem (Subalgebra.smul_mem _ (mul_mem (hGmem _ (Or.inr (Or.inl ⟨i, rfl⟩)))
        (hGmem _ (Or.inl hg))) a)
    refine ⟨h1, ?_⟩
    rw [hw]
    exact neg_mem (mul_mem (mul_mem (hGmem _ (Or.inr (Or.inr ⟨i, rfl⟩)))
      (hGmem _ (Or.inr (Or.inr ⟨i, rfl⟩)))) h1)
  have hG : ∀ a ∈ G, ∀ b ∈ G, P.bracket a b ∈ Algebra.adjoin ℂ G := by
    rintro a (ha | ⟨i, rfl⟩ | ⟨i, rfl⟩) b (hb | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact hGmem _ (Or.inl (.bracket ha hb))
    · exact (hzg ha j).1
    · exact (hzg ha j).2
    · rw [bracket_swap P]; exact neg_mem (hzg hb i).1
    · rw [hzz]; exact zero_mem _
    · rw [hwz]; exact zero_mem _
    · rw [bracket_swap P]; exact neg_mem (hzg hb i).2
    · rw [bracket_swap P, hwz, neg_zero]; exact zero_mem _
    · rw [hww]; exact zero_mem _
  have htop : Algebra.adjoin ℂ G = ⊤ :=
    hgen _ (fun f hf g hg => P.bracket_mem_adjoin hG hf hg)
      (fun i => hGmem _ (Or.inl (.of (Or.inl ⟨i, rfl⟩))))
      (fun i => hGmem _ (Or.inl (.of (Or.inr ⟨i, rfl⟩))))
      (fun i => hGmem _ (Or.inr (Or.inl ⟨i, rfl⟩))) (fun i => hGmem _ (Or.inr (Or.inr ⟨i, rfl⟩)))
  -- the vector of each `z i`
  have hz : ∀ i, ∃ g ∈ T, ∀ b, χ (P.bracket (z i) b) = χ (P.bracket g b) := by
    intro i
    have hu : z i - w i ∈ T := by
      have h1 := T.smul_mem (c i)⁻¹ (hT _ (hx i) _ (hy i))
      rwa [hxy, smul_smul, inv_mul_cancel₀ (hc i), one_smul] at h1
    have hzw' : χ (z i) * χ (w i) = 1 := by rw [← map_mul, hzw, map_one]
    have hwb : ∀ b, χ (P.bracket (w i) b) = -(χ (w i) * χ (w i)) * χ (P.bracket (z i) b) :=
      fun b => by
        rw [bracket_swap P (w i), hw, neg_neg, map_mul, map_mul, bracket_swap P b, map_neg]
        ring
    by_cases hne : 1 + χ (w i) * χ (w i) = 0
    · have hsum : χ (z i) + χ (w i) = 0 := by linear_combination χ (z i) * hne - χ (w i) * hzw'
      by_cases hex : ∃ g, P.IsBracketMonomial (Set.range x ∪ Set.range y) g ∧
          ∃ a : ℂ, P.bracket (z i) g = a • (z i * g) ∧ a * χ g ≠ 0
      · obtain ⟨g, hg, a, ha, hag⟩ := hex
        refine ⟨(2 * (a * χ g))⁻¹ • P.bracket (z i - w i) g,
          T.smul_mem _ (hT _ hu _ (hmemT hg)), fun b => ?_⟩
        have e : P.bracket (z i - w i) g = a • ((z i + w i) * g) := by
          rw [map_sub, LinearMap.sub_apply, bracket_swap P (w i), hw, bracket_swap P g (z i), ha]
          simp only [Algebra.smul_def]
          linear_combination (algebraMap ℂ A a * w i * g) * hzw i
        have e' : χ (P.bracket (P.bracket (z i - w i) g) b) =
            2 * (a * χ g) * χ (P.bracket (z i) b) := by
          rw [e, map_smul, LinearMap.smul_apply, bracket_mul_left, map_smul, smul_eq_mul]
          simp only [map_add, map_mul, LinearMap.add_apply, hwb]
          linear_combination (-(a * χ g * χ (P.bracket (z i) b))) * hne +
            a * χ (P.bracket g b) * hsum
        rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, e', ← mul_assoc,
          inv_mul_cancel₀ (mul_ne_zero two_ne_zero hag), one_mul]
      · push Not at hex
        refine ⟨0, zero_mem _, fun b => ?_⟩
        have hb : b ∈ Algebra.adjoin ℂ G := htop ▸ Algebra.mem_top
        rw [map_zero, LinearMap.zero_apply, map_zero]
        induction hb using Algebra.adjoin_induction with
        | mem g hg =>
          rcases hg with hg | ⟨j, rfl⟩ | ⟨j, rfl⟩
          · obtain ⟨a, ha⟩ := hweight hg i
            rw [ha, map_smul, map_mul, smul_eq_mul, mul_left_comm, hex g hg a ha, mul_zero]
          · rw [hzz, map_zero]
          · rw [hwz, map_zero]
        | algebraMap r => rw [bracket_algebraMap, map_zero]
        | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, add_zero]
        | mul p q _ _ hp hq => rw [P.leibniz, map_add, map_mul, map_mul, hp, hq]; ring
    · refine ⟨(1 + χ (w i) * χ (w i))⁻¹ • (z i - w i), T.smul_mem _ hu, fun b => ?_⟩
      rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply,
        map_sub, hwb, neg_mul, sub_neg_eq_add, inv_mul_eq_div, eq_div_iff hne]
      ring
  have hh : h ∈ Algebra.adjoin ℂ G := htop ▸ Algebra.mem_top
  induction hh using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with hg | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨g, hmemT hg, fun b => rfl⟩
    · exact hz i
    · obtain ⟨g, hg, hgb⟩ := hz i
      refine ⟨-(χ (w i) * χ (w i)) • g, T.smul_mem _ hg, fun b => ?_⟩
      rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, ← hgb, bracket_swap P (w i), hw,
        neg_neg, map_mul, map_mul, bracket_swap P b, map_neg]
      ring
  | algebraMap r =>
    refine ⟨0, zero_mem _, fun b => ?_⟩
    rw [bracket_swap P, bracket_algebraMap, neg_zero]
    simp
  | add p q _ _ hp hq =>
    obtain ⟨g, hg, hgb⟩ := hp
    obtain ⟨g', hg', hgb'⟩ := hq
    exact ⟨g + g', add_mem hg hg', fun b => by simp [hgb b, hgb' b]⟩
  | mul p q _ _ hp hq =>
    obtain ⟨g, hg, hgb⟩ := hp
    obtain ⟨g', hg', hgb'⟩ := hq
    refine ⟨χ q • g + χ p • g', add_mem (T.smul_mem _ hg) (T.smul_mem _ hg'), fun b => ?_⟩
    rw [bracket_mul_left]
    simp [hgb b, hgb' b]
    ring

end PoissonAlgebra
