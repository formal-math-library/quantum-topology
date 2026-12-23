/-
Classes that are finite sums of cross products, and their images.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.NodeTerms

/-!
# Sums of cross products and their images

A linear map of each factor acts on a sum of cross products term by term.  As the presentation of
a class as such a sum is not unique, the image is kept as a relation.

## Main definitions

* `StableMappingClass.Recon.HasCrossImage L₁ L₂ z z'`: some presentation of `z` is carried to
  `z'`.

## Main results

* `HasCrossImage.sum`, `pairSum`, `nodeTerm`: closure under the operations at a node.
* `sum_sum_sub`, `sum_sum_sub_comm`: sharing edges among three parts.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {X Y X' Y' : Type 1} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {L₁ : ComplexCohomology X →ₗ[ℂ] ComplexCohomology X'}
  {L₂ : ComplexCohomology Y →ₗ[ℂ] ComplexCohomology Y'}

/-- A presentation of `z` as a sum of cross products is carried to `z'` by the two maps. -/
def HasCrossImage (L₁ : ComplexCohomology X →ₗ[ℂ] ComplexCohomology X')
    (L₂ : ComplexCohomology Y →ₗ[ℂ] ComplexCohomology Y') (z : ComplexCohomology (X × Y))
    (z' : ComplexCohomology (X' × Y')) : Prop :=
  ∃ k, ∃ a : ℕ → ComplexCohomology X, ∃ b : ℕ → ComplexCohomology Y,
    z = ∑ i ∈ Finset.range k, pairClass (a i) (b i) ∧
      z' = ∑ i ∈ Finset.range k, pairClass (L₁ (a i)) (L₂ (b i))

namespace HasCrossImage

/-- One cross product. -/
theorem pairClass (a : ComplexCohomology X) (b : ComplexCohomology Y) :
    HasCrossImage L₁ L₂ (Recon.pairClass a b) (Recon.pairClass (L₁ a) (L₂ b)) :=
  ⟨1, fun _ => a, fun _ => b, by simp, by simp⟩

/-- No term. -/
theorem zero : HasCrossImage L₁ L₂ 0 0 :=
  ⟨0, fun _ => 0, fun _ => 0, by simp, by simp⟩

variable {z w : ComplexCohomology (X × Y)} {z' w' : ComplexCohomology (X' × Y')}

/-- A sum of two. -/
theorem add (hz : HasCrossImage L₁ L₂ z z') (hw : HasCrossImage L₁ L₂ w w') :
    HasCrossImage L₁ L₂ (z + w) (z' + w') := by
  obtain ⟨k, a, b, rfl, rfl⟩ := hz
  obtain ⟨l, a', b', rfl, rfl⟩ := hw
  refine ⟨k + l, fun i => if i < k then a i else a' (i - k),
    fun i => if i < k then b i else b' (i - k), ?_, ?_⟩ <;>
  · rw [Finset.sum_range_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · simp [Finset.mem_range.1 hi]
    · simp

/-- A multiple. -/
theorem smul (t : ℂ) (hz : HasCrossImage L₁ L₂ z z') : HasCrossImage L₁ L₂ (t • z) (t • z') := by
  obtain ⟨k, a, b, rfl, rfl⟩ := hz
  exact ⟨k, fun i => t • a i, b, by simp [Finset.smul_sum, pairClass_smul_left],
    by simp [Finset.smul_sum, pairClass_smul_left]⟩

/-- A difference. -/
theorem sub (hz : HasCrossImage L₁ L₂ z z') (hw : HasCrossImage L₁ L₂ w w') :
    HasCrossImage L₁ L₂ (z - w) (z' - w') := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ w, ← neg_one_smul ℂ w']
  exact hz.add (hw.smul _)

/-- A sum. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → ComplexCohomology (X × Y)}
    {f' : ι → ComplexCohomology (X' × Y')} (h : ∀ i ∈ s, HasCrossImage L₁ L₂ (f i) (f' i)) :
    HasCrossImage L₁ L₂ (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (L₁ := L₁) (L₂ := L₂)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A contraction. -/
theorem pairSum {r : ℕ} (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ)
    {f : ℕ × Fin r → ℕ × Fin r → ComplexCohomology (X × Y)}
    {f' : ℕ × Fin r → ℕ × Fin r → ComplexCohomology (X' × Y')}
    (h : ∀ x y, HasCrossImage L₁ L₂ (f x y) (f' x y)) :
    HasCrossImage L₁ L₂ (Recon.pairSum K F f) (Recon.pairSum K F f') :=
  sum fun x _ => sum fun y _ => (h x y).smul _

/-- The product with classes the maps carry to one another. -/
theorem mul_left {u : ComplexCohomology X} {u' : ComplexCohomology X'}
    {v : ComplexCohomology Y} {v' : ComplexCohomology Y'} (hv : IsEvenClass v)
    (hv' : IsEvenClass v') (h₁ : ∀ a, L₁ (u * a) = u' * L₁ a) (h₂ : ∀ b, L₂ (v * b) = v' * L₂ b)
    (hz : HasCrossImage L₁ L₂ z z') :
    HasCrossImage L₁ L₂ ((pullFst u + pullSnd v) * z) ((pullFst u' + pullSnd v') * z') := by
  obtain ⟨k, a, b, rfl, rfl⟩ := hz
  have hl : ∀ (u a : ComplexCohomology X) (v b : ComplexCohomology Y), IsEvenClass v →
      (pullFst u + pullSnd v) * Recon.pairClass a b =
        Recon.pairClass (u * a) b + Recon.pairClass a (v * b) := fun u a v b hv => by
    simp only [Recon.pairClass, add_mul, map_mul, mul_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← mul_assoc, ((hv.pullback _).commute _).eq, mul_assoc]
    rfl
  have hl' : ∀ (u a : ComplexCohomology X') (v b : ComplexCohomology Y'), IsEvenClass v →
      (pullFst u + pullSnd v) * Recon.pairClass a b =
        Recon.pairClass (u * a) b + Recon.pairClass a (v * b) := fun u a v b hv => by
    simp only [Recon.pairClass, add_mul, map_mul, mul_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← mul_assoc, ((hv.pullback _).commute _).eq, mul_assoc]
    rfl
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum fun i _ => ?_
  rw [hl _ _ _ _ hv, hl' _ _ _ _ hv', ← h₁, ← h₂]
  exact (pairClass _ _).add (pairClass _ _)

/-- A term at a node. -/
theorem nodeTerm {r : ℕ} (K : ℕ) (P E : ℕ × Fin r → ℕ × Fin r → ℂ)
    {u : ComplexCohomology X} {u' : ComplexCohomology X'} {v : ComplexCohomology Y}
    {v' : ComplexCohomology Y'} (hv : IsEvenClass v) (hv' : IsEvenClass v')
    (h₁ : ∀ a, L₁ (u * a) = u' * L₁ a) (h₂ : ∀ b, L₂ (v * b) = v' * L₂ b)
    {Φ : ℕ → ℕ × Fin r → ℕ × Fin r → ComplexCohomology (X × Y)}
    {Φ' : ℕ → ℕ × Fin r → ℕ × Fin r → ComplexCohomology (X' × Y')}
    (h : ∀ L x y, HasCrossImage L₁ L₂ (Φ L x y) (Φ' L x y)) (N : ℕ) :
    HasCrossImage L₁ L₂ (Recon.nodeTerm K P E (pullFst u + pullSnd v) Φ N)
      (Recon.nodeTerm K P E (pullFst u' + pullSnd v') Φ' N) := by
  refine (pairSum K P (h N)).sub ((?_ : HasCrossImage L₁ L₂
    (prevTerm (fun L => Recon.pairSum K E (Φ L)) N)
    (prevTerm (fun L => Recon.pairSum K E (Φ' L)) N)).mul_left hv hv' h₁ h₂)
  rcases N with _ | N
  · exact zero
  · exact pairSum K E (h N)

end HasCrossImage

/-- Sharing edges among three parts, the first two taken together. -/
theorem sum_sum_sub {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → ℕ → A) (L : ℕ) :
    ∑ a : Fin (L + 1), ∑ b : Fin (L - (a : ℕ) + 1), f a b (L - a - b) =
      ∑ m : Fin (L + 1), ∑ a : Fin ((m : ℕ) + 1), f a (m - a) (L - m) := by
  rw [Fin.sum_univ_eq_sum_range fun a => ∑ b : Fin (L - a + 1), f a b (L - a - b),
    Fin.sum_univ_eq_sum_range fun m => ∑ a : Fin (m + 1), f a (m - a) (L - m)]
  rw [Finset.sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (fun b => f a b (L - a - b)) _,
    Finset.sum_congr rfl fun m _ => Fin.sum_univ_eq_sum_range (fun a => f a (m - a) (L - m)) _]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1 + x.2, x.1⟩) (fun x => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals intro x hx
  all_goals simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
  all_goals first | omega | (refine Sigma.ext ?_ (heq_of_eq ?_) <;> simp only <;> omega) |
    (congr 1 <;> omega)

/-- Sharing edges among three parts, the first two exchanged. -/
theorem sum_sum_sub_comm {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → ℕ → A) (L : ℕ) :
    ∑ a : Fin (L + 1), ∑ b : Fin (L - (a : ℕ) + 1), f a b (L - a - b) =
      ∑ b : Fin (L + 1), ∑ a : Fin (L - (b : ℕ) + 1), f a b (L - b - a) := by
  rw [Fin.sum_univ_eq_sum_range fun a => ∑ b : Fin (L - a + 1), f a b (L - a - b),
    Fin.sum_univ_eq_sum_range fun b => ∑ a : Fin (L - b + 1), f a b (L - b - a)]
  rw [Finset.sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (fun b => f a b (L - a - b)) _,
    Finset.sum_congr rfl fun b _ => Fin.sum_univ_eq_sum_range (fun a => f a b (L - b - a)) _]
  rw [Finset.sum_comm' (t' := Finset.range (L + 1))
    (s' := fun b => Finset.range (L - b + 1)) fun a b => by simp; omega]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
    rw [Nat.sub_right_comm]

end StableMappingClass.Recon
