/-
The terms of the gluing laws of sums over graphs.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Shift

/-!
# The terms at a node

Pulled back to a node, the sum over graphs with `N` edges is the sum with `N` edges in all at the
node contracted with a matrix `P`, less the normal class times the one with `N - 1` edges
contracted with the edge matrix `E`.

## Main definitions

* `StableMappingClass.Recon.nodeTerm K P E Ψ Φ N`: `∑ P Φ_N - Ψ ∑ E Φ_(N-1)`.
* `StableMappingClass.Recon.loopFamily`, `pairFamily`: the `Φ` at the two kinds of node.
* `StableMappingClass.Recon.loopExcess`, `sepExcess`: the classes `Ψ = ψ' + ψ''`.
* `StableMappingClass.Recon.HasLoopLaw`, `HasPairLaw`: the laws at `N` edges.

## Main results

* `map_nodeTerm`, `pairSum_nodeTerm`, `sum_pairClass_nodeTerm`: how the terms move through maps,
  contractions and products.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {r : ℕ}

section Algebra

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (K : ℕ)
  (P E : ℕ × Fin r → ℕ × Fin r → ℂ)

/-- `∑ P Φ_N - Ψ ∑ E Φ_(N-1)`. -/
def nodeTerm (Ψ : A) (Φ : ℕ → ℕ × Fin r → ℕ × Fin r → A) (N : ℕ) : A :=
  pairSum K P (Φ N) - Ψ * prevTerm (fun L => pairSum K E (Φ L)) N

/-- The term before passes through maps fixing zero. -/
theorem map_prevTerm {A B : Type*} [Zero A] [Zero B] (φ : A → B) (hφ : φ 0 = 0) (G : ℕ → A)
    (N : ℕ) : φ (prevTerm G N) = prevTerm (fun L => φ (G L)) N := by
  rcases N with _ | N
  · exact hφ
  · rfl

/-- Terms equal up to `N`. -/
theorem nodeTerm_congr (Ψ : A) {Φ Φ' : ℕ → ℕ × Fin r → ℕ × Fin r → A} {N : ℕ}
    (h : ∀ L ≤ N, ∀ x y, Φ L x y = Φ' L x y) :
    nodeTerm K P E Ψ Φ N = nodeTerm K P E Ψ Φ' N := by
  rw [nodeTerm, nodeTerm, pairSum_congr K P (h N le_rfl)]
  rcases N with _ | N
  · rfl
  · rw [prevTerm_succ, prevTerm_succ, pairSum_congr K E (h N (Nat.le_succ N))]

/-- A linear map carrying `Ψ` to `Ψ'`. -/
theorem map_nodeTerm (φ : A →ₗ[ℂ] B) {Ψ : A} {Ψ' : B} (hΨ : ∀ z, φ (Ψ * z) = Ψ' * φ z)
    (Φ : ℕ → ℕ × Fin r → ℕ × Fin r → A) (N : ℕ) :
    φ (nodeTerm K P E Ψ Φ N) = nodeTerm K P E Ψ' (fun L x y => φ (Φ L x y)) N := by
  rw [nodeTerm, nodeTerm, map_sub, hΨ, map_pairSum, map_prevTerm φ (map_zero φ)]
  simp only [map_pairSum]

/-- A ring map. -/
theorem algHom_nodeTerm (φ : A →ₐ[ℂ] B) (Ψ : A) (Φ : ℕ → ℕ × Fin r → ℕ × Fin r → A) (N : ℕ) :
    φ (nodeTerm K P E Ψ Φ N) = nodeTerm K P E (φ Ψ) (fun L x y => φ (Φ L x y)) N :=
  map_nodeTerm K P E φ.toLinearMap (fun z => map_mul φ Ψ z) Φ N

/-- A sum of terms. -/
theorem nodeTerm_sum {ι : Type*} (s : Finset ι) (Ψ : A)
    (Φ : ι → ℕ → ℕ × Fin r → ℕ × Fin r → A) (N : ℕ) :
    ∑ i ∈ s, nodeTerm K P E Ψ (Φ i) N = nodeTerm K P E Ψ (fun L x y => ∑ i ∈ s, Φ i L x y) N := by
  simp only [nodeTerm, Finset.sum_sub_distrib, ← Finset.mul_sum, pairSum_sum]
  rcases N with _ | N <;> simp [prevTerm]

/-- A sum of two terms. -/
theorem nodeTerm_add (Ψ : A) (Φ Φ' : ℕ → ℕ × Fin r → ℕ × Fin r → A) (N : ℕ) :
    nodeTerm K P E Ψ Φ N + nodeTerm K P E Ψ Φ' N =
      nodeTerm K P E Ψ (fun L x y => Φ L x y + Φ' L x y) N := by
  simp only [nodeTerm, pairSum_add]
  rcases N with _ | N
  · simp [prevTerm]
  · simp only [prevTerm, mul_add]
    abel

/-- A multiple of a term. -/
theorem smul_nodeTerm (t : ℂ) (Ψ : A) (Φ : ℕ → ℕ × Fin r → ℕ × Fin r → A) (N : ℕ) :
    t • nodeTerm K P E Ψ Φ N = nodeTerm K P E Ψ (fun L x y => t • Φ L x y) N := by
  simp only [nodeTerm, pairSum_smul, smul_sub]
  rcases N with _ | N <;> simp [prevTerm]

/-- A contraction of terms. -/
theorem pairSum_nodeTerm (K' : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ) (Ψ : A)
    (Φ : ℕ × Fin r → ℕ × Fin r → ℕ → ℕ × Fin r → ℕ × Fin r → A) (N : ℕ) :
    pairSum K' F (fun x y => nodeTerm K P E Ψ (Φ x y) N) =
      nodeTerm K P E Ψ (fun L u w => pairSum K' F fun x y => Φ x y L u w) N := by
  simp only [nodeTerm, pairSum_sub]
  refine congrArg₂ (· - ·) (pairSum_comm K' F K P fun x y => Φ x y N) ?_
  rcases N with _ | N
  · simp [prevTerm, pairSum]
  · simp only [prevTerm, ← pairSum_comm K' F K E]
    exact (map_pairSum K' F (LinearMap.mulLeft ℂ Ψ) _).symm

/-- **Collecting a multiple of the recursion**: what is left after the node itself. -/
theorem nodeTerm_recursion (Ψ : A) (G : ℕ → ℕ × Fin r → ℕ × Fin r → A)
    {Φ : ℕ → ℕ × Fin r → ℕ × Fin r → A} {N : ℕ}
    (hΦ : ∀ L ≤ N, ∀ x y, Φ L x y = (2 * ((L : ℂ) + 1)) • G (L + 1) x y) :
    -(2 : ℂ) • (Ψ * pairSum K E (G N)) + nodeTerm K P E Ψ Φ N =
      (2 * ((N : ℂ) + 1)) • nodeTerm K P E Ψ G (N + 1) := by
  simp only [nodeTerm, prevTerm_succ, smul_sub, ← pairSum_smul]
  rw [pairSum_congr K P (hΦ N le_rfl)]
  rcases N with _ | N
  · simp only [prevTerm, mul_zero, sub_zero, pairSum_smul, Nat.cast_zero, zero_add, mul_one,
      neg_smul]
    abel
  · simp only [prevTerm, pairSum_congr K E (hΦ N (Nat.le_succ N)), pairSum_smul, mul_smul_comm]
    push_cast
    module

end Algebra

variable {M : ModuliIntersectionData.{1}}

/-- A cross product with a term on the left. -/
theorem sum_pairClass_nodeTerm {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (K : ℕ) (P E : ℕ × Fin r → ℕ × Fin r → ℂ) (Ψ : ComplexCohomology X)
    (Φ : ℕ → ℕ × Fin r → ℕ × Fin r → ComplexCohomology X) (B : ℕ → ComplexCohomology Y) (N : ℕ) :
    ∑ a : Fin (N + 1), pairClass (nodeTerm K P E Ψ Φ a) (B (N - a)) =
      nodeTerm K P E (ComplexCohomology.pullback (ContinuousMap.fst : C(X × Y, X)) Ψ)
        (fun L x y => ∑ a : Fin (L + 1), pairClass (Φ a x y) (B (L - a))) N := by
  let R : ComplexCohomology Y → ComplexCohomology X →ₗ[ℂ] ComplexCohomology (X × Y) := fun b =>
    (LinearMap.mulRight ℂ (ComplexCohomology.pullback (ContinuousMap.snd : C(X × Y, Y)) b)).comp
      (ComplexCohomology.pullback (ContinuousMap.fst : C(X × Y, X))).toLinearMap
  have hR : ∀ a b, pairClass a b = R b a := fun a b => rfl
  have hmul : ∀ b z, R b (Ψ * z) =
      ComplexCohomology.pullback (ContinuousMap.fst : C(X × Y, X)) Ψ * R b z := fun b z => by
    simp [R, mul_assoc]
  rw [Finset.sum_congr rfl fun (a : Fin (N + 1)) _ => (hR _ _).trans
    (map_nodeTerm K P E (R (B (N - (a : ℕ)))) (hmul _) Φ a)]
  simp only [← hR, nodeTerm, Finset.sum_sub_distrib, ← Finset.mul_sum, pairSum_sum]
  refine congrArg₂ (· - ·) rfl (congrArg _ ?_)
  rcases N with _ | N
  · simp [prevTerm]
  · rw [prevTerm_succ, Fin.sum_univ_succ]
    simp [prevTerm]

/-- A cross product with a term on the right. -/
theorem sum_pairClass_nodeTerm_right {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (K : ℕ) (P E : ℕ × Fin r → ℕ × Fin r → ℂ) (Ψ : ComplexCohomology Y)
    (Φ : ℕ → ℕ × Fin r → ℕ × Fin r → ComplexCohomology Y) {B : ℕ → ComplexCohomology X}
    (hB : ∀ a, IsEvenClass (B a)) (N : ℕ) :
    ∑ a : Fin (N + 1), pairClass (B a) (nodeTerm K P E Ψ Φ (N - a)) =
      nodeTerm K P E (ComplexCohomology.pullback (ContinuousMap.snd : C(X × Y, Y)) Ψ)
        (fun L x y => ∑ a : Fin (L + 1), pairClass (B a) (Φ (L - a) x y)) N := by
  let R : ℕ → ComplexCohomology Y →ₗ[ℂ] ComplexCohomology (X × Y) := fun a =>
    (LinearMap.mulLeft ℂ (ComplexCohomology.pullback (ContinuousMap.fst : C(X × Y, X)) (B a))).comp
      (ComplexCohomology.pullback (ContinuousMap.snd : C(X × Y, Y))).toLinearMap
  have hR : ∀ a y, pairClass (B a) y = R a y := fun a y => rfl
  have hmul : ∀ a z, R a (Ψ * z) =
      ComplexCohomology.pullback (ContinuousMap.snd : C(X × Y, Y)) Ψ * R a z := fun a z => by
    simp only [R, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      LinearMap.mulLeft_apply]
    rw [← mul_assoc, (((hB a).pullback _).commute _).eq, mul_assoc]
  rw [Finset.sum_congr rfl fun (a : Fin (N + 1)) _ => (hR _ _).trans
    (map_nodeTerm K P E (R a) (hmul a) Φ (N - (a : ℕ)))]
  simp only [← hR, nodeTerm, Finset.sum_sub_distrib, ← Finset.mul_sum, pairSum_sum]
  refine congrArg₂ (· - ·) rfl (congrArg _ ?_)
  rcases N with _ | N
  · simp [prevTerm]
  · rw [prevTerm_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, prevTerm_zero, add_zero]
    exact Finset.sum_congr rfl fun a _ => by
      rw [show N + 1 - (a : ℕ) = (N - a) + 1 by omega, prevTerm_succ]

variable (M) (E : ℕ × Fin r → ℕ × Fin r → ℂ)
  (c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n))

/-- `ψ' + ψ''` at a non-separating node. -/
def loopExcess (g' n : ℕ) : ComplexCohomology (M.space g' (n + 2)) :=
  M.psiClass (Fin.last n).castSucc + M.psiClass (Fin.last (n + 1))

/-- `ψ' + ψ''` at a separating node. -/
def sepExcess (g₁ n₁ g₂ n₂ : ℕ) :
    ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
  ComplexCohomology.pullback
      (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
      (M.psiClass (Fin.last n₁)) +
    ComplexCohomology.pullback
      (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
      (M.psiClass (Fin.last n₂))

/-- `L` edges on the curve with a non-separating node, with indices at the node. -/
def loopFamily {n : ℕ} (p : Fin n → ℕ × Fin r) (g' : ℕ) (L : ℕ) (x y : ℕ × Fin r) :
    ComplexCohomology (M.space g' (n + 2)) :=
  graphCoeff M E c L g' (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)

/-- `L` edges in all on the two sides of a node, with indices at the node. -/
def pairFamily {n : ℕ} (p : Fin n → ℕ × Fin r) (g₁ n₁ g₂ n₂ : ℕ)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (L : ℕ) (x y : ℕ × Fin r) :
    ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
  ∑ a : Fin (L + 1), pairClass
    (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) x))
    (graphCoeff M E c (L - a) g₂ (n₂ + 1) (Fin.snoc (fun i => p (e (.inr i))) y))

variable (P : ℕ × Fin r → ℕ × Fin r → ℂ)

/-- **The law of the non-separating gluing** for `N` edges. -/
def HasLoopLaw (N : ℕ) : Prop :=
  ∀ g g' n (h : g' + 1 = g), 1 ≤ n → 2 < 2 * g' + (n + 2) → ∀ K, 3 * g + n - 2 ≤ K → ∀ p,
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (graphCoeff M E c N g n p) =
      nodeTerm K P E (loopExcess M g' n) (loopFamily M E c p g') N

/-- **The law of the separating gluing** for `N` edges. -/
def HasPairLaw (N : ℕ) : Prop :=
  ∀ g n g₁ n₁ g₂ n₂ (hg : g₁ + g₂ = g) (hn : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → ∀ K, 3 * g + n - 2 ≤ K → ∀ p,
    ComplexCohomology.pullback (M.glueSep hg hn).hom (graphCoeff M E c N g n p) =
      nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂)
        (pairFamily M E c p g₁ n₁ g₂ n₂ (blockLabel hn)) N

variable {M E c P}

/-- The contraction of the family at a non-separating node. -/
theorem pairSum_loopFamily {n g' : ℕ} (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ)
    (p : Fin n → ℕ × Fin r) (L : ℕ) :
    pairSum K F (loopFamily M E c p g' L) = edgeLoop M E c K F L p g' := rfl

/-- The law of the separating gluing with any labels. -/
theorem HasPairLaw.pullback_labelGlue {N : ℕ} (hN : HasPairLaw M E c P N)
    (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)
    (hE : ∀ x y, E x y = E y x) {g n g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    {K : ℕ} (hK : 3 * g + n - 2 ≤ K) (p : Fin n → ℕ × Fin r) :
    ComplexCohomology.pullback (labelGlue M hg e) (graphCoeff M E c N g n p) =
      nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂) (pairFamily M E c p g₁ n₁ g₂ n₂ e) N := by
  have hn := card_labels e
  rw [labelGlue, ← singularCohomologyRingMap_map,
    C.pullback_relabel_graphCoeff H hc hE N (by omega), hN g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ K hK]
  refine nodeTerm_congr K P E _ fun L _ x y => ?_
  simp [pairFamily, blockLabel, labelPerm]

end StableMappingClass.Recon
