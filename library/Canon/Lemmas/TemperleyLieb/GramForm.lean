/-
The Gram form on monic Temperley–Lieb diagrams (link states) and its block form with respect to
the last top point.
-/
import Canon.Lemmas.TemperleyLieb.BendStack
import Canon.Lemmas.TemperleyLieb.CapSpan
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The Gram form on monic diagrams

The Gram pairing of two diagrams `y`, `x` with `t` bottom and `n` top points is the coefficient
of the identity diagram in the composite of `x` with the reflection of `y`: a power of the loop
value `δ` if the stack is the identity diagram and `0` otherwise (`Diagram.pair`). It extends to
a symmetric bilinear form on combinations of diagrams (`gramForm`) which only sees the monic
diagrams; its matrix on the monic diagrams is `gram δ t n`.

The main result `gram_block` brings the Gram matrix of the monic diagrams from `t + 1` to `n + 1`
points to block diagonal form, given a combination of diagrams on `t + 2` strands with the
properties of a Jones–Wenzl idempotent: the diagrams with a strand added on the right keep their
pairings (`Diagram.pair_tensor_id`), and the bent diagrams corrected by the idempotent are
orthogonal to them and pair as the unbent ones, up to the coefficient of the identity diagram in
the partial trace of the idempotent. `gram_reindex_splitZero` is the case without bottom points
and `det_gram_self` the case of equal numbers of points.
-/

namespace TemperleyLiebB

open Matrix

namespace Diagram

variable {l m n p t : ℕ}

variable {k : Type*} [CommRing k]

/-- The Gram pairing of two diagrams with the same numbers of points: `δ` to the number of
closed loops if the reflection of the first stacked on the second is the identity diagram, and
`0` otherwise. -/
def pair (δ : k) (y x : Diagram t n) : k :=
  if x.comp y.flip = Diagram.id t then δ ^ x.loops y.flip else 0

/-- The Gram pairing of diagrams is symmetric. -/
theorem pair_comm (δ : k) (y x : Diagram t n) : pair δ y x = pair δ x y := by
  unfold pair
  have h1 : x.comp y.flip = Diagram.id t ↔ y.comp x.flip = Diagram.id t := by
    have e : (x.comp y.flip).flip = y.comp x.flip := by rw [flip_comp, flip_flip]
    constructor
    · intro h
      rw [← e, h, flip_id]
    · intro h
      rw [← flip_flip (x.comp y.flip), e, h, flip_id]
  have h2 : y.loops x.flip = x.loops y.flip := by
    have := loops_flip x y.flip
    rwa [flip_flip] at this
  simp only [h1, h2]

/-- The Gram pairing vanishes when its second argument is not monic. -/
theorem pair_eq_zero_of_not_isMonic (δ : k) (y : Diagram t n) {x : Diagram t n}
    (hx : ¬ x.IsMonic) : pair δ y x = 0 := by
  unfold pair
  rw [if_neg]
  intro h
  exact not_isMonic_comp hx y.flip (h ▸ isMonic_id t)

/-- The Gram pairing vanishes when its first argument is not monic. -/
theorem pair_eq_zero_of_not_isMonic_left (δ : k) {y : Diagram t n} (hy : ¬ y.IsMonic)
    (x : Diagram t n) : pair δ y x = 0 := by
  rw [pair_comm, pair_eq_zero_of_not_isMonic δ x hy]

end Diagram

section flip

variable {m n m' n' s : ℕ}

/-- Reflecting two pairings placed side by side is placing the reflected pairings side by
side. -/
theorem flipPartner_tensorPartner (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') :
    flipPartner (tensorPartner f g) = tensorPartner (flipPartner f) (flipPartner g) := by
  have key : ∀ (a b a' b' : ℕ) (w : (Fin a ⊕ Fin b) ⊕ (Fin a' ⊕ Fin b')),
      Sum.swap (tensorEquiv a b a' b' w) = tensorEquiv b a b' a' (Sum.map Sum.swap Sum.swap w) := by
    rintro a b a' b' ((i | i) | (i | i)) <;> rfl
  funext x
  obtain ⟨w, rfl⟩ := (tensorEquiv n m n' m').surjective x
  rw [tensorPartner_apply]
  unfold flipPartner
  rw [key, tensorPartner_apply, key]
  rcases w with (i | i) | (i | i) <;> rfl

/-- Reflecting two diagrams placed side by side is placing the reflected diagrams side by
side. -/
theorem Diagram.flip_tensor (a : Diagram m n) (b : Diagram m' n') :
    (a.tensor b).flip = a.flip.tensor b.flip :=
  Subtype.ext (flipPartner_tensorPartner a.1 b.1)

/-- A bent diagram is the diagram with one more strand on the right stacked on the bent
identity diagram. -/
theorem Diagram.bend_id_comp (d : Diagram (s + 1) n) :
    (Diagram.id (s + 1)).bend.comp (d.tensor (Diagram.id 1)) = d.bend := by
  rw [Diagram.bend_comp, Diagram.id_comp]

/-- Stacking a diagram with one more strand on the bent identity diagram closes no loop. -/
theorem Diagram.bend_id_loops (d : Diagram (s + 1) n) :
    (Diagram.id (s + 1)).bend.loops (d.tensor (Diagram.id 1)) = 0 := by
  rw [Diagram.bend_loops, Diagram.loops_id_left]

/-- The reflection of a bent diagram: the reflected bent identity diagram stacked on the
reflected diagram with one more strand on the right. -/
theorem Diagram.flip_bend (d : Diagram (s + 1) n) :
    d.bend.flip = (d.flip.tensor (Diagram.id 1)).comp (Diagram.id (s + 1)).bend.flip := by
  rw [← Diagram.bend_id_comp d, Diagram.flip_comp, Diagram.flip_tensor, Diagram.flip_id]

/-- Stacking the reflected bent identity diagram on a diagram with one more strand on the right
closes no loop. -/
theorem Diagram.flip_bend_loops (d : Diagram n (s + 1)) :
    (d.tensor (Diagram.id 1)).loops (Diagram.id (s + 1)).bend.flip = 0 := by
  have h := Diagram.loops_flip (Diagram.id (s + 1)).bend (d.flip.tensor (Diagram.id 1))
  rw [Diagram.bend_id_loops, Diagram.flip_tensor, Diagram.flip_flip, Diagram.flip_id] at h
  exact h

variable {k : Type*} [CommRing k]

/-- The reflection of a bent combination of diagrams: the reflected bent identity diagram
composed with the reflected combination with one more strand on the right. -/
theorem flipLin_bendLin (δ : k) (u : Diagram (s + 1) n →₀ k) :
    flipLin (bendLin u) =
      compose δ (tensorLin (flipLin u) (Finsupp.single (Diagram.id 1) 1))
        (Finsupp.single (Diagram.id (s + 1)).bend.flip 1) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  | single d r =>
    rw [bendLin_single, flipLin_single, flipLin_single, tensorLin_single_single,
      compose_single_single, Diagram.flip_bend, Diagram.flip_bend_loops, pow_zero, mul_one,
      mul_one, mul_one]

/-- The composite of a bent combination with a reflected bent combination: bend the composite
of the two combinations and close the bent strand with the reflected bent identity diagram. -/
theorem compose_bendLin_flipLin_bendLin (δ : k) (v u : Diagram (s + 1) n →₀ k) :
    compose δ (bendLin v) (flipLin (bendLin u)) =
      compose δ (bendLin (compose δ v (flipLin u)))
        (Finsupp.single (Diagram.id (s + 1)).bend.flip 1) := by
  rw [flipLin_bendLin δ u, ← compose_assoc, compose_bendLin_tensorLin]

end flip

variable {k : Type*} [CommRing k] {t n : ℕ}

/-- The Gram form on combinations of diagrams with `t` bottom and `n` top points: the
coefficient of the identity diagram in the composite of the second argument with the reflection
of the first. -/
noncomputable def gramForm (δ : k) : (Diagram t n →₀ k) →ₗ[k] (Diagram t n →₀ k) →ₗ[k] k :=
  ((compose δ).flip.comp flipLin).compr₂ (Finsupp.lapply (Diagram.id t))

/-- The Gram form as a coefficient of a composite. -/
theorem gramForm_apply (δ : k) (u v : Diagram t n →₀ k) :
    gramForm δ u v = compose δ v (flipLin u) (Diagram.id t) :=
  rfl

/-- The Gram form on two diagrams with coefficients. -/
theorem gramForm_single_single (δ : k) (y x : Diagram t n) (r s : k) :
    gramForm δ (Finsupp.single y r) (Finsupp.single x s) = r * s * Diagram.pair δ y x := by
  rw [gramForm_apply, flipLin_single, compose_single_single, Finsupp.single_apply]
  unfold Diagram.pair
  split_ifs <;> ring

/-- Reflection does not change the coefficient of the identity diagram. -/
theorem flipLin_apply_id (w : Diagram t t →₀ k) :
    flipLin w (Diagram.id t) = w (Diagram.id t) := by
  have hinj : Function.Injective (Diagram.flip : Diagram t t → Diagram t t) := by
    intro a b h
    rw [← Diagram.flip_flip a, h, Diagram.flip_flip]
  have h := Finsupp.mapDomain_apply hinj w (Diagram.id t)
  rw [Diagram.flip_id] at h
  exact h

/-- The Gram form is symmetric. -/
theorem gramForm_comm (δ : k) (u v : Diagram t n →₀ k) : gramForm δ u v = gramForm δ v u := by
  rw [gramForm_apply, gramForm_apply, ← flipLin_apply_id, flipLin_compose, flipLin_flipLin]

/-- A sum over all diagrams of a function that vanishes on the diagrams that are not monic is
the sum over the monic diagrams. -/
theorem sum_monicDiagram {M : Type*} [AddCommMonoid M] (F : Diagram t n → M)
    (hF : ∀ d, ¬ d.IsMonic → F d = 0) : ∑ d, F d = ∑ a : MonicDiagram t n, F a.1 := by
  have h1 : ∑ d ∈ Finset.univ.filter Diagram.IsMonic, F d = ∑ d, F d :=
    Finset.sum_filter_of_ne fun d _ hd => by_contra fun h => hd (hF d h)
  rw [← h1]
  exact Finset.sum_subtype (p := Diagram.IsMonic) _ (by simp) F

/-- The Gram matrix of the monic diagrams with `t` bottom and `n` top points. -/
def gram (δ : k) (t n : ℕ) : Matrix (MonicDiagram t n) (MonicDiagram t n) k :=
  Matrix.of fun y x => Diagram.pair δ y.1 x.1

/-- The entries of the Gram matrix. -/
theorem gram_apply (δ : k) (y x : MonicDiagram t n) : gram δ t n y x = Diagram.pair δ y.1 x.1 :=
  rfl

/-- The Gram matrix is compatible with ring homomorphisms. -/
theorem gram_map {k' : Type*} [CommRing k'] (φ : k →+* k') (δ : k) (t n : ℕ) :
    (gram δ t n).map φ = gram (φ δ) t n := by
  ext y x
  rw [Matrix.map_apply, gram_apply, gram_apply]
  unfold Diagram.pair
  split_ifs
  · rw [map_pow]
  · rw [map_zero]

/-- The entries of the Gram matrix are coefficients of the identity diagram in composites. -/
theorem compose_flipLin_apply_id (δ : k) (y x : MonicDiagram t n) :
    compose δ (Finsupp.single x.1 1) (flipLin (Finsupp.single y.1 1)) (Diagram.id t) =
      gram δ t n y x := by
  rw [← gramForm_apply, gramForm_single_single, one_mul, one_mul, gram_apply]

/-- The Gram form in terms of the Gram matrix: only the coefficients of the monic diagrams
matter. -/
theorem gramForm_eq_sum (δ : k) (u v : Diagram t n →₀ k) :
    gramForm δ u v = ∑ a : MonicDiagram t n, ∑ b : MonicDiagram t n,
      u a.1 * gram δ t n a b * v b.1 := by
  have h1 : gramForm δ u v = ∑ d, ∑ d', u d * Diagram.pair δ d d' * v d' := by
    conv_lhs => rw [← Finsupp.univ_sum_single u, ← Finsupp.univ_sum_single v]
    simp only [map_sum, LinearMap.sum_apply, gramForm_single_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
    exact mul_right_comm _ _ _
  rw [h1, sum_monicDiagram]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_monicDiagram]
    · rfl
    · intro d hd
      rw [Diagram.pair_eq_zero_of_not_isMonic δ a.1 hd, mul_zero, zero_mul]
  · intro d hd
    refine Finset.sum_eq_zero fun d' _ => ?_
    rw [Diagram.pair_eq_zero_of_not_isMonic_left δ hd, mul_zero, zero_mul]

section block

variable {K : Type*} [CommRing K] {m t n : ℕ}

/-- Adding a strand on the right of two diagrams does not change their Gram pairing. -/
theorem Diagram.pair_tensor_id (δ : K) (y x : Diagram t n) :
    Diagram.pair δ (y.tensor (Diagram.id 1)) (x.tensor (Diagram.id 1)) = Diagram.pair δ y x := by
  unfold Diagram.pair
  rw [Diagram.flip_tensor, Diagram.flip_id, Diagram.tensor_comp, Diagram.loops_tensor,
    Diagram.comp_id, Diagram.loops_id_left, add_zero]
  simp only [Diagram.tensor_id_eq_id_iff]

/-- A combination of diagrams that is annihilated by every diagram that is not monic, stacked
on top: composing it with an endomorphism diagram gives the combination back for the identity
diagram and zero otherwise. -/
theorem compose_single_of_kill (δ : K) (f : Diagram m m →₀ K)
    (hkill : ∀ D : Diagram m m, ¬ D.IsMonic → compose δ f (Finsupp.single D 1) = 0)
    (E : Diagram m m) (r : K) :
    compose δ f (Finsupp.single E r) = if E = Diagram.id m then r • f else 0 := by
  rw [← Finsupp.smul_single_one, map_smul]
  by_cases hE : E = Diagram.id m
  · rw [if_pos hE, hE, compose_id_right]
  · rw [if_neg hE, hkill E fun h => hE h.eq_id, smul_zero]

/-- The coefficient of a monic diagram in the composite of an endomorphism with a diagram: only
the identity diagram of the endomorphism contributes. -/
theorem compose_single_apply_of_isMonic (δ : K) (f : Diagram m m →₀ K) (y y' : Diagram m n)
    (hy' : y'.IsMonic) :
    compose δ f (Finsupp.single y 1) y' = if y = y' then f (Diagram.id m) else 0 := by
  conv_lhs => rw [← Finsupp.univ_sum_single f]
  simp only [map_sum, LinearMap.sum_apply, compose_single_single, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single (Diagram.id m)]
  · rw [Diagram.id_comp, Diagram.loops_id_left, pow_zero, mul_one, mul_one]
  · intro D _ hD
    rw [if_neg]
    intro h
    by_contra hD'
    exact hD (Diagram.IsMonic.eq_id (by_contra fun hm => Diagram.not_isMonic_comp hm y (h ▸ hy')))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The block form of the Gram matrix.** Let `f` be a combination of diagrams on `t + 2`
strands in which the identity diagram has coefficient `1` and which is annihilated by every
diagram that is not monic, stacked on top. Let `c` be the coefficient of the identity diagram in
the partial trace of `f`: bend the last strand of `f` and close it with the reflected bent
identity diagram. Then, in the basis of the monic diagrams from `t + 1` to `n + 1` points split
into those with a strand added on the right and the bent ones, a unitriangular change of basis
brings the Gram matrix to block diagonal form, with blocks the Gram matrix of the monic diagrams
from `t` to `n` points and `c` times that of the monic diagrams from `t + 2` to `n` points. -/
theorem gram_block (δ : K) (t n : ℕ) (f : Diagram (t + 2) (t + 2) →₀ K) (c : K)
    (hf : f (Diagram.id (t + 2)) = 1)
    (hkill : ∀ (l : ℕ) (D : Diagram (t + 2) l), ¬ D.IsMonic →
      compose δ f (Finsupp.single D 1) = 0)
    (hc : compose δ (bendLin f) (Finsupp.single (Diagram.id (t + 2)).bend.flip 1)
      (Diagram.id (t + 1)) = c) :
    ∃ M : Matrix (MonicDiagram t n) (MonicDiagram (t + 2) n) K,
      (fromBlocks 1 M 0 1)ᵀ *
          reindex (MonicDiagram.split t n).symm (MonicDiagram.split t n).symm
            (gram δ (t + 1) (n + 1)) *
          fromBlocks 1 M 0 1 =
        fromBlocks (gram δ t n) 0 0 (c • gram δ (t + 2) n) := by
  classical
  -- the corrected bent vectors
  let φ : MonicDiagram (t + 2) n → (Diagram (t + 1) (n + 1) →₀ K) :=
    fun y => bendLin (compose δ f (Finsupp.single y.1 1))
  have hkill' : ∀ (l : ℕ) (D : Diagram (t + 2) l) (r : K), ¬ D.IsMonic →
      compose δ f (Finsupp.single D r) = 0 := by
    intro l D r hD
    rw [← Finsupp.smul_single_one, map_smul, hkill l D hD, smul_zero]
  -- coefficients of the bent monic diagrams
  have φ1 : ∀ y y' : MonicDiagram (t + 2) n, φ y y'.bend.1 = if y' = y then 1 else 0 := by
    intro y y'
    have e : φ y y'.bend.1 = compose δ f (Finsupp.single y.1 1) y'.1 :=
      bendLin_apply_bend _ _
    rw [e, compose_single_apply_of_isMonic δ f y.1 y'.1 y'.2, hf]
    by_cases h : y' = y
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  -- orthogonality to the diagrams with a strand added
  have φ2 : ∀ (x : MonicDiagram t n) (y : MonicDiagram (t + 2) n),
      gramForm δ (Finsupp.single x.addStrand.1 1) (φ y) = 0 := by
    intro x y
    have e1 : flipLin (Finsupp.single x.addStrand.1 (1 : K)) =
        tensorLin (Finsupp.single x.1.flip 1) (Finsupp.single (Diagram.id 1) 1) := by
      rw [flipLin_single, tensorLin_single_single, mul_one]
      change Finsupp.single (x.1.tensor (Diagram.id 1)).flip 1 = _
      rw [Diagram.flip_tensor, Diagram.flip_id]
    rw [gramForm_apply, e1, compose_bendLin_tensorLin, compose_assoc, compose_single_single,
      hkill' t _ _ (Diagram.not_isMonic_of_lt _ (by omega)), map_zero]
    rfl
  -- pairing of a bent diagram with a corrected bent vector
  have φ3 : ∀ (w : Diagram (t + 2) n) (r : K) (y : MonicDiagram (t + 2) n),
      gramForm δ (Finsupp.single w.bend r) (φ y) = c * (r * Diagram.pair δ w y.1) := by
    intro w r y
    rw [gramForm_apply, ← bendLin_single, compose_bendLin_flipLin_bendLin, flipLin_single,
      compose_assoc, compose_single_single, compose_single_of_kill δ f (hkill (t + 2))]
    unfold Diagram.pair
    by_cases hE : y.1.comp w.flip = Diagram.id (t + 2)
    · rw [if_pos hE, if_pos hE, map_smul, map_smul, LinearMap.smul_apply, Finsupp.smul_apply, hc,
        smul_eq_mul]
      ring
    · rw [if_neg hE, if_neg hE, map_zero, map_zero, mul_zero, mul_zero]
      rfl
  have φ4 : ∀ (u : Diagram (t + 2) n →₀ K) (y : MonicDiagram (t + 2) n),
      gramForm δ (bendLin u) (φ y) = c * gramForm δ u (Finsupp.single y.1 1) := by
    intro u y
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
    | single w r => rw [bendLin_single, φ3, gramForm_single_single, mul_one]
  -- pairing of two corrected bent vectors
  have φ5 : ∀ y₁ y₂ : MonicDiagram (t + 2) n,
      gramForm δ (φ y₁) (φ y₂) = c * Diagram.pair δ y₁.1 y₂.1 := by
    intro y₁ y₂
    rw [φ4, gramForm_comm, gramForm_apply, flipLin_single, compose_assoc, compose_single_single,
      compose_single_of_kill δ f (hkill (t + 2)), Diagram.pair_comm]
    unfold Diagram.pair
    by_cases hE : y₁.1.comp y₂.1.flip = Diagram.id (t + 2)
    · rw [if_pos hE, if_pos hE, Finsupp.smul_apply, hf, smul_eq_mul]
      ring
    · rw [if_neg hE, if_neg hE]
      rfl
  -- the new basis vectors and their coordinates
  let v : MonicDiagram t n ⊕ MonicDiagram (t + 2) n → (Diagram (t + 1) (n + 1) →₀ K) :=
    Sum.elim (fun x => Finsupp.single x.addStrand.1 1) φ
  let M : Matrix (MonicDiagram t n) (MonicDiagram (t + 2) n) K :=
    Matrix.of fun x y => φ y x.addStrand.1
  refine ⟨M, ?_⟩
  have U1 : ∀ a b, (fromBlocks 1 M 0 1 : Matrix _ _ K) a b = v b (MonicDiagram.split t n a).1 := by
    rintro (x' | y') (x | y)
    · rw [fromBlocks_apply₁₁, MonicDiagram.split_inl, Matrix.one_apply]
      change _ = Finsupp.single x.addStrand.1 (1 : K) x'.addStrand.1
      rw [Finsupp.single_apply]
      by_cases h : x' = x
      · rw [if_pos h, if_pos (by rw [h])]
      · rw [if_neg h, if_neg fun h' => h (MonicDiagram.addStrand_injective (Subtype.ext h'.symm))]
    · rw [fromBlocks_apply₁₂, MonicDiagram.split_inl]
      rfl
    · rw [fromBlocks_apply₂₁, MonicDiagram.split_inr]
      change _ = Finsupp.single x.addStrand.1 (1 : K) y'.bend.1
      rw [Finsupp.single_apply, if_neg, Matrix.zero_apply]
      intro h'
      have h2 : MonicDiagram.split t n (Sum.inl x) = MonicDiagram.split t n (Sum.inr y') :=
        Subtype.ext h'
      exact Sum.inl_ne_inr ((MonicDiagram.split t n).injective h2)
    · rw [fromBlocks_apply₂₂, MonicDiagram.split_inr, Matrix.one_apply]
      exact (φ1 y y').symm
  have U2 : ∀ a b, ((fromBlocks 1 M 0 1)ᵀ *
      reindex (MonicDiagram.split t n).symm (MonicDiagram.split t n).symm
        (gram δ (t + 1) (n + 1)) * fromBlocks 1 M 0 1 :
      Matrix (MonicDiagram t n ⊕ MonicDiagram (t + 2) n)
        (MonicDiagram t n ⊕ MonicDiagram (t + 2) n) K) a b = gramForm δ (v a) (v b) := by
    intro a b
    rw [gramForm_eq_sum, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, U1, Finset.sum_mul]
    rw [Finset.sum_comm, ← Equiv.sum_comp (MonicDiagram.split t n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (MonicDiagram.split t n)]
  ext a b
  rw [U2]
  rcases a with x₁ | y₁ <;> rcases b with x₂ | y₂
  · rw [fromBlocks_apply₁₁, gram_apply]
    change gramForm δ (Finsupp.single x₁.addStrand.1 1) (Finsupp.single x₂.addStrand.1 1) = _
    rw [gramForm_single_single, one_mul, one_mul]
    exact Diagram.pair_tensor_id δ x₁.1 x₂.1
  · rw [fromBlocks_apply₁₂]
    exact φ2 x₁ y₂
  · rw [fromBlocks_apply₂₁, gramForm_comm]
    exact φ2 x₂ y₁
  · rw [fromBlocks_apply₂₂, Matrix.smul_apply, gram_apply, smul_eq_mul]
    exact φ5 y₁ y₂

end block

section zero

variable {K : Type*} [CommRing K] {s n : ℕ}

/-- The reflected bent identity diagram stacked on the bent identity diagram is the identity
diagram. -/
theorem Diagram.bend_id_comp_flip (s : ℕ) :
    (Diagram.id (s + 1)).bend.comp (Diagram.id (s + 1)).bend.flip = Diagram.id s :=
  Subtype.ext (congrArg Prod.fst (stack_bendPartner_idPartner_flipPartner (s := s)))

/-- The reflected bent identity diagram stacked on the bent identity diagram closes one loop. -/
theorem Diagram.bend_id_loops_flip (s : ℕ) :
    (Diagram.id (s + 1)).bend.loops (Diagram.id (s + 1)).bend.flip = 1 :=
  congrArg Prod.snd (stack_bendPartner_idPartner_flipPartner (s := s))

/-- The only diagram from one point to one point is the identity diagram. -/
theorem Diagram.eq_id_one (E : Diagram 1 1) : E = Diagram.id 1 := by
  refine Diagram.IsMonic.eq_id fun i => ?_
  rcases h : E.1 (Sum.inl i) with a | j
  · exact (E.2.2.1 (Sum.inl i) (by rw [h, Subsingleton.elim a i])).elim
  · exact ⟨j, rfl⟩

/-- Bending two diagrams with one bottom point multiplies their Gram pairing by the loop
value. -/
theorem Diagram.pair_bend_one (δ : K) (y x : Diagram 1 n) :
    Diagram.pair δ y.bend x.bend = δ * Diagram.pair δ y x := by
  have h1 : Diagram.pair δ y.bend x.bend =
      gramForm δ (Finsupp.single y.bend 1) (Finsupp.single x.bend 1) := by
    rw [gramForm_single_single, one_mul, one_mul]
  rw [h1, gramForm_apply, ← bendLin_single, ← bendLin_single, compose_bendLin_flipLin_bendLin,
    flipLin_single, compose_single_single, bendLin_single, compose_single_single,
    Diagram.eq_id_one (x.comp y.flip), Diagram.bend_id_comp_flip, Diagram.bend_id_loops_flip,
    Finsupp.single_eq_same]
  unfold Diagram.pair
  rw [if_pos (Diagram.eq_id_one _)]
  ring

/-- The Gram matrix of the monic diagrams without bottom points is the loop value times the
Gram matrix of the monic diagrams with one bottom point, bent. -/
theorem gram_reindex_splitZero (δ : K) (n : ℕ) :
    reindex (MonicDiagram.splitZero n).symm (MonicDiagram.splitZero n).symm
      (gram δ 0 (n + 1)) = δ • gram δ 1 n := by
  ext y x
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, gram_apply, gram_apply,
    Equiv.symm_symm, MonicDiagram.splitZero_apply, MonicDiagram.splitZero_apply, smul_eq_mul]
  exact Diagram.pair_bend_one δ y.1 x.1

/-- The Gram matrix of the one monic diagram between equal numbers of points has
determinant `1`. -/
theorem det_gram_self (δ : K) (n : ℕ) : (gram δ n n).det = 1 := by
  let _ : Unique (MonicDiagram n n) := ⟨⟨MonicDiagram.one n⟩, MonicDiagram.eq_one⟩
  rw [Matrix.det_unique, gram_apply]
  change Diagram.pair δ (Diagram.id n) (Diagram.id n) = 1
  unfold Diagram.pair
  rw [Diagram.flip_id, Diagram.comp_id, Diagram.loops_id_left, if_pos rfl, pow_zero]

end zero

end TemperleyLiebB
