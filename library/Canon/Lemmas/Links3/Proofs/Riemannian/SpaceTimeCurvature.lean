import Canon.Lemmas.Links3.Proofs.Riemannian.ComponentCalculus
import Canon.Lemmas.Links3.Proofs.Riemannian.CurvatureReaction
import Canon.Published3.Riemannian.RoughLaplacian

/-!
# The evolution of the curvature of a space-time connection in components

The proof of the Harnack inequality for the Ricci flow writes the terms in the evolution equation of
the curvature with a degenerate inverse metric. They are the official terms.

## Main results

* `Published3.Links.SpaceTimeCurvature.ricContr_eq`: the Ricci contraction.
* `Published3.Links.SpaceTimeCurvature.reactionSharp_eq`, `reaction_eq`: the reaction terms of a
  tensor with the symmetries of the curvature.
* `Published3.Links.SpaceTimeCurvature.lapT_eq`: the rough Laplacian of the curvature.
-/

open TensorCalc Finset

namespace Published3.Links.SpaceTimeCurvature

/-- A four-tensor of the proofs as an official one. -/
def ofComponents {κ A : Type*} (T : κ → κ → κ → κ → A) (I : Fin 4 → κ) : A :=
  T (I 0) (I 1) (I 2) (I 3)

section Reaction

variable {κ A : Type*} [Fintype κ] [CommRing A] {H : κ → κ → A} {T : κ → κ → κ → κ → A}

/-- **The Ricci contraction** of a four-tensor is the official one. -/
theorem ricContr_eq (H : κ → κ → A) (T : κ → κ → κ → κ → A) (j k : κ) :
    ricContr H T j k = Riemannian.ricciContraction (.of H) (ofComponents T) j k :=
  rfl

variable (h1 : ∀ i j k l, T i j k l = -T j i k l) (h2 : ∀ i j k l, T i j k l = -T i j l k)

include h1 in
/-- **The square part** of the reaction term is the official square. -/
theorem reactionSq_eq (b c p q : κ) :
    reactionSq H T T b c p q =
      Riemannian.curvatureSquare (.of H) (ofComponents T) ![b, c, p, q] :=
  CurvatureReaction.reactionSq_self (.of H) (fun i j => h1 j i) b c p q

include h2 in
/-- A crossed product does not change if both pairs of indices are exchanged. -/
theorem reactionCross_comm (hH : ∀ a b, H a b = H b a) (b c p q : κ) :
    reactionCross H T T c b q p = reactionCross H T T b c p q := by
  rw [reactionCross, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  rw [hH a' a, sum_comm]
  refine congrArg _ (sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_)
  rw [hH m n, h2 a' c, h2 a b]
  ring

include h1 h2 in
/-- **The sharp part** of the reaction term is the official Lie algebra square. -/
theorem reactionSharp_eq (hH : ∀ a b, H a b = H b a) (b c p q : κ) :
    reactionSharp H T T b c p q =
      Riemannian.curvatureSharp (.of H) (ofComponents T) ![b, c, p, q] := by
  have e1 : (fun i j k l => ofComponents T ![j, i, k, l]) = fun i j k l => -T i j k l := by
    funext i j k l
    exact h1 j i k l
  have e2 : (fun i j k l => ofComponents T ![j, i, l, k]) = T := by
    funext i j k l
    exact (h1 j i l k).trans (neg_eq_iff_eq_neg.2 (h2 i j l k))
  have e (b c p q : κ) : reactionCross (Matrix.of H) (fun i j k l => -T i j k l) T b c p q =
      -reactionCross H T T b c p q := by
    simp [reactionCross]
  rw [CurvatureReaction.curvatureSharp_eq_reactionCross, e1, e2, e, e, reactionSharp,
    reactionCross_comm h2 hH b c p q, reactionCross_comm h2 hH b c q p]
  simp only [Matrix.cons_val]
  ring

include h1 h2 in
/-- **The reaction term** of a tensor with the symmetries of the curvature is the official one. -/
theorem reaction_eq (hH : ∀ a b, H a b = H b a) (b c p q : κ) :
    reaction H T T b c p q =
      Riemannian.curvatureReaction (.of H) (ofComponents T) ![b, c, p, q] := by
  rw [reaction, reactionSq_eq h1, reactionSharp_eq h1 h2 hH, Riemannian.curvatureReaction]

end Reaction

section Laplacian

open ComponentCalculus Riemannian.Coord

variable {n m : ℕ} {U : Set (Space n)} (hU : IsOpen U) {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq κ] {d : ι → Derivation ℝ (smoothAlgebra U) (smoothAlgebra U)}
  {Γ : ι → ι → ι → smoothAlgebra U} {Γ' : Space n → Space n → Space n → Space n} {c : ι ≃ Fin n}

/-- The covariant derivative of a tensor with any names for the coordinates and for its indices. -/
theorem cov_eq (hd : ∀ i, d i = partials hU (c i))
    (hΓ : ∀ (q : U) i j l, evalAt q (Γ i j l) = Γ' q (vec (c i)) (vec (c j)) (c l)) (e : κ ≃ Fin m)
    {T : (κ → ι) → smoothAlgebra U} {S : Riemannian.CovariantTensor n m}
    (hS : ∀ (q : U) I, evalAt q (T I) = S (c ∘ I ∘ e.symm) q) (p : U) (i : ι) (I : κ → ι) :
    evalAt p (cov d Γ T (cons i I)) =
      Riemannian.connectionDerivative Γ' S (Fin.cons (c i) (c ∘ I ∘ e.symm)) p := by
  rw [cov_cons, map_sub, hd, evalAt_partials hU fun q => hS q I, Riemannian.connectionDerivative]
  refine congrArg₂ (· - ·) rfl ?_
  rw [map_sum, ← e.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  rw [map_sum, ← c.sum_comp]
  refine sum_congr rfl fun l _ => ?_
  have h : c ∘ Function.update I s l ∘ e.symm = Function.update (c ∘ I ∘ e.symm) (e s) (c l) := by
    rw [← Function.comp_assoc, Function.comp_update, Function.update_comp_equiv, e.symm_symm]
    rfl
  rw [map_mul, hS, hΓ, h, Fin.tail_cons]
  simp

/-- **The rough Laplacian of the curvature** of a space-time connection is the official one, in
coordinates whose partial derivatives are the derivations. -/
theorem lapT_eq [DecidableEq ι] (P : SpaceTime ι (smoothAlgebra U))
    (hd : ∀ i, P.d i = partials hU (c i))
    (hΓ : ∀ (q : U) i j l, evalAt q (P.Γ i j l) = Γ' q (vec (c i)) (vec (c j)) (c l))
    {H : Space n → Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ (q : U) a b, evalAt q (P.H a b) = H q (c a) (c b)) {S : Riemannian.CovariantTensor n 4}
    (hS : ∀ (q : U) i j k l, evalAt q (P.T i j k l) = S ![c i, c j, c k, c l] q) (p : U)
    (i j k l : ι) :
    evalAt p (P.lapT i j k l) = Riemannian.roughLaplacian Γ' H S ![c i, c j, c k, c l] p := by
  let e : Fin 2 ⊕ Bool ≃ Fin 4 := ⟨Sum.elim ![0, 1] fun b => cond b 3 2,
    ![.inl 0, .inl 1, .inr false, .inr true], by decide, by decide⟩
  let e' : Option (Fin 2 ⊕ Bool) ≃ Fin 5 := e.optionCongr.trans (finSuccEquiv 4).symm
  have he (I : Fin 2 ⊕ Bool → ι) : c ∘ I ∘ e.symm =
      ![c (I (.inl 0)), c (I (.inl 1)), c (I (.inr false)), c (I (.inr true))] :=
    funext fun x => by fin_cases x <;> rfl
  have he' (a : ι) (I : Fin 2 ⊕ Bool → ι) :
      c ∘ cons a I ∘ e'.symm = Fin.cons (c a) (c ∘ I ∘ e.symm) :=
    funext fun x => by cases x using Fin.cases <;> rfl
  have h1 := cov_eq hU hd hΓ e (T := quadTensor P.T) (S := S) fun q I => by
    rw [he]
    exact hS q _ _ _ _
  have h2 := cov_eq hU hd hΓ e' (T := cov P.d P.Γ (quadTensor P.T))
    (S := Riemannian.connectionDerivative Γ' S) fun q J => by rw [← cons_eta J, he', h1]
  simp only [SpaceTime.lapT, SpaceTime.nabla2T, Riemannian.roughLaplacian, map_sum, map_mul, hH, h2,
    he', he]
  simp [← c.sum_comp, quad]

end Laplacian

end Published3.Links.SpaceTimeCurvature
