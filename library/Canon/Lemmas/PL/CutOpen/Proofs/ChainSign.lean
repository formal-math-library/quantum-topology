/-
Orientations of the complex of chains of a graded set.
-/
import Canon.Lemmas.PL.CoherentSign
import Canon.Lemmas.PL.CutOpen.Proofs.ChainComplex

/-!
# Orientations of complexes of chains

In an ordered set with ranks from `0` to `n` the longest chains list their elements by rank.  Signs
of these chains that change with each single element are coherent signs of the complex of chains.

## Main results

* `PL.exists_isCoherentSign_chainComplex`
-/

open Finset SpineModels

namespace PL

/-- Signs of the longest chains that change with each element are coherent signs. -/
theorem exists_isCoherentSign_chainComplex {O : Type*} [PartialOrder O] [Fintype O] [DecidableEq O]
    {n : ℕ} (r : O → Fin (n + 1)) (hr : StrictMono r) (ε : Finset O → ℤˣ)
    (hε : ∀ (c : Finset O) (a b : O), c.card = n → a ∉ c → b ∉ c → a ≠ b →
      (∀ x ∈ insert a c, ∀ y ∈ insert a c, x ≤ y ∨ y ≤ x) →
      (∀ x ∈ insert b c, ∀ y ∈ insert b c, x ≤ y ∨ y ≤ x) → ε (insert a c) = -ε (insert b c)) :
    ∃ o : (Fin (n + 1) → O → ℝ) → ℤˣ, IsCoherentSign (chainComplex O) o := by
  classical
  rcases isEmpty_or_nonempty O with hO | hO
  · have hno (v : Fin (n + 1) → O → ℝ) : ¬(chainComplex O).IsOrderedFace v := fun h => by
      obtain ⟨b, hb, -⟩ := mem_faces_realise_iff.1 h.2
      obtain ⟨⟨a, -⟩, -⟩ := mem_faces_orderComplex_iff.1 hb
      exact isEmptyElim a
    exact ⟨fun _ => 1, fun v hv => absurd hv (hno v), fun a _ g _ _ h => absurd h (hno _)⟩
  let k : (O → ℝ) → O := Function.invFun corner
  have hk (a : O) : k (corner a) = a := Function.leftInverse_invFun corner_injective a
  let o (v : Fin (n + 1) → O → ℝ) : ℤˣ :=
    if h : Function.Bijective fun i => r (k (v i)) then
      Equiv.Perm.sign (Equiv.ofBijective _ h) * ε (univ.image fun i => k (v i)) else 1
  have ho {v : Fin (n + 1) → O → ℝ} (h : Function.Bijective fun i => r (k (v i))) :
      o v = Equiv.Perm.sign (Equiv.ofBijective _ h) * ε (univ.image fun i => k (v i)) := dif_pos h
  -- the listings of the longest chains
  have hv {v : Fin (n + 1) → O → ℝ} (hv : (chainComplex O).IsOrderedFace v) :
      (∀ i, v i = corner (k (v i))) ∧ (Function.Injective fun i => k (v i)) ∧
        (∀ i j, k (v i) ≤ k (v j) ∨ k (v j) ≤ k (v i)) ∧
          Function.Bijective fun i => r (k (v i)) := by
    obtain ⟨hinj, b, hb, hbv⟩ := hv.imp_right mem_faces_realise_iff.1
    have h1 (i : Fin (n + 1)) : k (v i) ∈ b ∧ v i = corner (k (v i)) := by
      obtain ⟨a, ha, h⟩ := mem_image.1 (hbv ▸ mem_image_of_mem v (mem_univ i))
      rw [← h, hk]
      exact ⟨ha, rfl⟩
    have h2 (i j : Fin (n + 1)) := (mem_faces_orderComplex_iff.1 hb).2 _ (h1 i).1 _ (h1 j).1
    have h3 : Function.Injective fun i => k (v i) := fun i j h => hinj <| by
      rw [(h1 i).2, (h1 j).2]
      exact congrArg corner h
    refine ⟨fun i => (h1 i).2, h3, h2, Finite.injective_iff_bijective.1 fun i j h => h3 ?_⟩
    rcases h2 i j with h' | h'
    · exact h'.eq_of_not_lt fun h'' => (hr h'').ne h
    · exact (h'.eq_of_not_lt fun h'' => (hr h'').ne h.symm).symm
  refine ⟨o, fun v hvo π => ?_, fun a a' g haa hg ha ha' => ?_⟩
  · have h := (hv hvo).2.2.2
    have h' : Function.Bijective fun i => r (k ((v ∘ π) i)) := h.comp π.bijective
    rw [ho h, ho h', show Equiv.ofBijective _ h' = Equiv.ofBijective _ h * π from
      Equiv.ext fun i => rfl, Equiv.Perm.sign_mul, show (univ.image fun i => k ((v ∘ π) i)) =
        univ.image fun i => k (v i) from ?_]
    · ac_rfl
    · ext x
      simp only [mem_image, mem_univ, true_and, Function.comp_apply]
      exact (π.surjective.exists (p := fun i => k (v i) = x)).symm
  · obtain ⟨hc, hinj, hch, hb⟩ := hv ha
    obtain ⟨hc', hinj', hch', hb'⟩ := hv ha'
    have hraa : r (k a) = r (k a') := by
      obtain ⟨i, hi⟩ := hb'.2 (r (k a))
      induction i using Fin.cases with
      | zero => exact hi.symm
      | succ j =>
        exact absurd (hb.1 (a₁ := j.succ) (a₂ := 0) (by simpa using hi)) (Fin.succ_ne_zero j)
    have hfun : (fun i => r (k ((Fin.cons a g : Fin (n + 1) → O → ℝ) i))) =
        fun i => r (k ((Fin.cons a' g : Fin (n + 1) → O → ℝ) i)) := by
      funext i
      induction i using Fin.cases with
      | zero => exact hraa
      | succ j => rfl
    have himg (x : O → ℝ) : (univ.image fun i => k ((Fin.cons x g : Fin (n + 1) → O → ℝ) i)) =
        insert (k x) (univ.image fun i => k (g i)) := by
      ext y
      simp [Fin.exists_fin_succ, eq_comm]
    have hsign : Equiv.ofBijective _ hb = Equiv.ofBijective _ hb' :=
      Equiv.ext fun i => congrFun hfun i
    have hnot {x : O → ℝ}
        (h : Function.Injective fun i => k ((Fin.cons x g : Fin (n + 1) → O → ℝ) i)) :
        k x ∉ univ.image fun i => k (g i) := fun hx => by
      obtain ⟨j, -, hj⟩ := mem_image.1 hx
      exact Fin.succ_ne_zero j (h (a₁ := j.succ) (a₂ := 0) (by simpa using hj))
    have hchain {x : O → ℝ} (h : ∀ i j, k ((Fin.cons x g : Fin (n + 1) → O → ℝ) i) ≤
        k ((Fin.cons x g : Fin (n + 1) → O → ℝ) j) ∨ k ((Fin.cons x g : Fin (n + 1) → O → ℝ) j) ≤
          k ((Fin.cons x g : Fin (n + 1) → O → ℝ) i)) :
        ∀ y ∈ insert (k x) (univ.image fun i => k (g i)),
          ∀ z ∈ insert (k x) (univ.image fun i => k (g i)), y ≤ z ∨ z ≤ y := by
      rw [← himg]
      intro y hy z hz
      obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      obtain ⟨j, -, rfl⟩ := mem_image.1 hz
      exact h i j
    rw [ho hb, ho hb', himg, himg, hsign, hε _ _ _ ?_ (hnot hinj) (hnot hinj') (fun e => haa ?_)
      (hchain hch) (hchain hch'), mul_neg]
    · rw [card_image_of_injective _ fun i j h => ?_, card_univ, Fintype.card_fin]
      exact Fin.succ_injective n (hinj (a₁ := i.succ) (a₂ := j.succ) (by simpa using h))
    · have h1 := hc 0
      have h2 := hc' 0
      rw [Fin.cons_zero] at h1 h2
      rw [h1, h2, e]

end PL
