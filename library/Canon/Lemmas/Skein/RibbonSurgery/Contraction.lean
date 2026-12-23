/-
The contraction of two by two matrices along the mating of the ends of pieces.
-/
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystemJoin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Contraction along the mating of the ends of pieces

Let finitely many pieces have some of their ends mated in pairs, and give a `2 × 2` matrix to each
piece, its rows indexed at the first end and its columns at the second.  The *contraction* puts an
index on every end, one index for two mated ends and the index `0` for an end without mate, and
sums the products of the entries of the pieces.  Reversing a piece transposes its matrix and
joining two pieces multiplies their matrices, so the contraction is the product of the traces of
the chains that close up and of the entries `0 0` of the others.  As the contraction is linear in
the tensor of a few pieces, a linear relation between such tensors gives one between contractions,
whatever the way in which the other pieces return.

## Main definitions

* `Skein.RibbonSurgery.contraction mate K`.

## Main statements

* `Skein.RibbonSurgery.contraction_flip`, `contraction_join`: reversing and joining pieces.
* `Skein.RibbonSurgery.contraction_eq_prod`: pieces mated to themselves.
* `Skein.RibbonSurgery.contraction_eq_sum`: some pieces inserted between ports.
-/

open Function
open scoped Matrix

noncomputable section

namespace Skein

namespace RibbonSurgery

variable {R : Type*} [CommRing R] {P : Type*} [Fintype P]

open Classical in
/-- The contraction of the matrices `K p` along the mating `mate` of the ends of the pieces: the
sum, over the indices at the ends that agree at mated ends and are `0` at the ends without mate,
of the products of the entries of the pieces. -/
def contraction (mate : P × Bool → Option (P × Bool)) (K : P → Matrix (Fin 2) (Fin 2) R) : R :=
  ∑ σ : P × Bool → Fin 2, if ∀ e, σ e = (mate e).elim 0 σ then
    ∏ p, K p (σ (p, false)) (σ (p, true)) else 0

variable {mate : P × Bool → Option (P × Bool)} {K : P → Matrix (Fin 2) (Fin 2) R}

/-- **Reversing pieces.**  Transposing the matrices of the reversed pieces keeps the
contraction. -/
theorem contraction_flip (f : P → Bool) :
    contraction (flipMate f mate) (fun p => if f p then (K p)ᵀ else K p) = contraction mate K := by
  classical
  let T : P × Bool ≃ P × Bool := (show Involutive (flipEnd f) from flipEnd_flipEnd f).toPerm
  refine Fintype.sum_equiv (T.arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
  have hT : (T.arrowCongr (Equiv.refl (Fin 2))) σ = fun e => σ (flipEnd f e) := by
    funext e
    simp [Equiv.arrowCongr, T, Involutive.toPerm]
  rw [hT]
  refine if_congr ⟨fun h e => ?_, fun h e => ?_⟩ (Finset.prod_congr rfl fun p _ => ?_) rfl
  · have h' := h (flipEnd f e)
    rw [flipMate, flipEnd_flipEnd] at h'
    cases hm : mate e <;> simp [hm] at h' ⊢ <;> exact h'
  · have h' := h (flipEnd f e)
    simp only [flipEnd_flipEnd] at h'
    rw [flipMate]
    cases hm : mate (flipEnd f e) <;> simp [hm] at h' ⊢ <;> exact h'
  · cases hp : f p <;> simp [flipEnd, hp]

omit [Fintype P] in
/-- The mating after joining reads the old mating at the old ends. -/
theorem mate_joinEndOld {p q : P} (hpq : p ≠ q) (hm : mate (p, true) = some (q, false))
    (hsymm : ∀ e e', mate e = some e' → mate e' = some e) (e : {r : P // r ≠ q} × Bool) :
    (joinMate mate hpq e).map (joinEndOld p q) = mate (joinEndOld p q e) := by
  rw [joinMate]
  rcases hme : mate (joinEndOld p q e) with _ | e'
  · rfl
  · rw [Option.map_some, Option.map_some, joinEndOld_joinEndNew hpq]
    · rintro rfl
      have h1 := hsymm _ _ hme
      rw [hm] at h1
      exact (joinEndOld_ne hpq e).2 (Option.some.inj h1).symm
    · rintro rfl
      have h1 := hsymm _ _ hme
      rw [hsymm _ _ hm] at h1
      exact (joinEndOld_ne hpq e).1 (Option.some.inj h1).symm

/-- **Joining pieces.**  When the second end of the piece `p` is mated to the first end of the
piece `q`, the joined piece gets the product of their matrices and the contraction is the
same. -/
theorem contraction_join {p q : P} [Fintype {r : P // r ≠ q}] (hpq : p ≠ q)
    (hm : mate (p, true) = some (q, false))
    (hsymm : ∀ e e', mate e = some e' → mate e' = some e) :
    contraction (joinMate mate hpq)
        (fun r : {r : P // r ≠ q} => open Classical in if r.1 = p then K p * K q else K r.1) =
      contraction mate K := by
  classical
  have hqm : mate (q, false) = some (p, true) := hsymm _ _ hm
  let ext : ({r : P // r ≠ q} × Bool → Fin 2) × Fin 2 → P × Bool → Fin 2 := fun x e =>
    if e = (p, true) ∨ e = (q, false) then x.2 else x.1 (joinEndNew hpq e)
  have hp : ∀ x, ext x (p, true) = x.2 := fun x => if_pos (Or.inl rfl)
  have hq : ∀ x, ext x (q, false) = x.2 := fun x => if_pos (Or.inr rfl)
  have hold : ∀ x e, ext x (joinEndOld p q e) = x.1 e := fun x e => by
    obtain ⟨h1, h2⟩ := joinEndOld_ne hpq e
    simp only [ext, h1, h2, or_self, if_false, joinEndNew_joinEndOld]
  have hcases : ∀ e : P × Bool, e = (p, true) ∨ e = (q, false) ∨ ∃ e', joinEndOld p q e' = e :=
    fun e => or_iff_not_imp_left.2 fun h1 => or_iff_not_imp_left.2 fun h2 =>
      ⟨_, joinEndOld_joinEndNew hpq h1 h2⟩
  -- a state of the old pieces is a state of the new ones and the index at the junction
  have hstate : ∀ x, (∀ e, ext x e = (mate e).elim 0 (ext x)) ↔
      ∀ e, x.1 e = (joinMate mate hpq e).elim 0 x.1 := fun x => by
    refine ⟨fun h e => ?_, fun h e => ?_⟩
    · rw [← hold x e, h, ← mate_joinEndOld hpq hm hsymm e]
      cases joinMate mate hpq e <;> simp [hold]
    · rcases hcases e with rfl | rfl | ⟨e', rfl⟩
      · simp [hm, hp, hq]
      · simp [hqm, hp, hq]
      · rw [hold, h e', ← mate_joinEndOld hpq hm hsymm e']
        cases joinMate mate hpq e' <;> simp [hold]
  symm
  refine (Finset.sum_bij_ne_zero
    (s := Finset.univ) (t := Finset.univ)
    (f := fun σ : P × Bool → Fin 2 => if ∀ e, σ e = (mate e).elim 0 σ then
      ∏ r, K r (σ (r, false)) (σ (r, true)) else 0)
    (g := fun x : ({r : P // r ≠ q} × Bool → Fin 2) × Fin 2 =>
      if ∀ e, x.1 e = (joinMate mate hpq e).elim 0 x.1 then
        ∏ r, K r (ext x (r, false)) (ext x (r, true)) else 0)
    (fun σ _ _ => (fun e => σ (joinEndOld p q e), σ (p, true))) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_).trans ?_
  · intro σ _ hσ τ _ hτ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hs := (ite_ne_right_iff.1 hσ).1 (q, false)
    have ht := (ite_ne_right_iff.1 hτ).1 (q, false)
    simp only [hqm, Option.elim_some] at hs ht
    funext e
    rcases hcases e with rfl | rfl | ⟨e', rfl⟩
    · exact h2
    · rw [hs, ht]
      exact h2
    · exact congrFun h1 e'
  · intro x _ hx
    have he : (fun e => ext x (joinEndOld p q e), ext x (p, true)) = x :=
      Prod.ext (funext fun e => hold x e) (hp x)
    have hne : (if ∀ e, ext x e = (mate e).elim 0 (ext x) then
        ∏ r, K r (ext x (r, false)) (ext x (r, true)) else 0) ≠ 0 := by
      simpa only [hstate] using hx
    exact ⟨ext x, Finset.mem_univ _, hne, he⟩
  · intro σ _ hσ
    have hs := (ite_ne_right_iff.1 hσ).1 (q, false)
    simp only [hqm, Option.elim_some] at hs
    have he : ext (fun e => σ (joinEndOld p q e), σ (p, true)) = σ := by
      funext e
      rcases hcases e with rfl | rfl | ⟨e', rfl⟩
      · exact hp _
      · rw [hq, hs]
      · exact hold _ e'
    have h2 := hstate (fun e => σ (joinEndOld p q e), σ (p, true))
    rw [he] at h2
    simp only [he]
    exact if_congr h2 rfl rfl
  -- the sum over the index at the junction is the product of the two matrices
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun σ _ => ?_
  split_ifs with h
  · let rest : R := ∏ r ∈ Finset.univ.erase (⟨p, hpq⟩ : {r : P // r ≠ q}),
      K r.1 (σ (r, false)) (σ (r, true))
    have hsplit : ∀ j, ∏ r, K r (ext (σ, j) (r, false)) (ext (σ, j) (r, true)) =
        K p (σ (⟨p, hpq⟩, false)) j * K q j (σ (⟨p, hpq⟩, true)) * rest := fun j => by
      have h1 : joinEndOld p q (⟨p, hpq⟩, false) = (p, false) := by simp [joinEndOld]
      have h2 : joinEndOld p q (⟨p, hpq⟩, true) = (q, true) := by simp [joinEndOld]
      have e1 : K p (σ (⟨p, hpq⟩, false)) j =
          K p (ext (σ, j) (p, false)) (ext (σ, j) (p, true)) := by
        rw [hp, ← h1, hold]
      have e2 : K q j (σ (⟨p, hpq⟩, true)) =
          K q (ext (σ, j) (q, false)) (ext (σ, j) (q, true)) := by
        rw [hq, ← h2, hold]
      rw [e1, e2, mul_comm (K p _ _), mul_assoc,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      congr 1
      rw [Finset.prod_subtype (p := fun r => r ≠ q) (Finset.univ.erase q) (by simp)
          fun r => K r (ext (σ, j) (r, false)) (ext (σ, j) (r, true)),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨p, hpq⟩ : {r : P // r ≠ q}))]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr' : r.1 ≠ p := fun e => Finset.ne_of_mem_erase hr (Subtype.ext e)
      have e3 : ∀ δ, joinEndOld p q (r, δ) = (r.1, δ) := fun δ => by simp [joinEndOld, hr']
      rw [← e3 false, ← e3 true, hold, hold]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, ← Finset.sum_mul, ← Matrix.mul_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨p, hpq⟩ : {r : P // r ≠ q}))]
    dsimp only
    rw [if_pos rfl]
    refine congrArg _ (Finset.prod_congr rfl fun r hr => ?_)
    rw [if_neg fun e => Finset.ne_of_mem_erase hr (Subtype.ext e)]
  · simp

open Classical in
/-- **Pieces mated to themselves.**  If every piece has its ends mated to each other or has no
mate, the contraction is the product of the traces of the former and of the entries `0 0` of the
latter. -/
theorem contraction_eq_prod
    (h : ∀ p, (∀ β, mate (p, β) = none) ∨ ∀ β, mate (p, β) = some (p, !β)) :
    contraction mate K =
      ∏ p, if mate (p, false) = none then K p 0 0 else (K p).trace := by
  let w : P → Fin 2 → R := fun p i =>
    if mate (p, false) = none ∧ i ≠ 0 then 0 else K p i i
  have hw : ∀ p, ∑ i, w p i = if mate (p, false) = none then K p 0 0 else (K p).trace := fun p => by
    by_cases hp : mate (p, false) = none <;> simp [w, hp, Fin.sum_univ_two, Matrix.trace_fin_two]
  rw [← Finset.prod_congr rfl fun p _ => hw p, Fintype.prod_sum]
  refine Finset.sum_bij_ne_zero (fun σ _ _ p => σ (p, false)) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro σ _ hσ τ _ hτ he
    have hs := (ite_ne_right_iff.1 hσ).1
    have ht := (ite_ne_right_iff.1 hτ).1
    funext e
    obtain ⟨p, β⟩ := e
    rcases h p with hp | hp
    · rw [hs, ht, hp]
      rfl
    · cases β
      · exact congrFun he p
      · rw [hs, ht, hp]
        exact congrFun he p
  · intro g _ hg
    have hg0 : ∀ p, mate (p, false) = none → g p = 0 := fun p hp => by
      by_contra hne
      exact hg (Finset.prod_eq_zero (Finset.mem_univ p) (if_pos ⟨hp, hne⟩))
    have hval : ∀ p, w p (g p) = K p (g p) (g p) := fun p =>
      if_neg fun hc => hc.2 (hg0 p hc.1)
    refine ⟨fun e => g e.1, Finset.mem_univ _, ?_, rfl⟩
    rw [if_pos]
    · rwa [← Finset.prod_congr rfl fun p _ => hval p]
    · rintro ⟨p, β⟩
      rcases h p with hp | hp <;> simp [hp]
      exact hg0 p (hp false)
  · intro σ _ hσ
    have hs := (ite_ne_right_iff.1 hσ).1
    rw [if_pos hs]
    refine Finset.prod_congr rfl fun p _ => ?_
    rcases h p with hp | hp
    · have h0 : ∀ β, σ (p, β) = 0 := fun β => by rw [hs, hp]; rfl
      simp [w, h0]
    · have h1 : σ (p, true) = σ (p, false) := by rw [hs, hp]; rfl
      simp [w, hp false, h1]

open Classical in
/-- **Pieces inserted between ports.**  Let the pieces `Q` be mated to the pieces `P` only, their
ends through the bijection `b` to the ports `port d`.  The contraction is a sum over the indices
at the ends of `P` in which the pieces `Q` enter by their tensor, read at the ports. -/
theorem contraction_eq_sum {Q D : Type*} [Fintype Q] (port : D → P × Bool) (b : Q × Bool ≃ D)
    (mate₀ : P × Bool → Option (P × Bool))
    {mate' : (P ⊕ Q) × Bool → Option ((P ⊕ Q) × Bool)}
    (hQ : ∀ e, mate' (Sum.inr e.1, e.2) = some (Sum.inl (port (b e)).1, (port (b e)).2))
    (hport : ∀ e, mate' (Sum.inl (port (b e)).1, (port (b e)).2) = some (Sum.inr e.1, e.2))
    (hrest : ∀ e, e ∉ Set.range port →
      mate' (Sum.inl e.1, e.2) = (mate₀ e).map fun e' => (Sum.inl e'.1, e'.2))
    (K : P ⊕ Q → Matrix (Fin 2) (Fin 2) R) :
    contraction mate' K = ∑ σ : P × Bool → Fin 2,
      if ∀ e, e ∉ Set.range port → σ e = (mate₀ e).elim 0 σ then
        (∏ p, K (Sum.inl p) (σ (p, false)) (σ (p, true))) *
          ∏ r, K (Sum.inr r) (σ (port (b (r, false)))) (σ (port (b (r, true))))
      else 0 := by
  let glue : (P × Bool → Fin 2) → (P ⊕ Q) × Bool → Fin 2 := fun σ e =>
    e.1.elim (fun p => σ (p, e.2)) fun r => σ (port (b (r, e.2)))
  refine Finset.sum_bij_ne_zero (fun σ _ _ e => σ (Sum.inl e.1, e.2))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro σ _ hσ τ _ hτ he
    funext e
    obtain ⟨p | r, β⟩ := e
    · exact congrFun he (p, β)
    · rw [(ite_ne_right_iff.1 hσ).1, (ite_ne_right_iff.1 hτ).1, hQ (r, β)]
      exact congrFun he (port (b (r, β)))
  · intro σ _ hσ
    refine ⟨glue σ, @Finset.mem_univ _ (_) _, ?_, rfl⟩
    obtain ⟨hs, hne⟩ := ite_ne_right_iff.1 hσ
    rw [if_pos]
    · simpa [Fintype.prod_sum_type, glue] using hne
    · rintro ⟨p | r, β⟩
      · by_cases hp : (p, β) ∈ Set.range port
        · obtain ⟨d, hd⟩ := hp
          have h1 := hport (b.symm d)
          rw [b.apply_symm_apply, hd] at h1
          rw [h1]
          simp [glue, hd]
        · rw [hrest _ hp]
          have h2 := hs _ hp
          cases hm : mate₀ (p, β) <;> simpa [hm, glue] using h2
      · rw [hQ (r, β)]
        simp [glue]
  · intro σ _ hσ
    have hs := (ite_ne_right_iff.1 hσ).1
    rw [if_pos hs, if_pos]
    · rw [Fintype.prod_sum_type]
      refine congrArg _ (Finset.prod_congr rfl fun r _ => ?_)
      rw [hs (Sum.inr r, false), hs (Sum.inr r, true), hQ (r, false), hQ (r, true)]
      rfl
    · intro e he
      have h2 := hs (Sum.inl e.1, e.2)
      rw [hrest e he] at h2
      cases hm : mate₀ e <;> simpa [hm] using h2

end RibbonSurgery

end Skein

end
