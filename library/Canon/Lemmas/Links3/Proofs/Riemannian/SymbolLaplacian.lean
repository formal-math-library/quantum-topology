import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.Surgery.Harnack.Comparison
import Canon.Published3.Riemannian.RoughLaplacian

/-!
# The rough Laplacian of a connection given by symbols

The proofs about Ricci flow compute with the components of tensors in an algebra `A` with
derivations `d i`, with symbols `Γ` and with a matrix `H`, the inverse metric, which is degenerate
on space-time.  When the elements of `A` are functions on a part of `ℝᴺ` and the derivations are the
partial derivatives, the contraction of the second covariant derivative with `H` is the official
rough Laplacian.

## Main results

* `Published3.Links.SymbolLaplacian.exists_isRealised`: functions on a part of `ℝᴺ` realise the
  data as a connection there.
* `Published3.Links.SymbolLaplacian.cov_eq`: covariant derivatives.
* `Published3.Links.SymbolLaplacian.sum_cov_cov_eq`: the rough Laplacian.
* `Published3.Links.SymbolLaplacian.lapPair_eq`: the Laplacian in space of a two-tensor on
  space-time.
-/

open TensorCalc Riemannian.Coord Function

namespace Published3.Links.SymbolLaplacian

variable {κ A : Type*} [Fintype κ] [CommRing A] [Algebra ℝ A] {N : ℕ}

/-- Derivations, symbols and an inverse metric in the algebra `A` are realised on the subset `U` of
`ℝᴺ`: for the values `φ z f` of the elements `f` of `A` at the points `z` of `U` the derivations are
the partial derivatives, the symbols those of `Γ'`, and the inverse metric is `H'`.  The coordinate
with the index `i` is `e i`. -/
structure IsRealised (d : κ → Derivation ℝ A A) (Γ : κ → κ → κ → A) (H : κ → κ → A)
    (e : κ ≃ Fin N) (U : Set (Space N)) (φ : U → A →ₐ[ℝ] ℝ)
    (Γ' : Space N → Space N → Space N → Space N) (H' : Space N → Matrix (Fin N) (Fin N) ℝ) :
    Prop where
  deriv : ∀ (f : A) (F : Space N → ℝ), (∀ z : U, φ z f = F z) → ∀ i (z : U),
    φ z (d i f) = fderiv ℝ F z (vec (e i))
  symbols : ∀ (z : U) i j l, φ z (Γ i j l) = Γ' z (vec (e i)) (vec (e j)) (e l)
  inverse : ∀ (z : U) i j, φ z (H i j) = H' z (e i) (e j)

variable {d : κ → Derivation ℝ A A} {Γ : κ → κ → κ → A} {H : κ → κ → A} {e : κ ≃ Fin N}
  {U : Set (Space N)} {φ : U → A →ₐ[ℝ] ℝ} {Γ' : Space N → Space N → Space N → Space N}
  {H' : Space N → Matrix (Fin N) (Fin N) ℝ} (h : IsRealised d Γ H e U φ Γ' H')

omit [Fintype κ] in
/-- When the derivations are the partial derivatives, some connection and some matrix realise the
symbols and the inverse metric. -/
theorem exists_isRealised (hd : ∀ (f : A) (F : Space N → ℝ), (∀ z : U, φ z f = F z) →
    ∀ i (z : U), φ z (d i f) = fderiv ℝ F z (vec (e i))) :
    ∃ Γ' H', IsRealised d Γ H e U φ Γ' H' := by
  classical
  refine ⟨fun z u v => if hz : z ∈ U then WithLp.toLp 2 fun l => ∑ i, ∑ j,
      u i * (v j * φ ⟨z, hz⟩ (Γ (e.symm i) (e.symm j) (e.symm l))) else 0,
    fun z => if hz : z ∈ U then Matrix.of fun i j => φ ⟨z, hz⟩ (H (e.symm i) (e.symm j)) else 0,
    hd, fun z i j l => ?_, fun z i j => ?_⟩
  · simp [z.2]
  · simp [z.2]

/-- The coordinates of a family of indices. -/
def slots {σ : Type*} {m : ℕ} (e : κ ≃ Fin N) (u : σ ≃ Fin m) (I : σ → κ) : Fin m → Fin N :=
  fun s => e (I (u.symm s))

omit [Fintype κ] in
/-- Substitution in one slot. -/
theorem slots_update {σ : Type*} [DecidableEq σ] {m : ℕ} (u : σ ≃ Fin m) (I : σ → κ) (s : σ)
    (l : κ) : slots e u (update I s l) = update (slots e u I) (u s) (e l) := by
  funext t
  by_cases ht : t = u s
  · subst ht
    simp [slots]
  · rw [update_of_ne ht, slots, update_of_ne fun h => ht (by rw [← h, Equiv.apply_symm_apply])]
    rfl

/-- The slots of a derivative. -/
def derivSlots {σ : Type*} {m : ℕ} (u : σ ≃ Fin m) : Option σ ≃ Fin (m + 1) :=
  u.optionCongr.trans (finSuccEquiv m).symm

omit [Fintype κ] in
/-- The coordinates of the indices of a derivative. -/
theorem slots_cons {σ : Type*} {m : ℕ} (u : σ ≃ Fin m) (i : κ) (I : σ → κ) :
    slots e (derivSlots u) (cons i I) = Fin.cons (e i) (slots e u I) := by
  funext s
  refine Fin.cases ?_ (fun s => ?_) s <;>
    simp only [slots, derivSlots, Fin.cons_zero, Fin.cons_succ, Equiv.symm_trans_apply,
      Equiv.symm_symm, finSuccEquiv_zero, finSuccEquiv_succ] <;> rfl

include h in
/-- **Covariant derivative.**  If a tensor of the proofs has the components `S` on `U`, then its
covariant derivative has those of the official covariant derivative of `S`. -/
theorem cov_eq {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ} (u : σ ≃ Fin m) {T : (σ → κ) → A}
    {S : Riemannian.CovariantTensor N m} (hS : ∀ (z : U) I, φ z (T I) = S (slots e u I) z) (z : U)
    (I : Option σ → κ) :
    φ z (cov d Γ T I) = Riemannian.connectionDerivative Γ' S (slots e (derivSlots u) I) z := by
  rw [← cons_eta I, slots_cons, cov_cons]
  simp only [Riemannian.connectionDerivative, map_sub, map_sum, map_mul, h.symbols, hS,
    h.deriv _ _ (fun z => hS z _), Fin.cons_zero, Fin.tail_cons, slots_update]
  congr 1
  refine Fintype.sum_equiv u _ _ fun s => Fintype.sum_equiv e _ _ fun l => ?_
  simp [slots]

include h in
/-- **The rough Laplacian.**  If a tensor of the proofs has the components `S` on `U`, then the
contraction of its second covariant derivative has those of the official rough Laplacian of `S`. -/
theorem sum_cov_cov_eq {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ} (u : σ ≃ Fin m)
    {T : (σ → κ) → A} {S : Riemannian.CovariantTensor N m}
    (hS : ∀ (z : U) I, φ z (T I) = S (slots e u I) z) (z : U) (I : σ → κ) :
    φ z (∑ a, ∑ b, H a b * cov d Γ (cov d Γ T) (cons a (cons b I))) =
      Riemannian.roughLaplacian Γ' H' S (slots e u I) z := by
  simp only [Riemannian.roughLaplacian, map_sum, map_mul, h.inverse,
    cov_eq h (derivSlots u) (cov_eq h u hS), slots_cons]
  exact Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b => rfl

/-- The second covariant derivative of a two-tensor. -/
theorem cov_cov_pair (k : κ → κ → A) (a a' b c : κ) :
    cov d Γ (cov d Γ fun I : Fin 2 → κ => k (I 0) (I 1)) (cons a (cons a' ![b, c])) =
      derivPair (d a) (Γ a) (derivPair (d a') (Γ a') k) b c -
        ∑ m, Γ a a' m * derivPair (d m) (Γ m) k b c := by
  have hu : ∀ b c l : κ, update ![b, c] 0 l = ![l, c] ∧ update ![b, c] 1 l = ![b, l] := fun b c l =>
    ⟨by ext s; fin_cases s <;> simp, by ext s; fin_cases s <;> simp⟩
  have h1 : ∀ a b c, cov d Γ (fun I : Fin 2 → κ => k (I 0) (I 1)) (cons a ![b, c]) =
      derivPair (d a) (Γ a) k b c := fun a b c => by
    simp [cov_cons, Fin.sum_univ_two, derivPair, sub_sub]
  rw [cov_cons, Fintype.sum_option, Fin.sum_univ_two]
  simp only [update_cons_none, update_cons_some, cons_none, cons_some, hu, h1]
  simp only [derivPair, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : LeviCivita ι A) (D : Derivation ℝ A A) (τ : A)

/-- **The Laplacian in space.**  For Levi-Civita data whose connection on space-time is realised by
the symbols `Γ'`, with the degenerate inverse metric `H'`, the Laplacian in space of a two-tensor
`k` on space-time is the official rough Laplacian of the tensor with the components of `k`. -/
theorem lapPair_eq {e : Option ι ≃ Fin N}
    (h : IsRealised (C.spaceTimeD D τ) (C.spaceTimeΓ τ) C.spaceG e U φ Γ' H')
    {k : Option ι → Option ι → A} {S : Riemannian.CovariantTensor N 2}
    (hS : ∀ (z : U) b c, φ z (k b c) = S ![e b, e c] z) (z : U) (b c : Option ι) :
    φ z (C.lapPair D τ k b c) = Riemannian.roughLaplacian Γ' H' S ![e b, e c] z := by
  have hs : ∀ I : Fin 2 → Option ι, slots e (Equiv.refl _) I = ![e (I 0), e (I 1)] := fun I => by
    ext s
    fin_cases s <;> rfl
  have := sum_cov_cov_eq h (Equiv.refl _) (T := fun I => k (I 0) (I 1)) (S := S)
    (fun z I => by rw [hS, hs]) z ![b, c]
  rw [hs] at this
  refine Eq.trans ?_ this
  simp only [LeviCivita.lapPair, cov_cov_pair, Fintype.sum_option, LeviCivita.spaceG, zero_mul,
    Finset.sum_const_zero, zero_add]

end Published3.Links.SymbolLaplacian
