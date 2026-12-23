import Canon.Lemmas.Subfactor.BasicConstructionOnSpace
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.TracePositive
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The Jones tower of von Neumann algebras on one Hilbert space

Every inclusion `N ≤ M` of factors of type II₁ of finite index on a Hilbert space `H` has a Jones
tower whose levels are von Neumann algebras on `H`
(`Subfactor.exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top`): iterate the basic
construction on `H` (`Subfactor.exists_isBasicConstruction`), and glue the traces of the levels,
which agree on the lower levels by uniqueness of the trace of a factor.
-/

universe u

open VonNeumannAlgebra

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A function that agrees on `M` with a trace of `M` is a trace of `M`. -/
theorem _root_.VonNeumannAlgebra.IsTrace.of_forall_eq {M : VonNeumannAlgebra H}
    {τ τ' : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) (h : ∀ x ∈ M, τ' x = τ x) : M.IsTrace τ' := by
  obtain ⟨⟨ξ, hξ, hval⟩, h1, htr, hf⟩ := hτ
  refine ⟨⟨ξ, hξ, fun x hx => (h x hx).trans (hval x hx)⟩, (h 1 (one_mem M)).trans h1,
    fun x hx y hy => ?_, fun x hx h0 => hf x hx ?_⟩
  · rw [h _ (mul_mem hx hy), h _ (mul_mem hy hx)]
    exact htr x hx y hy
  · rwa [h _ (mul_mem (star_mem hx) hx)] at h0

/-- Dependent choice: a sequence through a relation, inside a predicate. -/
private theorem exists_seq_of_forall_exists {α : Type*} {P : α → Prop} {R : α → α → Prop}
    (a₀ : α) (h₀ : P a₀) (hstep : ∀ a, P a → ∃ b, P b ∧ R a b) :
    ∃ f : ℕ → α, f 0 = a₀ ∧ ∀ n, P (f n) ∧ R (f n) (f (n + 1)) := by
  have : Nonempty α := ⟨a₀⟩
  choose! g hg using hstep
  have hP : ∀ n, P (g^[n] a₀) := by
    intro n
    induction n with
    | zero => exact h₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun n => g^[n] a₀, rfl, fun n => ⟨hP n, ?_⟩⟩
  show R (g^[n] a₀) (g^[n + 1] a₀)
  rw [Function.iterate_succ_apply']
  exact (hg _ (hP n)).2

/-- Functions `φ k` that are linear on the subspaces `U k` of an increasing chain, each agreeing
with the next one on its subspace, are the restrictions of one linear functional. -/
private theorem exists_linearMap_eq_of_chain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : ℕ → Submodule ℂ V) (φ : ℕ → V → ℂ) (hU : ∀ k, U k ≤ U (k + 1))
    (hadd : ∀ k, ∀ x ∈ U k, ∀ y ∈ U k, φ k (x + y) = φ k x + φ k y)
    (hsmul : ∀ k (c : ℂ), ∀ x ∈ U k, φ k (c • x) = c * φ k x)
    (hφ : ∀ k, ∀ x ∈ U k, φ (k + 1) x = φ k x) :
    ∃ tr : V →ₗ[ℂ] ℂ, ∀ k, ∀ x ∈ U k, tr x = φ k x := by
  let p : ℕ → V →ₗ.[ℂ] ℂ := fun k =>
    ⟨U k, { toFun := fun x => φ k x
            map_add' := fun x y => hadd k x x.2 y y.2
            map_smul' := fun c x => hsmul k c x x.2 }⟩
  have hmono : Monotone p := monotone_nat_of_le_succ fun k =>
    ⟨hU k, fun x y hxy => by
      show φ k x = φ (k + 1) y
      rw [← hxy, hφ k x x.2]⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range p) := directedOn_range.mpr hmono.directed_le
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (LinearPMap.sSup (Set.range p) hdir).toFun
  refine ⟨g, fun k x hx => ?_⟩
  have hle : p k ≤ LinearPMap.sSup (Set.range p) hdir := LinearPMap.le_sSup hdir ⟨k, rfl⟩
  have h1 := LinearMap.congr_fun hg ⟨x, hle.1 hx⟩
  have h2 : p k ⟨x, hx⟩ = LinearPMap.sSup (Set.range p) hdir ⟨x, hle.1 hx⟩ := hle.2 rfl
  calc g x = LinearPMap.sSup (Set.range p) hdir ⟨x, hle.1 hx⟩ := h1
    _ = φ k x := h2.symm

/-- **The Jones tower on the Hilbert space of the inclusion.** An inclusion `N ≤ M` of factors of
type II₁ on `H` of finite index has a Jones tower whose levels are von Neumann algebras on `H`,
starting with `N` and `M`; the levels are factors of type II₁, and the functional of the tower
restricts to the trace of every level. -/
theorem exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top
    {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : jonesIndex N M ≠ ⊤) :
    ∃ (L : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr ∧ L 0 = N ∧ L 1 = M ∧
        (∀ k, (L k).IsIIOneFactor) ∧ ∀ k, (L k).IsTrace (fun x => tr x) := by
  -- the levels and the projections, by dependent choice
  obtain ⟨f, hf0, hf⟩ := exists_seq_of_forall_exists
    (P := fun s : VonNeumannAlgebra H × VonNeumannAlgebra H × (H →L[ℂ] H) =>
      s.1.IsIIOneFactor ∧ s.2.1.IsIIOneFactor ∧ s.1 ≤ s.2.1 ∧
        jonesIndex s.1 s.2.1 = jonesIndex N M)
    (R := fun s s' => s'.1 = s.2.1 ∧ IsBasicConstruction s.1 s.2.1 s'.2.1 s'.2.2)
    (N, M, 0) ⟨hN, hM, hNM, rfl⟩ (by
      rintro ⟨A, B, p⟩ ⟨hA, hB, hAB, hidx⟩
      obtain ⟨B₁, q, hq⟩ := exists_isBasicConstruction hA hB hAB (hidx ▸ h)
      exact ⟨(B, B₁, q), ⟨hB, hq.isIIOneFactor, hq.le, hq.jonesIndex_eq.trans hidx⟩, rfl, hq⟩)
  set L : ℕ → VonNeumannAlgebra H := fun k => (f k).1 with hL
  set e : ℕ → H →L[ℂ] H := fun k => (f k).2.2 with he
  have hL0 : L 0 = N := by rw [hL]; simp only [hf0]
  have he0 : e 0 = 0 := by rw [he]; simp only [hf0]
  have hsucc : ∀ k, (f k).2.1 = L (k + 1) := fun k => ((hf k).2.1).symm
  have hL1 : L 1 = M := by rw [← hsucc 0, hf0]
  have hfac : ∀ k, (L k).IsIIOneFactor := fun k => (hf k).1.1
  have hle : ∀ k, L k ≤ L (k + 1) := fun k => hsucc k ▸ (hf k).1.2.2.1
  have hidx : ∀ k, jonesIndex (L k) (L (k + 1)) = jonesIndex N M :=
    fun k => hsucc k ▸ (hf k).1.2.2.2
  have hbc : ∀ k, IsBasicConstruction (L k) (L (k + 1)) (L (k + 2)) (e (k + 1)) := by
    intro k
    have h1 := (hf k).2.2
    rw [hsucc k, hsucc (k + 1)] at h1
    exact h1
  -- the traces of the levels, and the functional that restricts to all of them
  choose τ hτ using fun k => (hfac k).2.2
  have hτsucc : ∀ k, ∀ x ∈ L k, τ (k + 1) x = τ k x := fun k x hx =>
    (hτ k).eq_of_isFactor (hfac k).1 ((hτ (k + 1)).of_le (hle k)) hx
  obtain ⟨tr, htr⟩ := exists_linearMap_eq_of_chain
    (fun k => (L k).toStarSubalgebra.toSubalgebra.toSubmodule) τ (fun k => hle k)
    (fun k x hx y hy => (hτ k).map_add hx hy) (fun k c x hx => (hτ k).map_smul c hx) hτsucc
  have htr' : ∀ k, ∀ x ∈ L k, tr x = τ k x := htr
  have heL : ∀ k, e (k + 1) ∈ L (k + 2) := by
    intro k
    have h1 : e (k + 1) ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ L (k + 1), ∃ y ∈ L (k + 1),
        z = x * e (k + 1) * y} :=
      Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩
    rw [(hbc k).span_eq] at h1
    exact h1
  have hτe : ∀ k, tr (e (k + 1)) = (((jonesIndex N M).toReal⁻¹ : ℝ) : ℂ) := by
    intro k
    have h1 := (hbc k).markov (τ (k + 2)) (hτ (k + 2)) 1 (one_mem _)
    rw [one_mul, (hτ (k + 2)).map_one, mul_one, hidx k] at h1
    rw [htr' (k + 2) _ (heL k), h1]
  have htower : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr := by
    refine ⟨fun k => hle k, ?_, ?_, ?_, he0, fun k => (hbc k).isStarProjection, ?_, ?_, ?_⟩
    · rw [htr' 0 1 (one_mem _), (hτ 0).map_one]
    · intro k x hx y hy
      rw [htr' k _ (mul_mem hx hy), htr' k _ (mul_mem hy hx), (hτ k).mul_comm hx hy]
    · intro k x hx hx0
      obtain ⟨r, hr, hr'⟩ := (hτ k).exists_pos_eq_star_mul_self hx hx0
      exact ⟨r, hr, by rw [htr' k _ (mul_mem (star_mem hx) hx), hr']⟩
    · intro k x hx
      obtain ⟨y, hy, hyz, hye⟩ := (hbc k).mul_mul_eq (τ (k + 1)) (hτ (k + 1)) x hx
      refine ⟨y, hy, fun z hz => ?_, hye⟩
      rw [htr' (k + 1) _ (mul_mem (hle k hy) (hle k hz)),
        htr' (k + 1) _ (mul_mem hx (hle k hz)), hyz z hz]
    · intro k
      exact (hbc k).span_eq
    · intro k x hx
      have h1 := (hbc k).markov (τ (k + 2)) (hτ (k + 2)) x hx
      rw [hidx k] at h1
      rw [htr' (k + 2) _ (mul_mem (hle (k + 1) hx) (heL k)), h1, hτe 0, htr' (k + 1) x hx,
        hτsucc (k + 1) x hx]
  -- the first two levels are `N` and `M`
  have key : ∀ S : StarSubalgebra ℂ (H →L[ℂ] H), S = M.toStarSubalgebra →
      ∃ ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] S, ∀ x, (ι x : H →L[ℂ] H) = x := by
    rintro S rfl
    exact ⟨StarAlgEquiv.refl ℂ _, fun x => rfl⟩
  obtain ⟨ι, hι⟩ := key (L 1).toStarSubalgebra (by rw [hL1])
  refine ⟨L, e, tr, isJonesTower_of_isAlgebraicJonesTower hN hM hNM h htower ⟨ι, ?_, ?_⟩,
    hL0, hL1, hfac, fun k => (hτ k).of_forall_eq (htr' k)⟩
  · intro x
    rw [hι x]
    show (x : H →L[ℂ] H) ∈ L 0 ↔ _
    rw [hL0]
  · intro τ' hτ' x
    have hx : (x : H →L[ℂ] H) ∈ L 1 := by rw [hL1]; exact x.2
    have h1 : (L 1).IsTrace τ' := by rw [hL1]; exact hτ'
    rw [hι x, htr' 1 _ hx]
    exact h1.eq_of_isFactor (hfac 1).1 (hτ 1) hx

end Subfactor
