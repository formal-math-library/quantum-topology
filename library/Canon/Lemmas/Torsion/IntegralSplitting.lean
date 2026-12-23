/-
Splittings of complexes of free modules that are exact below their top.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Splittings of complexes with one generator of homology at the top

A complex of finite free modules over a principal ideal domain that is exact below the degree `k`
and whose cycles of degree `k` are the multiples of a vector `z` has sequences `s q` such that
`z` and `s k` form a basis in degree `k` and the boundaries of `s (q + 1)` and `s q` one in every
degree `q < k`.

* `Torsion.exists_basis_of_ker_range`: bases of the kernel and of the range give one of the
  source.
* `Torsion.exists_splitting_of_exact_below`: the splitting.
-/

namespace Torsion

variable {R : Type*} [CommRing R]

/-- A basis of the kernel and lifts of a basis of the range form a basis. -/
theorem exists_basis_of_ker_range {V W ι κ : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (L : V →ₗ[R] W) (u : ι → V) (hu : LinearIndependent R u)
    (huspan : Submodule.span R (Set.range u) = LinearMap.ker L) (s : κ → V)
    (hs : LinearIndependent R (L ∘ s))
    (hsspan : Submodule.span R (Set.range (L ∘ s)) = LinearMap.range L) :
    ∃ b : Module.Basis (ι ⊕ κ) R V, ⇑b = Sum.elim u s := by
  have hsi : LinearIndependent R s := hs.of_comp L
  have hdis : Disjoint (Submodule.span R (Set.range u)) (Submodule.span R (Set.range s)) := by
    rw [huspan, Submodule.disjoint_def]
    intro x hx hxs
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hxs
    have h0 : Finsupp.linearCombination R (L ∘ s) c = 0 := by
      rw [LinearMap.mem_ker, map_finsuppSum] at hx
      rw [Finsupp.linearCombination_apply, ← hx]
      simp
    rw [linearIndependent_iff.1 hs c h0]
    simp
  refine ⟨Module.Basis.mk (hu.sum_type hsi hdis) fun v _ => ?_, Module.Basis.coe_mk _ _⟩
  have hv : L v ∈ Submodule.span R (Set.range (L ∘ s)) := hsspan ▸ LinearMap.mem_range_self L v
  rw [Set.range_comp, ← Submodule.map_span] at hv
  obtain ⟨y, hy, hyv⟩ := hv
  have hk : v - y ∈ Submodule.span R (Set.range u) := by
    rw [huspan, LinearMap.mem_ker, map_sub, hyv, sub_self]
  rw [Set.Sum.elim_range, Submodule.span_union, ← sub_add_cancel v y]
  exact Submodule.add_mem_sup hk hy

variable [IsDomain R] [IsPrincipalIdealRing R] {ι : ℕ → Type*} [∀ q, Fintype (ι q)]

/-- **The splitting of a complex with one generator of homology at its top.** -/
theorem exists_splitting_of_exact_below (M : ∀ q, (ι (q + 1) → R) →ₗ[R] (ι q → R))
    (hM : ∀ q, M q ∘ₗ M (q + 1) = 0) (k : ℕ) (z : ι k → R) (hz : z ≠ 0)
    (hbot : 0 < k → LinearMap.range (M 0) = ⊤)
    (hexact : ∀ q, q + 1 < k → LinearMap.ker (M q) ≤ LinearMap.range (M (q + 1)))
    (htop : ∀ v : ι k → R, (∀ q (h : q + 1 = k), M q (h ▸ v) = 0) → ∃ a : R, v = a • z)
    (hcyc : ∀ q (h : q + 1 = k), M q (h ▸ z) = 0) :
    ∃ (σ : ℕ → ℕ) (s : ∀ q, Fin (σ q) → ι q → R), σ 0 = 0 ∧ (∀ q, k < q → σ q = 0) ∧
      (∀ q, q < k → ∃ b : Module.Basis (Fin (σ (q + 1)) ⊕ Fin (σ q)) R (ι q → R),
        ⇑b = Sum.elim (fun a => M q (s (q + 1) a)) (s q)) ∧
      ∃ b : Module.Basis (Unit ⊕ Fin (σ k)) R (ι k → R), ⇑b = Sum.elim (fun _ => z) (s k) := by
  classical
  let out : ∀ q, Submodule R (ι q → R) := fun q => match q with
    | 0 => ⊤
    | q + 1 => LinearMap.ker (M q)
  have hrange : ∀ q, q < k → LinearMap.range (M q) = out q := by
    intro q hq
    cases q with
    | zero => exact hbot hq
    | succ q =>
      exact le_antisymm (LinearMap.range_le_ker_iff.2 (hM q)) (hexact q hq)
  have hfree : ∀ q, ∃ m : ℕ, Nonempty (Module.Basis (Fin m) R (out q)) := fun q =>
    ⟨_, ⟨(Submodule.basisOfPid (Pi.basisFun R (ι q)) (out q)).2⟩⟩
  choose rk hrk using hfree
  let ρ : ℕ → ℕ := fun q => if q < k then rk q else 0
  let σ : ℕ → ℕ := fun q => match q with
    | 0 => 0
    | q + 1 => ρ q
  have hbasis : ∀ q, ∃ v : Fin (σ (q + 1)) → (ι q → R), LinearIndependent R v ∧
      (q < k → Submodule.span R (Set.range v) = out q) := by
    intro q
    by_cases hq : q < k
    · have hc : σ (q + 1) = rk q := if_pos hq
      obtain ⟨b₀⟩ := hrk q
      obtain ⟨b, -⟩ : ∃ b : Module.Basis (Fin (σ (q + 1))) R (out q), True :=
        ⟨b₀.reindex (finCongr hc.symm), trivial⟩
      refine ⟨(out q).subtype ∘ b, ?_, fun _ => ?_⟩
      · exact b.linearIndependent.map' (out q).subtype (Submodule.ker_subtype (out q))
      ·
        rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
          Submodule.range_subtype]
    · have hc : σ (q + 1) = 0 := by simp [σ, ρ, hq]
      have : IsEmpty (Fin (σ (q + 1))) := by rw [hc]; infer_instance
      exact ⟨isEmptyElim, linearIndependent_empty_type, fun h => absurd h hq⟩
  choose v hv hvspan using hbasis
  have hlift : ∀ q a, ∃ w : ι (q + 1) → R, M q w = v q a := by
    intro q a
    by_cases hq : q < k
    · have : v q a ∈ LinearMap.range (M q) := by
        rw [hrange q hq, ← hvspan q hq]
        exact Submodule.subset_span ⟨a, rfl⟩
      exact this
    · have hc : σ (q + 1) = 0 := by simp [σ, ρ, hq]
      exact absurd a.isLt (by omega)
  choose w hw using hlift
  let s : ∀ q, Fin (σ q) → ι q → R := fun q => match q with
    | 0 => fun a => absurd a.isLt (Nat.not_lt_zero _)
    | q + 1 => w q
  have hMs : ∀ q, (fun a => M q (s (q + 1) a)) = v q := fun q => funext (hw q)
  have step : ∀ {κ : Type} (q : ℕ), q ≤ k → ∀ u : κ → ι q → R, LinearIndependent R u →
      Submodule.span R (Set.range u) = out q →
      ∃ b : Module.Basis (κ ⊕ Fin (σ q)) R (ι q → R), ⇑b = Sum.elim u (s q) := by
    intro κ q hq u hu hspan
    cases q with
    | zero =>
      refine exists_basis_of_ker_range (0 : (ι 0 → R) →ₗ[R] (ι 0 → R)) u hu
        (by rw [hspan, LinearMap.ker_zero]) (s 0) ?_ ?_
      · have : IsEmpty (Fin (σ 0)) := inferInstanceAs (IsEmpty (Fin 0))
        exact linearIndependent_empty_type
      · have : IsEmpty (Fin (σ 0)) := inferInstanceAs (IsEmpty (Fin 0))
        rw [LinearMap.range_zero, Set.range_eq_empty, Submodule.span_empty]
    | succ q =>
      refine exists_basis_of_ker_range (M q) u hu hspan (s (q + 1)) ?_ ?_
      · rw [Function.comp_def, hMs]
        exact hv q
      · rw [Function.comp_def, hMs, hvspan q hq, hrange q hq]
  refine ⟨σ, s, rfl, fun q hq => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    simp [σ, ρ, show ¬ q < k by omega]
  · obtain ⟨b, hb⟩ := step q hq.le (v q) (hv q) (hvspan q hq)
    exact ⟨b, by rw [hb, hMs]⟩
  · refine step k le_rfl (fun _ => z) ?_ ?_
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      simp only [Finset.univ_unique, Finset.sum_singleton, smul_eq_zero, hz, or_false] at hg
      exact hg
    · rw [Set.range_const]
      refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) fun x hx => ?_
      · cases k with
        | zero => exact Submodule.mem_top
        | succ k => exact hcyc k rfl
      · refine Submodule.mem_span_singleton.2 ?_
        obtain ⟨a, rfl⟩ := htop x fun q h => by subst h; exact hx
        exact ⟨a, rfl⟩

end Torsion
