/-
Torsion twisted modules of groups acting on trees with free edges.
-/
import Canon.Lemmas.TwistedAlexander.Detection.PrincipalCocycle
import Canon.Lemmas.TwistedAlexander.Regular
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Twisted torsion and free splittings

Let `π` act on a tree with one free orbit of edges, as the group of a manifold cut along a sphere
does, let `φ : π → ℤ` be non-trivial and let a non-zero Laurent polynomial annihilate the twisted
module of a homomorphism `α` to a finite group.  An equivariant function on the edges with values
in the functionals is then the difference of an equivariant one on the vertices, so every
functional is a combination of functionals fixed by the two vertex groups.  Hence a vertex group
dies under `φ` and `α` together; the two sides of the edge do so alike when they lie in one
orbit.  This is the algebra behind the primeness of manifolds with non-zero twisted Alexander
polynomials.

## Main results

* `TwistedAlexanderB.stabilizer_le_ker_of_smul_eq`: the vertex group of a loop dies.
* `TwistedAlexanderB.stabilizer_le_ker_of_not_le_ker`: a side dies when the other survives `φ`.
* `TwistedAlexanderB.exists_stabilizer_eq_bot`: in a residually finite group one is trivial.
* `TwistedAlexanderB.ker_eq_bot_of_smul_eq`: a loop of trivial groups carries the whole class.
-/

open scoped LaurentPolynomial
open Finsupp MulAction

noncomputable section

namespace TwistedAlexanderB

variable {π G : Type} [Group π] [Group G] (φ : π →* Multiplicative ℤ) (α : π →* G)

/-- The functionals on the twisted module with values in the rational functions. -/
private abbrev Dual (G : Type) : Type := (G →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] FractionRing ℤ[T;T⁻¹]

/-- The dual action, as affine permutations without translation part. -/
private def dualAct : π →* Equiv.Perm (Dual G) where
  toFun g :=
    { toFun := fun a => a.comp (regularRep ℤ φ α g⁻¹)
      invFun := fun a => a.comp (regularRep ℤ φ α g)
      left_inv := fun a => by
        dsimp only
        rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        exact LinearMap.comp_id a
      right_inv := fun a => by
        dsimp only
        rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        exact LinearMap.comp_id a }
  map_one' := Equiv.ext fun a => by
    show a.comp (regularRep ℤ φ α (1 : π)⁻¹) = a
    rw [inv_one, map_one]
    exact LinearMap.comp_id a
  map_mul' g h := Equiv.ext fun a => by
    show a.comp (regularRep ℤ φ α (g * h)⁻¹) = (a.comp _).comp _
    rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- A functional fixed by an element on which the class does not vanish is zero. -/
private theorem eq_zero_of_fixed [Finite G] {g : π} (hg : φ g ≠ 1) {a : Dual G}
    (ha : dualAct φ α g a = a) : a = 0 := by
  set m := orderOf (α g)
  have hm : 0 < m := orderOf_pos _
  have hfix : ∀ k : ℕ, dualAct φ α (g ^ k) a = a := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, Equiv.Perm.mul_apply, ha, ih]
  set c := (φ (g ^ m)⁻¹).toAdd
  have hc : c ≠ 0 := by
    simp only [c, map_inv, map_pow, toAdd_inv, toAdd_pow, ne_eq, neg_eq_zero, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') fun h => hg (toAdd_eq_zero.1 h)
  refine Finsupp.lhom_ext fun x p => ?_
  have h := LinearMap.congr_fun (hfix m) (single x p)
  change a (regularRep ℤ φ α (g ^ m)⁻¹ (single x p)) = a (single x p) at h
  rw [regularRep_single, map_inv α, map_pow α, pow_orderOf_eq_one, inv_one, one_mul,
    ← smul_eq_mul, ← smul_single, map_smul, Algebra.smul_def] at h
  rw [LinearMap.zero_apply]
  by_contra hne
  have h1 := mul_eq_right₀ hne |>.1 h
  rw [← map_one (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))] at h1
  have h2 : (LaurentPolynomial.T c : ℤ[T;T⁻¹]) = LaurentPolynomial.T 0 := by
    rw [LaurentPolynomial.T_zero]
    exact IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) h1
  exact hc ((Finsupp.single_left_inj one_ne_zero).1 (congrArg AddMonoidAlgebra.coeff h2))

/-- An element that fixes every functional dies under the class and in the finite group. -/
private theorem eq_one_of_forall_fixed {g : π} (hg : ∀ a : Dual G, dualAct φ α g a = a) :
    φ g = 1 ∧ α g = 1 := by
  classical
  let a : Dual G := (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp (Finsupp.lapply 1)
  have h := LinearMap.congr_fun (hg a) (single 1 1)
  change a (regularRep ℤ φ α g⁻¹ (single 1 1)) = a (single 1 1) at h
  simp only [a, regularRep_single, mul_one, LinearMap.comp_apply, Finsupp.lapply_apply,
    Algebra.linearMap_apply, single_apply, map_inv α, inv_eq_one, ↓reduceIte] at h
  by_cases hα : α g = 1
  · rw [if_pos hα] at h
    refine ⟨?_, hα⟩
    have h2 := congrArg (fun q : ℤ[T;T⁻¹] => q.coeff 0)
      (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) h)
    have h3 : (φ g⁻¹).toAdd = 0 := by
      simpa [LaurentPolynomial.T_apply, ← LaurentPolynomial.T_zero, eq_comm] using h2
    simpa using h3
  · rw [if_neg hα, map_zero, map_one] at h
    exact absurd h zero_ne_one

variable {V E : Type*} [MulAction π V] [MulAction π E] {s t : E → V}

/-- Every functional is the difference of functionals fixed by the two ends of a free edge, and
these are translates of one another when the ends are. -/
private theorem exists_fixed_ends
    (hs : ∀ (g : π) e, s (g • e) = g • s e) (ht : ∀ (g : π) e, t (g • e) = g • t e)
    (hpot : ∀ (A : Type) [AddCommGroup A] (F : E → A),
      ∃ P : V → A, ∀ e, P (t e) - P (s e) = F e)
    (hconn : ∀ A : Set V, (∀ e, s e ∈ A ↔ t e ∈ A) → ∀ v ∈ A, ∀ w, w ∈ A)
    (e₀ : E) (hE : ∀ e, ∃ g : π, g • e₀ = e) (hfree : stabilizer π e₀ = ⊥)
    {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0) (w : Dual G) :
    ∃ Q : V → Dual G, (∀ g v, dualAct φ α g (Q v) = Q (g • v)) ∧
      Q (t e₀) - Q (s e₀) = w := by
  have hsub : ∀ g u v, dualAct φ α g (u - v) = dualAct φ α g u - dualAct φ α g v :=
    fun g u v => LinearMap.sub_comp _ _ _
  choose γ hγ using hE
  have hu : ∀ g h : π, g • e₀ = h • e₀ → g = h := fun g h e => by
    have h1 : h⁻¹ * g ∈ stabilizer π e₀ := by
      rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
    rw [hfree, Subgroup.mem_bot, inv_mul_eq_one] at h1
    exact h1.symm
  let F : E → Dual G := fun e => dualAct φ α (γ e) w
  have hF : ∀ g e, F (g • e) = dualAct φ α g (F e) := fun g e => by
    simp only [F, hu (γ (g • e)) (g * γ e) (by rw [hγ, mul_smul, hγ]), map_mul,
      Equiv.Perm.mul_apply]
  have hF₀ : F e₀ = w := by
    simp only [F, hu (γ e₀) 1 (by rw [hγ, one_smul]), map_one, Equiv.Perm.one_apply]
  obtain ⟨P, hP⟩ := hpot _ F
  let c : π → Dual G := fun g => dualAct φ α g (P (s e₀)) - P (g • s e₀)
  have hconst : ∀ g v, dualAct φ α g (P v) - P (g • v) = c g := by
    intro g v
    refine hconn {v | dualAct φ α g (P v) - P (g • v) = c g} (fun e => ?_) _ rfl v
    have h1 := congrArg (dualAct φ α g) (hP e)
    rw [hsub, ← hF, ← hP, hs, ht] at h1
    show _ = _ ↔ _ = _
    rw [show dualAct φ α g (P (t e)) - P (g • t e) = dualAct φ α g (P (s e)) - P (g • s e)
      from sub_eq_sub_iff_sub_eq_sub.1 h1]
  obtain ⟨a, ha⟩ := groupHomology.exists_eq_comp_sub_of_smul_eq_zero
    (Rep.of (regularRep ℤ φ α)) (K := FractionRing ℤ[T;T⁻¹]) hr hH c fun g h => by
      show c (g * h) = c g + dualAct φ α g (c h)
      have h1 := hconst g (h • s e₀)
      simp only [c, mul_smul, map_mul, Equiv.Perm.mul_apply, hsub] at h1 ⊢
      rw [← h1]
      abel
  refine ⟨fun v => P v - a, fun g v => ?_, ?_⟩
  · rw [hsub, sub_eq_sub_iff_sub_eq_sub, hconst]
    exact ha g
  · rw [sub_sub_sub_cancel_right, hP, hF₀]

variable (hs : ∀ (g : π) e, s (g • e) = g • s e) (ht : ∀ (g : π) e, t (g • e) = g • t e)
  (hpot : ∀ (A : Type) [AddCommGroup A] (F : E → A), ∃ P : V → A, ∀ e, P (t e) - P (s e) = F e)
  (hconn : ∀ A : Set V, (∀ e, s e ∈ A ↔ t e ∈ A) → ∀ v ∈ A, ∀ w, w ∈ A)
  (e₀ : E) (hE : ∀ e, ∃ g : π, g • e₀ = e) (hfree : stabilizer π e₀ = ⊥)
include hs ht hpot hconn hE hfree

/-- **A free loop.**  When the two ends of the free edge lie in one orbit, the vertex group dies
under the class and under the homomorphism to the finite group. -/
theorem stabilizer_le_ker_of_smul_eq [Finite G] {τ : π} (hτ : τ • s e₀ = t e₀)
    {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0) :
    stabilizer π (s e₀) ≤ φ.ker ⊓ α.ker := by
  intro x hx
  suffices h : ∀ w : Dual G, dualAct φ α x w = w from eq_one_of_forall_fixed φ α h
  intro w
  let K := FractionRing ℤ[T;T⁻¹]
  let actL : π → Dual G →ₗ[K] Dual G := fun g =>
    { toFun := dualAct φ α g
      map_add' := fun u v => LinearMap.add_comp _ _ _
      map_smul' := fun c u => rfl }
  let Wf : Submodule K (Dual G) :=
    ⨅ x : stabilizer π (s e₀), LinearMap.ker (actL x - LinearMap.id)
  have hWf : ∀ a, a ∈ Wf ↔ ∀ x : stabilizer π (s e₀), dualAct φ α x a = a := fun a => by
    simp only [Wf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      LinearMap.id_apply]
    rfl
  have : FiniteDimensional K (Dual G) := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun a x => a (single x 1), map_add' := fun _ _ => rfl,
          map_smul' := fun _ _ => rfl } : Dual G →ₗ[K] (G → K)) fun a b hab => ?_
    refine Finsupp.lhom_ext fun x p => ?_
    rw [← mul_one p, ← smul_eq_mul, ← smul_single, map_smul, map_smul]
    exact congrArg (p • ·) (congrFun hab x)
  have hsurj : Function.Surjective ((actL τ - LinearMap.id).domRestrict Wf) := fun w => by
    obtain ⟨Q, hQ, hd⟩ := exists_fixed_ends φ α hs ht hpot hconn e₀ hE hfree hr hH w
    refine ⟨⟨Q (s e₀), (hWf _).2 fun x => by rw [hQ, mem_stabilizer_iff.1 x.2]⟩, ?_⟩
    show dualAct φ α τ (Q (s e₀)) - Q (s e₀) = w
    rw [hQ, hτ, hd]
  have htop : Wf = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_surjective hsurj))
  exact (hWf w).1 (htop ▸ Submodule.mem_top) ⟨x, hx⟩

/-- When the class survives on one end of the free edge, the other end dies. -/
theorem stabilizer_le_ker_of_not_le_ker [Finite G] {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0) :
    (¬ stabilizer π (s e₀) ≤ φ.ker → stabilizer π (t e₀) ≤ φ.ker ⊓ α.ker) ∧
      (¬ stabilizer π (t e₀) ≤ φ.ker → stabilizer π (s e₀) ≤ φ.ker ⊓ α.ker) := by
  have key := exists_fixed_ends φ α hs ht hpot hconn e₀ hE hfree hr hH
  constructor <;> intro hne <;> obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 hne <;>
    refine fun x hx => eq_one_of_forall_fixed φ α fun w => ?_
  · obtain ⟨Q, hQ, hd⟩ := key w
    have h0 : Q (s e₀) = 0 :=
      eq_zero_of_fixed φ α hy' (by rw [hQ, mem_stabilizer_iff.1 hy])
    rw [← hd, h0, sub_zero, hQ, mem_stabilizer_iff.1 hx]
  · obtain ⟨Q, hQ, hd⟩ := key (-w)
    have h0 : Q (t e₀) = 0 :=
      eq_zero_of_fixed φ α hy' (by rw [hQ, mem_stabilizer_iff.1 hy])
    rw [h0, zero_sub, neg_inj] at hd
    rw [← hd, hQ, mem_stabilizer_iff.1 hx]

omit hpot hfree in
/-- A loop of trivial vertex groups makes the whole class injective. -/
theorem ker_eq_bot_of_smul_eq (hφ : φ ≠ 1) {τ : π} (hτ : τ • s e₀ = t e₀)
    (htriv : stabilizer π (s e₀) = ⊥) : φ.ker = ⊥ := by
  have hu : ∀ g h : π, g • s e₀ = h • s e₀ → g = h := fun g h e => by
    have h1 : h⁻¹ * g ∈ stabilizer π (s e₀) := by
      rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
    rw [htriv, Subgroup.mem_bot, inv_mul_eq_one] at h1
    exact h1.symm
  have htop : ∀ g : π, g ∈ Subgroup.zpowers τ := by
    intro g
    obtain ⟨k, hk, he⟩ := hconn {v | ∃ k ∈ Subgroup.zpowers τ, k • s e₀ = v} (fun e => by
      obtain ⟨k, rfl⟩ := hE e
      rw [hs, ht, ← hτ, ← mul_smul]
      constructor <;> rintro ⟨m, hm, he⟩ <;> refine ⟨_, ?_, rfl⟩ <;> obtain rfl := hu _ _ he
      · exact Subgroup.mul_mem _ hm (Subgroup.mem_zpowers τ)
      · exact (Subgroup.mul_mem_cancel_right _ (Subgroup.mem_zpowers τ)).1 hm)
      (s e₀) ⟨1, one_mem _, one_smul _ _⟩ (g • s e₀)
    exact hu _ _ he ▸ hk
  have hφτ : φ τ ≠ 1 := fun h => hφ (MonoidHom.ext fun g => by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (htop g)
    rw [map_zpow, h, one_zpow, MonoidHom.one_apply])
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (htop g)
  rw [MonoidHom.mem_ker, map_zpow] at hg
  have hn : n • (φ τ).toAdd = 0 := by rw [← toAdd_zpow, hg, toAdd_one]
  rw [(smul_eq_zero.1 hn).resolve_right fun h => hφτ (Multiplicative.toAdd.injective h), zpow_zero]

/-- **A trivial side.**  When every surjection of a residually finite group onto a finite group
has torsion twisted module, one end of the free edge has trivial group. -/
theorem exists_stabilizer_eq_bot [Group.ResiduallyFinite π] (hφ : φ ≠ 1)
    (hall : ∀ (G : Type) [Group G] [Finite G] (α : π →* G), Function.Surjective α →
      ∃ r : ℤ[T;T⁻¹], r ≠ 0 ∧ ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0) :
    stabilizer π (s e₀) = ⊥ ∨ stabilizer π (t e₀) = ⊥ := by
  -- what dies in every finite quotient is trivial
  have hbot : ∀ v : V, (∀ (G : Type) [Group G] [Finite G] (α : π →* G) (r : ℤ[T;T⁻¹]), r ≠ 0 →
      (∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0) →
      stabilizer π v ≤ φ.ker ⊓ α.ker) → stabilizer π v = ⊥ := by
    refine fun v h => (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    by_contra hne
    obtain ⟨N, hxN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem x hne
    let K := N.toSubgroup
    obtain ⟨r, hr, hr'⟩ := hall (π ⧸ K) (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    exact hxN ((QuotientGroup.eq_one_iff x).1 (h _ _ r hr hr' hx).2)
  by_cases hloop : ∃ τ : π, τ • s e₀ = t e₀
  · obtain ⟨τ, hτ⟩ := hloop
    exact Or.inl (hbot _ fun G _ _ α r hr hr' =>
      stabilizer_le_ker_of_smul_eq φ α hs ht hpot hconn e₀ hE hfree hτ hr hr')
  by_cases hA : stabilizer π (s e₀) ≤ φ.ker
  · refine Or.inl (hbot _ fun G _ _ α r hr hr' =>
      (stabilizer_le_ker_of_not_le_ker φ α hs ht hpot hconn e₀ hE hfree hr hr').2 fun hB => hφ ?_)
    -- the two ends generate
    have key : ∀ a b : π, a • s e₀ = b • s e₀ ∨ a • t e₀ = b • t e₀ → φ a = φ b := by
      rintro a b (h | h) <;>
        refine inv_mul_eq_one.1 ((map_inv φ a ▸ map_mul φ a⁻¹ b).symm.trans ?_)
      · exact hA (by rw [mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul])
      · exact hB (by rw [mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul])
    ext g
    have hloop' : ¬ ∃ τ : π, τ • t e₀ = s e₀ := fun ⟨τ, hτ⟩ =>
      hloop ⟨τ⁻¹, by rw [inv_smul_eq_iff]; exact hτ.symm⟩
    obtain ⟨k, hk, he⟩ := hconn
      {v | ∃ k, φ k = 1 ∧ (k • s e₀ = v ∨ k • t e₀ = v)} (fun e => by
        obtain ⟨m, rfl⟩ := hE e
        rw [hs, ht]
        constructor <;> rintro ⟨k, hk, he | he⟩
        · exact ⟨m, (key k m (Or.inl he)).symm.trans hk, Or.inr rfl⟩
        · exact (hloop' ⟨m⁻¹ * k, by rw [mul_smul, inv_smul_eq_iff]; exact he⟩).elim
        · exact (hloop ⟨m⁻¹ * k, by rw [mul_smul, inv_smul_eq_iff]; exact he⟩).elim
        · exact ⟨m, (key k m (Or.inr he)).symm.trans hk, Or.inl rfl⟩)
      (s e₀) ⟨1, map_one φ, Or.inl (one_smul _ _)⟩ (g • s e₀)
    rcases he with he | he
    · exact (key k g (Or.inl he)).symm.trans hk
    · exact (hloop' ⟨g⁻¹ * k, by rw [mul_smul, inv_smul_eq_iff]; exact he⟩).elim
  · exact Or.inr (hbot _ fun G _ _ α r hr hr' =>
      (stabilizer_le_ker_of_not_le_ker φ α hs ht hpot hconn e₀ hE hfree hr hr').1 hA)

end TwistedAlexanderB
