/-
A cycle of decorated tetrahedra has the value of the developed fundamental chain.
-/
import Canon.Lemmas.Ptolemy.CellValue
import Canon.Lemmas.Ptolemy.PushChainMap

/-!
# The value of a cycle on the developed chain

Let an invariant value on an exact complex be given, a chain map of tuples to it, and an
equivariant map of a space with balls that is constant in fibres on each ball. If a function of
four entries is the value of the tuple up to the faces of an invariant function of three, then on
a cycle of decorated tetrahedra it is the value of the image of any chain with the same relative
class.

Route: the comparison of equivariant chain maps, with the push of the relative complex along the
map as the chain map.

## Main results

* `CuspChains.BallSystem.tupleCycle_eq_value_push`.
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology EquivariantChain

namespace CuspChains

/-- Invariant values of faces cancel on a cycle of decorated tetrahedra. -/
theorem sum_tupleFace_eq_zero {X A ι : Type*} [Fintype ι] [AddCommGroup A]
    (η : (Fin 3 → X) → A) (x : ι → Fin 4 → X) (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4)
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hη : ∀ f, η (x (pair f).1 ∘ (pair f).2.succAbove) = η (x f.1 ∘ f.2.succAbove)) :
    ∑ j, ε j • ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • η (x j ∘ i.succAbove) = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (f := fun j (i : Fin 4) =>
    (ε j * (-1) ^ (i : ℕ)) • η (x j ∘ i.succAbove))]
  refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
    (fun _ _ => Finset.mem_univ _) fun f _ => hpair f
  · rw [hsign f, hη f, neg_smul, add_neg_cancel]
  · have h := hsign f
    rw [he] at h
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_smul]

namespace BallSystem

variable {G H P M X Y : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousConstSMul G Y] (S : BallSystem G H P) (π : C(H, M))
  (Q : TupleSystem G X)

/-- **The cycle of decorated tetrahedra has the value of the developed chain.** -/
theorem tupleCycle_eq_value_push (hfree : ∀ (g : G) (x : H), g • x = x → g = 1)
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (v : P → X)
    (hv : ∀ (g : G) p, v (g • p) = g • v p)
    (F : C(H, Y)) (hF : ∀ (g : G) x, F (g • x) = g • F x) (q : Y → X)
    (hball : ∀ p, ∀ x ∈ S.ball p, q (F x) = v p)
    {T : ℕ → Type*} [∀ n, AddCommGroup (T n)] [∀ n, DistribMulAction G (T n)]
    {δ : ∀ n, T (n + 1) →+ T n} {ε' : T 0 →+ ℤ}
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε' t = 0 → ∃ u, δ 0 u = t)
    (e : ∀ k, SChain Y k →+ T k)
    (he : ∀ k (g : G) (σ : C(Splx k, Y)), e k (single (g • σ) 1) = g • e k (single σ 1))
    (hed : ∀ k (σ : C(Splx (k + 1), Y)),
      δ k (e (k + 1) (single σ 1)) = e k (sbdry Y k (single σ 1)))
    (point : X → T 0) (hpoint : ∀ (g : G) y, point (g • y) = g • point y)
    (hpointε : ∀ y, ε' (point y) = 1)
    (he₀ : ∀ σ : C(Splx 0, Y), e 0 (single σ 1) = point (q (σ (stdSimplex.vertex 0))))
    (he₁ : ∀ k (σ : C(Splx (k + 1), Y)), (∀ s t, q (σ s) = q (σ t)) →
      e (k + 1) (single σ 1) = 0)
    (ψ : ∀ k, Q.Simplex k → T k)
    (hψ : IsChainMap (G := G) (fun k x => Q.boundary k (single x 1)) δ ψ)
    (hψ₀ : ∀ y, ψ 0 ⟨fun _ => y, Q.single_mem y⟩ = point y)
    {A : Type*} [AddCommGroup A] (V : T 3 →+ A)
    (hV : ∀ (g : G) t, V (g • t) = V t) (hVδ : ∀ t, V (δ 3 t) = 0)
    (R : (Fin 4 → X) → A) (η : (Fin 3 → X) → A) (hη : ∀ (g : G) y, η (g • y) = η y)
    (hR : ∀ x : Q.Simplex 3, V (ψ 3 x) =
      R x.1 + ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • η (x.1 ∘ i.succAbove))
    {ι : Type*} [Fintype ι] (σ : ι → C(Splx 3, S.Hat)) (x : ι → Fin 4 → X) (ε : ι → ℤ)
    (pair : ι × Fin 4 → ι × Fin 4) (hcell : ∀ j, S.IsTupleCell Q v (σ j) (x j))
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : ∀ f, ∃ g : G, g • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
        (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2) ∧
      g • (x f.1 ∘ f.2.succAbove) = x (pair f).1 ∘ (pair f).2.succAbove)
    (z : SChain H 3)
    (hz : ∀ W : SChain M 3 →ₗ[ℤ] A,
      (∀ c : SChain M 3, (∀ τ ∈ c.support, range τ ⊆ S.ends π) → W c = 0) →
      (∀ b : SChain M 4, W (sbdry M 3 b) = 0) →
      mapDomain (Quotient.mk'' : C(Splx 2, S.Hat) →
          MulAction.orbitRel.Quotient G C(Splx 2, S.Hat))
            (sbdry S.Hat 2 (∑ j, single (σ j) (ε j))) = 0 →
      W (push π 3 z) = W (S.project π 3 (S.toRelative 3 (∑ j, single (σ j) (ε j))))) :
    ∑ j, ε j • R (x j) = V (e 3 (push F 3 z)) := by
  obtain ⟨Φ, hΦ, hΦinl, hΦinr⟩ :=
    S.exists_pushChainMap F hF q v hv hball e he hed point hpoint he₀ he₁
  have hΦε : ∀ s, ε' (Φ 0 s) = 1 := fun s => by
    rcases s with σ | ⟨p, -⟩
    · rw [hΦinl, he₀, hpointε]
    · exact (congrArg ε' (hΦinr p)).trans (hpointε _)
  have hψε : ∀ y : Q.Simplex 0, ε' (ψ 0 y) = 1 := fun y => by
    rw [show y = ⟨fun _ => y.1 0, Q.single_mem _⟩ from
      Subtype.ext (funext fun i => congrArg y.1 (Fin.fin_one_eq_zero i)), hψ₀, hpointε]
  obtain ⟨W, hWe, hWb, hWp, hW⟩ := S.exists_tupleCycle_value_of_chainMap π Q hfree hπ hsurj hfib
    v hv hδ hexact hexact₀ Φ hΦ hΦε ψ hψ hψε (fun p => (hψ₀ _).trans (hΦinr p).symm) V hV hVδ
  obtain ⟨h₁, h₂⟩ := hW ι σ x ε pair hcell hpair hsign hglue
  have hsum : ∑ j, ε j • R (x j) = ∑ j, ε j • V (ψ 3 ⟨x j, (hcell j).mem⟩) := by
    simp only [hR, smul_add, Finset.sum_add_distrib]
    rw [sum_tupleFace_eq_zero η x ε pair hpair hsign (fun f => by
      obtain ⟨g, -, hg⟩ := hglue f
      rw [← hg, hη]), add_zero]
  rw [hsum, h₁ fun j => (hcell j).mem, ← hz W hWe hWb h₂]
  clear hsum h₁ hz
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single τ m =>
    rw [← smul_single_one, map_smul, map_smul, map_smul, map_zsmul, map_zsmul]
    congr 1
    rw [push_single, push_single]
    by_cases h : ∀ p, ¬ range τ ⊆ S.ball p
    · have := hWp (single (.inl ⟨τ, h⟩) 1)
      rw [linearCombination_single, one_smul, hΦinl, project, linearCombination_single,
        one_smul] at this
      exact this
    · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 h
      rw [he₁ 2 (F.comp τ) fun s t =>
        (hball p _ (hp ⟨s, rfl⟩)).trans (hball p _ (hp ⟨t, rfl⟩)).symm, map_zero]
      refine hWe _ fun τ' hτ' => ?_
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ')]
      rintro _ ⟨t, rfl⟩
      exact ⟨τ t, mem_iUnion.2 ⟨p, hp ⟨t, rfl⟩⟩, rfl⟩

end BallSystem

end CuspChains

end
