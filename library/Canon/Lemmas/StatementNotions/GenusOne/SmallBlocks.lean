/-
The twisted cocentre of an algebra with small blocks.
-/
import Canon.Lemmas.RingTheory.SimpleModuleBaseChange
import Canon.Lemmas.StatementNotions.GenusOne.Trace
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# The twisted cocentre of an algebra with small blocks

A finite-dimensional algebra over an algebraically closed field is a product of matrix algebras if
it has many blocks and no small modules. An automorphism that keeps a block is inner on it, so the
quotient of the block by the twisted commutators is a line.

## Main result

* `StatementNotions.GenusOne.finrank_twistedCocentre_le`
-/

open Module

universe u

namespace StatementNotions.GenusOne

/-- The image of a matrix block that the automorphism fixes is at most a line. -/
private theorem exists_forall_mkQ_mem_span {k F V : Type*} [Field k] [Ring F] [Algebra k F]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V] {e : F}
    (he : ∀ a, e * a = a * e) {θ : F →ₐ[k] F} (hθ : θ e = e) {ρ : F →ₐ[k] End k V}
    (hρ : Function.Surjective ρ) (hρe : ∀ a, ρ a = 0 ↔ e * a = 0) :
    ∃ c, ∀ a, (twistedCommutators k (θ : F →+* F)).mkQ (e * a) ∈ Submodule.span k {c} := by
  obtain ⟨s, hs⟩ := ρ.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hρ)
  have hs (f : End k V) : ρ (s f) = f := LinearMap.congr_fun hs f
  have hs₁ (a : F) : e * s (ρ a) = e * a := by
    rw [← sub_eq_zero, ← mul_sub, ← hρe, map_sub, hs, sub_self]
  have hθ₁ (a : F) : ρ (θ (s (ρ a))) = ρ (θ a) := by
    rw [← sub_eq_zero, ← map_sub, hρe, mul_sub, sub_eq_zero]
    simpa [hθ] using congrArg θ (hs₁ a)
  let θ' : End k V →ₐ[k] End k V :=
    .ofLinearMap (ρ.toLinearMap ∘ₗ θ.toLinearMap ∘ₗ s)
      (by simpa using hθ₁ 1)
      (fun f g => by simpa [hs] using hθ₁ (s f * s g))
  have : IsSimpleRing (End k V) := by
    have := (finBasis k V).index_nonempty
    exact .of_ringEquiv (algEquivMatrix (finBasis k V)).symm.toRingEquiv inferInstance
  obtain ⟨u, hu⟩ := (AlgEquiv.ofBijective θ' θ'.bijective).eq_linearEquivConjAlgEquiv
  have hu (f : End k V) (v : V) : θ' f v = u (f (u.symm v)) :=
    LinearMap.congr_fun (AlgEquiv.congr_fun hu f) v
  let π : End k V →ₗ[k] _ :=
    (twistedCommutators k (θ : F →+* F)).mkQ ∘ₗ LinearMap.mulLeft k e ∘ₗ s
  have hπ (a : F) : π (ρ a) = (twistedCommutators k (θ : F →+* F)).mkQ (e * a) :=
    congrArg _ (hs₁ a)
  have hcomm (f g : End k V) : π (θ' f * g) = π (g * f) := by
    have h₁ : θ' f * g = ρ (θ (s f) * s g) := by simp [θ', hs]
    have h₂ : g * f = ρ (s g * s f) := by simp [hs]
    rw [h₁, h₂, hπ, hπ, ← mul_assoc, he, mul_assoc, ← mul_assoc e]
    exact mkQ_mul_comm k (θ : F →+* F) _ _
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨g, hg⟩ := Projective.exists_dual_eq_one k hw
  refine ⟨π (.smulRight (g ∘ₗ u) w), fun a => ?_⟩
  have hπ₁ (f : Dual k V) (v : V) : π (.smulRight f v) =
      f (u.symm v) • π (.smulRight (g ∘ₗ u) w) := by
    have h₁ : LinearMap.smulRight f v =
        θ' (.smulRight (g ∘ₗ u.toLinearMap) (u.symm v)) * .smulRight f w :=
      LinearMap.ext fun x => by simp [hu, hg]
    rw [h₁, hcomm, ← map_smul]
    exact congrArg π (LinearMap.ext fun x => by simp [smul_smul, mul_comm])
  have h₁ : ρ a = ∑ i, .smulRight ((finBasis k V).coord i) (ρ a (finBasis k V i)) :=
    (finBasis k V).ext fun i => by simp [Finsupp.single_apply]
  rw [← hπ, h₁, map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_span_singleton.2 ⟨_, (hπ₁ _ _).symm⟩

/-- A central idempotent that is not zero acts as the identity on a simple module. -/
private theorem exists_isSimpleModule {F : Type*} [Ring F] {e : F} (he : ∀ a, e * a = a * e)
    (he₀ : e ≠ 0) (he₁ : e * e = e) :
    ∃ I : Ideal F, IsSimpleModule F (F ⧸ I) ∧ ∀ x : F ⧸ I, e • x = x := by
  obtain ⟨I, hI, h⟩ := Ideal.exists_le_maximal (Ideal.span {1 - e}) fun h => he₀ <| by
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one _).1 h)
    rw [← one_mul e, ← hf, mul_assoc, sub_mul, one_mul, he₁, sub_self, mul_zero]
  refine ⟨I, isSimpleModule_iff_isCoatom.2 hI.out, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I x
  refine ((Submodule.Quotient.eq I).2 (?_ : x - e * x ∈ I)).symm
  rw [he, ← mul_one_sub]
  exact I.mul_mem_left x (h (Ideal.mem_span_singleton_self _))

/-- **The twisted cocentre of an algebra with small blocks**: its dimension is at most the number
of the blocks that the automorphism fixes. -/
theorem finrank_twistedCocentre_le {k F : Type u} [Field k] [IsAlgClosed k] [Ring F] [Algebra k F]
    [Module.Finite k F] {β : Type*} [Fintype β] {e : β → F} (he : ∀ b a, e b * a = a * e b)
    (he₀ : ∀ b, e b ≠ 0) (he₁ : ∑ b, e b = 1) (he₂ : ∀ b b', b ≠ b' → e b * e b' = 0) {d : ℕ}
    (hd : ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V],
      (F →ₐ[k] Module.End k V) → d ≤ finrank k V)
    (hF : finrank k F ≤ d ^ 2 * Fintype.card β) (θ : F →ₐ[k] F) {v : β → β}
    (hθ : ∀ b, θ (e b) = e (v b)) :
    finrank k (F ⧸ twistedCommutators k (θ : F →+* F)) ≤ Nat.card {b // v b = b} := by
  classical
  have he₃ (b : β) : e b * e b = e b := by
    conv_rhs => rw [← mul_one (e b), ← he₁, Finset.mul_sum]
    exact (Finset.sum_eq_single b (fun b' _ h => he₂ b b' h.symm) (by simp)).symm
  choose I hI hI₁ using fun b => exists_isSimpleModule (he b) (he₀ b) (he₃ b)
  let ρ (b : β) : F →ₐ[k] End k (F ⧸ I b) := Algebra.lsmul k k (F ⧸ I b)
  have hρ (b : β) : Function.Surjective (ρ b) := fun g => by
    obtain ⟨a, ha⟩ := IsSimpleModule.exists_smul_eq_of_end_eq_smul (A := F) (fun φ => by
      obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 φ
      exact ⟨c, fun _ => rfl⟩) g
    exact ⟨a, LinearMap.ext ha⟩
  have hρ₁ (b : β) (a : F) : ρ b (e b * a) = ρ b a :=
    LinearMap.ext fun x => (mul_smul (e b) a x).trans (hI₁ b _)
  have hρ₂ {b b' : β} (h : b ≠ b') (a : F) : ρ b (e b' * a) = 0 := by
    rw [← hρ₁, ← mul_assoc, he₂ b b' h, zero_mul, map_zero]
  let Φ : F →ₗ[k] ∀ b, F ⧸ I b →ₗ[k] F ⧸ I b := LinearMap.pi fun b => (ρ b).toLinearMap
  have hΦ : Function.Surjective Φ := fun g => by
    choose a ha using fun b => hρ b (g b)
    refine ⟨∑ b, e b * a b, funext fun b => ?_⟩
    change ρ b (∑ b', e b' * a b') = _
    rw [map_sum, Finset.sum_eq_single b (fun b' _ h => hρ₂ h.symm _) (by simp), hρ₁, ha]
  have hΦ₁ : finrank k F = finrank k (∀ b, F ⧸ I b →ₗ[k] F ⧸ I b) := by
    refine le_antisymm (hF.trans ?_) (LinearMap.finrank_le_finrank_of_surjective hΦ)
    rw [finrank_pi_fintype, mul_comm, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.card_nsmul_le_sum _ _ _ fun b _ => ?_
    have := IsSimpleModule.nontrivial F (F ⧸ I b)
    rw [pow_two]
    exact (Nat.mul_le_mul (hd _ (ρ b)) (hd _ (ρ b))).trans_eq (finrank_linearMap k k _ _).symm
  have hΦ₂ : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := F)
      (V₂ := ∀ b, F ⧸ I b →ₗ[k] F ⧸ I b) hΦ₁).2 hΦ
  have hρe (b : β) (a : F) : ρ b a = 0 ↔ e b * a = 0 := by
    refine ⟨fun h => hΦ₂ (funext fun b' => ?_), fun h => by rw [← hρ₁, h, map_zero]⟩
    change ρ b' (e b * a) = ρ b' 0
    obtain rfl | hb := eq_or_ne b' b
    · rw [hρ₁, h, map_zero]
    · rw [hρ₂ hb, map_zero]
  choose c hc using fun b : {b // v b = b} =>
    have := IsSimpleModule.nontrivial F (F ⧸ I b)
    exists_forall_mkQ_mem_span (he b) ((hθ b).trans (congrArg e b.2)) (hρ b) (hρe b)
  have h : Submodule.span k (Set.range c) = ⊤ := top_unique fun q _ => by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [← one_mul a, ← he₁, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : v b = b
    · exact Submodule.span_mono (by simp) (hc ⟨b, hb⟩ a)
    · have h := mkQ_mul_comm k (θ : F →+* F) (e b) (e b * a)
      rw [RingHom.coe_coe, hθ, ← mul_assoc, he₂ _ _ hb, zero_mul, map_zero, ← he, ← mul_assoc,
        he₃] at h
      exact h ▸ zero_mem _
  rw [Nat.card_eq_fintype_card, ← finrank_top, ← h]
  exact finrank_range_le_card c

end StatementNotions.GenusOne
