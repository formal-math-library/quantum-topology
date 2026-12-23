import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SumMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange

/-!
# Exchanges in the two summands of a connected sum

Surgery along tubes off the discs in the two summands of a connected sum gives the connected sum
of the results.

## Main results

* `Canon.IsSurgeryExchange.exists_connectedSum`
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M₁ M₂ M N₁ N₂ N : Type*}
  [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [IsManifold (𝓡 3) ∞ M₂]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]
  [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] [IsManifold (𝓡 3) ∞ N₂]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o₁ : ManifoldOrientation (𝓡 3) M₁} {o₂ : ManifoldOrientation (𝓡 3) M₂}
  {o : ManifoldOrientation (𝓡 3) M} {p₁ : ManifoldOrientation (𝓡 3) N₁}
  {p₂ : ManifoldOrientation (𝓡 3) N₂} {p : ManifoldOrientation (𝓡 3) N}
  {i : EuclideanSpace ℝ (Fin 3) → M₁} {j : EuclideanSpace ℝ (Fin 3) → M₂}
  {θ₁ : puncturedAt (𝓡 3) (i 0) → M} {θ₂ : puncturedAt (𝓡 3) (j 0) → M}
  {i' : EuclideanSpace ℝ (Fin 3) → N₁} {j' : EuclideanSpace ℝ (Fin 3) → N₂}
  {φ₁ : puncturedAt (𝓡 3) (i' 0) → N} {φ₂ : puncturedAt (𝓡 3) (j' 0) → N}
  {n m : ℕ} {τ₁ : Fin n → ℝ × ℂ → M₁} {σ₁ : Fin n → ℝ × ℂ → N₁} {f₁ : M₁ → N₁}
  {τ₂ : Fin m → ℝ × ℂ → M₂} {σ₂ : Fin m → ℝ × ℂ → N₂} {f₂ : M₂ → N₂}

namespace IsSurgeryExchange

/-- An exchange off a disc carries nothing else into the image of the disc, and its new tubes miss
that image. -/
theorem mem_disc_imp (g : IsSurgeryExchange o₁ p₁ τ₁ σ₁ f₁)
    (d : ∀ k q, τ₁ k q ∉ i '' closedBall 0 1) (e : EqOn (f₁ ∘ i) i' (closedBall 0 1)) :
    (∀ x ∉ tubeCores τ₁, f₁ x ∈ i' '' closedBall 0 1 → x ∈ i '' closedBall 0 1) ∧
      ∀ k q, σ₁ k q ∉ i' '' closedBall 0 1 := by
  have hi : ∀ v ∈ closedBall (0 : E) 1, i v ∉ tubeCores τ₁ := fun v hv hm => by
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
    exact d k (t, 0) ⟨v, hv, ht.symm⟩
  refine ⟨fun x hx ⟨v, hv, hvx⟩ => ⟨v, hv, g.injOn (hi v hv) hx ((e hv).trans hvx)⟩,
    fun k q ⟨v, hv, hvq⟩ => ?_⟩
  have hfv : f₁ (i v) = σ₁ k q := (e hv).trans hvq
  by_cases hq : q.2 = 0
  · exact g.notMem_tubeCores (hi v hv)
      (mem_iUnion.2 ⟨k, q.1, hfv ▸ congrArg (σ₁ k) (Prod.ext rfl hq.symm : (q.1, (0 : ℂ)) = q)⟩)
  · obtain ⟨r, hr, hqr⟩ := g.exists_eq k hq
    have hr' : τ₁ k r ∉ tubeCores τ₁ := fun hm => hr (g.source_tubes.mem_tubeCores_iff.1 hm)
    exact d k r ⟨v, hv, g.injOn (hi v hv) hr' (hfv.trans hqr)⟩

/-- Exchanges off the discs in both summands give an exchange in the sum. -/
theorem exists_connectedSum [T2Space M₁] [T2Space M₂]
    (g₁ : IsSurgeryExchange o₁ p₁ τ₁ σ₁ f₁) (g₂ : IsSurgeryExchange o₂ p₂ τ₂ σ₂ f₂)
    (h : IsOrientedConnectedSumBy o₁ o₂ o i j θ₁ θ₂)
    (h' : IsOrientedConnectedSumBy p₁ p₂ p i' j' φ₁ φ₂)
    (d₁ : ∀ k q, τ₁ k q ∉ i '' closedBall 0 1) (e₁ : EqOn (f₁ ∘ i) i' (closedBall 0 1))
    (d₂ : ∀ k q, τ₂ k q ∉ j '' closedBall 0 1) (e₂ : EqOn (f₂ ∘ j) j' (closedBall 0 1))
    {Θ₁ : M₁ → M} (hΘ₁ : ∀ a : puncturedAt (𝓡 3) (i 0), Θ₁ a = θ₁ a)
    {Θ₂ : M₂ → M} (hΘ₂ : ∀ b : puncturedAt (𝓡 3) (j 0), Θ₂ b = θ₂ b) :
    ∃ (S : Fin (n + m) → ℝ × ℂ → N) (F : M → N),
      IsSurgeryExchange o p (Fin.append (fun k => Θ₁ ∘ τ₁ k) fun k => Θ₂ ∘ τ₂ k) S F ∧
      (∀ a : puncturedAt (𝓡 3) (i 0), (a : M₁) ∉ tubeCores τ₁ →
        ∃ ha : f₁ a ∈ puncturedAt (𝓡 3) (i' 0), F (θ₁ a) = φ₁ ⟨f₁ a, ha⟩) ∧
      ∀ b : puncturedAt (𝓡 3) (j 0), (b : M₂) ∉ tubeCores τ₂ →
        ∃ hb : f₂ b ∈ puncturedAt (𝓡 3) (j' 0), F (θ₂ b) = φ₂ ⟨f₂ b, hb⟩ := by
  classical
  have h0 : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  obtain ⟨b₁, s₁⟩ := g₁.mem_disc_imp d₁ e₁
  obtain ⟨b₂, s₂⟩ := g₂.mem_disc_imp d₂ e₂
  obtain ⟨F, hF₁, hF₂⟩ := h.exists_sumMap h' g₁.source_tubes.isOpen_compl_tubeCores
    (fun x hx => ⟨g₁.isLocalDiffeomorphAt x hx, g₁.preservesOrientationAt hx⟩) e₁ b₁
    g₂.source_tubes.isOpen_compl_tubeCores
    (fun x hx => ⟨g₂.isLocalDiffeomorphAt x hx, g₂.preservesOrientationAt hx⟩) e₂ b₂
  have t₁ : ∀ k q, τ₁ k q ∈ puncturedAt (𝓡 3) (i 0) := fun k q e => d₁ k q ⟨0, h0, e.symm⟩
  have t₂ : ∀ k q, τ₂ k q ∈ puncturedAt (𝓡 3) (j 0) := fun k q e => d₂ k q ⟨0, h0, e.symm⟩
  have u₁ : ∀ k q, σ₁ k q ∈ puncturedAt (𝓡 3) (i' 0) := fun k q e => s₁ k q ⟨0, h0, e.symm⟩
  have u₂ : ∀ k q, σ₂ k q ∈ puncturedAt (𝓡 3) (j' 0) := fun k q e => s₂ k q ⟨0, h0, e.symm⟩
  have : Nonempty N := ⟨φ₁ ⟨i' (EuclideanSpace.single 0 1), fun e => by
    simpa using h'.disc₁.isOpenEmbedding.injective (mem_singleton_iff.1 e)⟩⟩
  let G₁ : N₁ → N := fun c => if hc : c = i' 0 then Classical.arbitrary N else φ₁ ⟨c, hc⟩
  let G₂ : N₂ → N := fun c => if hc : c = j' 0 then Classical.arbitrary N else φ₂ ⟨c, hc⟩
  have hG₁ : ∀ c : puncturedAt (𝓡 3) (i' 0), G₁ c = φ₁ c := fun c => dif_neg c.2
  have hG₂ : ∀ c : puncturedAt (𝓡 3) (j' 0), G₂ c = φ₂ c := fun c => dif_neg c.2
  have pT₁ := h.isOpenPush₁ hΘ₁
  have pT₂ := h.isOpenPush₂ hΘ₂
  have pS₁ := h'.isOpenPush₁ hG₁
  have pS₂ := h'.isOpenPush₂ hG₂
  have hT : IsTubeSystem (Fin.append (fun k => Θ₁ ∘ τ₁ k) fun k => Θ₂ ∘ τ₂ k) := by
    refine (g₁.source_tubes.comp (U := {i 0}ᶜ) t₁ pT₁.isLocalDiffeomorphAt pT₁.injOn).append
      (g₂.source_tubes.comp (U := {j 0}ᶜ) t₂ pT₂.isLocalDiffeomorphAt pT₂.injOn)
      fun k l => disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨r, e⟩
    obtain ⟨u, hu, t, ht, hq, -⟩ := (h.eq_iff ⟨_, t₁ k q⟩ ⟨_, t₂ l r⟩).1
      ((hΘ₁ _).symm.trans (e.symm.trans (hΘ₂ ⟨_, t₂ l r⟩)))
    exact d₁ k q ⟨_, by
      rw [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hu ht.1.le]; exact ht.2.le, hq.symm⟩
  have hS : IsTubeSystem (Fin.append (fun k => G₁ ∘ σ₁ k) fun k => G₂ ∘ σ₂ k) := by
    refine (g₁.target_tubes.comp (U := {i' 0}ᶜ) u₁ pS₁.isLocalDiffeomorphAt pS₁.injOn).append
      (g₂.target_tubes.comp (U := {j' 0}ᶜ) u₂ pS₂.isLocalDiffeomorphAt pS₂.injOn)
      fun k l => disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨r, e⟩
    obtain ⟨u, hu, t, ht, hq, -⟩ := (h'.eq_iff ⟨_, u₁ k q⟩ ⟨_, u₂ l r⟩).1
      ((hG₁ _).symm.trans (e.symm.trans (hG₂ ⟨_, u₂ l r⟩)))
    exact s₁ k q ⟨_, by
      rw [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hu ht.1.le]; exact ht.2.le, hq.symm⟩
  -- a point of a summand is on a core of the sum exactly if it is on one of the summand
  have hball : ∀ {u : E}, u ∈ sphere (0 : E) 1 → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      t • u ∈ closedBall (0 : E) 1 := fun hu t ht => by
    rw [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hu ht.1]; exact ht.2
  have hcT₁ : ∀ a : puncturedAt (𝓡 3) (i 0),
      θ₁ a ∈ tubeCores (Fin.append (fun k => Θ₁ ∘ τ₁ k) fun k => Θ₂ ∘ τ₂ k) ↔
        (a : M₁) ∈ tubeCores τ₁ := fun a => by
    rw [tubeCores_append]
    refine ⟨?_, fun ha => ?_⟩
    · rintro (hm | hm) <;> obtain ⟨k, t, e⟩ := mem_iUnion.1 hm
      · exact mem_iUnion.2 ⟨k, t, congrArg Subtype.val
          (h.injective₁ (a₁ := ⟨_, t₁ k (t, 0)⟩) ((hΘ₁ ⟨_, t₁ k (t, 0)⟩).symm.trans e))⟩
      · obtain ⟨u, hu, s, hs, -, hb⟩ := (h.eq_iff a ⟨_, t₂ k (t, 0)⟩).1
          (e.symm.trans (hΘ₂ ⟨_, t₂ k (t, 0)⟩))
        exact absurd ⟨_, hball hu ⟨by linarith [hs.2], by linarith [hs.1]⟩, hb.symm⟩
          (d₂ k (t, 0))
    · obtain ⟨k, t, e⟩ := mem_iUnion.1 ha
      exact .inl (mem_iUnion.2 ⟨k, t, (congrArg Θ₁ e).trans (hΘ₁ a)⟩)
  have hcT₂ : ∀ b : puncturedAt (𝓡 3) (j 0),
      θ₂ b ∈ tubeCores (Fin.append (fun k => Θ₁ ∘ τ₁ k) fun k => Θ₂ ∘ τ₂ k) ↔
        (b : M₂) ∈ tubeCores τ₂ := fun b => by
    rw [tubeCores_append]
    refine ⟨?_, fun hb => ?_⟩
    · rintro (hm | hm) <;> obtain ⟨k, t, e⟩ := mem_iUnion.1 hm
      · obtain ⟨u, hu, s, hs, ha, -⟩ := (h.eq_iff ⟨_, t₁ k (t, 0)⟩ b).1
          ((hΘ₁ ⟨_, t₁ k (t, 0)⟩).symm.trans e)
        exact absurd ⟨_, hball hu (Ioo_subset_Icc_self hs), ha.symm⟩ (d₁ k (t, 0))
      · exact mem_iUnion.2 ⟨k, t, congrArg Subtype.val
          (h.injective₂ (a₁ := ⟨_, t₂ k (t, 0)⟩) ((hΘ₂ ⟨_, t₂ k (t, 0)⟩).symm.trans e))⟩
    · obtain ⟨k, t, e⟩ := mem_iUnion.1 hb
      exact .inr (mem_iUnion.2 ⟨k, t, (congrArg Θ₂ e).trans (hΘ₂ b)⟩)
  have hcS₁ : ∀ c : puncturedAt (𝓡 3) (i' 0),
      φ₁ c ∈ tubeCores (Fin.append (fun k => G₁ ∘ σ₁ k) fun k => G₂ ∘ σ₂ k) ↔
        (c : N₁) ∈ tubeCores σ₁ := fun c => by
    rw [tubeCores_append]
    refine ⟨?_, fun hc => ?_⟩
    · rintro (hm | hm) <;> obtain ⟨k, t, e⟩ := mem_iUnion.1 hm
      · exact mem_iUnion.2 ⟨k, t, congrArg Subtype.val
          (h'.injective₁ (a₁ := ⟨_, u₁ k (t, 0)⟩) ((hG₁ ⟨_, u₁ k (t, 0)⟩).symm.trans e))⟩
      · obtain ⟨u, hu, s, hs, -, hb⟩ := (h'.eq_iff c ⟨_, u₂ k (t, 0)⟩).1
          (e.symm.trans (hG₂ ⟨_, u₂ k (t, 0)⟩))
        exact absurd ⟨_, hball hu ⟨by linarith [hs.2], by linarith [hs.1]⟩, hb.symm⟩
          (s₂ k (t, 0))
    · obtain ⟨k, t, e⟩ := mem_iUnion.1 hc
      exact .inl (mem_iUnion.2 ⟨k, t, (congrArg G₁ e).trans (hG₁ c)⟩)
  have hcS₂ : ∀ c : puncturedAt (𝓡 3) (j' 0),
      φ₂ c ∈ tubeCores (Fin.append (fun k => G₁ ∘ σ₁ k) fun k => G₂ ∘ σ₂ k) ↔
        (c : N₂) ∈ tubeCores σ₂ := fun c => by
    rw [tubeCores_append]
    refine ⟨?_, fun hc => ?_⟩
    · rintro (hm | hm) <;> obtain ⟨k, t, e⟩ := mem_iUnion.1 hm
      · obtain ⟨u, hu, s, hs, ha, -⟩ := (h'.eq_iff ⟨_, u₁ k (t, 0)⟩ c).1
          ((hG₁ ⟨_, u₁ k (t, 0)⟩).symm.trans e)
        exact absurd ⟨_, hball hu (Ioo_subset_Icc_self hs), ha.symm⟩ (s₁ k (t, 0))
      · exact mem_iUnion.2 ⟨k, t, congrArg Subtype.val
          (h'.injective₂ (a₁ := ⟨_, u₂ k (t, 0)⟩) ((hG₂ ⟨_, u₂ k (t, 0)⟩).symm.trans e))⟩
    · obtain ⟨k, t, e⟩ := mem_iUnion.1 hc
      exact .inr (mem_iUnion.2 ⟨k, t, (congrArg G₂ e).trans (hG₂ c)⟩)
  have hcases : ∀ x ∈ (tubeCores (Fin.append (fun k => Θ₁ ∘ τ₁ k) fun k => Θ₂ ∘ τ₂ k))ᶜ,
      (∃ a, θ₁ a = x ∧ (a : M₁) ∉ tubeCores τ₁) ∨ ∃ b, θ₂ b = x ∧ (b : M₂) ∉ tubeCores τ₂ :=
    fun x hx => (h.exists_eq x).imp
      (fun ⟨a, e⟩ => ⟨a, e, fun hm => hx (e ▸ (hcT₁ a).2 hm)⟩)
      fun ⟨b, e⟩ => ⟨b, e, fun hm => hx (e ▸ (hcT₂ b).2 hm)⟩
  have hcross : ∀ (a : puncturedAt (𝓡 3) (i 0)) (b : puncturedAt (𝓡 3) (j 0)),
      (a : M₁) ∉ tubeCores τ₁ → (b : M₂) ∉ tubeCores τ₂ →
      F (θ₁ a) = F (θ₂ b) → θ₁ a = θ₂ b := fun a b ha hb e => by
    obtain ⟨ha', hea⟩ := (hF₁ a ha).1
    obtain ⟨hb', heb⟩ := (hF₂ b hb).1
    rw [hea, heb] at e
    obtain ⟨u, hu, t, ht, hau, hbu⟩ := (h'.eq_iff _ _).1 e
    refine (h.eq_iff a b).2 ⟨u, hu, t, ht, ?_, ?_⟩
    · obtain ⟨v, hv, hva⟩ := b₁ a ha ⟨_, hball hu (Ioo_subset_Icc_self ht), hau.symm⟩
      rw [← hva]
      exact congrArg i (h'.disc₁.isOpenEmbedding.injective
        ((e₁ hv).symm.trans ((congrArg f₁ hva).trans hau)))
    · obtain ⟨v, hv, hvb⟩ := b₂ b hb
        ⟨_, hball hu ⟨by linarith [ht.2], by linarith [ht.1]⟩, hbu.symm⟩
      rw [← hvb]
      exact congrArg j (h'.disc₂.isOpenEmbedding.injective
        ((e₂ hv).symm.trans ((congrArg f₂ hvb).trans hbu)))
  refine ⟨_, F, ⟨hT, hS, fun x hx => ?_, fun x hx y hy e => ?_, subset_antisymm ?_ ?_,
    fun x hx => ?_, fun k t u r hr => ?_⟩, fun a ha => (hF₁ a ha).1, fun b hb => (hF₂ b hb).1⟩
  · rcases hcases x hx with ⟨a, rfl, ha⟩ | ⟨b, rfl, hb⟩
    exacts [(hF₁ a ha).2.1, (hF₂ b hb).2.1]
  · rcases hcases x hx with ⟨a, rfl, ha⟩ | ⟨b, rfl, hb⟩ <;>
      rcases hcases y hy with ⟨a', rfl, ha'⟩ | ⟨b', rfl, hb'⟩
    · obtain ⟨_, hea⟩ := (hF₁ a ha).1
      obtain ⟨_, hea'⟩ := (hF₁ a' ha').1
      rw [hea, hea'] at e
      exact congrArg θ₁ (Subtype.ext (g₁.injOn ha ha' (congrArg Subtype.val (h'.injective₁ e))))
    · exact hcross a b' ha hb' e
    · exact (hcross a' b ha' hb e.symm).symm
    · obtain ⟨_, heb⟩ := (hF₂ b hb).1
      obtain ⟨_, heb'⟩ := (hF₂ b' hb').1
      rw [heb, heb'] at e
      exact congrArg θ₂ (Subtype.ext (g₂.injOn hb hb' (congrArg Subtype.val (h'.injective₂ e))))
  · rintro _ ⟨x, hx, rfl⟩ hm
    rcases hcases x hx with ⟨a, rfl, ha⟩ | ⟨b, rfl, hb⟩
    · obtain ⟨_, hea⟩ := (hF₁ a ha).1
      exact g₁.notMem_tubeCores ha ((hcS₁ _).1 (hea ▸ hm))
    · obtain ⟨_, heb⟩ := (hF₂ b hb).1
      exact g₂.notMem_tubeCores hb ((hcS₂ _).1 (heb ▸ hm))
  · intro y hy
    rcases h'.exists_eq y with ⟨⟨c, hc⟩, rfl⟩ | ⟨⟨c, hc⟩, rfl⟩
    · obtain ⟨a, ha, hac⟩ := g₁.image_compl.superset fun hm => hy ((hcS₁ ⟨c, hc⟩).2 hm)
      have ha0 : a ∈ puncturedAt (𝓡 3) (i 0) := fun e => hc (mem_singleton_iff.2
        (hac.symm.trans ((congrArg f₁ (mem_singleton_iff.1 e)).trans (e₁ h0))))
      obtain ⟨_, hea⟩ := (hF₁ ⟨a, ha0⟩ ha).1
      exact ⟨θ₁ ⟨a, ha0⟩, fun hm => ha ((hcT₁ _).1 hm),
        hea.trans (congrArg φ₁ (Subtype.ext hac))⟩
    · obtain ⟨b, hb, hbc⟩ := g₂.image_compl.superset fun hm => hy ((hcS₂ ⟨c, hc⟩).2 hm)
      have hb0 : b ∈ puncturedAt (𝓡 3) (j 0) := fun e => hc (mem_singleton_iff.2
        (hbc.symm.trans ((congrArg f₂ (mem_singleton_iff.1 e)).trans (e₂ h0))))
      obtain ⟨_, heb⟩ := (hF₂ ⟨b, hb0⟩ hb).1
      exact ⟨θ₂ ⟨b, hb0⟩, fun hm => hb ((hcT₂ _).1 hm),
        heb.trans (congrArg φ₂ (Subtype.ext hbc))⟩
  · rcases hcases x hx with ⟨a, rfl, ha⟩ | ⟨b, rfl, hb⟩
    exacts [(hF₁ a ha).2.2, (hF₂ b hb).2.2]
  · induction k using Fin.addCases with
    | left k =>
      simp only [Fin.append_left, comp_apply]
      have hk : τ₁ k (u, r * unitPoint t) ∉ tubeCores τ₁ := fun hm =>
        mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
          (g₁.source_tubes.mem_tubeCores_iff.1 hm)
      obtain ⟨hm, he⟩ := (hF₁ ⟨_, t₁ k _⟩ hk).1
      rw [hΘ₁ ⟨_, t₁ k _⟩, he, g₁.exchange k t u r hr]
      exact hG₁ ⟨_, hm⟩
    | right k =>
      simp only [Fin.append_right, comp_apply]
      have hk : τ₂ k (u, r * unitPoint t) ∉ tubeCores τ₂ := fun hm =>
        mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
          (g₂.source_tubes.mem_tubeCores_iff.1 hm)
      obtain ⟨hm, he⟩ := (hF₂ ⟨_, t₂ k _⟩ hk).1
      rw [hΘ₂ ⟨_, t₂ k _⟩, he, g₂.exchange k t u r hr]
      exact hG₂ ⟨_, hm⟩

end IsSurgeryExchange

end Canon

end
