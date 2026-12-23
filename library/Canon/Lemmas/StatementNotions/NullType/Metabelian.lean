/-
Surgery on a Y-graph with null-homologous leaves and metabelian representations.
-/
import Canon.Lemmas.StatementNotions.NullType.Colourable
import Canon.Lemmas.StatementNotions.NullType.Meridians
import Canon.Lemmas.StatementNotions.NullType.NodeTwist

/-!
# Metabelian representations under surgery on a Y-graph with null leaves

Let `G` be a group with a commutative normal subgroup and a commutative quotient, for example the
permutations of three letters.  Surgery on a Y-graph whose leaves are null-homologous does not
change whether the fundamental group of a 3-manifold has a homomorphism to `G` with non-commutative
image.

A homomorphism from the group of the framed link factors through the group of the manifold when it
kills the meridians, and through that of the result of the surgery when it kills the parallels.
Twisting it at the node turns one condition into the other.

## Main results

* `StatementNotions.NullType.isColourable_iff`: the invariance under surgery.
-/

open Set Clasper FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

/-! ### The two exchanges -/

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} [PathConnectedSpace M]
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hcon : (incidenceGraph ends).Connected)
  (hd : nd = 0) (hn : nn = 1) (hnl : nl = 3) (hχ : HasNullLeaves χ) {c : ℕ}
  {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
  (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
    ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
  {G : Type*} [Group G] {B : Subgroup G} [B.Normal] {b : L.complementOf Finset.univ}

include h hcon hd hn hnl hχ hT in
/-- **From the parallels to the meridians.**  Let a homomorphism kill the parallels, and the
meridians modulo the commutative normal subgroup `B`.  Then it kills the meridians, or another
homomorphism that kills the meridians has a non-commutative image. -/
theorem killsLoop_meridian_or (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (φ : FundamentalGroup (L.complementOf Finset.univ) b →* G)
    (hp : ∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
      (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop φ ℓ)
    (hm : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (T.meridianOf Finset.univ j)) :
    (∀ j, KillsLoop φ (T.meridianOf Finset.univ j)) ∨
      ∃ ψ : FundamentalGroup (L.complementOf Finset.univ) b →* G,
        (∀ j, KillsLoop ψ (T.meridianOf Finset.univ j)) ∧ ∃ g g', ψ g * ψ g' ≠ ψ g' * ψ g := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨v, l, hl, hls, hv⟩ := exists_isLeafSlots hcon hd hn hnl
  have := simplyConnectedSpace_node h hl L
  obtain ⟨τ, rfl, hτ⟩ :=
    exists_transport T (χ (Sum.inr (Sum.inr v)) '' nodeDomain) φ hm
  -- the components at the node and the values on their meridians
  let j₀ : Fin 3 → Fin c := fun i => e.symm (ends (Sum.inr (Sum.inr (v, i))))
  have hj₀ : ∀ {j i}, e j = ends (Sum.inr (Sum.inr (v, i))) → j = j₀ i := fun hj =>
    e.injective (hj.trans (e.apply_symm_apply _).symm)
  let α : Fin 3 → G := fun i => τ.toFun (circleLoop (T.meridianOf Finset.univ (j₀ i)))
  have hα : ∀ i, α i ∈ B := fun i => hτ _ fun t =>
    ⟨_, slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
      (Sum.inr (Sum.inr (v, i))) 0 ((Circle.norm_coe _).le.trans one_le_two),
      (hT _ (Sum.inr (Sum.inr (v, i))) 0 _ (e.apply_symm_apply _) (Circle.norm_coe _).le).symm⟩
  obtain ⟨ρ, h1, h2, h3⟩ := exists_nodeTwist h hl T e hT hB τ hτ (a := fun i => (α i)⁻¹)
    fun i => B.inv_mem (hα i)
  have hρ : ∀ j, KillsLoop (ρ.holonomyHom b) (T.meridianOf Finset.univ j) := by
    refine killsLoop_meridian h T e hT hcon hd (by omega) (fun j v' i hj => ?_)
      fun j v' i hj ℓ hℓ => ?_
    · obtain rfl := hv v'
      rw [killsLoop_holonomyHom_iff, h1 j i hj, hj₀ hj, mul_inv_cancel]
    · obtain rfl := hv v'
      rw [killsLoop_holonomyHom_iff, h2 j i hj ℓ hℓ, ← killsLoop_holonomyHom_iff τ (x₀ := b)]
      exact hp j ℓ hℓ
  by_cases hall : ∀ i, α i = 1
  · refine Or.inl (killsLoop_meridian h T e hT hcon hd (by omega) (fun j v' i hj => ?_)
      fun j _ _ _ ℓ hℓ => hp j ℓ hℓ)
    obtain rfl := hv v'
    rw [killsLoop_holonomyHom_iff, hj₀ hj]
    exact hall i
  · refine Or.inr ⟨ρ.holonomyHom b, hρ, ?_⟩
    by_contra hcomm
    push Not at hcomm
    refine hall fun i => ?_
    obtain ⟨ℓ, hℓ⟩ := Manifold3.exists_parallel_complementOf_univ T
      (e.symm (ends (Sum.inl (l i)))) one_ne_zero
    have h4 := (killsLoop_holonomyHom_iff ρ).1
      (killsLoop_parallel h T e hT hd hχ hcomm hρ _ hℓ)
    have h5 := (killsLoop_holonomyHom_iff τ).1 (hp _ ℓ hℓ)
    rw [h3 _ i (e.apply_symm_apply _) ℓ hℓ (h5 ▸ B.one_mem), h5, one_mul] at h4
    split_ifs at h4 <;> simpa using h4

include h hcon hd hn hnl hχ hT in
/-- A homomorphism with commutative image that kills the parallels kills the meridians. -/
theorem killsLoop_meridian_of_commute
    {φ : FundamentalGroup (L.complementOf Finset.univ) b →* G}
    (hφ : ∀ g g', φ g * φ g' = φ g' * φ g)
    (hp : ∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
      (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop φ ℓ) (j : Fin c) :
    KillsLoop φ (T.meridianOf Finset.univ j) := by
  have hr : ∀ a b : φ.range, a * b = b * a := by
    rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩
    exact Subtype.ext (hφ g g')
  have hk : ∀ {ℓ : C(Circle, L.complementOf Finset.univ)}, KillsLoop φ.rangeRestrict ℓ ↔
      KillsLoop φ ℓ := fun {ℓ} =>
    forall₂_congr fun g _ => by
      rw [← Subtype.coe_inj]
      rfl
  rcases killsLoop_meridian_or h hcon hd hn hnl hχ T e hT (B := (⊤ : Subgroup φ.range))
    (fun a _ b _ => hr a b) φ.rangeRestrict (fun j ℓ hℓ => hk.2 (hp j ℓ hℓ))
    (fun _ _ _ => (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_top _)) with h1 | ⟨ψ, -, g, g', hg⟩
  · exact hk.1 (h1 j)
  · exact absurd (hr _ _) hg

include h hcon hd hn hnl hχ hT in
/-- **From the meridians to the parallels.**  Let a homomorphism to a group with a commutative
quotient by the commutative normal subgroup `B` kill the meridians.  Then it kills the parallels, or
another homomorphism that kills the parallels has a non-commutative image. -/
theorem killsLoop_parallel_or (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hGB : ∀ a b : G ⧸ B, a * b = b * a)
    (φ : FundamentalGroup (L.complementOf Finset.univ) b →* G)
    (hm : ∀ j, KillsLoop φ (T.meridianOf Finset.univ j)) :
    (∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
      (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop φ ℓ) ∨
    ∃ ψ : FundamentalGroup (L.complementOf Finset.univ) b →* G,
      (∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop ψ ℓ) ∧
      ∃ g g', ψ g * ψ g' ≠ ψ g' * ψ g := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨v, l, hl, hls, hv⟩ := exists_isLeafSlots hcon hd hn hnl
  have hm' : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (T.meridianOf Finset.univ j) :=
    fun j g hg => by rw [MonoidHom.comp_apply, hm j g hg, map_one]
  have := simplyConnectedSpace_node h hl L
  obtain ⟨τ, rfl, hτ⟩ :=
    exists_transport T (χ (Sum.inr (Sum.inr v)) '' nodeDomain) φ hm'
  -- the parallels at the leaves and the values on them
  choose ℓ hℓ using fun i => Manifold3.exists_parallel_complementOf_univ T
    (e.symm (ends (Sum.inl (l i)))) one_ne_zero
  have huniq : ∀ {j i}, e j = ends (Sum.inl (l i)) → ∀ ℓ' : C(Circle, L.complementOf Finset.univ),
      (∀ z : Circle, (ℓ' z : M) = T j ((z : ℂ).arg, 1)) → ℓ' = ℓ i := fun hj ℓ' hℓ' => by
    obtain rfl := e.injective (hj.trans (e.apply_symm_apply _).symm)
    exact ContinuousMap.ext fun z => Subtype.ext ((hℓ' z).trans (hℓ _ z).symm)
  let β : Fin 3 → G := fun i => τ.toFun (circleLoop (ℓ i))
  have hβ : ∀ i, β i ∈ B := fun i => by
    have h1 : KillsLoop ((τ.map (QuotientGroup.mk' B)).holonomyHom b) (ℓ i) := by
      have e1 : (τ.map (QuotientGroup.mk' B)).holonomyHom b =
          (QuotientGroup.mk' B).comp (τ.holonomyHom b) := MonoidHom.ext fun g => by
        induction g using Quotient.inductionOn with
        | _ p => exact (map_inv (QuotientGroup.mk' B) (τ.toFun p)).symm
      rw [e1]
      exact killsLoop_parallel h T e hT hd hχ (fun _ _ => hGB _ _) hm' _ (hℓ i)
    exact (QuotientGroup.eq_one_iff _).1 ((killsLoop_holonomyHom_iff _).1 h1)
  let n : Fin 3 → ℤ := fun i => if twist (ends (Sum.inr (Sum.inr (v, i)))).1 then 1 else -1
  have hn2 : ∀ i, n i * n i = 1 := fun i => by
    simp only [n]
    split_ifs <;> rfl
  obtain ⟨ρ, h1, h2, h3⟩ := exists_nodeTwist h hl T e hT hB τ hτ (a := fun i => β i ^ (-n i))
    fun i => B.zpow_mem (hβ i) _
  have hρ : ∀ (j : Fin c) (ℓ' : C(Circle, L.complementOf Finset.univ)),
      (∀ z : Circle, (ℓ' z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop (ρ.holonomyHom b) ℓ' := by
    intro j ℓ' hℓ'
    rw [killsLoop_holonomyHom_iff]
    rcases hx : ends.symm (e j) with a | d | ⟨v', i⟩
    · obtain ⟨i, rfl⟩ := hls a
      have hj : e j = ends (Sum.inl (l i)) := by rw [← hx, ends.apply_symm_apply]
      obtain rfl := huniq hj ℓ' hℓ'
      rw [h3 j i hj _ hℓ' (hβ i), ← zpow_mul]
      show β i * β i ^ (-n i * n i) = 1
      rw [neg_mul, hn2, zpow_neg_one, mul_inv_cancel]
    · exact (hd ▸ d).elim0
    · obtain rfl := hv v'
      have hj : e j = ends (Sum.inr (Sum.inr (v', i))) := by rw [← hx, ends.apply_symm_apply]
      rw [h2 j i hj ℓ' hℓ', ← killsLoop_holonomyHom_iff τ (x₀ := b)]
      exact killsLoop_parallel_node h T e hT hm hj hℓ'
  by_cases hall : ∀ i, β i = 1
  · refine Or.inl fun j ℓ' hℓ' => ?_
    rcases hx : ends.symm (e j) with a | d | ⟨v', i⟩
    · obtain ⟨i, rfl⟩ := hls a
      obtain rfl := huniq (by rw [← hx, ends.apply_symm_apply]) ℓ' hℓ'
      exact (killsLoop_holonomyHom_iff τ).2 (hall i)
    · exact (hd ▸ d).elim0
    · exact killsLoop_parallel_node h T e hT hm (by rw [← hx, ends.apply_symm_apply]) hℓ'
  · refine Or.inr ⟨ρ.holonomyHom b, hρ, ?_⟩
    by_contra hcomm
    push Not at hcomm
    refine hall fun i => ?_
    have h4 := (killsLoop_holonomyHom_iff ρ).1 (killsLoop_meridian_of_commute h hcon hd hn hnl hχ
      T e hT hcomm hρ (e.symm (ends (Sum.inr (Sum.inr (v, i))))))
    have h5 := (killsLoop_holonomyHom_iff τ).1 (hm (e.symm (ends (Sum.inr (Sum.inr (v, i))))))
    rw [h1 _ i (e.apply_symm_apply _), h5, one_mul] at h4
    have h6 := congrArg (· ^ (-n i)) h4
    simpa only [← zpow_mul, neg_mul_neg, hn2, zpow_one, one_zpow] using h6

include h hcon hd hn hnl hχ hT in
/-- **Surgery on a Y-graph with null leaves keeps metabelian colourability.**  Let `B` be a
commutative normal subgroup of `G` with commutative quotient.  The manifold is colourable by `G`
exactly when the result of surgery on a Y-graph with null-homologous leaves is. -/
theorem isColourable_iff (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hGB : ∀ a b : G ⧸ B, a * b = b * a) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery o T (fun _ => 0) (fun _ => 1) oN) :
    IsColourable G M ↔ IsColourable G N := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  have : PathConnectedSpace (L.complementOf ∅) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf ∅)
  have : PathConnectedSpace N := hs.pathConnectedSpace
  obtain ⟨b⟩ : Nonempty (L.complementOf Finset.univ) := inferInstance
  obtain ⟨ε, hεs, hεk, hεf⟩ := hs.exists_continuousMap_complementOf_factor
  let Ψ : L.complementOf ∅ ≃ₜ M :=
    (Homeomorph.setCongr L.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  set i := L.inclusionOf (Finset.empty_subset Finset.univ) with hi
  constructor
  · intro hM
    obtain ⟨ψ, g, g', hg⟩ := hM.of_surjective (Ψ : C(L.complementOf ∅, M))
      (map_homeomorph_bijective Ψ (i b)).2
    obtain ⟨φ, g, g', hg⟩ := IsColourable.of_surjective
      ⟨i b, ψ.comp (FundamentalGroup.map (Ψ : C(L.complementOf ∅, M)) (i b)), g, g', hg⟩ i
      (T.map_inclusionOf_surjective (Finset.empty_subset Finset.univ) b)
    have hm : ∀ j, KillsLoop (φ.comp (FundamentalGroup.map i b)) (T.meridianOf Finset.univ j) :=
      fun j => KillsLoop.comp_map _ (killsLoop_of_nullhomotopic _ (nullhomotopic_complementOf_empty
        (H := fun p => T j (0, ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)))
        ((T.continuous j).comp (by fun_prop)) (fun z => by simp [hi]; rfl)
        (fun z => by simp)))
    obtain ⟨φ', hp, g, g', hg⟩ : ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
        (∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
          (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop φ' ℓ) ∧
        ∃ g g', φ' g * φ' g' ≠ φ' g' * φ' g := by
      rcases killsLoop_parallel_or h hcon hd hn hnl hχ T e hT hB hGB _ hm with h1 | h1
      · exact ⟨_, h1, g, g', hg⟩
      · exact h1
    obtain ⟨θ, rfl⟩ := hεf b φ' hp
    exact ⟨ε b, θ, _, _, hg⟩
  · intro hN
    obtain ⟨φ, g, g', hg⟩ := hN.of_surjective ε (hεs b)
    have hp : ∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) →
          KillsLoop (φ.comp (FundamentalGroup.map ε b)) ℓ := fun j ℓ hℓ x hx => by
      rw [MonoidHom.comp_apply, hεk j 1 one_ne_zero ℓ hℓ b x hx, map_one]
    have hm : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp (φ.comp (FundamentalGroup.map ε b)))
        (T.meridianOf Finset.univ j) :=
      killsLoop_meridian_of_commute h hcon hd hn hnl hχ T e hT (fun _ _ => hGB _ _)
        fun j ℓ hℓ x hx => by rw [MonoidHom.comp_apply, hp j ℓ hℓ x hx, map_one]
    obtain ⟨φ', hm', g, g', hg⟩ : ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
        (∀ j, KillsLoop φ' (T.meridianOf Finset.univ j)) ∧
        ∃ g g', φ' g * φ' g' ≠ φ' g' * φ' g := by
      rcases killsLoop_meridian_or h hcon hd hn hnl hχ T e hT hB _ hp hm with h1 | h1
      · exact ⟨_, h1, g, g', hg⟩
      · exact h1
    obtain ⟨ψ, rfl⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.empty_subset Finset.univ) φ'
      fun j _ _ => hm' j
    obtain ⟨θ, rfl⟩ := exists_monoidHom_comp_map_homeomorph Ψ ψ
    exact ⟨_, θ, _, _, hg⟩

end StatementNotions.NullType

end
