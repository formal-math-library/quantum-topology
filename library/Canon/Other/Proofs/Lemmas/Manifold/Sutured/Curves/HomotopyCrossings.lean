import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.LiftedCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Return
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup

/-!
# Crossings of a curve that has no bigon with the zeros

On a surface a curve that crosses the flat zeros of a function, and has no bigon with them, has
in a period no more crossings than a curve homotopic to it, and on an interval no more than a
path homotopic to it with ends that stay off the zeros.

## Main results

* `Canon.Sutured.ncard_zeros_le_of_periodic`
* `Canon.Sutured.ncard_zeros_le_of_ends`
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.Sutured

universe u

variable {U : Type u} [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [PathConnectedSpace U] {Q : U → ℝ} {G : ℝ × ℝ → U}

/-- A homotopy lifts to a simply connected covering, and there no two consecutive zeros of the
curve at the start lie in one component, as that would give a bigon. -/
private theorem exists_lift (hU : HasPlaneCharts U) (hQ : Continuous Q) (hflat : IsFlatZero Q)
    (hG : Continuous G)
    (hinj : ∀ a b, a < b → Q (G (0, a)) = 0 → Q (G (0, b)) = 0 →
      (∀ t ∈ Ioo a b, Q (G (0, t)) ≠ 0) → InjOn (fun t => G (0, t)) (Icc a b))
    (hno : ¬ HasBigon univ (range fun t => G (0, t)) (Q ⁻¹' {0})) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (p : X → U) (Λ : ℝ × ℝ → X),
      IsCoveringMap p ∧ Continuous Λ ∧ (∀ v, p (Λ v) = G v) ∧ SimplyConnectedSpace X ∧
      LocallyPathConnectedSpace X ∧ NormalSpace X ∧ LocallyConnectedSpace ((Q ∘ p) ⁻¹' {0}) ∧
      ∀ a b, a < b → Q (p (Λ (0, a))) = 0 → Q (p (Λ (0, b))) = 0 →
        (∀ t ∈ Ioo a b, Q (p (Λ (0, t))) ≠ 0) →
        Λ (0, b) ∉ connectedComponentIn ((Q ∘ p) ⁻¹' {0}) (Λ (0, a)) := by
  have := hU.locallyPathConnectedSpace
  obtain ⟨X, _, p, hp, hps, _, _⟩ :=
    exists_simplyConnected_covering hU.exists_nhds_loops_nullhomotopic
  have := t2Space_of_isCoveringMap hp
  have := secondCountableTopology_of_isCoveringMap hp
  have hX : HasPlaneCharts X := fun x => by
    obtain ⟨φ, hx, -⟩ := hp.isLocalHomeomorph x
    obtain ⟨e, he⟩ := hU (φ x)
    exact ⟨φ.trans e, hx, he⟩
  have : LocallyCompactSpace X := by
    choose e he using hX
    let _ : ChartedSpace ℂ X :=
      { atlas := range e
        chartAt := e
        mem_chart_source := he
        chart_mem_atlas := mem_range_self }
    exact ChartedSpace.locallyCompactSpace ℂ X
  obtain ⟨x₀, hx₀⟩ := hps (G (0, 0))
  obtain ⟨Λ, ⟨-, hΛ⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨G, hG⟩ (0, 0) x₀ hx₀
  have hΛp : ∀ v, p (Λ v) = G v := congrFun hΛ
  refine ⟨X, inferInstance, p, Λ, hp, Λ.continuous, hΛp, inferInstance, inferInstance,
    inferInstance,
      (hflat.comp_isLocalHomeomorph hp.isLocalHomeomorph).hasArcs.locallyConnectedSpace,
    fun a b hab ha hb hmid hmem => hno ?_⟩
  set α : ℝ → X := fun s => Λ (0, a + s * (b - a))
  have hα : ∀ s, p (α s) = G (0, a + s * (b - a)) := fun s => hΛp _
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  simp only [hΛp] at ha hb hmid
  refine (exists_hasBigon_of_return hU hp hQ hflat (a := α)
    (Λ.continuous.comp (by fun_prop)).continuousOn ?_ ?_ ?_ ?_).mono subset_rfl ?_ subset_rfl
  · intro s hs t ht e
    simp only [comp_apply, hα] at e
    exact mul_right_cancel₀ (sub_ne_zero.2 hab.ne')
      (add_left_cancel (hinj a b hab ha hb hmid (hI s hs) (hI t ht) e))
  · simpa [hα] using ha
  · simpa [α] using hmem
  · intro t ht
    rw [hα]
    exact hmid _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨_, (hα s).symm⟩

/-- On a surface, a closed curve without bigons with flat zeros, crossing them, has no more
crossings in a period than a curve homotopic to it. -/
theorem ncard_zeros_le_of_periodic (hU : HasPlaneCharts U) (hQ : Continuous Q)
    (hflat : IsFlatZero Q) (hG : Continuous G) (hper : ∀ u t, G (u, t + 1) = G (u, t))
    (hfin : ∀ a b, {t ∈ Ioo a b | Q (G (0, t)) = 0}.Finite)
    (hsign : ∀ τ, Q (G (0, τ)) = 0 → (∀ᶠ t in 𝓝[≠] τ, (Q (G (0, t)) < 0 ↔ t < τ)) ∨
      ∀ᶠ t in 𝓝[≠] τ, (Q (G (0, t)) < 0 ↔ τ < t))
    (hinj : ∀ a b, a < b → Q (G (0, a)) = 0 → Q (G (0, b)) = 0 →
      (∀ t ∈ Ioo a b, Q (G (0, t)) ≠ 0) → InjOn (fun t => G (0, t)) (Icc a b))
    (hno : ¬ HasBigon univ (range fun t => G (0, t)) (Q ⁻¹' {0}))
    {t₀ : ℝ} (h₀ : Q (G (0, t₀)) ≠ 0) (h₁ : Q (G (1, t₀)) ≠ 0)
    (hfin' : {t ∈ Ioc t₀ (t₀ + 1) | Q (G (1, t)) = 0}.Finite) :
    {t ∈ Ioc t₀ (t₀ + 1) | Q (G (0, t)) = 0}.ncard ≤
      {t ∈ Ioc t₀ (t₀ + 1) | Q (G (1, t)) = 0}.ncard := by
  obtain ⟨X, _, p, Λ, hp, hΛ, hΛp, _, _, _, _, hcons⟩ := exists_lift hU hQ hflat hG hinj hno
  have e₁ : p (Λ (0, 0 + 1)) = p (Λ (0, 0)) := by rw [hΛp, hΛp, hper]
  obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp e₁
  have hdeck : ∀ v : ℝ × ℝ, Λ (v.1, v.2 + 1) = g.1 (Λ v) :=
    congrFun (hp.eq_of_comp_eq (hΛ.comp (by fun_prop)) (g.1.continuous.comp hΛ)
      (funext fun v => by
        show p (Λ (v.1, v.2 + 1)) = p (g.1 (Λ v))
        rw [g.2, hΛp, hΛp, hper]) (0, 0) hg.symm)
  have key := ncard_crossings_le_of_periodic (q := Q ∘ p) (hQ.comp hp.continuous) g.1
    (fun x => congrArg Q (g.2 x)) (B := (Q ∘ p) ⁻¹' {0}) subset_rfl
    (fun x _ => connectedComponentIn_subset _ _)
    (fun x => by rw [mem_preimage, mem_preimage, comp_apply, comp_apply, g.2])
    (σ := fun t => Λ (0, t)) (σ' := fun t => Λ (1, t)) (hΛ.comp (by fun_prop))
    (hΛ.comp (by fun_prop)) (fun t => hdeck (0, t)) (fun t => hdeck (1, t))
    (by simpa [hΛp] using hfin) (by simpa [hΛp] using hsign) hcons (t₀ := t₀)
    (by simpa [hΛp] using h₀) (by simpa [hΛp] using h₁) (by simpa [hΛp] using hfin')
  simpa [hΛp] using key

/-- On a surface, a path without bigons with flat zeros, crossing them, has no more crossings than
a path to which it is homotopic with ends off the zeros. -/
theorem ncard_zeros_le_of_ends (hU : HasPlaneCharts U) (hQ : Continuous Q)
    (hflat : IsFlatZero Q) (hG : Continuous G)
    (hfin : ∀ a b, {t ∈ Ioo a b | Q (G (0, t)) = 0}.Finite)
    (hsign : ∀ τ, Q (G (0, τ)) = 0 → (∀ᶠ t in 𝓝[≠] τ, (Q (G (0, t)) < 0 ↔ t < τ)) ∨
      ∀ᶠ t in 𝓝[≠] τ, (Q (G (0, t)) < 0 ↔ τ < t))
    (hinj : ∀ a b, a < b → Q (G (0, a)) = 0 → Q (G (0, b)) = 0 →
      (∀ t ∈ Ioo a b, Q (G (0, t)) ≠ 0) → InjOn (fun t => G (0, t)) (Icc a b))
    (hno : ¬ HasBigon univ (range fun t => G (0, t)) (Q ⁻¹' {0}))
    {a b : ℝ} (hab : a ≤ b) (ha : ∀ u ∈ Icc (0 : ℝ) 1, Q (G (u, a)) ≠ 0)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, Q (G (u, b)) ≠ 0)
    (hfin' : {t ∈ Icc a b | Q (G (1, t)) = 0}.Finite) :
    {t ∈ Icc a b | Q (G (0, t)) = 0}.ncard ≤ {t ∈ Icc a b | Q (G (1, t)) = 0}.ncard := by
  classical
  obtain ⟨X, _, p, Λ, hp, hΛ, hΛp, _, _, _, _, hcons⟩ := exists_lift hU hQ hflat hG hinj hno
  set q : X → ℝ := Q ∘ p
  set Z := q ⁻¹' {0}
  have hqΛ : ∀ v, q (Λ v) = Q (G v) := fun v => congrArg Q (hΛp v)
  have hqc : Continuous q := hQ.comp hp.continuous
  set σ : ℝ → X := fun t => Λ (0, t)
  set σ' : ℝ → X := fun t => Λ (1, t)
  have hσ : Continuous σ := hΛ.comp (by fun_prop)
  have hfq : ∀ a b, {t ∈ Ioo a b | q (σ t) = 0}.Finite := by simpa [σ, hqΛ] using hfin
  have hsq : ∀ τ, q (σ τ) = 0 → (∀ᶠ t in 𝓝[≠] τ, (q (σ t) < 0 ↔ t < τ)) ∨
      ∀ᶠ t in 𝓝[≠] τ, (q (σ t) < 0 ↔ τ < t) := by simpa [σ, hqΛ] using hsign
  set T := {t ∈ Icc a b | Q (G (0, t)) = 0}
  set T' := {t ∈ Icc a b | Q (G (1, t)) = 0}
  set f : ℝ → Set X := fun t => connectedComponentIn Z (σ t)
  have hTZ : ∀ t ∈ T, σ t ∈ Z := fun t ht => (hqΛ _).trans ht.2
  have hdist : InjOn f T := fun u hu v hv e => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact notMem_component_of_lt hqc hσ hfq hsq hcons h (hTZ u hu)
        (show σ v ∈ f u from e ▸ mem_connectedComponentIn (hTZ v hv))
    · exact notMem_component_of_lt hqc hσ hfq hsq hcons h (hTZ v hv)
        (show σ u ∈ f v from e.symm ▸ mem_connectedComponentIn (hTZ u hu))
  have hex : ∀ τ ∈ T, ∃ s ∈ T', σ' s ∈ f τ := fun τ hτ => by
    by_contra! hnone
    obtain ⟨n, hn⟩ := exists_isSideIndex hqc (connectedComponentIn_subset Z (σ τ))
      (isClosed_component_and_diff hqc (σ τ)).1 (isClosed_component_and_diff hqc (σ τ)).2
    have hoff : ∀ v, Q (G v) ≠ 0 → Λ v ∉ f τ := fun v hv h =>
      hv ((hqΛ v).symm.trans (connectedComponentIn_subset Z _ h))
    have honly : ∀ t ∈ Icc a b, t ≠ τ → σ t ∉ f τ := fun t ht hne hmem =>
      hne (hdist ⟨ht, (hqΛ _).symm.trans (connectedComponentIn_subset Z _ hmem)⟩ hτ
        (connectedComponentIn_eq hmem).symm)
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hτa : a < τ := lt_of_le_of_ne hτ.1.1 fun e => ha 0 h01 (e ▸ hτ.2)
    have hτb : τ < b := lt_of_le_of_ne hτ.1.2 fun e => hb 0 h01 (e ▸ hτ.2)
    have hone := hn.abs_sub_eq_one hσ hτa hτb (mem_connectedComponentIn (hTZ τ hτ)) honly
      (hsq τ (hTZ τ hτ))
    have hend : ∀ c, (∀ u ∈ Icc (0 : ℝ) 1, Q (G (u, c)) ≠ 0) → n (σ c) = n (σ' c) := fun c hc =>
      hn.eq_of_isPreconnected
        (isPreconnected_Icc.image (fun u => Λ (u, c)) (hΛ.comp (by fun_prop)).continuousOn)
        (disjoint_left.2 fun y ⟨u, hu, e⟩ h => hoff _ (hc u hu) (by subst e; exact h))
        (mem_image_of_mem _ h01) (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
    have hsame : n (σ' b) = n (σ' a) := hn.eq_of_isPreconnected
      (isPreconnected_Icc.image σ' (hΛ.comp (by fun_prop)).continuousOn)
      (disjoint_left.2 fun y ⟨t, ht, e⟩ h => hnone t
        ⟨ht, (hqΛ _).symm.trans (connectedComponentIn_subset Z _ (e ▸ h))⟩ (e ▸ h))
      (mem_image_of_mem _ (right_mem_Icc.2 hab)) (mem_image_of_mem _ (left_mem_Icc.2 hab))
    rw [hend b hb, hend a ha, hsame] at hone
    simp at hone
  choose! s hs hsf using hex
  exact ncard_le_ncard_of_injOn s hs (fun u hu v hv e => hdist hu hv
    ((connectedComponentIn_eq (hsf u hu)).trans
      (by rw [e]; exact (connectedComponentIn_eq (hsf v hv)).symm))) hfin'

end Canon.Sutured
