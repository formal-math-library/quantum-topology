/-
Functions with simple poles in a holomorphic family of curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Family.Parameters

/-!
# Functions with simple poles in a family of curves

In a holomorphic family of compact curves with holomorphic sections, a function on one fibre with
at most simple poles at the sections extends to the nearby fibres, holomorphically in all
variables, when the space of such functions has on the nearby fibres at least the dimension it
has on the given one.

## Main results

* `StableMappingClass.Moduli.exists_component_points`
* `StableMappingClass.Moduli.exists_family_function`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Every component of a compact surface meets some finite set avoiding given finitely many
points. -/
theorem exists_component_points {X : Type*} [TopologicalSpace X] [T1Space X] [CompactSpace X]
    [ChartedSpace ℂ X] {S : Set X} (hS : S.Finite) :
    ∃ Q : Finset X, (∀ y ∈ Q, y ∉ S) ∧ ∀ x, ∃ y ∈ Q, y ∈ connectedComponent x := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have hpick : ∀ x, ∃ y ∈ connectedComponent x, y ∉ S := fun x => by
    set e := chartAt ℂ x
    set U := e '' (connectedComponent x ∩ e.source)
    have hU : IsOpen U := e.isOpen_image_of_subset_source
      (isOpen_connectedComponent.inter e.open_source) inter_subset_right
    have hxU : e x ∈ U := mem_image_of_mem _ ⟨mem_connectedComponent, mem_chart_source ℂ x⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU _ hxU
    have hinf : U.Infinite := Set.Infinite.mono hrU
      (infinite_of_mem_nhds (e x) (ball_mem_nhds (e x) hr))
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := (hinf.sdiff (hS.image e)).nonempty
    exact ⟨y, hy.1, fun h => hy' (mem_image_of_mem _ h)⟩
  choose y hy hyS using hpick
  obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x => connectedComponent x)
    (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  refine ⟨t.image y, fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    exact hyS x
  · obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨y x₀, Finset.mem_image_of_mem y hx₀, connectedComponent_eq hx ▸ hy x₀⟩

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type} [TopologicalSpace E] [T2Space E] [ChartedSpace V E] [IsManifold 𝓘(ℂ, V) ω E]
  {σ : Type} [Finite σ] {π : E → P} {s : σ → P → E} {b₀ : P} {R : ℝ}
  {B : Type*} {pt : B → P} {X : B → Type*} [∀ b, TopologicalSpace (X b)] [∀ b, T2Space (X b)]
  [∀ b, CompactSpace (X b)] [∀ b, Nonempty (X b)] [∀ b, ChartedSpace ℂ (X b)]
  [∀ b, IsManifold 𝓘(ℂ) ω (X b)] {κ : B → Type*} [∀ b, IsEmpty (κ b)]
  {node : ∀ b, κ b → X b × X b} {i : ∀ b, X b → E} {q : ∀ b, σ → X b}

/-- **Functions with simple poles at sections extend holomorphically to nearby fibres.**  The
extension is holomorphic off the sections and near each a holomorphic function divided by a
coordinate vanishing exactly on the section. -/
theorem exists_family_function (hR : 0 < R) (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1)
    (hsurj : ∀ x, π x = b₀ → Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π x))
    (hK : IsCompact (π ⁻¹' closedBall b₀ R))
    (hs : ∀ j, MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) (s j) (ball b₀ R) ∧
      ∀ b ∈ ball b₀ R, π (s j b) = b)
    (hsi : Function.Injective fun j => s j b₀)
    (hfam : ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) (i b) ∧ Function.Injective (i b) ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V) (i b) x)) ∧
      range (i b) = π ⁻¹' {pt b} ∧ ∀ j, i b (q b j) = s j (pt b))
    (hbase : ∀ p ∈ ball b₀ R, ∃ b, pt b = p) {b₁ : B} (hb₁ : pt b₁ = b₀)
    (hrr : ∀ b, pt b ∈ ball b₀ R → Module.finrank ℂ (polarFunctions (node b₁) (q b₁)) ≤
      Module.finrank ℂ (polarFunctions (node b) (q b)))
    (f : polarFunctions (node b₁) (q b₁)) :
    ∃ δ > (0 : ℝ), δ ≤ R ∧ ∃ F : E → ℂ,
      (∀ b, pt b ∈ ball b₀ δ → F ∘ i b ∈ polarFunctions (node b) (q b)) ∧
      F ∘ i b₁ = f ∧
      MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) F {y | π y ∈ ball b₀ δ ∧ ∀ j, y ≠ s j (π y)} ∧
      ∀ j, ∃ (Ψ : OpenPartialHomeomorph E (ℂ × P)) (W : Set E) (N : E → ℂ), IsOpen W ∧
        W ⊆ Ψ.source ∧ s j b₀ ∈ W ∧ (∀ y ∈ W, (Ψ y).2 = π y - b₀) ∧
        MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Ψ Ψ.source ∧
        MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Ψ.symm Ψ.target ∧
        (∀ y ∈ W, (Ψ y).1 = 0 ↔ y = s j (π y)) ∧
        MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) N W ∧
        ∀ y ∈ W, y ≠ s j (π y) → F y = N y / (Ψ y).1 := by
  classical
  obtain ⟨Q, hQq, hQ⟩ := exists_component_points (finite_range (q b₁))
  obtain ⟨t, A, hAl, hAr, hAR, hQt, hAt⟩ := exists_discAtlas (V := V) hR hπ hsurj hK hs hsi hdim
    (Q.image (i b₁)) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨((hfam b₁).2.2.2.1.subset (mem_range_self y)).trans hb₁, fun j hj => hQq y hy ⟨j, ?_⟩⟩
      rw [← hb₁, ← (hfam b₁).2.2.2.2 j] at hj
      exact ((hfam b₁).2.1 hj).symm
  cases nonempty_fintype σ
  have hfib : ∀ b, pt b ∈ ball b₀ A.radius → A.IsFibre (i b) (pt b) (q b) := fun b hb =>
    ⟨(hfam b).1, (hfam b).2.1, (hfam b).2.2.1, (hfam b).2.2.2.1, (hfam b).2.2.2.2, hb⟩
  have hF₁ := hfib b₁ (by rw [hb₁]; exact mem_ball_self A.radius_pos)
  have hmeet : ∀ x : X b₁, ∃ α, A.pole α = none ∧ ∃ y ∈ connectedComponent x,
      i b₁ y ∈ (A.chart α).source ∧ (A.chart α (i b₁ y)).1 = 0 := fun x => by
    obtain ⟨y, hy, hyx⟩ := hQ x
    obtain ⟨-, h1, h2⟩ := hAt ⟨_, hQt (Finset.mem_image_of_mem _ hy)⟩
    exact ⟨_, hAr _, y, hyx, h1, congrArg Prod.fst h2⟩
  set T₁ : polarFunctions (node b₁) (q b₁) →ₗ[ℂ] (σ ⊕ ↥t → ℂ) := hF₁.centres
  have hT₁ : Function.Injective T₁ := (injective_iff_map_eq_zero _).2 fun G hG =>
    hF₁.eq_zero_of_centres hmeet hG
  obtain ⟨W', hW'⟩ := (LinearMap.range T₁).exists_isCompl
  set L : (σ ⊕ ↥t → ℂ) →ₗ[ℂ] LinearMap.range T₁ :=
    (LinearMap.range T₁).projectionOnto W' hW'
  have hLT : ∀ G, L (T₁ G) = ⟨T₁ G, LinearMap.mem_range_self T₁ G⟩ := fun G =>
    Submodule.projectionOnto_apply_left hW' ⟨T₁ G, LinearMap.mem_range_self T₁ G⟩
  have hdet : GlueSystem.IsDetermined A.system L (9 / 16) 0 := by
    intro H hH hL α z hz
    have hH' : A.system.Solves (9 / 16) (pt b₁ - b₀) H := by rwa [hb₁, sub_self]
    obtain ⟨G, hG⟩ := hF₁.exists_mem_polarFunctions (node := node b₁) (ρ := 9 / 16) (by norm_num)
      (by norm_num) hH'
    have hc : T₁ G = fun α => H α 0 :=
      funext fun α => hF₁.centres_eq (by norm_num) (by norm_num) hG α
    have hG0 : G = 0 := hT₁ <| by
      rw [map_zero]
      rw [← hc, hLT] at hL
      exact congrArg Subtype.val hL
    subst hG0
    refine hF₁.numer_unique hG (H' := fun _ _ => (0 : ℂ)) ⟨fun _ => differentiableOn_const 0,
      fun β x _ _ _ => by simp⟩ (by norm_num) α (closedBall_subset_ball (by norm_num) hz)
  obtain ⟨δ₁, hδ₁, hdet'⟩ := GlueSystem.exists_forall_isDetermined hdet
  set δ' := min δ₁ A.radius
  have hδ' : 0 < δ' := lt_min hδ₁ A.radius_pos
  have hnear : ∀ {b}, pt b ∈ ball b₀ δ' → pt b ∈ ball b₀ A.radius := fun hb =>
    ball_subset_ball (min_le_right _ _) hb
  -- near `b₀` the normalised values of the functions are arbitrary
  have hinj : ∀ b (hb : pt b ∈ ball b₀ δ'),
      Function.Injective (L.comp ((hfib b (hnear hb)).centres : polarFunctions (node b) (q b) →ₗ[ℂ]
        _)) := by
    intro b hb
    have hF := hfib b (hnear hb)
    refine (injective_iff_map_eq_zero _).2 fun G hG => ?_
    obtain ⟨H, hH⟩ := hF.exists_isNumer G.2
    have hc : (hF.centres G : σ ⊕ ↥t → ℂ) = fun α => H α 0 :=
      funext fun α => hF.centres_eq one_pos le_rfl hH α
    rw [LinearMap.comp_apply, hc] at hG
    have h0 := hdet' (pt b - b₀) (by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (hb.le).trans (min_le_left _ _)) H ((hF.solves hH le_rfl).mono (by norm_num)) hG
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ range (q b)
    · obtain ⟨j, rfl⟩ := hx
      exact G.2.2.1 j
    obtain ⟨α, hα, hα'⟩ := A.cover (i b x) (by rw [hF.proj]; exact hF.mem_ball)
    have h := hH.2 α x hα (ball_subset_ball (by norm_num) hα') hx
    rw [h0 α _ (ball_subset_closedBall hα')] at h
    refine (mul_eq_zero.1 h.symm).resolve_left ?_
    refine A.factor_ne_zero hα (by rw [hF.proj]; exact hF.mem_ball) fun j hj => hx ⟨j, ?_⟩
    rw [hF.proj, ← hF.apply_pole] at hj
    exact (hF.injective hj).symm
  have hexG : ∀ b (hb : pt b ∈ ball b₀ δ'), ∃ G : polarFunctions (node b) (q b),
      L ((hfib b (hnear hb)).centres G) = L (T₁ f) := by
    intro b hb
    set T : polarFunctions (node b) (q b) →ₗ[ℂ] _ := L.comp (hfib b (hnear hb)).centres
    have := FiniteDimensional.of_injective T (hinj b hb)
    have h1 := LinearMap.finrank_le_finrank_of_injective (hinj b hb)
    have h2 : Module.finrank ℂ (LinearMap.range T₁) =
        Module.finrank ℂ (polarFunctions (node b₁) (q b₁)) := LinearMap.finrank_range_of_inj hT₁
    have h3 := hrr b (ball_subset_ball hAR (hnear hb))
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) (by omega)).1
      (hinj b hb) _
  have hex : ∀ᶠ h in 𝓝 (0 : P), ∃ H, A.system.Solves 1 h H ∧ L (fun α => H α 0) = L (T₁ f) := by
    filter_upwards [ball_mem_nhds (0 : P) hδ'] with h hh
    obtain ⟨b, hb⟩ := hbase (h + b₀) (ball_subset_ball hAR (ball_subset_ball (min_le_right _ _)
      (show h + b₀ ∈ ball b₀ δ' by simpa [dist_eq_norm] using hh)))
    have hb' : pt b ∈ ball b₀ δ' := by rw [hb]; simpa [dist_eq_norm] using hh
    obtain ⟨G, hG⟩ := hexG b hb'
    obtain ⟨H, hH⟩ := (hfib b (hnear hb')).exists_isNumer G.2
    refine ⟨H, ?_, ?_⟩
    · have h' := (hfib b (hnear hb')).solves hH le_rfl
      rwa [hb, add_sub_cancel_right] at h'
    · rw [← hG]
      exact congrArg L (funext fun α => ((hfib b (hnear hb')).centres_eq one_pos le_rfl hH α).symm)
  obtain ⟨δ₂, hδ₂, Ft, -, hFu, hFd⟩ := GlueSystem.exists_differentiableOn hdet hex
  set δ := min δ₂ δ'
  have hδ : 0 < δ := lt_min hδ₂ hδ'
  have hδA : ball b₀ δ ⊆ ball b₀ A.radius := fun p hp =>
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp
  have hδR : δ ≤ R := ((min_le_right _ _).trans (min_le_right _ _)).trans hAR
  let F : E → ℂ := fun y =>
    if h : π y ∈ ball b₀ A.radius ∧ ∀ j, y ≠ s j (π y) then
      Ft (π y - b₀) (A.cover y h.1).choose (A.chart (A.cover y h.1).choose y).1 /
        A.factor (A.cover y h.1).choose (A.chart (A.cover y h.1).choose y).1
    else 0
  -- the chosen function on each fibre
  have hfun : ∀ b, pt b ∈ ball b₀ δ → ∃ G : polarFunctions (node b) (q b),
      F ∘ i b = G ∧ (∀ (hb : pt b ∈ ball b₀ δ'), L ((hfib b (hnear hb)).centres G) = L (T₁ f)) ∧
      ∀ α x, x ∉ range (q b) → i b x ∈ (A.chart α).source →
        (A.chart α (i b x)).1 ∈ ball (0 : ℂ) (1 / 2) →
        Ft (pt b - b₀) α (A.chart α (i b x)).1 =
          A.factor α (A.chart α (i b x)).1 * (G : X b → ℂ) x := by
    intro b hb
    have hb' : pt b ∈ ball b₀ δ' := ball_subset_ball (min_le_right _ _) hb
    have hF := hfib b (hnear hb')
    obtain ⟨G, hG⟩ := hexG b hb'
    obtain ⟨H, hH⟩ := hF.exists_isNumer G.2
    have hhb : pt b - b₀ ∈ ball (0 : P) δ₂ := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact lt_of_lt_of_le hb (min_le_left _ _)
    have heq := hFu _ hhb H (hF.solves hH le_rfl) (by
      rw [← hG]
      exact congrArg L (funext fun α => (hF.centres_eq one_pos le_rfl hH α).symm))
    have hval : ∀ α x, x ∉ range (q b) → i b x ∈ (A.chart α).source →
        (A.chart α (i b x)).1 ∈ ball (0 : ℂ) (1 / 2) →
        Ft (pt b - b₀) α (A.chart α (i b x)).1 =
          A.factor α (A.chart α (i b x)).1 * (G : X b → ℂ) x := fun α x hx hα hz => by
      rw [← heq α _ (ball_subset_closedBall hz)]
      exact hH.2 α x hα (ball_subset_ball (by norm_num) hz) hx
    refine ⟨G, funext fun x => ?_, fun _ => hG, hval⟩
    change F (i b x) = _
    by_cases hx : x ∈ range (q b)
    · obtain ⟨j, rfl⟩ := hx
      have : ¬ (π (i b (q b j)) ∈ ball b₀ A.radius ∧ ∀ k, i b (q b j) ≠ s k (π (i b (q b j)))) :=
        fun h => h.2 j (by rw [hF.proj, hF.apply_pole])
      exact (dif_neg this).trans (G.2.2.1 j).symm
    have hy : π (i b x) ∈ ball b₀ A.radius ∧ ∀ k, i b x ≠ s k (π (i b x)) := by
      rw [hF.proj]
      exact ⟨hF.mem_ball, fun k hk => hx ⟨k, (hF.injective (hk.trans (hF.apply_pole k).symm)).symm⟩⟩
    obtain ⟨hc, hc'⟩ := (A.cover (i b x) hy.1).choose_spec
    simp only [F, dif_pos hy]
    rw [show π (i b x) - b₀ = pt b - b₀ by rw [hF.proj], hval _ x hx hc hc',
      mul_div_cancel_left₀ _ (A.factor_ne_zero hc hy.1 hy.2)]
  have hpoint : ∀ y, π y ∈ ball b₀ δ → ∀ α, y ∈ (A.chart α).source →
      (A.chart α y).1 ∈ ball (0 : ℂ) (1 / 2) → (∀ j, y ≠ s j (π y)) →
      Ft (A.chart α y).2 α (A.chart α y).1 = A.factor α (A.chart α y).1 * F y := by
    intro y hy α hα hz hne
    obtain ⟨b, hb⟩ := hbase (π y) (ball_subset_ball hδR hy)
    obtain ⟨x, rfl⟩ := (hfam b).2.2.2.1.superset (show y ∈ π ⁻¹' {pt b} from hb.symm)
    obtain ⟨G, hG, -, hval⟩ := hfun b (hb ▸ hy)
    rw [show F (i b x) = (G : X b → ℂ) x from congrFun hG x, A.snd_eq α _ hα, ← hb]
    refine hval α x (fun ⟨j, hj⟩ => hne j ?_) hα hz
    rw [← hb, ← hj, (hfam b).2.2.2.2]
  have hlocal : ∀ α, ∀ y ∈ (A.chart α).source, (A.chart α y).1 ∈ ball (0 : ℂ) (1 / 2) →
      π y ∈ ball b₀ δ →
      MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ) (fun w => Ft (A.chart α w).2 α (A.chart α w).1) y := by
    intro α y hy hz hb
    have hmem : A.chart α y ∈ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : P) δ₂ := by
      refine ⟨hz, ?_⟩
      rw [A.snd_eq α y hy, mem_ball_zero_iff, ← dist_eq_norm]
      exact lt_of_lt_of_le hb (min_le_left _ _)
    exact (mdifferentiableAt_iff_differentiableAt.2 ((hFd α).differentiableAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hmem))).comp y
      ((A.mdifferentiableOn α y hy).mdifferentiableAt ((A.chart α).open_source.mem_nhds hy))
  refine ⟨δ, hδ, hδR, F, fun b hb => ?_, ?_, ?_, ?_⟩
  · obtain ⟨G, hG, -⟩ := hfun b hb
    exact hG ▸ G.2
  · have hb₁δ : pt b₁ ∈ ball b₀ δ := by rw [hb₁]; exact mem_ball_self hδ
    obtain ⟨G, hG, hL, -⟩ := hfun b₁ hb₁δ
    have h := hL (ball_subset_ball (min_le_right _ _) hb₁δ)
    change L (T₁ G) = L (T₁ f) at h
    rw [hLT, hLT] at h
    rw [hG, hT₁ (congrArg Subtype.val h)]
  · rintro y ⟨hy, hne⟩
    obtain ⟨α, hα, hz⟩ := A.cover y (hδA hy)
    have hf := A.factor_ne_zero hα (hδA hy) hne
    have hN := hlocal α y hα hz hy
    have hD : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ) (fun w => (A.chart α w).1) y :=
      (ContinuousLinearMap.fst ℂ ℂ P).mdifferentiableAt.comp y
        ((A.mdifferentiableOn α y hα).mdifferentiableAt ((A.chart α).open_source.mem_nhds hα))
    have hg : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ)
        (fun w => Ft (A.chart α w).2 α (A.chart α w).1 * (A.factor α (A.chart α w).1)⁻¹) y :=
      hN.mul (MDifferentiableAt.comp (g := fun z => (A.factor α z)⁻¹) y
        (mdifferentiableAt_iff_differentiableAt.2 (((A.differentiable_factor α) _).inv hf)) hD)
    refine (hg.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    have h1 : ∀ᶠ w in 𝓝 y, π w ∈ ball b₀ δ :=
      hπ.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hy)
    have h2 : ∀ᶠ w in 𝓝 y, ∀ j, w ≠ s j (π w) := eventually_all.2 fun j => by
      have hc : ContinuousAt (fun w => (w, s j (π w))) y :=
        continuousAt_id.prodMk (((hs j).1.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (ball_subset_ball hδR hy))).comp hπ.continuous.continuousAt)
      exact hc.preimage_mem_nhds ((isClosed_diagonal.isOpen_compl).mem_nhds (hne j))
    have hcont : ContinuousAt (fun w => (A.chart α w).1) y := hD.continuousAt
    filter_upwards [h1, h2, (A.chart α).open_source.mem_nhds hα,
      hcont.preimage_mem_nhds (isOpen_ball.mem_nhds hz),
      hcont.preimage_mem_nhds (((A.differentiable_factor α).continuous.isOpen_preimage _
        isOpen_ne).mem_nhds hf)] with w hw1 hw2 hw3 hw4 hw5
    rw [hpoint w hw1 α hw3 hw4 hw2, mul_right_comm, mul_inv_cancel₀ hw5, one_mul]
  · intro j
    obtain ⟨α, hα⟩ := A.exists_pole j
    set W := (A.chart α).source ∩
      ((fun y => (A.chart α y).1) ⁻¹' ball (0 : ℂ) (1 / 2) ∩ π ⁻¹' ball b₀ δ)
    have hWo : IsOpen W := by
      rw [show W = ((A.chart α).source ∩ (fun y => (A.chart α y).1) ⁻¹' ball (0 : ℂ) (1 / 2)) ∩
        π ⁻¹' ball b₀ δ from (inter_assoc _ _ _).symm]
      exact ((continuous_fst.comp_continuousOn (A.chart α).continuousOn).isOpen_inter_preimage
        (A.chart α).open_source isOpen_ball).inter (isOpen_ball.preimage hπ.continuous)
    obtain ⟨hcs, hc0⟩ := A.centre_mem α j hα b₀ (mem_ball_self A.radius_pos)
    have hiff : ∀ y ∈ W, (A.chart α y).1 = 0 ↔ y = s j (π y) := fun y hy => by
      obtain ⟨hys, hyc⟩ := A.centre_mem α j hα _ (hδA hy.2.2)
      refine ⟨fun h => (A.chart α).injOn hy.1 hys (hyc.symm ▸ Prod.ext h (A.snd_eq α y hy.1)),
        fun h => ?_⟩
      rw [h, hyc]
    refine ⟨A.chart α, W, fun y => Ft (A.chart α y).2 α (A.chart α y).1, hWo, inter_subset_left,
      ⟨hcs, ?_, ?_⟩, fun y hy => A.snd_eq α y hy.1, A.mdifferentiableOn α,
      A.mdifferentiableOn_symm α, hiff,
      fun y hy => (hlocal α y hy.1 hy.2.1 hy.2.2).mdifferentiableWithinAt, fun y hy hne => ?_⟩
    · change (A.chart α (s j b₀)).1 ∈ ball (0 : ℂ) (1 / 2)
      rw [hc0]
      exact mem_ball_self (by norm_num)
    · change π (s j b₀) ∈ ball b₀ δ
      rw [(hs j).2 b₀ (mem_ball_self hR)]
      exact mem_ball_self hδ
    · have hne' : ∀ k, y ≠ s k (π y) := fun k hk => by
        by_cases hkj : A.pole α = some k
        · rw [hα, Option.some.injEq] at hkj
          exact hne (hkj ▸ hk)
        · exact A.avoid α k hkj _ (hδA hy.2.2) (hk ▸ hy.1)
      have h0 : (A.chart α y).1 ≠ 0 := fun h => hne ((hiff y hy).1 h)
      dsimp only
      rw [eq_div_iff h0, hpoint y hy.2.2 α hy.1 hy.2.1 hne', mul_comm]
      simp [DiscAtlas.factor, hα]

end StableMappingClass.Moduli
