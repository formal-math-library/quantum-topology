/-
Isomorphisms of families of curves with functions of the same branch values.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreSlice
import Canon.Lemmas.StableMappingClass.Moduli.Family.GlueMaps

/-!
# Families with the same branch values

Two families of compact curves with functions are biholomorphic near the fibres over a point,
compatibly with the functions, when an isomorphism of these fibres is given, round corresponding
points there are coordinates in which both functions are the same and the isomorphism is the
identity, and off finitely many points the functions and projections are locally injective.

## Main definitions

* `StableMappingClass.Moduli.IsMatched`

## Main results

* `StableMappingClass.Moduli.exists_fibred_biholomorph`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V V' P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup P] [NormedSpace ℂ P]
  {E E' : Type} [TopologicalSpace E] [ChartedSpace V E] [TopologicalSpace E'] [ChartedSpace V' E']

/-- Fibred coordinates at `z'` and `z` in which `F'` and `F` are the same function. -/
structure IsMatched (V V' : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [ChartedSpace V E] [ChartedSpace V' E']
    (π : E → P) (π' : E' → P) (b₀ : P) (F : E → ℂ) (F' : E' → ℂ)
    (Φ' : OpenPartialHomeomorph E' (ℂ × P)) (Φ : OpenPartialHomeomorph E (ℂ × P)) : Prop where
  snd : ∀ y ∈ Φ.source, (Φ y).2 = π y - b₀
  snd' : ∀ y ∈ Φ'.source, (Φ' y).2 = π' y - b₀
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Φ Φ.source
  mdifferentiableOn' : MDifferentiableOn 𝓘(ℂ, V') 𝓘(ℂ, ℂ × P) Φ' Φ'.source
  mdifferentiableOn_symm : MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Φ.symm Φ.target
  mdifferentiableOn_symm' : MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V') Φ'.symm Φ'.target
  eq : ∀ p ∈ Φ.target, p ∈ Φ'.target → F (Φ.symm p) = F' (Φ'.symm p)

variable {π : E → P} {π' : E' → P} {b₀ : P} {F : E → ℂ} {F' : E' → ℂ}
  {Φ' : OpenPartialHomeomorph E' (ℂ × P)} {Φ : OpenPartialHomeomorph E (ℂ × P)}

/-- Matched coordinates read backwards. -/
theorem IsMatched.symm (h : IsMatched V V' π π' b₀ F F' Φ' Φ) :
    IsMatched V' V π' π b₀ F' F Φ Φ' :=
  ⟨h.snd', h.snd, h.mdifferentiableOn', h.mdifferentiableOn, h.mdifferentiableOn_symm',
    h.mdifferentiableOn_symm, fun p hp hp' => (h.eq p hp' hp).symm⟩

/-- What the identification by matched coordinates keeps. -/
theorem IsMatched.map (h : IsMatched V V' π π' b₀ F F' Φ' Φ) {y : E'} (hy : y ∈ Φ'.source)
    (hy' : Φ' y ∈ Φ.target) : π (Φ.symm (Φ' y)) = π' y ∧ F (Φ.symm (Φ' y)) = F' y := by
  refine ⟨?_, ?_⟩
  · have h1 := h.snd _ (Φ.map_target hy')
    rw [Φ.right_inv hy', h.snd' y hy] at h1
    exact (sub_left_inj.1 h1).symm
  · rw [h.eq _ hy' (Φ'.map_source hy), Φ'.left_inv hy]

/-- Local identifications of two families near a fibre agree near it where one function and its
projection are locally injective, so they glue. -/
theorem exists_fibred_map [T2Space E'] [Nonempty E] (hπ' : Continuous π') {R : ℝ} (hR : 0 < R)
    (hK : IsCompact (π' ⁻¹' closedBall b₀ R))
    {X : Type*} {j : X → E} {j' : X → E'} (hrange : range j' = π' ⁻¹' {b₀})
    {A : Type*} {Φ' : A → OpenPartialHomeomorph E' (ℂ × P)}
    {Φ : A → OpenPartialHomeomorph E (ℂ × P)}
    (hM : ∀ α, IsMatched V V' π π' b₀ F F' (Φ' α) (Φ α)) {U : A → Set E'} (hU : ∀ α, IsOpen (U α))
    (hUs : ∀ α, U α ⊆ (Φ' α).source ∩ Φ' α ⁻¹' (Φ α).target) (hcov : ∀ x, ∃ α, j' x ∈ U α)
    (hval : ∀ α x, j' x ∈ U α → (Φ α).symm (Φ' α (j' x)) = j x)
    (hinj : ∀ α β x, α ≠ β → j' x ∈ U α → j' x ∈ U β →
      ∃ N ∈ 𝓝 (j x), InjOn (fun y => (F y, π y)) N) :
    ∃ δ > (0 : ℝ), δ ≤ R ∧ ∃ L : E' → E, (∀ x, L (j' x) = j x) ∧
      (∀ α x, j' x ∈ U α → L =ᶠ[𝓝 (j' x)] fun y => (Φ α).symm (Φ' α y)) ∧
      ∀ y, π' y ∈ ball b₀ δ → π (L y) = π' y ∧ F (L y) = F' y ∧
        MDifferentiableAt 𝓘(ℂ, V') 𝓘(ℂ, V) L y ∧ ∃ α, L y ∈ (Φ α).source := by
  have hfib : ∀ y, π' y = b₀ → ∃ x, j' x = y := fun y hy => hrange.superset hy
  have hsymmc : ∀ α, ContinuousOn (fun y => (Φ α).symm (Φ' α y)) (U α) := fun α =>
    (Φ α).continuousOn_symm.comp ((Φ' α).continuousOn.mono fun y hy => (hUs α hy).1)
      fun y hy => (hUs α hy).2
  obtain ⟨δ, hδ, hδR, L, hLc, hL⟩ := exists_glue_near_fibre hπ' hR hK hU
    (L := fun α y => (Φ α).symm (Φ' α y))
    (fun y hy => by obtain ⟨x, rfl⟩ := hfib y hy; exact hcov x) (fun α β y hy hα hβ => by
      obtain ⟨x, rfl⟩ := hfib y hy
      rcases eq_or_ne α β with rfl | hne
      · exact EventuallyEq.rfl
      obtain ⟨N, hN, hNinj⟩ := hinj α β x hne hα hβ
      have hmem : ∀ γ, j' x ∈ U γ → ∀ᶠ y in 𝓝 (j' x),
          y ∈ U γ ∧ (Φ γ).symm (Φ' γ y) ∈ N := fun γ hγ => by
        refine ((hU γ).eventually_mem hγ).and ?_
        exact ((hsymmc γ).continuousAt ((hU γ).mem_nhds hγ)).preimage_mem_nhds (by
          rwa [hval γ x hγ])
      filter_upwards [hmem α hα, hmem β hβ] with y hyα hyβ
      refine hNinj hyα.2 hyβ.2 ?_
      obtain ⟨e1, e2⟩ := (hM α).map (hUs α hyα.1).1 (hUs α hyα.1).2
      obtain ⟨e3, e4⟩ := (hM β).map (hUs β hyβ.1).1 (hUs β hyβ.1).2
      exact Prod.ext (e2.trans e4.symm) (e1.trans e3.symm))
  refine ⟨δ, hδ, hδR, L, fun x => ?_, fun α x hx => hLc α _ (hrange.subset (mem_range_self x)) hx,
    fun y hy => ?_⟩
  · obtain ⟨α, hα⟩ := hcov x
    rw [(hLc α _ (hrange.subset (mem_range_self x)) hα).self_of_nhds]
    exact hval α x hα
  · obtain ⟨α, hα, hLα⟩ := hL y hy
    obtain ⟨h1, h2⟩ := hUs α hα
    obtain ⟨e1, e2⟩ := (hM α).map h1 h2
    rw [hLα.self_of_nhds]
    refine ⟨e1, e2, ?_, α, (Φ α).map_target h2⟩
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hLα
    exact (((hM α).mdifferentiableOn_symm _ h2).mdifferentiableAt
      ((Φ α).open_target.mem_nhds h2)).comp y
      (((hM α).mdifferentiableOn' _ h1).mdifferentiableAt ((Φ' α).open_source.mem_nhds h1))

variable [T2Space E] [T2Space E']
  {X X' : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [Nonempty X] [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X'] [CompactSpace X']
  [Nonempty X']

omit [RiemannSurface X'] [CompactSpace X'] [Nonempty X'] in
/-- A holomorphic map into the total space with values in one fibre is holomorphic into it. -/
theorem mdifferentiableAt_of_comp_fibre {Φ : OpenPartialHomeomorph E (ℂ × P)} {b : P}
    (hΦ : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Φ Φ.source)
    (hΦ' : MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Φ.symm Φ.target)
    (hsnd : ∀ y ∈ Φ.source, (Φ y).2 = π y - b₀) {i : X → E}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) i) (hinj : Injective i)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V) i x)) (hrange : range i = π ⁻¹' {b})
    {g : X' → X} (hg : Continuous g) {x : X'} (hx : i (g x) ∈ Φ.source)
    (hig : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, V) (i ∘ g) x) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := by
  obtain ⟨ψ, hψ, hψs, hψc, -, -⟩ := exists_sliceChart hΦ hΦ' hsnd hi hinj himm hrange
  have hgx : g x ∈ ψ.source := hψs.symm ▸ hx
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => (Φ (i (g y))).1) x :=
    ((ContinuousLinearMap.fst ℂ ℂ P).mdifferentiableAt).comp x
      (((hΦ _ hx).mdifferentiableAt (Φ.open_source.mem_nhds hx)).comp x hig)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ.symm (Φ (i (g x))).1 :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)).mdifferentiableAt
      (ψ.open_target.mem_nhds (hψc (g x) ▸ ψ.map_source hgx))
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hgx)] with y hy
  change g y = ψ.symm (Φ (i (g y))).1
  rw [← hψc, ψ.left_inv hy]

omit [CompactSpace X] in
/-- **Families with the same branch values are biholomorphic near a fibre.** -/
theorem exists_fibred_biholomorph (hπ : Continuous π) (hπ' : Continuous π') {R : ℝ} (hR : 0 < R)
    (hK : IsCompact (π ⁻¹' closedBall b₀ R)) (hK' : IsCompact (π' ⁻¹' closedBall b₀ R))
    {i₁ : X → E} (hi₁ : Continuous i₁) (hi₁inj : Injective i₁) (hrange : range i₁ = π ⁻¹' {b₀})
    {i₁' : X' → E'} (hi₁' : Continuous i₁') (hi₁inj' : Injective i₁')
    (hrange' : range i₁' = π' ⁻¹' {b₀})
    (e₀ : RiemannSurface.Biholomorph X' X) {S : Set X'} (hS : S.Finite)
    (hpairs : ∀ x, ∃ Φ' Φ, IsMatched V V' π π' b₀ F F' Φ' Φ ∧ i₁' x ∈ Φ'.source ∧
      i₁ (e₀.toEquiv x) ∈ Φ.source ∧ (∀ᶠ y in 𝓝 x, Φ (i₁ (e₀.toEquiv y)) = Φ' (i₁' y)) ∧
      (x ∉ S → InjOn (fun y => (F y, π y)) Φ.source ∧
        InjOn (fun y => (F' y, π' y)) Φ'.source)) :
    ∃ δ > (0 : ℝ), δ ≤ R ∧ ∃ L : E' → E, (∀ x, L (i₁' x) = i₁ (e₀.toEquiv x)) ∧
      (∀ y, π' y ∈ ball b₀ δ → π (L y) = π' y ∧ F (L y) = F' y ∧
        MDifferentiableAt 𝓘(ℂ, V') 𝓘(ℂ, V) L y) ∧
      ∀ b ∈ ball b₀ δ, ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
        [CompactSpace Y] [Nonempty Y] (i : Y → E) (Y' : Type) [TopologicalSpace Y']
        [ChartedSpace ℂ Y'] [RiemannSurface Y'] [CompactSpace Y'] [Nonempty Y'] (i' : Y' → E'),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) i → Injective i →
        (∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V) i y)) → range i = π ⁻¹' {b} →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V') i' → Injective i' →
        (∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V') i' y)) → range i' = π' ⁻¹' {b} →
        ∃ e : RiemannSurface.Biholomorph Y' Y, ∀ y, i (e.toEquiv y) = L (i' y) := by
  classical
  have : Nonempty E := Nonempty.map i₁ inferInstance
  have : Nonempty E' := Nonempty.map i₁' inferInstance
  choose Φ' Φ hM hmem' hmem heq hinj using hpairs
  set j : X' → E := fun x => i₁ (e₀.toEquiv x)
  have hj : Continuous j := hi₁.comp e₀.mdifferentiable_toFun.continuous
  have hjinj : Injective j := hi₁inj.comp e₀.toEquiv.injective
  have hjrange : range j = π ⁻¹' {b₀} := by
    rw [← hrange]
    exact e₀.toEquiv.surjective.range_comp i₁
  -- where each pair is used
  have hW : ∀ x, ∃ W : Set X', IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, (y ∈ S → y = x) ∧
      i₁' y ∈ (Φ' x).source ∧ j y ∈ (Φ x).source ∧ Φ x (j y) = Φ' x (i₁' y) := fun x => by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ S → y = x :=
      (((hS.sdiff (t := {x})).isClosed.isOpen_compl).eventually_mem fun h => h.2 rfl).mono
        fun y hy hyS => by_contra fun hne => hy ⟨hyS, hne⟩
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 (h1.and
      ((hi₁'.continuousAt.eventually ((Φ' x).open_source.eventually_mem (hmem' x))).and
        ((hj.continuousAt.eventually ((Φ x).open_source.eventually_mem (hmem x))).and (heq x))))
    exact ⟨W, hWo, hxW, hW⟩
  choose W hWo hxW hW using hW
  let U' : X' → Set E' := fun x =>
    ((Φ' x).source ∩ Φ' x ⁻¹' (Φ x).target) ∩ (i₁' '' (W x)ᶜ)ᶜ
  let U : X' → Set E := fun x =>
    ((Φ x).source ∩ Φ x ⁻¹' (Φ' x).target) ∩ (j '' (W x)ᶜ)ᶜ
  have hU' : ∀ x, IsOpen (U' x) := fun x =>
    ((Φ' x).continuousOn.isOpen_inter_preimage (Φ' x).open_source (Φ x).open_target).inter
      ((hWo x).isClosed_compl.isCompact.image hi₁').isClosed.isOpen_compl
  have hU : ∀ x, IsOpen (U x) := fun x =>
    ((Φ x).continuousOn.isOpen_inter_preimage (Φ x).open_source (Φ' x).open_target).inter
      ((hWo x).isClosed_compl.isCompact.image hj).isClosed.isOpen_compl
  have hmemU' : ∀ α x, i₁' x ∈ U' α ↔ x ∈ W α := fun α x => by
    refine ⟨fun h => by_contra fun hx => h.2 ⟨x, hx, rfl⟩, fun h => ⟨⟨(hW α x h).2.1, ?_⟩, ?_⟩⟩
    · rw [mem_preimage, ← (hW α x h).2.2.2]
      exact (Φ α).map_source (hW α x h).2.2.1
    · rintro ⟨y, hy, hyx⟩
      obtain rfl := hi₁inj' hyx
      exact hy h
  have hmemU : ∀ α x, j x ∈ U α ↔ x ∈ W α := fun α x => by
    refine ⟨fun h => by_contra fun hx => h.2 ⟨x, hx, rfl⟩, fun h => ⟨⟨(hW α x h).2.2.1, ?_⟩, ?_⟩⟩
    · rw [mem_preimage, (hW α x h).2.2.2]
      exact (Φ' α).map_source (hW α x h).2.1
    · rintro ⟨y, hy, hyx⟩
      obtain rfl := hjinj hyx
      exact hy h
  have hspec : ∀ {α β x}, α ≠ β → x ∈ W α → x ∈ W β → x ∉ S := fun hne hα hβ hS =>
    hne (((hW _ _ hα).1 hS).symm.trans ((hW _ _ hβ).1 hS))
  obtain ⟨δ₁, hδ₁, hδ₁R, L, hLj, hLα, hL⟩ := exists_fibred_map hπ' hR hK'
    (j := j) hrange' hM hU' (fun α => inter_subset_left)
    (fun x => ⟨x, (hmemU' x x).2 (hxW x)⟩)
    (fun α x h => by
      obtain ⟨-, -, h2, h3⟩ := hW α x ((hmemU' α x).1 h)
      rw [← h3, (Φ α).left_inv h2])
    (fun α β x hne h h' => ⟨_, (Φ x).open_source.mem_nhds (hmem x),
      (hinj x (hspec hne ((hmemU' α x).1 h) ((hmemU' β x).1 h'))).1⟩)
  obtain ⟨δ₂, hδ₂, -, L', hL'j, hL'α, hL'⟩ := exists_fibred_map hπ hR hK
    (j := i₁') hjrange (fun α => (hM α).symm) hU
    (fun α => inter_subset_left) (fun x => ⟨x, (hmemU x x).2 (hxW x)⟩)
    (fun α x h => by
      obtain ⟨-, h1, -, h3⟩ := hW α x ((hmemU α x).1 h)
      rw [h3, (Φ' α).left_inv h1])
    (fun α β x hne h h' => ⟨_, (Φ' x).open_source.mem_nhds (hmem' x),
      (hinj x (hspec hne ((hmemU α x).1 h) ((hmemU β x).1 h'))).2⟩)
  -- the two maps are inverse near the fibres
  have hinv' : ∀ x, ∀ᶠ y in 𝓝 (i₁' x), L' (L y) = y := fun x => by
    have hx' := (hmemU' x x).2 (hxW x)
    have hc : ContinuousAt L (i₁' x) :=
      (hL _ (by rw [hrange'.subset (mem_range_self x)]; exact mem_ball_self hδ₁)).2.2.1.continuousAt
    have h2 : ∀ᶠ y in 𝓝 (i₁' x), L' (L y) = (Φ' x).symm (Φ x (L y)) :=
      hc.eventually (by rw [hLj x]; exact hL'α x x ((hmemU x x).2 (hxW x)))
    filter_upwards [(hU' x).mem_nhds hx', hLα x x hx', h2] with y hy hy1 hy2
    rw [hy2, hy1, (Φ x).right_inv hy.1.2, (Φ' x).left_inv hy.1.1]
  have hinv : ∀ x, ∀ᶠ y in 𝓝 (j x), L (L' y) = y := fun x => by
    have hx' := (hmemU x x).2 (hxW x)
    have hc : ContinuousAt L' (j x) :=
      (hL' _ (by
        rw [hjrange.subset (mem_range_self x)]; exact mem_ball_self hδ₂)).2.2.1.continuousAt
    have h2 : ∀ᶠ y in 𝓝 (j x), L (L' y) = (Φ x).symm (Φ' x (L' y)) :=
      hc.eventually (by rw [hL'j x]; exact hLα x x ((hmemU' x x).2 (hxW x)))
    filter_upwards [(hU x).mem_nhds hx', hL'α x x hx', h2] with y hy hy1 hy2
    rw [hy2, hy1, (Φ' x).right_inv hy.1.2, (Φ x).left_inv hy.1.1]
  have htube : ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] {p : Z → P}, Continuous p →
      IsCompact (p ⁻¹' closedBall b₀ R) → ∀ {O : Set Z}, IsOpen O → p ⁻¹' {b₀} ⊆ O →
      ∃ δ > (0 : ℝ), p ⁻¹' ball b₀ δ ⊆ O := fun {Z} _ _ {p} hp hKp {O} hO hsub => by
    have hb : b₀ ∉ p '' (p ⁻¹' closedBall b₀ R \ O) := fun ⟨x, hx, hxb⟩ => hx.2 (hsub hxb)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (((hKp.diff hO).image hp).isClosed.isOpen_compl.mem_nhds hb)
    refine ⟨min ε R, lt_min hε hR, fun z hz => by_contra fun hzO => ?_⟩
    exact hball (ball_subset_ball (min_le_left _ _) hz)
      ⟨z, ⟨ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz), hzO⟩, rfl⟩
  obtain ⟨δ₃, hδ₃, hO'⟩ := htube hπ' hK' (isOpen_interior (s := {y | L' (L y) = y})) fun y hy => by
    obtain ⟨x, rfl⟩ := hrange'.superset hy
    exact mem_interior_iff_mem_nhds.2 (hinv' x)
  obtain ⟨δ₄, hδ₄, hO⟩ := htube hπ hK (isOpen_interior (s := {y | L (L' y) = y})) fun y hy => by
    obtain ⟨x, rfl⟩ := hjrange.superset hy
    exact mem_interior_iff_mem_nhds.2 (hinv x)
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    (min_le_left _ _).trans ((min_le_left _ _).trans hδ₁R), L, hLj,
    fun y hy => ⟨(hL y ?_).1, (hL y ?_).2.1, (hL y ?_).2.2.1⟩, ?_⟩
  · exact ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy
  · exact ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy
  · exact ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy
  intro b hb Y _ _ _ _ _ i Y' _ _ _ _ _ i' hi hii himm hri hi' hii' himm' hri'
  have hb' : ∀ {δ : ℝ}, min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ → b ∈ ball b₀ δ := fun h =>
    ball_subset_ball h hb
  have hπi' : ∀ y, π' (i' y) = b := fun y => hri'.subset (mem_range_self y)
  have hπi : ∀ y, π (i y) = b := fun y => hri.subset (mem_range_self y)
  have hLi : ∀ y, π' (i' y) ∈ ball b₀ δ₁ := fun y => by
    rw [hπi']; exact hb' ((min_le_left _ _).trans (min_le_left _ _))
  have hL'i : ∀ y, π (i y) ∈ ball b₀ δ₂ := fun y => by
    rw [hπi]; exact hb' ((min_le_left _ _).trans (min_le_right _ _))
  set g : Y' → Y := fun y => invFun i (L (i' y))
  set g' : Y → Y' := fun y => invFun i' (L' (i y))
  have hg : ∀ y, i (g y) = L (i' y) := fun y =>
    invFun_eq (hri.superset (show π (L (i' y)) = b by rw [(hL _ (hLi y)).1, hπi']))
  have hg' : ∀ y, i' (g' y) = L' (i y) := fun y =>
    invFun_eq (hri'.superset (show π' (L' (i y)) = b by rw [(hL' _ (hL'i y)).1, hπi]))
  have hgc : Continuous g := (hi.continuous.isClosedEmbedding hii).isEmbedding.continuous_iff.2
    (continuous_iff_continuousAt.2 fun y => by
      rw [show i ∘ g = L ∘ i' from funext hg]
      exact (hL _ (hLi y)).2.2.1.continuousAt.comp hi'.continuous.continuousAt)
  have hgc' : Continuous g' := (hi'.continuous.isClosedEmbedding hii').isEmbedding.continuous_iff.2
    (continuous_iff_continuousAt.2 fun y => by
      rw [show i' ∘ g' = L' ∘ i from funext hg']
      exact (hL' _ (hL'i y)).2.2.1.continuousAt.comp hi.continuous.continuousAt)
  have hgd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := fun y => by
    obtain ⟨α, hα⟩ := (hL _ (hLi y)).2.2.2
    refine mdifferentiableAt_of_comp_fibre (hM α).mdifferentiableOn (hM α).mdifferentiableOn_symm
      (hM α).snd hi hii himm hri hgc (by rwa [hg]) ?_
    rw [show i ∘ g = L ∘ i' from funext hg]
    exact (hL _ (hLi y)).2.2.1.comp y (hi' y)
  have hgd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g' := fun y => by
    obtain ⟨α, hα⟩ := (hL' _ (hL'i y)).2.2.2
    refine mdifferentiableAt_of_comp_fibre (hM α).mdifferentiableOn' (hM α).mdifferentiableOn_symm'
      (hM α).snd' hi' hii' himm' hri' hgc' (by rwa [hg']) ?_
    rw [show i' ∘ g' = L' ∘ i from funext hg']
    exact (hL' _ (hL'i y)).2.2.1.comp y (hi y)
  refine ⟨⟨⟨g, g', fun y => hii' ?_, fun y => hii ?_⟩, hgd, hgd'⟩, hg⟩
  · rw [hg', hg]
    exact interior_subset (s := {y | L' (L y) = y}) (hO' (by
      rw [mem_preimage, hπi']; exact hb' ((min_le_right _ _).trans (min_le_left _ _))))
  · rw [hg, hg']
    exact interior_subset (s := {y | L (L' y) = y}) (hO (by
      rw [mem_preimage, hπi]; exact hb' ((min_le_right _ _).trans (min_le_right _ _))))

end StableMappingClass.Moduli
