/-
Paths of a low level and their exchanges are homotopic.
-/
import Canon.Lemmas.Covering.RetractionHomotopy
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Feet

/-!
# The exchange keeps paths up to homotopy

A path of the low level off the feet is carried along the orbits to the middle level, and its
exchange to the same path along the orbits of the second flow.  So both are homotopic in the lower
side to the crossing path closed up by the orbit pieces at the ends, which agree where the orbits
agree.  The retraction along the first flow brings the homotopy into the low level.

## Main results

* `Sutured.Slides.IsSideFlow.homotopic_exchange`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Topology

noncomputable section

/-- The two ways around a continuous square are homotopic. -/
theorem Path.Homotopic.square {X : Type*} [TopologicalSpace X] (K : C(I × I, X)) {a b c d : X}
    (p : Path a b) (r : Path b d) (l : Path a c) (q : Path c d) (hp : ∀ t, p t = K (t, 0))
    (hr : ∀ s, r s = K (1, s)) (hl : ∀ s, l s = K (0, s)) (hq : ∀ t, q t = K (t, 1)) :
    (p.trans r).Homotopic (l.trans q) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  let e₀ : Path ((0 : I), (0 : I)) ((1 : I), (0 : I)) :=
    ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let e₁ : Path ((1 : I), (0 : I)) ((1 : I), (1 : I)) :=
    ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let f₀ : Path ((0 : I), (0 : I)) ((0 : I), (1 : I)) :=
    ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let f₁ : Path ((0 : I), (1 : I)) ((1 : I), (1 : I)) :=
    ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  have ha : a = K (0, 0) := by rw [← hp, p.source]
  have hd : d = K (1, 1) := by rw [← hr, r.target]
  have hb : b = K (1, 0) := by rw [← hp, p.target]
  have hc : c = K (0, 1) := by rw [← hl, l.target]
  subst ha hd hb hc
  have h := (SimplyConnectedSpace.paths_homotopic (e₀.trans e₁) (f₀.trans f₁)).map K
  rw [show p = e₀.map K.continuous from Path.ext (funext hp),
    show r = e₁.map K.continuous from Path.ext (funext hr),
    show l = f₀.map K.continuous from Path.ext (funext hl),
    show q = f₁.map K.continuous from Path.ext (funext hq)]
  convert h using 1 <;> exact (Path.map_trans ..).symm

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g g' : M → ℝ} {Θ Θ' : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S}
  {a a' : Fin d → M} {c : ℝ}

omit [CompactSpace M] in
/-- An orbit piece from the low to the middle level stays between them. -/
theorem climb_mem (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0)
    (hca : ∀ i, c < g (a i)) {q : M} (hqi : q ∈ (𝓡∂ 3).interior M) (hq : g q = c)
    (hr : ∃ t, g (Θ t q) = 0) (s : I) :
    Θ (s * levelTime g Θ 0 q) q ∈ (𝓡∂ 3).interior M ∧ c ≤ g (Θ (s * levelTime g Θ 0 q) q) ∧
      g (Θ (s * levelTime g Θ 0 q) q) ≤ 0 := by
  have h := H.flow
  have hv : v q ≠ 0 := H.field_ne_zero_of_exists_time hc hca (hq.trans_le hc0)
    ⟨0, by rw [h.map_zero, hq]⟩
  have hτ : g (Θ (levelTime g Θ 0 q) q) = 0 := IsHeightFlow.apply_levelTime hr
  have h0 : 0 ≤ levelTime g Θ 0 q := (h.strictMono_height hv).le_iff_le.1
    (show g (Θ 0 q) ≤ g (Θ (levelTime g Θ 0 q) q) by rw [hτ, h.map_zero, hq]; exact hc0)
  refine ⟨(h.mem_interior_iff _ q).2 hqi, ?_,
    (h.monotone_height q (mul_le_of_le_one_left h0 s.2.2)).trans_eq hτ⟩
  calc c = g (Θ 0 q) := by rw [h.map_zero, hq]
    _ ≤ _ := h.monotone_height q (mul_nonneg s.2.1 h0)

omit [CompactSpace M] in
/-- A path of the low level and its crossing path, closed up by the orbit pieces at the ends. -/
theorem homotopic_climb (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0)
    (hca : ∀ i, c < g (a i)) {X : Set M}
    (hX : ∀ q ∈ (𝓡∂ 3).interior M, c ≤ g q → g q ≤ 0 → q ∈ X)
    {q₀ q₁ z₀ z₁ : X} (p : Path q₀ q₁) (δ : Path z₀ z₁) (T₀ : Path q₀ z₀) (T₁ : Path q₁ z₁)
    (hpi : ∀ t, (p t : M) ∈ (𝓡∂ 3).interior M) (hpc : ∀ t, g (p t) = c)
    (hr : ∀ t, ∃ s, g (Θ s (p t)) = 0) (hδ : ∀ t, (δ t : M) = levelPoint g Θ 0 (p t))
    (hT₀ : ∀ s : I, (T₀ s : M) = Θ (s * levelTime g Θ 0 q₀) q₀)
    (hT₁ : ∀ s : I, (T₁ s : M) = Θ (s * levelTime g Θ 0 q₁) q₁) :
    (p.trans T₁).Homotopic (T₀.trans δ) := by
  have h := H.flow
  have hv : ∀ t, v (p t : M) ≠ 0 := fun t =>
    H.field_ne_zero_of_exists_time hc hca ((hpc t).trans_le hc0) ⟨0, by rw [h.map_zero, hpc]⟩
  have hmem : ∀ x : I × I, Θ (x.2 * levelTime g Θ 0 (p x.1)) (p x.1) ∈ X := fun x =>
    have h1 := H.climb_mem hc hc0 hca (hpi x.1) (hpc x.1) (hr x.1) x.2
    hX _ h1.1 h1.2.1 h1.2.2
  have hp : Continuous fun x : I × I => (p x.1 : M) :=
    continuous_subtype_val.comp (p.continuous.comp continuous_fst)
  have hτ : Continuous fun x : I × I => levelTime g Θ 0 (p x.1) := continuous_iff_continuousAt.2
    fun x => ContinuousAt.comp (g := levelTime g Θ 0) (f := fun x : I × I => (p x.1 : M))
      (h.continuousAt_levelTime (hv x.1) (hr x.1)) hp.continuousAt
  let K : C(I × I, X) := ⟨fun x => ⟨_, hmem x⟩, (h.continuous_flow.comp
    (((continuous_subtype_val.comp continuous_snd).mul hτ).prodMk hp)).subtype_mk _⟩
  refine Path.Homotopic.square K p T₁ T₀ δ (fun t => Subtype.ext ?_) (fun s => Subtype.ext ?_)
    (fun s => Subtype.ext ?_) fun t => Subtype.ext ?_
  · show _ = Θ (((0 : I) : ℝ) * _) _
    rw [Set.Icc.coe_zero, zero_mul, h.map_zero]
  · show _ = Θ ((s : ℝ) * levelTime g Θ 0 (p 1)) (p 1)
    rw [hT₁, p.target]
  · show _ = Θ ((s : ℝ) * levelTime g Θ 0 (p 0)) (p 0)
    rw [hT₀, p.source]
  · show _ = Θ (((1 : I) : ℝ) * levelTime g Θ 0 (p t)) (p t)
    rw [Set.Icc.coe_one, one_mul, hδ]
    rfl

omit [CompactSpace M] in
/-- Orbit pieces of the two flows which run along one another are homotopic. -/
theorem homotopic_tracks (H : IsSideFlow ι C a v g Θ) (H' : IsSideFlow ι C a' v' g' Θ')
    (hc : -1 < c) (hc0 : c < 0) (hca : ∀ i, c < g (a i)) (hca' : ∀ i, c < g' (a' i)) {X : Set M}
    (hside : ∀ q ∈ (𝓡∂ 3).interior M, c ≤ g q → g q ≤ 0 → c ≤ g' q ∧ g' q ≤ 0)
    {q z : X} (T T' : Path q z) (hqi : (q : M) ∈ (𝓡∂ 3).interior M) (hq : g q = c)
    (hq' : g' q = c) (hr : ∃ t, g (Θ t q) = 0) (hr' : ∃ t, g' (Θ' t q) = 0)
    (hT : ∀ s : I, (T s : M) = Θ (s * levelTime g Θ 0 q) q)
    (hT' : ∀ s : I, (T' s : M) = Θ' (s * levelTime g' Θ' 0 q) q)
    (horb : ∀ s, c ≤ g (Θ s q) → g (Θ s q) ≤ 0 → ∃ s', Θ' s' q = Θ s q) :
    T'.Homotopic T := by
  have h' := H'.flow
  have hv : v' q ≠ 0 := H'.field_ne_zero_of_exists_time hc hca' (hq'.trans_le hc0.le)
    ⟨0, by rw [h'.map_zero, hq']⟩
  set τ := levelTime g' Θ' 0 (q : M)
  have hτ : g' (Θ' τ q) = 0 := IsHeightFlow.apply_levelTime hr'
  have h0 : 0 < τ := (h'.strictMono_height hv).lt_iff_lt.1
    (show g' (Θ' 0 q) < g' (Θ' τ q) by rw [hτ, h'.map_zero, hq']; exact hc0)
  -- the time of the second flow along the first piece
  set u : I → ℝ := fun s => levelTime g' Θ' (g' (T s)) q
  have key : ∀ s : I, Θ' (u s) q = (T s : M) ∧ 0 ≤ u s ∧ u s ≤ τ ∧
      ∃ t, g' (Θ' t q) = g' (T s) := fun s => by
    obtain ⟨hi, h1, h2⟩ := H.climb_mem hc hc0.le hca hqi hq hr s
    obtain ⟨s', hs'⟩ := horb _ h1 h2
    obtain ⟨h3, h4⟩ := hside _ hi h1 h2
    rw [← hT] at hs' h3 h4
    have he : u s = s' := h'.levelTime_eq hv (by rw [hs'])
    refine ⟨he ▸ hs', (h'.strictMono_height hv).le_iff_le.1 ?_,
      (h'.strictMono_height hv).le_iff_le.1 ?_, s', by rw [hs']⟩ <;> simp only [he, hs', hτ]
    · rw [h'.map_zero, hq']; exact h3
    · exact h4
  have hu : Continuous u := continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (g := fun y : ℝ × M => levelTime g' Θ' y.1 y.2)
      (f := fun s : I => (g' (T s), (q : M)))
      (h'.continuousAt_levelTime₂ hv (key s).2.2.2)
      (((h'.contMDiff_height.continuous.comp (continuous_subtype_val.comp T.continuous)).prodMk
        continuous_const).continuousAt)
  let f : I → I := fun s =>
    ⟨u s / τ, div_nonneg (key s).2.1 h0.le, (div_le_one h0).2 (key s).2.2.1⟩
  have hf : Continuous f := (hu.div_const τ).subtype_mk _
  have hf0 : f 0 = 0 := Subtype.ext <| by
    show u 0 / τ = 0
    rw [show u 0 = 0 from h'.levelTime_eq hv (by rw [h'.map_zero, T.source]), zero_div]
  have hf1 : f 1 = 1 := Subtype.ext <| by
    show u 1 / τ = 1
    have : u 1 = τ := h'.levelTime_eq hv (by
      rw [T.target, ← T'.target, hT' 1, Set.Icc.coe_one, one_mul])
    rw [this, div_self h0.ne']
  have he : T = T'.reparam f hf hf0 hf1 := Path.ext <| funext fun s => Subtype.ext <| by
    rw [Path.coe_reparam, comp_apply, hT']
    show (T s : M) = Θ' (u s / τ * τ) q
    rw [div_mul_cancel₀ _ h0.ne', (key s).1]
  exact he ▸ ⟨Path.Homotopy.reparam T' f hf hf0 hf1⟩

/-- **A path and its exchange are homotopic in the low level.** -/
theorem homotopic_exchange (H : IsSideFlow ι C a v g Θ) (H' : IsSideFlow ι C a' v' g' Θ')
    (hc : -1 < c) (hc0 : c < 0) (hca : ∀ i, c < g (a i)) (hca' : ∀ i, c < g' (a' i)) {F : Set M}
    (hF : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g q = c)
    (hF' : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g' q = c)
    (hside : ∀ q ∈ (𝓡∂ 3).interior M, c ≤ g q ∧ g q ≤ 0 ↔ c ≤ g' q ∧ g' q ≤ 0)
    [LocallyPathConnectedSpace F]
    (hloop : ∀ x : F, ∃ N ∈ 𝓝 x, ∀ (a : F) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hfin : {y : F | ¬∃ t, g (Θ t y) = 0}.Finite) {x y : F} (p p' : Path x y)
    (hp : ∀ t, ∃ s, g (Θ s (p t)) = 0)
    (hp' : ∀ t, (p' t : M) = levelPoint g' Θ' c (levelPoint g Θ 0 (p t)))
    (hx : ∀ s, c ≤ g (Θ s x) → g (Θ s x) ≤ 0 → ∃ s', Θ' s' x = Θ s x)
    (hy : ∀ s, c ≤ g (Θ s y) → g (Θ s y) ≤ 0 → ∃ s', Θ' s' y = Θ s y) :
    p'.Homotopic p := by
  classical
  have h := H.flow
  have h' := H'.flow
  set X : Set M := {q | q ∈ (𝓡∂ 3).interior M ∧ c ≤ g q ∧ g q ≤ 0}
  have hFX : ∀ w : F, (w : M) ∈ X := fun w =>
    have h1 := (hF w).1 w.2
    ⟨h1.1, h1.2.ge, h1.2.trans_le hc0.le⟩
  -- the crossing path and its exchange
  have hcross : ∀ t, levelPoint g Θ 0 (p t) ∈ X ∧ (∃ s, g' (Θ' s (p' t)) = 0) ∧
      levelPoint g' Θ' 0 (p' t) = levelPoint g Θ 0 (p t) := fun t => by
    obtain ⟨w, hw, hwp, -⟩ :=
      H.exists_crossing hc hc0.le hca ((hF _).1 (p t).2).1 ((hF _).1 (p t).2).2 (hp t)
    obtain ⟨hwi, hw0⟩ := H.range_eq.subset (mem_range_self w)
    obtain ⟨-, -, h2, h3⟩ := H'.levelPoint_low hc hc0.le hca' hw
    rw [hp', ← hwp]
    exact ⟨⟨hwi, hw0.symm ▸ hc0.le, hw0.le⟩, h2, h3⟩
  have hv : ∀ t, v (p t : M) ≠ 0 := fun t =>
    H.field_ne_zero_of_exists_time hc hca (((hF _).1 (p t).2).2.trans_le hc0.le)
      ⟨0, by rw [h.map_zero]; exact ((hF _).1 (p t).2).2⟩
  have hδc : Continuous fun t => levelPoint g Θ 0 (p t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := levelPoint g Θ 0) (f := fun t => (p t : M))
      (h.continuousAt_flow_levelTime (hv t) (hp t))
      (continuous_subtype_val.comp p.continuous).continuousAt
  let q₀ : X := ⟨x, hFX x⟩
  let q₁ : X := ⟨y, hFX y⟩
  let δ : Path (⟨levelPoint g Θ 0 (p 0), (hcross 0).1⟩ : X)
      ⟨levelPoint g Θ 0 (p 1), (hcross 1).1⟩ :=
    ⟨⟨fun t => ⟨_, (hcross t).1⟩, hδc.subtype_mk _⟩, rfl, rfl⟩
  let P : Path q₀ q₁ := ⟨⟨fun t => ⟨p t, hFX _⟩,
    (continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
    Subtype.ext (congrArg (fun w : F => (w : M)) p.source :),
    Subtype.ext (congrArg (fun w : F => (w : M)) p.target :)⟩
  let P' : Path q₀ q₁ := ⟨⟨fun t => ⟨p' t, hFX _⟩,
    (continuous_subtype_val.comp p'.continuous).subtype_mk _⟩,
    Subtype.ext (congrArg (fun w : F => (w : M)) p'.source :),
    Subtype.ext (congrArg (fun w : F => (w : M)) p'.target :)⟩
  -- the orbit pieces
  have track : ∀ (t : I) (w : F), w = p t → ∃ T : Path (⟨w, hFX w⟩ : X) ⟨_, (hcross t).1⟩,
      ∀ s : I, (T s : M) = Θ (s * levelTime g Θ 0 w) w := fun t w hw => by
    subst hw
    have hm := H.climb_mem hc hc0.le hca ((hF _).1 (p t).2).1 ((hF _).1 (p t).2).2 (hp t)
    exact ⟨⟨⟨fun s => ⟨_, hm s⟩, ((h.continuous_orbit _).comp
      (continuous_subtype_val.mul continuous_const)).subtype_mk _⟩,
      Subtype.ext (by simp [h.map_zero]),
      Subtype.ext (by simp [levelPoint])⟩, fun s => rfl⟩
  have track' : ∀ (t : I) (w : F), w = p' t → ∃ T : Path (⟨w, hFX w⟩ : X) ⟨_, (hcross t).1⟩,
      ∀ s : I, (T s : M) = Θ' (s * levelTime g' Θ' 0 w) w := fun t w hw => by
    subst hw
    have hm := H'.climb_mem hc hc0.le hca' ((hF' _).1 (p' t).2).1 ((hF' _).1 (p' t).2).2
      (hcross t).2.1
    exact ⟨⟨⟨fun s => ⟨_, (hm s).1, (hside _ (hm s).1).2 (hm s).2⟩, ((h'.continuous_orbit _).comp
      (continuous_subtype_val.mul continuous_const)).subtype_mk _⟩,
      Subtype.ext (by simp [h'.map_zero]),
      Subtype.ext (by simpa [levelPoint] using (hcross t).2.2)⟩, fun s => rfl⟩
  obtain ⟨T₀, hT₀⟩ := track 0 x p.source.symm
  obtain ⟨T₁, hT₁⟩ := track 1 y p.target.symm
  obtain ⟨T₀', hT₀'⟩ := track' 0 x p'.source.symm
  obtain ⟨T₁', hT₁'⟩ := track' 1 y p'.target.symm
  have h1 := H.homotopic_climb hc hc0.le hca (X := X) (fun q hi h1 h2 => ⟨hi, h1, h2⟩) P δ T₀ T₁
    (fun t => ((hF _).1 (p t).2).1) (fun t => ((hF _).1 (p t).2).2) hp (fun t => rfl) hT₀ hT₁
  have h2 := H'.homotopic_climb hc hc0.le hca' (X := X)
    (fun q hi h1 h2 => ⟨hi, (hside q hi).2 ⟨h1, h2⟩⟩) P' δ T₀' T₁'
    (fun t => ((hF' _).1 (p' t).2).1) (fun t => ((hF' _).1 (p' t).2).2) (fun t => (hcross t).2.1)
    (fun t => (hcross t).2.2.symm) hT₀' hT₁'
  have hsame : ∀ (w : F) (z : X) (T T' : Path (⟨w, hFX w⟩ : X) z), (∃ s, g (Θ s w) = 0) →
      (∃ s, g' (Θ' s w) = 0) → (∀ s, c ≤ g (Θ s w) → g (Θ s w) ≤ 0 → ∃ s', Θ' s' w = Θ s w) →
      (∀ s : I, (T s : M) = Θ (s * levelTime g Θ 0 w) w) →
      (∀ s : I, (T' s : M) = Θ' (s * levelTime g' Θ' 0 w) w) → T'.Homotopic T :=
    fun w z T T' hr hr' horb hT hT' => H.homotopic_tracks H' hc hc0 hca hca'
      (fun q hi h1 h2 => (hside q hi).1 ⟨h1, h2⟩) T T' ((hF _).1 w.2).1 ((hF _).1 w.2).2
      ((hF' _).1 w.2).2 hr hr' hT hT' horb
  have e₀ := hsame x _ T₀ T₀' (p.source ▸ hp 0) (p'.source ▸ (hcross 0).2.1) hx hT₀ hT₀'
  have e₁ := hsame y _ T₁ T₁' (p.target ▸ hp 1) (p'.target ▸ (hcross 1).2.1) hy hT₁ hT₁'
  have hPP : P'.Homotopic P := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    have q1 := Path.Homotopic.Quotient.eq.2 h1
    have q2 := Path.Homotopic.Quotient.eq.2 h2
    simp only [Path.Homotopic.Quotient.mk_trans] at q1 q2
    rw [Path.Homotopic.Quotient.eq.2 e₀, Path.Homotopic.Quotient.eq.2 e₁, ← q1] at q2
    simpa [Path.Homotopic.Quotient.trans_assoc] using congrArg
      (fun r => Path.Homotopic.Quotient.trans r (Path.Homotopic.Quotient.mk T₁).symm) q2
  -- the retraction along the first flow
  set W : Set X := {q | ∃ s, g (Θ s q) = c}
  let π : X → F := fun q => if hq : levelPoint g Θ c q ∈ F then ⟨_, hq⟩ else x
  have hπv : ∀ q ∈ W, (π q : M) = levelPoint g Θ c q := fun q hq => by
    simp only [π, dif_pos ((hF _).2
      ⟨h.levelPoint_mem_interior q.2.1, IsHeightFlow.height_levelPoint hq⟩)]
  have hvW : ∀ q ∈ W, v (q : M) ≠ 0 := fun q hq =>
    H.field_ne_zero_of_exists_time hc hca q.2.2.2 hq
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun q hq =>
    (continuous_subtype_val.continuousAt.eventually
      (h.eventually_levelTime_mem (hvW q hq) hq one_pos)).mono fun _ hq' => hq'.1
  have hπc : ContinuousOn π W := fun q hq =>
    ((Topology.IsInducing.subtypeVal.continuousAt_iff).2
      ((ContinuousAt.comp (g := levelPoint g Θ c) (f := fun q : X => (q : M))
        (h.continuousAt_flow_levelTime (hvW q hq) hq) continuous_subtype_val.continuousAt).congr
          ((hWo.eventually_mem hq).mono fun r hr => (hπv r hr).symm))).continuousWithinAt
  have hnear : ∀ q ∉ W, ∀ O, IsOpen O → {y : F | ¬∃ t, g (Θ t y) = 0} ⊆ O →
      ∀ᶠ r in 𝓝 q, r ∈ W → π r ∈ O := by
    intro q hq O hO hPO
    obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hO
    have h1 := H.eventually_levelPoint_mem_bottom hc hc0.le hca hq hO₁ fun r hr =>
      hPO (show (⟨r, (hF r).2 ⟨hr.1, hr.2.1⟩⟩ : F) ∈ {y : F | ¬∃ t, g (Θ t y) = 0} from hr.2.2)
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with r hr hrW
    show (π r : M) ∈ O₁
    rw [hπv r hrW]
    exact hr r.2.2 hrW
  have hPW : ∀ w : F, (⟨w, hFX w⟩ : X) ∈ W ∧ π ⟨w, hFX w⟩ = w := fun w => by
    have hw : g (Θ 0 w) = c := by rw [h.map_zero]; exact ((hF _).1 w.2).2
    have hwW : (⟨w, hFX w⟩ : X) ∈ W := ⟨0, hw⟩
    exact ⟨hwW, Subtype.ext ((hπv _ hwW).trans
      (h.levelPoint_self (hvW _ hwW) ((hF _).1 w.2).2))⟩
  exact Path.Homotopic.of_partial_retraction hloop hWo hπc hfin hnear
    (fun t => (hPW _).1) (fun t => (hPW _).1) hPP p' p
    (fun t => (hPW _).2.symm) (fun t => (hPW _).2.symm)

end Sutured.Slides.IsSideFlow

end
