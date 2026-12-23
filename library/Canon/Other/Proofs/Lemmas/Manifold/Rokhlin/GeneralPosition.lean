import Canon.Other.Proofs.Lemmas.Manifold.Loop.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Index
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BandIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CurveCovers
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleCircle

/-!
# Index two points in general position

On a four-manifold a gradient-like field can be changed in bands below the critical values so
that every orbit tending to a critical point of index two in a band of heights comes from below
the band and misses a given set covered by curves in the bottom level: the descending circles of
each point are moved off the ascending circles of the lower ones, one after the other.

## Main definitions

* `Canon.DescendsOff f φ a Z p`: every orbit into `p` passes the level `a` outside `Z`.

## Main results

* `Canon.exists_isGradientLike_descendsOff`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- Every other orbit tending to `p` in the future passes the level `a` outside `Z`. -/
def DescendsOff {X : Type*} [TopologicalSpace X] (f : X → ℝ) (φ : ℝ → X → X) (a : ℝ) (Z : Set X)
    (p : X) : Prop :=
  ∀ x, x ≠ p → Tendsto (fun t => φ t x) atTop (𝓝 p) → ∃ t, f (φ t x) = a ∧ φ t x ∉ Z

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  {f : X → ℝ} {V V' : X → EuclideanSpace ℝ (Fin 4)} {φ φ' : ℝ → X → X} {a : ℝ} {Z : Set X} {p : X}

/-- A change of the field above a point does not disturb the orbits into it. -/
theorem DescendsOff.congr (hd : DescendsOff f φ a Z p) (hφ : IsFlowOf φ V)
    (h' : IsGradientLike f V')
    (hφ' : IsFlowOf φ' V') (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) X))
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} (hpc : f p ≤ c)
    (heq : ∀ x, f x ≤ c → V' x = V x) : DescendsOff f φ' a Z p := fun x hxp hx => by
  have hle : ∀ t, f (φ' t x) ≤ f p := fun t =>
    (h'.monotone_height hφ' hf x).ge_of_tendsto ((hf.continuous.tendsto p).comp hx) t
  have he := hφ'.eq_of_forall_eq hφ hV fun t => (heq _ ((hle t).trans hpc)).symm
  obtain ⟨t, ht⟩ := hd x hxp (hx.congr fun t => (he t).symm)
  exact ⟨t, by rwa [← he t]⟩

/-- A point other than a critical one tending to it is below it. -/
private theorem height_lt (h : IsGradientLike f V) (hφ : IsFlowOf φ V)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {x : X} (hx : Tendsto (fun t => φ t x) atTop (𝓝 p))
    (hxp : x ≠ p) : f x < f p := by
  by_cases hc : IsCriticalPoint (𝓡 4) f x
  · exact absurd (tendsto_nhds_unique (tendsto_const_nhds (x := x) (f := atTop (α := ℝ)))
      (hx.congr fun t => h.flow_eq_self hφ hc t)) hxp
  · have h1 : f (φ 0 x) < f (φ 1 x) := h.strictMono_height hφ hf hc one_pos
    rw [hφ.map_zero] at h1
    exact h1.trans_le
      ((h.monotone_height hφ hf x).ge_of_tendsto ((hf.continuous.tendsto p).comp hx) 1)

omit [T2Space X] in
/-- The linear chart of a point of index two. -/
theorem IsGradientLike.exists_isLinearChart_two (h : IsGradientLike f V)
    (hp : IsCriticalPoint (𝓡 4) f p) (hidx : HasMorseIndex 4 f p 2) :
    ∃ χ, IsLinearChart V p 2 χ := by
  obtain ⟨i, χ, ⟨h₁, h₂, h₃, h₄⟩, hX⟩ := h.2.2 p hp
  have hi : min i 4 = 2 :=
    HasMorseIndex.unique ⟨min_le_right _ _, χ, h₁, h₂, h₃, fun x hx => by
      rw [h₄ x hx]; simp only [morseSign_min]⟩ hidx
  exact ⟨χ, h₁, h₂, h₃, fun x hx l => by rw [hX x hx l, ← hi, morseSign_min]⟩

private theorem morseSign_two_one (l : Fin 4) : morseSign 2 l = 1 ↔ l ≠ 0 ∧ l ≠ 1 := by
  fin_cases l <;> simp [morseSign] <;> norm_num

private theorem morseSign_two_neg_one (l : Fin 4) : morseSign 2 l = -1 ↔ l ≠ 2 ∧ l ≠ 3 := by
  fin_cases l <;> simp [morseSign] <;> norm_num

variable {b : ℝ} (hf : IsMorseFunction (𝓡 4) f) {top : ℝ} (hlt : ∀ x, f x < top)
  (hsub : ∀ c < top, IsCompact {x | f x ≤ c})
  (hfin : {x | IsCriticalPoint (𝓡 4) f x}.Finite)
  (hinj : InjOn f {x | IsCriticalPoint (𝓡 4) f x})
  (ha : ∀ x, IsCriticalPoint (𝓡 4) f x → f x ≠ a)
  (hidx : ∀ x, IsCriticalPoint (𝓡 4) f x → f x ∈ Ioo a b → HasMorseIndex 4 f x 2)
  (hZ : IsClosed Z) (hZc : CoveredByCurves (𝓡 4) Z)

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] in
include hf hsub in
/-- The compact bands of heights. -/
private theorem isCompact_band {c c' : ℝ} (hc : c' < top) : IsCompact (f ⁻¹' Icc c c') :=
  (hsub c' hc).of_isClosed_subset (isClosed_Icc.preimage hf.1.continuous) fun _ hx => hx.2

include hf hlt hsub hfin hinj ha hidx hZ hZc in
/-- One point is pushed: the field changes only in the band below it, and afterwards the orbits
into the point pass the bottom level off the given set. -/
theorem IsGradientLike.exists_descendsOff_step (h : IsGradientLike f V) (hφ : IsFlowOf φ V)
    (hp : IsCriticalPoint (𝓡 4) f p) (hpI : f p ∈ Ioo a b) {c c' : ℝ} (hac : a < c) (hcc : c < c')
    (hcp : c' < f p) (hnone : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∉ Ico c (f p))
    (hunit : ∀ x, f x ∈ Icc c c' → differential (𝓡 4) 𝓘(ℝ, ℝ) f x (V x) = 1) :
    ∃ (V' : X → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → X → X), IsGradientLike f V' ∧
      IsFlowOf φ' V' ∧ (∀ x, f x ∉ Ioo c c' → V' x = V x) ∧
      (∀ x, f x ∈ Icc c c' → differential (𝓡 4) 𝓘(ℝ, ℝ) f x (V' x) = 1) ∧
      DescendsOff f φ' a Z p := by
  classical
  have hs := hf.1
  have hc : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ≠ c := fun q hq e =>
    hnone q hq ⟨e.ge, e ▸ hcc.trans hcp⟩
  have hband : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∉ Icc c c' := fun q hq hI =>
    hnone q hq ⟨hI.1, hI.2.trans_lt hcp⟩
  -- a chart above the band, and the descending circle
  have hU : IsOpen {x | c' < f x} := isOpen_lt continuous_const hs.continuous
  obtain ⟨χ₀, hχ₀⟩ := h.exists_isLinearChart_two hp (hidx p hp hpI)
  have hχ := hχ₀.congr hU hcp fun _ _ => (rfl : V _ = V _)
  set χ := χ₀.restr {x | c' < f x}
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset
    (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
  set γ := saddleCircle χ 0 1 r
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hγU : ∀ u, c' < f (γ u) := fun u => by
    have hm := χ.map_target (hr (show (EuclideanSpace.single (0 : Fin 4)
      (r * Real.cos (2 * Real.pi * u)) + EuclideanSpace.single 1
      (r * Real.sin (2 * Real.pi * u)) : EuclideanSpace ℝ (Fin 4)) ∈ coordBox r from fun l => by
        have h1 := mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one (2 * Real.pi * u))
        have h2 := mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one (2 * Real.pi * u))
        fin_cases l <;> simp [abs_mul, abs_of_pos hr0, h1, h2, hr0.le]))
    rw [χ₀.restr_source' _ hU] at hm
    exact hm.2
  have hγp : ∀ u, Tendsto (fun t => φ t (γ u)) atTop (𝓝 p) := fun u => by
    simpa using hχ.tendsto_saddleCircle hr0 hr h01 hφ h.1 (.inl rfl) morseSign_two_one u
  have hγlt : ∀ u, f (γ u) < f p := fun u =>
    height_lt h hφ hs (hγp u) (hχ.saddleCircle_ne hr0 hr h01 u)
  have hγreach : ∀ u, γ u ∈ levelReach f φ c := fun u => by
    refine (h.mem_levelReach_or_tendsto_atBot hφ hs hinj (hcc.trans (hγU u)).le
      (isCompact_band hf hsub (hlt _))).resolve_right ?_
    rintro ⟨q, hq, hqI, -⟩
    exact hnone q hq ⟨hqI.1, hqI.2.trans_lt (hγlt u)⟩
  -- the level
  set L := h.levelClock hφ hs hc
  have : CompactSpace L.Section := h.compactSpace_levelClock hφ hs hc
    ((hsub c (hcc.trans (hcp.trans (hlt p)))).of_isClosed_subset
      (isClosed_singleton.preimage hs.continuous) fun _ hx => le_of_eq hx)
  obtain ⟨y₀, -⟩ := h.exists_incl_levelClock_eq hφ hs hc (apply_levelTime (hγreach 0))
  have : Nonempty L.Section := ⟨y₀⟩
  let proj : X → L.Section := fun x => FlowClock.ofPoint y₀ (φ (levelTime f φ c x) x)
  have hproj : ∀ x ∈ levelReach f φ c,
      FlowClock.incl (proj x) = φ (levelTime f φ c x) x := fun x hx => by
    refine FlowClock.incl_ofPoint y₀ ?_
    obtain ⟨y, hy⟩ := h.exists_incl_levelClock_eq hφ hs hc (apply_levelTime hx)
    rw [← hy]
    exact y.2
  have hprojs : ContMDiffOn (𝓡 4) (𝓡 3) ∞ proj (levelReach f φ c) := fun x hx => by
    have ho := (h.isOpen_levelReach hφ hs hc).mem_nhds hx
    refine (FlowClock.contMDiffAt_of_incl ?_).contMDiffWithinAt
    refine (hφ.contMDiff.contMDiffAt.comp x
      (((h.contMDiffOn_levelTime hφ hs hc).contMDiffAt ho).prodMk
        contMDiffAt_id)).congr_of_eventuallyEq ?_
    filter_upwards [ho] with z hz using hproj z hz
  have hprojy : ∀ (y : L.Section) (s : ℝ), proj (φ s (FlowClock.incl y)) = y := fun y s => by
    have hy : φ s (FlowClock.incl y) ∈ levelReach f φ c :=
      (hφ.flow_mem_levelReach_iff s).2 y.2.1
    refine FlowClock.isEmbedding_incl.injective ?_
    have hy0 : FlowClock.incl y ∈ levelReach f φ c := y.2.1
    rw [hproj _ hy, h.levelTime_flow hφ hs hc hy0,
      show levelTime f φ c (FlowClock.incl y) = 0 from neg_eq_zero.1 y.2.2, ← hφ.map_add]
    simp [hφ.map_zero]
  -- what is to be avoided
  set good : Set X :=
    levelReach f φ a ∩ (fun x => φ (levelTime f φ a x) x) ⁻¹' Zᶜ with hgood
  have hgoodo : IsOpen good := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (h.isOpen_levelReach hφ hs ha) hZ.isOpen_compl
    exact hφ.continuous.comp_continuousOn
      ((h.contMDiffOn_levelTime hφ hs ha).continuousOn.prodMk continuousOn_id)
  set B : Set L.Section := FlowClock.incl ⁻¹' goodᶜ
  have hB : IsClosed B := hgoodo.isClosed_compl.preimage FlowClock.isEmbedding_incl.continuous
  -- the ascending circles of the lower points, and the set to avoid in space
  let P := {q : X | IsCriticalPoint (𝓡 4) f q ∧ f q ∈ Ioo a b}
  have hPfin : P.Finite := hfin.subset fun q hq => hq.1
  have : Countable P := hPfin.countable.to_subtype
  choose e he using fun q : P => h.exists_isLinearChart_two q.2.1 (hidx q q.2.1 q.2.2)
  choose ρ hρ0 hρ using fun q : P => exists_coordBox_subset
    ((e q).open_target.mem_nhds ((he q).map_center ▸ (e q).map_source (he q).mem_source))
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  set S : Set X := Z ∪ ⋃ q : P, range (saddleCircle (e q) 2 3 (ρ q))
  have hS : CoveredByCurves (𝓡 4) S := hZc.union <| .iUnion fun q =>
    coveredByCurves_range ((he q).contMDiff_saddleCircle (hρ0 q) (hρ q) h23)
  have hBc : B ⊆ proj '' (S ∩ levelReach f φ c) := fun y hy => by
    by_cases hya : FlowClock.incl y ∈ levelReach f φ a
    · refine ⟨φ (levelTime f φ a (FlowClock.incl y)) (FlowClock.incl y),
        ⟨.inl (not_not.1 fun hn => hy ⟨hya, hn⟩), (hφ.flow_mem_levelReach_iff _).2 y.2.1⟩,
        hprojy y _⟩
    · have hyc := h.apply_incl_levelClock hφ hs hc y
      rcases h.mem_levelReach_or_tendsto_atBot hφ hs hinj (hyc ▸ hac.le)
        (isCompact_band hf hsub (hlt _)) with h' | ⟨q, hq, hqI, hlim⟩
      · exact absurd h' hya
      · rw [hyc] at hqI
        let q' : P := ⟨q, hq, hqI.1.lt_of_ne (ha q hq).symm,
          hqI.2.trans_lt ((hcc.trans hcp).trans hpI.2)⟩
        have hne : FlowClock.incl y ≠ q := fun e' => hc q hq (e' ▸ hyc)
        obtain ⟨t, u, htu⟩ := (he q').exists_flow_eq_saddleCircle (hρ0 q') (hρ q') h23 hφ h.1
          (.inr rfl) morseSign_two_neg_one hne
          (by simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot)
        refine ⟨φ t (FlowClock.incl y), ⟨.inr (mem_iUnion.2 ⟨q', u, htu.symm⟩),
          (hφ.flow_mem_levelReach_iff _).2 y.2.1⟩, hprojy y t⟩
  obtain ⟨Kc, hKc, hKs, hKB⟩ :=
    ((hS.image (h.isOpen_levelReach hφ hs hc) hprojs).mono hBc)
  have : Countable Kc := hKc.to_subtype
  -- the isotopy of the level, and the twist
  have hγs : ContMDiff 𝓘(ℝ) (𝓡 4) ∞ γ := hχ.contMDiff_saddleCircle hr0 hr h01
  obtain ⟨g, ⟨Φ, hΦ, hΦ', h0, hΦ1, -⟩, hg⟩ := exists_isIsotopicToIdIn_disjoint_periodic hB
    (k := fun γ' : Kc => (γ' : ℝ → L.Section)) (fun γ' => hKs _ γ'.2)
    (fun y hy => by simpa [mem_iUnion] using hKB hy) isOpen_univ (subset_univ B)
    (c := fun _ : Unit => proj ∘ γ) (fun _ => hprojs.comp_contMDiff hγs hγreach)
    (fun _ u => congrArg proj (periodic_saddleCircle u))
  obtain ⟨V', φ', h', hφ', hoff, hunit', htw⟩ :=
    h.exists_bandTwist hφ hs hc hunit hcc hband Φ hΦ hΦ' h0
  refine ⟨V', φ', h', hφ', hoff, hunit', fun x hxp hx => ?_⟩
  -- the orbit passes the circle, the band and, moved, the bottom level
  have hEq : EqOn V' V {x | c' < f x} := fun z hz => hoff z fun hI => hI.2.not_gt hz
  have hχ' : IsLinearChart V' p 2 χ := ⟨hχ.mem_atlas, hχ.mem_source, hχ.map_center, fun z hz l => by
    rw [hEq (by rw [χ₀.restr_source' _ hU] at hz; exact hz.2)]
    exact hχ.differential_apply z hz l⟩
  obtain ⟨t, u, htu⟩ := hχ'.exists_flow_eq_saddleCircle hr0 hr h01 hφ' h'.1 (.inl rfl)
    morseSign_two_one hxp (by simpa using hx)
  set y := proj (γ u)
  have hyl : FlowClock.incl y = φ (levelTime f φ c (γ u)) (γ u) := hproj _ (hγreach u)
  set s := c' - c + levelTime f φ c (γ u)
  have hfs : f (φ s (γ u)) = c' := by
    rw [hφ.map_add, ← hyl, h.height_eq_add_of_unit hφ hs hunit
      (h.apply_incl_levelClock hφ hs hc y) ⟨(sub_pos.2 hcc).le, le_rfl⟩, add_sub_cancel]
  have hm := h.monotone_height hφ hs (γ u)
  have hs0 : s < 0 := by
    by_contra hn
    have := hm (not_lt.1 hn)
    simp only [hφ.map_zero, hfs] at this
    linarith [hγU u]
  have heqI : EqOn (fun t => φ' t (γ u)) (fun t => φ t (γ u)) (Ioo s 1) :=
    hφ.eqOn_of_forall_eq hφ' h'.1 ⟨hs0, one_pos⟩ fun t ht => hoff _ fun hI =>
      absurd (hfs ▸ hm ht.1.le : c' ≤ f (φ t (γ u))) hI.2.not_ge
  have hcont : ∀ {ψ : ℝ → X → X} {U : X → EuclideanSpace ℝ (Fin 4)}, IsFlowOf ψ U →
      Continuous fun t => ψ t (γ u) :=
    fun hψ => hψ.continuous.comp (continuous_id.prodMk continuous_const)
  have hs' : φ' s (γ u) = φ s (γ u) := heqI.closure (hcont hφ') (hcont hφ) (by
    rw [closure_Ioo (hs0.trans one_pos).ne]
    exact left_mem_Icc.2 (hs0.trans one_pos).le)
  have hcross : φ' (c' - c) (FlowClock.incl (g y)) = φ s (γ u) := by
    rw [htw, ← hΦ1, Diffeomorph.symm_apply_apply, hyl, ← hφ.map_add]
  have hback : φ' (s - (c' - c)) (γ u) = FlowClock.incl (g y) := by
    rw [← hcross] at hs'
    rw [sub_eq_add_neg, add_comm, hφ'.map_add, hs', hφ'.neg_apply]
  have hgood' : FlowClock.incl (g y) ∈ good := not_not.1 fun hn =>
    (hg ()).notMem_of_mem_left ⟨y, ⟨u, rfl⟩, rfl⟩ hn
  set τ := levelTime f φ a (FlowClock.incl (g y))
  set w := FlowClock.incl (g y)
  have hwc : f w = c := h.apply_incl_levelClock hφ hs hc (g y)
  have hwa : f (φ τ w) = a := apply_levelTime hgood'.1
  have hmw := h.monotone_height hφ hs w
  have hτ : τ < 0 := by
    by_contra hn
    have := hmw (not_lt.1 hn)
    simp only [hφ.map_zero, hwa, hwc] at this
    linarith
  have hcont' : ∀ {ψ : ℝ → X → X} {U : X → EuclideanSpace ℝ (Fin 4)}, IsFlowOf ψ U →
      Continuous fun t => ψ t (φ τ w) :=
    fun hψ => hψ.continuous.comp (continuous_id.prodMk continuous_const)
  have heqJ : EqOn (fun t => φ' t (φ τ w)) (fun t => φ t (φ τ w)) (Ioo (-1) (-τ)) :=
    hφ.eqOn_of_forall_eq hφ' h'.1 ⟨by norm_num, neg_pos.2 hτ⟩ fun v hv => hoff _ fun hI => by
      have := hmw (show v + τ ≤ 0 by linarith [hv.2])
      simp only [hφ.map_zero, hwc, hφ.map_add] at this
      linarith [hI.1]
  have hτ' : φ' τ w = φ τ w := by
    have e := heqJ.closure (hcont' hφ') (hcont' hφ) (x := -τ) (by
      rw [closure_Ioo (by linarith)]
      exact right_mem_Icc.2 (by linarith))
    simp only [hφ.neg_apply] at e
    conv_lhs => rw [← e]
    rw [hφ'.apply_neg]
  refine ⟨τ + (s - (c' - c)) + t, ?_⟩
  rw [hφ'.map_add, htu, hφ'.map_add, hback, hτ']
  exact ⟨hwa, hgood'.2⟩

include hf hlt hsub hfin hinj ha hidx hZ hZc in
/-- Below a proper height, a gradient-like field can be changed so that every orbit into a point
of the band `(a, b)`, all of index two, passes the level `a` off a closed set covered by
curves. Below a height above the critical values it changes only over the band. -/
theorem exists_isGradientLike_descendsOff (h : IsGradientLike f V) :
    ∃ (V' : X → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → X → X), IsGradientLike f V' ∧
      IsFlowOf φ' V' ∧
      (∀ p, IsCriticalPoint (𝓡 4) f p → f p ∈ Ioo a b → DescendsOff f φ' a Z p) ∧
      ∃ s, (∀ p, IsCriticalPoint (𝓡 4) f p → f p < s) ∧
        ∀ x, f x ≤ s → f x ∉ Ioo a b → V' x = V x := by
  classical
  set P := (hfin.inter_of_left (f ⁻¹' Ioo a b)).toFinset with hP
  have hPiff : ∀ p, p ∈ P ↔ IsCriticalPoint (𝓡 4) f p ∧ f p ∈ Ioo a b := fun p => by simp [hP]
  -- room below each point
  have hex : ∀ p : P, ∃ c c', a < c ∧ c < c' ∧ c' < f p ∧
      ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∉ Ico c (f p) := fun p => by
    obtain ⟨hp, hpI⟩ := (hPiff p).1 p.2
    have hev : ∀ᶠ c in 𝓝[<] f p, a < c ∧ c < f p ∧
        ∀ q ∈ {x | IsCriticalPoint (𝓡 4) f x}, f q < f p → f q < c :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hpI.1)).and
        ((eventually_mem_nhdsWithin (a := f p) (s := Iio (f p))).and
          (hfin.eventually_all.2 fun q _ => by
          rcases lt_or_ge (f q) (f p) with hq | hq
          · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hq)).mono
              fun c hc _ => hc
          · exact Eventually.of_forall fun c hlt => absurd hlt hq.not_gt))
    obtain ⟨c, hac, hcp, hcq⟩ := hev.exists
    obtain ⟨c', hc1, hc2⟩ := exists_between hcp
    exact ⟨c, c', hac, hc1, hc2, fun q hq hI => (hcq q hq hI.2).not_ge hI.1⟩
  choose c c' hac hcc hcp hnone using hex
  -- the bands are disjoint
  have hsep : ∀ p q : P, f q < f p → f q < c p := fun p q hqp =>
    lt_of_not_ge fun hn => hnone p q ((hPiff q).1 q.2).1 ⟨hn, hqp⟩
  obtain ⟨V₀, φ₀, h₀, hφ₀, hunit, top', htop', hkeep⟩ := h.exists_unit_on hf hlt hsub hfin
    (K := ⋃ p : P, Icc (c p) (c' p)) (isCompact_iUnion fun _ => isCompact_Icc)
    (fun q hq hK => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 hK
      exact hnone p q hq ⟨hp.1, hp.2.trans_lt (hcp p)⟩)
    (fun t ht => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 ht
      exact hp.2.trans_lt ((hcp p).trans (hlt _)))
    (isOpen_Ioo (a := a) (b := b)).isClosed_compl (disjoint_left.2 fun t ht ht' => ht <| by
      obtain ⟨p, hp⟩ := mem_iUnion.1 ht'
      exact ⟨(hac p).trans_le hp.1, hp.2.trans_lt ((hcp p).trans ((hPiff p).1 p.2).2.2)⟩)
  suffices key : ∀ s : Finset P, ∃ (V' : X → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → X → X),
      IsGradientLike f V' ∧ IsFlowOf φ' V' ∧
      (∀ (p : P) x, f x ∈ Icc (c p) (c' p) →
        differential (𝓡 4) 𝓘(ℝ, ℝ) f x (V' x) = 1) ∧
      (∀ x, f x ∉ Ioo a b → V' x = V₀ x) ∧
      ∀ p ∈ s, DescendsOff f φ' a Z p by
    obtain ⟨V', φ', h', hφ', -, hkeep', hd⟩ := key Finset.univ
    exact ⟨V', φ', h', hφ', fun p hp hpI =>
      hd ⟨p, (hPiff p).2 ⟨hp, hpI⟩⟩ (Finset.mem_univ _), top', htop',
      fun x hx hxI => (hkeep' x hxI).trans (hkeep x hx hxI)⟩
  intro s
  induction s using Finset.induction_on_max_value (fun p : P => f p) with
  | empty =>
    exact ⟨V₀, φ₀, h₀, hφ₀, fun p x hx => hunit x (mem_iUnion.2 ⟨p, hx⟩), fun _ _ => rfl,
      fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert p s hps hmax ih =>
    obtain ⟨V₁, φ₁, h₁, hφ₁, hu₁, hk₁, hd₁⟩ := ih
    obtain ⟨hp, hpI⟩ := (hPiff p).1 p.2
    obtain ⟨V₂, φ₂, h₂, hφ₂, hoff, hu₂, hdp⟩ := h₁.exists_descendsOff_step hf hlt hsub hfin hinj ha
      hidx hZ hZc hφ₁ hp hpI (hac p) (hcc p) (hcp p) (hnone p) (hu₁ p)
    refine ⟨V₂, φ₂, h₂, hφ₂, fun q x hx => ?_, fun x hx => ?_, fun q hq => ?_⟩
    rotate_left
    · rw [hoff x fun hI => hx ⟨(hac p).trans hI.1, hI.2.trans ((hcp p).trans hpI.2)⟩, hk₁ x hx]
    rotate_left
    · by_cases hxI : f x ∈ Ioo (c p) (c' p)
      · exact hu₂ x (Ioo_subset_Icc_self hxI)
      · rw [hoff x hxI]
        exact hu₁ q x hx
    rcases Finset.mem_insert.1 hq with rfl | hqs
    · exact hdp
    have hlt' : f q < f p := (hmax q hqs).lt_of_ne fun e => hps <| by
      have : q = p := Subtype.ext (hinj ((hPiff q).1 q.2).1 hp e)
      exact this ▸ hqs
    exact (hd₁ q hqs).congr hφ₁ h₂ hφ₂ h₁.1 hf.1 (hsep p q hlt').le
      fun x hx => hoff x fun hI => hx.not_gt hI.1

end Canon

end
