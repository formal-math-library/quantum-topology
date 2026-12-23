/-
The level set of a function on a surface as a closed oriented one-manifold with a flow bicollar.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.FlowCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LevelBicollar.Flows
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar
import Canon.Lemmas.Manifold.OrbitManifold
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# The bicollar of a level set swept out by two flows

Let `f` be a real function on an oriented surface `F` and `c` a level with compact level set.
Suppose `F` carries two smooth flows: `ΘY`, which raises `f` at unit speed near the level, and
`ΘT`, which preserves `f`, such that for every point `x` of the level set the flow box
`(s, t) ↦ ΘY s (ΘT t x)` is an orientation-preserving local diffeomorphism at the origin.  Then
the level set is a closed oriented one-manifold `L`, charted by the orbits of `ΘT`, and
`β (s, y) = ΘY s y` is a bicollar of it: `Manifold.exists_bicollar_of_level_flows`.

## Main results

* `Manifold.isLocalDiffeomorphAt_flowBox_of_level`, `Manifold.preservesAt_flowBox_of_level`: the
  flow box is an orientation-preserving local diffeomorphism everywhere.
* `Manifold.isLocalHomeomorph_levelOrbit`: the orbit maps of `ΘT` in the level set are local
  homeomorphisms.
* `Manifold.exists_bicollar_of_level_flows`: the level set as a one-manifold with bicollar.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [ChartedSpace H F]

/-! ### Flows -/

/-- A translation of the real line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sub_const (a : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t - a :=
  (Diffeomorph.mk ⟨fun t => t - a, fun t => t + a, fun t => sub_add_cancel t a,
    fun t => add_sub_cancel_right t a⟩ (contDiff_id.sub contDiff_const).contMDiff
    (contDiff_id.add contDiff_const).contMDiff).isLocalDiffeomorph

section FlowBox

variable {f : F → ℝ} {c δ : ℝ} {ΘY ΘT : ℝ → F → F}

/-- If the flow box of two flows, the second of which preserves the level set `f = c`, is a
local diffeomorphism at the origin for every point of the level set, then it is a local
diffeomorphism everywhere. -/
theorem isLocalDiffeomorphAt_flowBox_of_level
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ΘY p.1 p.2)
    (hY0 : ∀ x, ΘY 0 x = x) (hYadd : ∀ s t x, ΘY (s + t) x = ΘY s (ΘY t x))
    (hTadd : ∀ s t x, ΘT (s + t) x = ΘT s (ΘT t x)) (hfT : ∀ t x, f (ΘT t x) = f x)
    (hbox : ∀ x, f x = c → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0))
    {x : F} (hx : f x = c) (s t : ℝ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x))
      (s, t) := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (fun a : ℝ => a - s) (fun b : ℝ => b - t)) (s, t) :=
    (isLocalDiffeomorph_sub_const s s).prodMap (isLocalDiffeomorph_sub_const t t)
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 (ΘT t x)))
      (Prod.map (fun a : ℝ => a - s) (fun b : ℝ => b - t) (s, t)) := by
    rw [Prod.map_apply, sub_self, sub_self]
    exact hbox _ ((hfT t x).trans hx)
  have h3 := IsLocalDiffeomorphAt.comp I F (IsLocalDiffeomorphAt.comp I F h1 h2)
    (isLocalDiffeomorph_of_flow hY hY0 hYadd s _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 (Eventually.of_forall fun q => ?_)
  change ΘY s (ΘY (q.1 - s) (ΘT (q.2 - t) (ΘT t x))) = ΘY q.1 (ΘT q.2 x)
  rw [← hYadd, ← hTadd, add_sub_cancel, sub_add_cancel]

/-- In the level set `f = c`, the orbit maps of a flow preserving `f` are local homeomorphisms
of the real line, provided the flow boxes with a flow raising `f` at unit speed are local
diffeomorphisms at the origin. -/
theorem isLocalHomeomorph_levelOrbit (hδ : 0 < δ)
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ΘT p.1 p.2)
    (hY0 : ∀ x, ΘY 0 x = x) (hTadd : ∀ s t x, ΘT (s + t) x = ΘT s (ΘT t x))
    (hfY : ∀ s x, |f x - c| < δ → |f x + s - c| < δ → f (ΘY s x) = f x + s)
    (hfT : ∀ t x, f (ΘT t x) = f x)
    (hbox : ∀ x, f x = c → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0))
    (y : f ⁻¹' {c}) :
    IsLocalHomeomorph fun t : ℝ => (⟨ΘT t y.1, (hfT t y.1).trans y.2⟩ : f ⁻¹' {c}) := by
  set γ : ℝ → f ⁻¹' {c} := fun t => ⟨ΘT t y.1, (hfT t y.1).trans y.2⟩ with hγ
  have hcont : Continuous γ :=
    (hT.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hc : ∀ t, f (ΘT t y.1) = c := fun t => (hfT t y.1).trans y.2
  have hΨ : ∀ t₀ t : ℝ, ΘY 0 (ΘT t (ΘT t₀ y.1)) = ΘT (t + t₀) y.1 := fun t₀ t => by
    rw [hY0, ← hTadd]
  have hopen : IsOpenMap γ := by
    rw [isOpenMap_iff_nhds_le]
    intro t₀ S hS
    have hS' : γ ⁻¹' S ∈ 𝓝 t₀ := hS
    have hN : {q : ℝ × ℝ | |q.1| < δ ∧ q.2 + t₀ ∈ γ ⁻¹' S} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), |q.1| < δ :=
        (continuous_abs.comp continuous_fst).continuousAt.eventually
          (gt_mem_nhds (by simpa using hδ))
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), q.2 + t₀ ∈ γ ⁻¹' S := by
        have hc2 : ContinuousAt (fun q : ℝ × ℝ => q.2 + t₀) ((0 : ℝ), (0 : ℝ)) :=
          (continuous_snd.add continuous_const).continuousAt
        have hS'' : γ ⁻¹' S ∈ 𝓝 ((0 : ℝ) + t₀) := by rwa [zero_add]
        exact hc2 hS''
      exact h1.and h2
    have h3 := image_mem_nhds_of_isLocalDiffeomorphAt (hbox _ (hc t₀)) hN
    rw [hΨ, zero_add] at h3
    have h4 : Subtype.val ⁻¹' ((fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 (ΘT t₀ y.1))) ''
        {q : ℝ × ℝ | |q.1| < δ ∧ q.2 + t₀ ∈ γ ⁻¹' S}) ∈ 𝓝 (γ t₀) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds h3
    refine mem_of_superset h4 ?_
    rintro z ⟨q, ⟨hq1, hq2⟩, hqz⟩
    have hz : f z.1 = c := z.2
    have hq0 : q.1 = 0 := by
      have h5 := hfY q.1 (ΘT q.2 (ΘT t₀ y.1)) (by rw [hfT, hc, sub_self, abs_zero]; exact hδ)
        (by rw [hfT, hc, add_sub_cancel_left]; exact hq1)
      rw [hfT, hc] at h5
      have h6 : f z.1 = c + q.1 := by rw [← hqz]; exact h5
      linarith
    have hzγ : z = γ (q.2 + t₀) := by
      apply Subtype.ext
      rw [← hqz]
      change ΘY q.1 (ΘT q.2 (ΘT t₀ y.1)) = ΘT (q.2 + t₀) y.1
      rw [hq0, hΨ]
    rw [hzγ]
    exact hq2
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun t₀ => ?_
  obtain ⟨Φ, h0Φ, hΦ⟩ := hbox _ (hc t₀)
  have hcU : Continuous fun t : ℝ => ((0 : ℝ), t - t₀) := by fun_prop
  refine ⟨(fun t : ℝ => ((0 : ℝ), t - t₀)) ⁻¹' Φ.source,
    (Φ.open_source.preimage hcU).mem_nhds (by simpa using h0Φ), ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hcont.comp continuous_subtype_val) ?_ (hopen.domRestrict (Φ.open_source.preimage hcU))
  rintro ⟨t, ht⟩ ⟨t', ht'⟩ htt
  have h7 : ΘT t y.1 = ΘT t' y.1 := congrArg Subtype.val htt
  have h8 : Φ ((0 : ℝ), t - t₀) = Φ ((0 : ℝ), t' - t₀) := by
    rw [← hΦ ht, ← hΦ ht']
    change ΘY 0 (ΘT (t - t₀) (ΘT t₀ y.1)) = ΘY 0 (ΘT (t' - t₀) (ΘT t₀ y.1))
    rw [hΨ, hΨ, sub_add_cancel, sub_add_cancel, h7]
  have h9 := Φ.injOn ht ht' h8
  apply Subtype.ext
  have h10 : t - t₀ = t' - t₀ := congrArg Prod.snd h9
  change t = t'
  linarith

variable [IsManifold I ∞ F] {o : Orientation I F}

/-- If moreover the flow box preserves orientation at the origin for every point of the level
set, then it preserves orientation everywhere. -/
theorem preservesAt_flowBox_of_level
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ΘY p.1 p.2)
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ΘT p.1 p.2)
    (hY0 : ∀ x, ΘY 0 x = x) (hYadd : ∀ s t x, ΘY (s + t) x = ΘY s (ΘY t x))
    (hTadd : ∀ s t x, ΘT (s + t) x = ΘT s (ΘT t x)) (hfT : ∀ t x, f (ΘT t x) = f x)
    (hbox : ∀ x, f x = c → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0))
    (hboxo : ∀ x, f x = c → (lineOrientation.prod lineOrientation).PreservesAt o
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0))
    {x : F} (hx : f x = c) (s t : ℝ) :
    (lineOrientation.prod lineOrientation).PreservesAt o
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (s, t) :=
  Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ isPreconnected_univ
    ((contMDiff_flowBox hY hT x).contMDiffOn.of_le (by simp))
    (fun q _ => by
      obtain ⟨a, b⟩ := q
      exact (isLocalDiffeomorphAt_flowBox_of_level hY hY0 hYadd hTadd hfT hbox hx a b).bijective_mfderiv
        (by simp)) (mem_univ (0, 0)) (hboxo x hx) (mem_univ (s, t))

end FlowBox

/-! ### The level set and its bicollar -/

section Main

variable [IsManifold I ∞ F] [T2Space F]

/-- **The bicollar of a level set swept out by two flows.**  Let `f` be a real function on an
oriented surface `F` whose level set `f = c` is compact, and let `ΘY`, `ΘT` be smooth flows on
`F` such that `ΘY` raises `f` at unit speed where `|f - c| < δ`, `ΘT` preserves `f`, and for
every point `x` of the level set the flow box `(s, t) ↦ ΘY s (ΘT t x)` is a local diffeomorphism
at the origin which preserves orientation there.  Then there are a closed oriented one-manifold
`L` and a smooth local diffeomorphism `β : ℝ × L → F` which is injective where `|s| < δ`, with
`f (β (s, y)) = c + s` there, and covers the region `|f - c| < δ`.  The half collar
`(t, y) ↦ β (t, y)`, `t ≥ 0`, preserves orientation and the reflected half collar
`(t, y) ↦ β (-t, y)` reverses it. -/
theorem exists_bicollar_of_level_flows (o : Orientation I F) {f : F → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact (f ⁻¹' {c})) {ΘY ΘT : ℝ → F → F}
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ΘY p.1 p.2)
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ΘT p.1 p.2)
    (hY0 : ∀ x, ΘY 0 x = x) (hT0 : ∀ x, ΘT 0 x = x)
    (hYadd : ∀ s t x, ΘY (s + t) x = ΘY s (ΘY t x))
    (hTadd : ∀ s t x, ΘT (s + t) x = ΘT s (ΘT t x))
    (hfY : ∀ s x, |f x - c| < δ → |f x + s - c| < δ → f (ΘY s x) = f x + s)
    (hfT : ∀ t x, f (ΘT t x) = f x)
    (hbox : ∀ x, f x = c → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0))
    (hboxo : ∀ x, f x = c → (lineOrientation.prod lineOrientation).PreservesAt o
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0)) :
    ∃ (L : BordismB.ClosedOrientedManifold 1) (β : ℝ × L.carrier → F),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) I ∞ β ∧
      (∀ p : ℝ × L.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) I ∞ β p) ∧
      InjOn β {p | |p.1| < δ} ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = c + p.1) ∧
      (∀ x, |f x - c| < δ → x ∈ β '' {p | |p.1| < δ}) ∧
      (∀ p : EuclideanHalfSpace 1 × L.carrier,
        (BordismB.halfLine.prod L.orientation).PreservesAt o
          (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p) ∧
      ∀ p : EuclideanHalfSpace 1 × L.carrier,
        (BordismB.halfLine.prod L.orientation).PreservesAt (-o)
          (fun q : EuclideanHalfSpace 1 × L.carrier => β (-(q.1.1 0), q.2)) p := by
  have : CompactSpace (f ⁻¹' {c}) := isCompact_iff_compactSpace.1 hK
  let φ : ℝ → f ⁻¹' {c} → f ⁻¹' {c} := fun t y => ⟨ΘT t y.1, (hfT t y.1).trans y.2⟩
  obtain ⟨L, e, hL⟩ := exists_closedOrientedManifold_of_flow φ (fun y => Subtype.ext (hT0 y.1))
    (fun s t y => Subtype.ext (hTadd s t y.1))
    (isLocalHomeomorph_levelOrbit hδ hT hY0 hTadd hfY hfT hbox)
  -- the inclusion of the level set and the orbit maps
  let ι : L.carrier → F := fun l => (e l).1
  have hfι : ∀ l, f (ι l) = c := fun l => (e l).2
  let γ : L.carrier → ℝ → L.carrier := fun l t => e.symm (φ t (e l))
  have hγ0 : ∀ l, γ l 0 = l := fun l => by
    have h : φ 0 (e l) = e l := Subtype.ext (hT0 _)
    change e.symm (φ 0 (e l)) = l
    rw [h, e.symm_apply_apply]
  have hιγ : ∀ l t, ι (γ l t) = ΘT t (ι l) := fun l t => by
    change (e (e.symm (φ t (e l)))).1 = _
    rw [e.apply_symm_apply]
  have hγd : ∀ l, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (γ l) 0 := fun l => (hL (e l) 0).1
  have hγo : ∀ l, lineOrientation.PreservesAt L.orientation (γ l) 0 := fun l => (hL (e l) 0).2
  have hι : ContMDiff (𝓡 1) I ∞ ι := by
    intro l
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (ι ∘ γ l) 0 := by
      have h3 : ι ∘ γ l = fun t => ΘT t (ι l) := funext (hιγ l)
      rw [h3]
      exact (hT.comp (contMDiff_id.prodMk contMDiff_const)) 0
    have h4 := (hγd l).contMDiffAt_comp_iff.1 h2
    rwa [hγ0] at h4
  -- the bicollar, and its expression in the flow boxes
  let β : ℝ × L.carrier → F := fun p => ΘY p.1 (ι p.2)
  have hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) I ∞ β :=
    hY.comp (contMDiff_fst.prodMk (hι.comp contMDiff_snd))
  have hJ : ∀ (s : ℝ) (l : L.carrier), IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (Prod.map id (γ l)) (s, 0) := fun s l =>
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap (hγd l)
  have hβJ : ∀ l : L.carrier, β ∘ Prod.map id (γ l) =
      fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 (ι l)) := fun l => funext fun q => by
    change ΘY q.1 (ι (γ l q.2)) = _
    rw [hιγ]
  have hJ0 : ∀ (s : ℝ) (l : L.carrier), Prod.map id (γ l) (s, 0) = (s, l) := fun s l => by
    rw [Prod.map_apply, hγ0, id]
  have hβd : ∀ p : ℝ × L.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) I ∞ β p := by
    rintro ⟨s, l⟩
    have h1 := isLocalDiffeomorphAt_of_comp_right (hJ s l) (ψ := β) (by
      rw [hβJ]
      exact isLocalDiffeomorphAt_flowBox_of_level hY hY0 hYadd hTadd hfT hbox (hfι l) s 0)
    rwa [hJ0] at h1
  have hβo : ∀ p : ℝ × L.carrier, (lineOrientation.prod L.orientation).PreservesAt o β p := by
    rintro ⟨s, l⟩
    have h1 : (lineOrientation.prod lineOrientation).PreservesAt
        (lineOrientation.prod L.orientation) (Prod.map id (γ l)) (s, 0) :=
      Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _) (hγo l)
        mdifferentiableAt_id ((hγd l).contMDiffAt.mdifferentiableAt (by simp))
    have h2 : (lineOrientation.prod lineOrientation).PreservesAt o
        (β ∘ Prod.map id (γ l)) (s, 0) := by
      rw [hβJ]
      exact preservesAt_flowBox_of_level hY hT hY0 hYadd hTadd hfT hbox hboxo (hfι l) s 0
    have h3 := Orientation.PreservesAt.of_comp_right h1 h2
      (by rw [hJ0]; exact (hβ _).mdifferentiableAt (by simp))
      ((hJ s l).contMDiffAt.mdifferentiableAt (by simp))
    rwa [hJ0] at h3
  have hfβ : ∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = c + p.1 := fun p hp => by
    have h := hfY p.1 (ι p.2) (by rw [hfι, sub_self, abs_zero]; exact hδ)
      (by rw [hfι, add_sub_cancel_left]; exact hp)
    rw [hfι] at h
    exact h
  refine ⟨L, β, hβ, hβd, ?_, hfβ, ?_, fun p => ?_, fun p => ?_⟩
  · rintro ⟨s, l⟩ hp ⟨s', l'⟩ hp' h
    have hs : s = s' := by
      have h1 := hfβ _ hp
      rw [h] at h1
      have h2 : c + s = c + s' := h1.symm.trans (hfβ _ hp')
      linarith
    subst hs
    have h3 : ι l = ι l' := by
      have h4 : ΘY (-s) (ΘY s (ι l)) = ΘY (-s) (ΘY s (ι l')) := congrArg (ΘY (-s)) h
      rwa [← hYadd, ← hYadd, neg_add_cancel, hY0, hY0] at h4
    have h5 : e l = e l' := Subtype.ext h3
    rw [e.injective h5]
  · intro x hx
    have hx' : f (ΘY (c - f x) x) = c := by
      rw [hfY (c - f x) x hx (by rw [add_sub_cancel, sub_self, abs_zero]; exact hδ)]
      ring
    refine ⟨(f x - c, e.symm ⟨ΘY (c - f x) x, hx'⟩), hx, ?_⟩
    change ΘY (f x - c) (e (e.symm ⟨ΘY (c - f x) x, hx'⟩)).1 = x
    rw [e.apply_symm_apply, ← hYadd, sub_add_sub_cancel, sub_self, hY0]
  · exact Orientation.PreservesAt.halfCollar (hβo _) ((hβ _).mdifferentiableAt (by simp))
  · exact Orientation.PreservesAt.halfCollar_neg (hβo _) ((hβ _).mdifferentiableAt (by simp))

end Main

end Manifold
