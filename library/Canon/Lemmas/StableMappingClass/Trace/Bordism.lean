import Canon.Lemmas.StableMappingClass.Trace.Realisation
import Canon.Lemmas.StableMappingClass.Trace.Regular

/-!
# Trace bordisms

A family `A` of objects and a path of parameters, constant near two times, give a family of
bordisms with positive boundary between the pullbacks of `A` at the two ends.

## Main definitions

* `StableMappingClass.Trace.retime A a`: the objects of `A` at new times.
* `StableMappingClass.Trace.traceGraph`: the trace of `A` along a path.
* `StableMappingClass.Trace.traceBordism`: the bordism it gives.

## Main results

* `StableMappingClass.Trace.isPositiveBordism_trace`
-/

open Bundle HigherBord CobordismProgram CobordismProgram.LongManifold Set

open scoped ContDiff Topology

noncomputable section

namespace StableMappingClass.Trace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m k : ℕ}
  {P : ℝ → (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ}

/-- The same manifolds at new times. -/
def retime (A : CobObj F E d l) {a : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a) :
    CobObj F E d l where
  time := a
  isSmooth_time := ha
  cylinder := A.cylinder
  translate_mem := A.translate_mem
  isFamily := A.isFamily

/-- The trace of a family of objects along a path, read off the realisations in finitely many
coordinates of the cylinder near the points of the path. -/
def traceGraph (hP : IsPath P) (A : CobObj F E d l) : Set (GraphInf F E 1 m) :=
  {z | ∃ (U : Set (ExtSimplex l)) (r : ℕ) (M : Set (Total r 1 l))
      (f : verticalBundle M → TotalSpace F E), IsOpen U ∧
      IsFamily d (univ ∩ Prod.snd ⁻¹' U) M ∧ IsBundleMap F M f ∧
      bundleGraph f = A.cylinder ∩ {w | w.1.1.2.2 ∈ U} ∧ z ∈ bundleGraph (traceMap hP f)}

/-- The family below a cylinder is upright. -/
theorem isUpright_of_cylinder {A : CobObj F E d l} {U : Set (ExtSimplex l)} {r : ℕ}
    {M : Set (Total r 1 l)} {f : verticalBundle M → TotalSpace F E}
    {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)} (hM : IsFamily d Ω M)
    (hf : bundleGraph f = A.cylinder ∩ {w | w.1.1.2.2 ∈ U}) : IsUpright d M :=
  ⟨hM.submersion, fun x hx => upright_mem_verticalSpace (a := fun _ => x.2.1 0) (f := f)
    ⟨fun _ => 1, continuous_const, fun _ => one_pos,
      fun z _ => hf ▸ and_congr_left' (mem_iff_setTime_mem A.translate_mem _ z)⟩ hx rfl⟩

/-- The trace is read off any realisation over a parameter of the path. -/
theorem mem_traceGraph_iff (hP : IsPath P) (A : CobObj F E d l) {U : Set (ExtSimplex l)} {r : ℕ}
    {M : Set (Total r 1 l)} {f : verticalBundle M → TotalSpace F E} (hU : IsOpen U)
    (hM : IsFamily d (univ ∩ Prod.snd ⁻¹' U) M) (hf : IsBundleMap F M f)
    (hg : bundleGraph f = A.cylinder ∩ {w | w.1.1.2.2 ∈ U}) {z : GraphInf F E 1 m}
    (hz : graphPathPoint hP z ∈ U) :
    z ∈ traceGraph hP A ↔ z ∈ bundleGraph (traceMap hP f) := by
  refine ⟨?_, fun h => ⟨U, r, M, f, hU, hM, hf, hg, h⟩⟩
  rintro ⟨U', r', M', f', hU', hM', hf', hg', h⟩
  have hz' : graphPathPoint hP z ∈ U' := by
    obtain ⟨⟨⟨x, v⟩, hx, hv⟩, rfl⟩ := h
    exact (hM'.mem_domain _ hx).2
  refine (bundleGraph_traceMap_congr hP (hU.inter hU') (isUpright_of_cylinder hM hg)
    (isUpright_of_cylinder hM' hg') (fun w hw => ?_) ⟨hz, hz'⟩).2 h
  rw [hg, hg']
  exact and_congr_right' (iff_of_true hw.1 hw.2)

/-- The trace is a structured family when near each parameter the path stays in a compact set. -/
theorem isStructuredFamily_traceGraph (hP : IsPath P) (A : CobObj F E d l)
    (hb : ∀ s, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ K : Set (ExtSimplex l), IsCompact K ∧
      ∀ u, ∀ s' ∈ V, pathPoint hP u s' ∈ K) :
    IsStructuredFamily F E d univ (traceGraph hP A) := fun s => by
  obtain ⟨V, hV, hsV, K, hK, hVK⟩ := hb s
  obtain ⟨U, hU, hKU, r, M, f, hM, hf, hg⟩ := A.isFamily.exists_of_isCompact isOpen_univ hK
  have hup := isUpright_of_cylinder hM hg
  obtain ⟨M', f', hM', hf', hg'⟩ := IsStructuredFamily.exists_inter (isFamily_trace hP hM hup)
    (isBundleMap_traceMap hP hup hf) (hV.preimage continuous_snd)
  refine ⟨V, hV, hsV, r, M', f', ?_, hf', ?_⟩
  · convert hM' using 1
    ext p
    exact ⟨fun h => ⟨⟨trivial, hKU (hVK _ _ h.2)⟩, h.2⟩, fun h => ⟨trivial, h.2⟩⟩
  · rw [hg']
    ext z
    exact and_congr_left fun hzV =>
      (mem_traceGraph_iff hP A hU hM hf hg (hKU (hVK _ _ hzV))).symm

/-- Two paths with the same parameter and speed at a triple give it the same membership. -/
theorem mem_traceGraph_congr {P' : ℝ → (Fin (k + 1) → ℝ) → Fin (l + 1) → ℝ} (hP : IsPath P)
    (hP' : IsPath P') (A : CobObj F E d l) {z : GraphInf F E 1 m} {z' : GraphInf F E 1 k}
    (hv : z.1.1.1 = z'.1.1.1) (ht : z.1.1.2.1 = z'.1.1.2.1) (hvec : z.1.2 = z'.1.2)
    (hval : z.2 = z'.2)
    (hpt : P (graphTime z) (graphParam z).1 = P' (graphTime z') (graphParam z').1)
    (hsp : speed P (graphTime z) (graphParam z).1 = speed P' (graphTime z') (graphParam z').1) :
    z ∈ traceGraph hP A ↔ z' ∈ traceGraph hP' A := by
  have hpp : graphPathPoint hP z = graphPathPoint hP' z' := Subtype.ext hpt
  obtain ⟨U, hU, hzU, r, M, f, hM, hf, hg⟩ := A.isFamily.exists_local (graphPathPoint hP z)
  have hup := isUpright_of_cylinder hM hg
  rw [mem_traceGraph_iff hP A hU hM hf hg hzU,
    mem_traceGraph_iff hP' A hU hM hf hg (hpp ▸ hzU)]
  have key : ∀ {i j : ℕ} {Q : ℝ → (Fin (i + 1) → ℝ) → Fin (l + 1) → ℝ}
      {Q' : ℝ → (Fin (j + 1) → ℝ) → Fin (l + 1) → ℝ} (hQ : IsPath Q) (hQ' : IsPath Q')
      {w : GraphInf F E 1 i} {w' : GraphInf F E 1 j}, w.1.1.1 = w'.1.1.1 →
      w.1.1.2.1 = w'.1.1.2.1 → w.1.2 = w'.1.2 → w.2 = w'.2 →
      Q (graphTime w) (graphParam w).1 = Q' (graphTime w') (graphParam w').1 →
      speed Q (graphTime w) (graphParam w).1 = speed Q' (graphTime w') (graphParam w').1 →
      w ∈ bundleGraph (traceMap hQ f) → w' ∈ bundleGraph (traceMap hQ' f) := by
    intro i j Q Q' hQ hQ' w w' h1 h2 h3 h4 h5 h6 hw
    obtain ⟨⟨⟨x, v⟩, hx, hv'⟩, rfl⟩ := hw
    let x' : Total _ 1 j := (x.1, x.2.1, w'.1.1.2.2)
    have h2' : x.2.1 = w'.1.1.2.1 := h2
    have h5' : Q (x.2.1 0) x.2.2.1 = Q' (x.2.1 0) w'.1.1.2.2.1 := by
      refine h5.trans ?_
      rw [h2']
      rfl
    have h6' : speed Q (x.2.1 0) x.2.2.1 = speed Q' (x.2.1 0) w'.1.1.2.2.1 := by
      refine h6.trans ?_
      rw [h2']
      rfl
    have he : traceTotal hQ' x' = traceTotal hQ x :=
      Prod.ext rfl (Prod.ext rfl (Subtype.ext h5'.symm))
    have hx' : traceTotal hQ' x' ∈ M := he.symm ▸ hx
    have hv'' : v ∈ verticalSpace (traceTotal hQ' ⁻¹' M) x' := by
      rw [mem_verticalSpace_trace hQ' hup hx', he]
      have h := (mem_verticalSpace_trace hQ hup hx).1 hv'
      rwa [h6'] at h
    refine ⟨⟨(x', v), hx', hv''⟩, Prod.ext (Prod.ext (Prod.ext h1 (Prod.ext h2 rfl)) h3) ?_⟩
    rw [← h4]
    exact congrArg f (Subtype.ext (Prod.ext he
      (congrArg (fun t => verticalProjection M t v) he)))
  exact ⟨key hP hP' hv ht hvec hval hpt hsp,
    key hP' hP hv.symm ht.symm hvec.symm hval.symm hpt.symm hsp.symm⟩

/-- Where the path stands still the trace is the cylinder over the parameter of the path. -/
theorem mem_traceGraph_of_speed (hP : IsPath P) (A : CobObj F E d l) {z : GraphInf F E 1 m}
    (hsp : speed P (graphTime z) (graphParam z).1 = 0) :
    z ∈ traceGraph hP A ↔
      ((((z.1.1.1, z.1.1.2.1, pathPoint hP (graphTime z) (graphParam z)) : TotalInf 1 l),
        z.1.2), z.2) ∈ A.cylinder := by
  obtain ⟨U, hU, hzU, r, M, f, hM, hf, hg⟩ := A.isFamily.exists_local (graphPathPoint hP z)
  have hup := isUpright_of_cylinder hM hg
  rw [mem_traceGraph_iff hP A hU hM hf hg hzU]
  constructor
  · rintro ⟨⟨⟨x, v⟩, hx, hv⟩, rfl⟩
    have hv' : v ∈ verticalSpace M (traceTotal hP x) := by
      rw [mem_verticalSpace_iff]
      have h := (mem_verticalSpace_trace hP hup hx).1 hv
      change speed P (x.2.1 0) x.2.2.1 = 0 at hsp
      rwa [hsp, smul_zero] at h
    suffices h : ((((traceTotal hP x).toInf), (extendZero r v.1, v.2)),
        traceMap hP f ⟨(x, v), hx, hv⟩) ∈ bundleGraph f from (hg.subset h).1
    refine ⟨⟨(traceTotal hP x, v), hx, hv'⟩, Prod.ext rfl ?_⟩
    exact congrArg f
      (Subtype.ext (Prod.ext rfl (verticalProjection_eq_self hv').symm))
  · intro h
    obtain ⟨⟨⟨y, v⟩, hy, hv⟩, he⟩ := hg.symm.subset ⟨h, hzU⟩
    let x : Total _ 1 m := (y.1, z.1.1.2.1, z.1.1.2.2)
    have hyx : traceTotal hP x = y :=
      Prod.ext rfl (Prod.ext (congrArg (fun w => w.1.1.2.1) he).symm
        (congrArg (fun w => w.1.1.2.2) he).symm)
    have hx : traceTotal hP x ∈ M := hyx.symm ▸ hy
    have hv' : v ∈ verticalSpace (traceTotal hP ⁻¹' M) x := by
      rw [mem_verticalSpace_trace hP hup hx, hyx,
        show speed P (x.2.1 0) x.2.2.1 = 0 from hsp, smul_zero]
      exact hv
    refine ⟨⟨(x, v), hx, hv'⟩, Prod.ext (Prod.ext (Prod.ext (congrArg (fun w => w.1.1.1) he :) rfl)
      (congrArg (fun w => w.1.2) he :)) ?_⟩
    refine Eq.trans ?_ (congrArg (fun w => w.2) he)
    exact congrArg f (Subtype.ext (Prod.ext hyx
      ((congrArg (fun t => verticalProjection M t v) hyx).trans
        (verticalProjection_eq_self hv))))

/-- Where the path is near a simplicial map the trace is the pullback along that map. -/
theorem mem_traceGraph_iff_pullback (hP : IsPath P) (A : CobObj F E d l)
    (f : Fin (m + 1) → Fin (l + 1)) {z : GraphInf F E 1 m}
    (h : ∀ᶠ u in 𝓝 (graphTime z), P u (graphParam z).1 =
      ExtSimplex.pushforward f (graphParam z).1) :
    z ∈ traceGraph hP A ↔ z ∈ (A.pullback f).cylinder := by
  have hsp : speed P (graphTime z) (graphParam z).1 = 0 := by
    rw [speed, Filter.EventuallyEq.deriv_eq h, deriv_const]
  rw [mem_traceGraph_of_speed hP A hsp]
  have he : pathPoint hP (graphTime z) (graphParam z) = ExtSimplex.map f (graphParam z) :=
    Subtype.ext h.self_of_nhds
  rw [he]
  exact Iff.rfl

variable (hP : IsPath P) (A : CobObj F E d l) {f₀ f₁ : Fin (m + 1) → Fin (l + 1)}
  {a b : ExtSimplex m → ℝ} (ha : ExtSimplex.IsSmooth a) (hb : ExtSimplex.IsSmooth b)
  (hab : ∀ s, a s < b s)

/-- A path is pinned at the times `a` to the simplicial map `f`: it is that map up to a little
after them. -/
def IsPinnedBelow (P : ℝ → (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1))
    (a : ExtSimplex m → ℝ) : Prop :=
  ∃ ε : ExtSimplex m → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
    ∀ s u, u < a s + ε s → P u s.1 = ExtSimplex.pushforward f s.1

/-- A path is pinned at the times `b` to the simplicial map `f` from a little before them on. -/
def IsPinnedAbove (P : ℝ → (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1))
    (b : ExtSimplex m → ℝ) : Prop :=
  ∃ ε : ExtSimplex m → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
    ∀ s u, b s - ε s < u → P u s.1 = ExtSimplex.pushforward f s.1

variable (h₀ : IsPinnedBelow P f₀ a) (h₁ : IsPinnedAbove P f₁ b)

include ha hb hab h₀ h₁ in
/-- Near each parameter a pinned path stays in a compact set. -/
theorem exists_isCompact_pathPoint (s : ExtSimplex m) :
    ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ K : Set (ExtSimplex l), IsCompact K ∧
      ∀ u, ∀ s' ∈ V, pathPoint hP u s' ∈ K := by
  obtain ⟨ε, -, hε, h0⟩ := h₀
  obtain ⟨δ, -, hδ, h1⟩ := h₁
  obtain ⟨G, hG, hGa⟩ := ha
  obtain ⟨H, hH, hHb⟩ := hb
  have hac : Continuous a := (hG.continuous.comp continuous_subtype_val).congr hGa
  have hbc : Continuous b := (hH.continuous.comp continuous_subtype_val).congr hHb
  have : LocallyCompactSpace (ExtSimplex m) :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds s
  obtain ⟨L, hL⟩ := hC.bddBelow_image hac.continuousOn
  obtain ⟨R, hR⟩ := hC.bddAbove_image hbc.continuousOn
  refine ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.2 hCn,
    (fun p : ℝ × ExtSimplex m => pathPoint hP p.1 p.2) '' (Icc L R ×ˢ C),
    (isCompact_Icc.prod hC).image ((hP.1.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _),
    fun u s' hs' => ?_⟩
  have hs := interior_subset hs'
  have hLa : L ≤ a s' := hL ⟨s', hs, rfl⟩
  have hbR : b s' ≤ R := hR ⟨s', hs, rfl⟩
  rcases lt_or_ge u L with hu | hu
  · exact ⟨(L, s'), ⟨⟨le_rfl, by linarith [hab s']⟩, hs⟩, Subtype.ext
      ((h0 s' L (by linarith [hε s'])).trans (h0 s' u (by linarith [hε s'])).symm)⟩
  rcases lt_or_ge R u with hu' | hu'
  · exact ⟨(R, s'), ⟨⟨by linarith [hab s'], le_rfl⟩, hs⟩, Subtype.ext
      ((h1 s' R (by linarith [hδ s'])).trans (h1 s' u (by linarith [hδ s'])).symm)⟩
  exact ⟨(u, s'), ⟨⟨hu, hu'⟩, hs⟩, rfl⟩

/-- The bordism traced by a family of objects along a pinned path. -/
def traceBordism : Bordism (retime (A.pullback f₀) ha) (retime (A.pullback f₁) hb) where
  graph := traceGraph hP A ∩
    {z | a (graphParam z) ≤ graphTime z ∧ graphTime z ≤ b (graphParam z)}
  time_lt := hab
  time_le_graphTime _ hz := hz.2.1
  graphTime_le_time _ hz := hz.2.2
  collar_left := by
    obtain ⟨ε, hε, hpos, h⟩ := h₀
    refine ⟨fun s => min (ε s) (b s - a s),
      hε.min ((retime (A.pullback f₁) hb).continuous_time.sub
        (retime (A.pullback f₀) ha).continuous_time),
      fun s => lt_min (hpos s) (sub_pos.2 (hab s)), fun z hz₁ hz₂ => ?_⟩
    change graphTime z < a (graphParam z) + min _ _ at hz₂
    have hz₁' : a (graphParam z) ≤ graphTime z := hz₁
    have hle : graphTime z ≤ b (graphParam z) := by
      linarith [min_le_right (ε (graphParam z)) (b (graphParam z) - a (graphParam z))]
    refine (and_iff_left ⟨hz₁', hle⟩).trans (mem_traceGraph_iff_pullback hP A f₀ ?_)
    have hlt : graphTime z < a (graphParam z) + ε (graphParam z) := by
      linarith [min_le_left (ε (graphParam z)) (b (graphParam z) - a (graphParam z))]
    filter_upwards [Iio_mem_nhds hlt] with u hu using h _ u hu
  collar_right := by
    obtain ⟨ε, hε, hpos, h⟩ := h₁
    refine ⟨fun s => min (ε s) (b s - a s),
      hε.min ((retime (A.pullback f₁) hb).continuous_time.sub
        (retime (A.pullback f₀) ha).continuous_time),
      fun s => lt_min (hpos s) (sub_pos.2 (hab s)), fun z hz₁ hz₂ => ?_⟩
    change b (graphParam z) - min _ _ < graphTime z at hz₂
    have hz₁' : graphTime z ≤ b (graphParam z) := hz₁
    have hle : a (graphParam z) ≤ graphTime z := by
      linarith [min_le_right (ε (graphParam z)) (b (graphParam z) - a (graphParam z))]
    refine (and_iff_left ⟨hle, hz₁'⟩).trans (mem_traceGraph_iff_pullback hP A f₁ ?_)
    have hlt : b (graphParam z) - ε (graphParam z) < graphTime z := by
      linarith [min_le_left (ε (graphParam z)) (b (graphParam z) - a (graphParam z))]
    filter_upwards [Ioi_mem_nhds hlt] with u hu using h _ u hu
  isFamily := by
    convert (isStructuredFamily_traceGraph hP A
      (exists_isCompact_pathPoint hP ha hb hab h₀ h₁)).restrict
      (isOpen_timeSlab (retime (A.pullback f₀) ha).continuous_time
        (retime (A.pullback f₁) hb).continuous_time) (subset_univ _) using 1
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1.le, h.2.2.le⟩, h.2⟩⟩

/-- Trace bordisms have positive boundary. -/
theorem isPositiveBordism_trace :
    PositiveBoundary.IsPositiveBordism (traceBordism hP A ha hb hab h₀ h₁) := by
  intro s
  obtain ⟨V, hV, hsV, K, hK, hVK⟩ := exists_isCompact_pathPoint hP ha hb hab h₀ h₁ s
  obtain ⟨U, hU, hKU, r, M, f, hM, hf, hg⟩ := A.isFamily.exists_of_isCompact isOpen_univ hK
  have hup := isUpright_of_cylinder hM hg
  have hfam := isFamily_trace hP hM hup
  have hall : ∀ c : Fin 1 → ℝ, ((c, s) : (Fin 1 → ℝ) × ExtSimplex m) ∈
      {p | (p.1, pathPoint hP (p.1 0) p.2) ∈ univ ∩ Prod.snd ⁻¹' U} :=
    fun c => ⟨trivial, hKU (hVK _ _ hsV)⟩
  have hcut : ∀ x ∈ traceTotal hP ⁻¹' M, IsCutAt d (traceTotal hP ⁻¹' M) x := by
    intro x hx
    obtain ⟨D, -, hsp, -⟩ := exists_fderiv_ambientTrace hP x.toAmbient
    obtain ⟨w, hw, hw1, hw2⟩ := exists_tangent_over hup hx 1
      ((mem_simplexDirection _).2 hsp)
    refine (isCutAt_iff (isSubmersed_trace hP hup) hx).2 ⟨(w.1, fun _ => 1), ?_, one_ne_zero⟩
    rw [mem_verticalSpace_trace hP hup hx, one_smul]
    have he : ((w.1, (fun _ => 1), speed P (x.2.1 0) x.2.2.1) : Ambient _ 1 l) = w :=
      Prod.ext rfl (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0, hw1]) hw2.symm)
    rw [he]
    exact hw
  set S := PositiveBoundary.slice (traceGraph hP A) s
  set S' := PositiveBoundary.slice (traceBordism hP A ha hb hab h₀ h₁).graph s
  have hS : ∀ p, p ∈ S' ↔ p ∈ S ∧ a s ≤ p.2 ∧ p.2 ≤ b s := fun p => by
    simp only [S, S', PositiveBoundary.mem_slice_iff]
    constructor
    · rintro ⟨z, ⟨hz, h1, h2⟩, e1, e2, rfl⟩
      exact ⟨⟨z, hz, e1, e2, rfl⟩, e2 ▸ h1, e2 ▸ h2⟩
    · rintro ⟨⟨z, hz, e1, e2, rfl⟩, h1, h2⟩
      exact ⟨z, ⟨hz, e2 ▸ h1, e2 ▸ h2⟩, e1, e2, rfl⟩
  have hslab : PositiveBoundary.slab S' Prod.snd (a s) (b s) =
      PositiveBoundary.slab S Prod.snd (a s) (b s) := by
    ext p
    exact ⟨fun hp => ⟨((hS p).1 hp.1).1, hp.2⟩, fun hp => ⟨(hS p).2 ⟨hp.1, hp.2⟩, hp.2⟩⟩
  have hSM : S = PositiveBoundary.slice (bundleGraph (traceMap hP f)) s := by
    ext p
    simp only [S, PositiveBoundary.mem_slice_iff]
    refine exists_congr fun z => ⟨?_, ?_⟩ <;> rintro ⟨hz, e1, e2, e3⟩
    all_goals
      have hzU : graphPathPoint hP z ∈ U := hKU (hVK _ _ (show graphParam z ∈ V from e3 ▸ hsV))
    · exact ⟨(mem_traceGraph_iff hP A hU hM hf hg hzU).1 hz, e1, e2, e3⟩
    · exact ⟨(mem_traceGraph_iff hP A hU hM hf hg hzU).2 hz, e1, e2, e3⟩
  have hK' : IsCompact (PositiveBoundary.slab S Prod.snd (a s) (b s)) :=
    hSM ▸ isCompact_slab_slice hfam s hall _ _
  have hr : PositiveBoundary.Reaches S Prod.snd (a s) (b s) :=
    hSM ▸ reaches_of_isCutAt hfam hcut s hall _ _
  rw [PositiveBoundary.reaches_iff_slab continuous_snd hK', ← hslab] at hr
  exact (PositiveBoundary.reaches_iff_slab continuous_snd (hslab ▸ hK')).2 hr

end StableMappingClass.Trace
