/-
Normal sections of surfaces that do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtRest
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStartExists
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticEnds

/-!
# Normal sections that do not move

A surface that does not move has a normal section that does not move, with a retraction that keeps
the time: the limits of any normal section at late times. It is defined off the set where the vacuum
is, and off small tubes about the closed orbits of higher multiplicity.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isJoined_const`
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isCurveSetting_const`
-/

open Complex Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Limits of positive multiples of a section that does not move. -/
private theorem isPositiveMultiple_limit {Y : Type*} {Ω : Set (ℝ × Y)} {c : ℝ} {s w : Y → ℍ[ℝ]}
    {σ : ℝ → Y → ℍ[ℝ]} (h : IsPositiveMultiple Ω c (fun _ => s) σ)
    (hw : ∀ y, Tendsto (fun t => σ t y) atTop (𝓝 (w y))) {U : Set Y} (hU : univ ×ˢ U ⊆ Ω) :
    IsPositiveMultiple (univ ×ˢ U) c (fun _ => s) fun _ => w := by
  obtain ⟨C, d, hd, h⟩ := h
  refine ⟨C, d, hd, fun p hp => ?_⟩
  choose f h1 h2 h3 h4 h5 using fun n : ℕ => h (n, p.2) (hU ⟨trivial, hp.2⟩)
  obtain ⟨a, ha, φ, hφ, hfa⟩ := isCompact_Icc.tendsto_subseq (x := f) fun n => ⟨h1 n, h2 n⟩
  have hs : Tendsto (fun n => σ (φ n) p.2) atTop (𝓝 (w p.2)) :=
    (hw p.2).comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have h6 := (hs.sub (hfa.smul_const (s p.2))).norm
  exact ⟨a, ha.1, ha.2, le_of_tendsto_of_tendsto' h6 ((hfa.div_const 2).mul_const _) fun n => h3 _,
    le_of_tendsto' h6 fun n => h4 _, fun hc => tendsto_nhds_unique hs
      ((hfa.smul_const (s p.2)).congr fun n => (h5 _ hc).symm)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
  {v : Y → Fin 3 → ℝ} {μ : Y → ℝ} {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ} {V : Set Y}
  {Z : Set (ℝ × Y)} {a a' : (i : ι) → Fin (k i) → ℂ → ℂ} {s : Y → ℍ[ℝ]}

/-- In smaller tubes a surface that does not move is given by powers of the coordinates. -/
private theorem StillSet.HasSurface.shrink (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' fun _ => s) {r : ℝ} (hr : 0 < r)
    (hrT : ∀ i, r ≤ (T i).radius / 2) : N.HasSurface (fun _ => v) (fun _ => μ)
      (fun i => (T i).shrink hr ((hrT i).trans (half_le_self (T i).radius_pos.le))) k k k ν V
      (univ ×ˢ {y | s y = 0 ∧ ∀ i t, k i ≠ 0 → y ≠ T i (t, 0)}) (fun _ _ _ => 0) (fun _ _ _ => 0)
        fun _ => s := by
  have hR (i : ι) := (T i).radius_pos
  have hrT' (i : ι) : r ≤ (T i).radius := (hrT i).trans (half_le_self (hR i).le)
  have hT (i : ι) : (T i).image r ⊆ (T i).image (T i).radius := (T i).image_subset (hrT' i)
  have h0 (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Y → F}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f :=
    hf.comp (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨d, hd⟩ := h.isSheetedEnd_right.exists_tendsto
  obtain ⟨c, hc, h1⟩ := h.exists_le
  have h2 := isSurfaceSection_const
    (T := fun i => (T i).shrink hr (hrT' i)) (k := k) (ν := ν) (V := V)
    (Z := {y | s y = 0 ∧ ∀ i t, k i ≠ 0 → y ≠ T i (t, 0)}) hn
    (h0 _ h.isSteady_field.contMDiff) (h.dotProduct_self 0) (h0 _ h.isSteady.contMDiff)
    (h.imQ_mul 0) (fun y hy => by
      have h3 := h.isMovingSectionAt (0, y) hy
      have h4 : ∀ᶠ q : ℝ × Y in 𝓝 (0, y), q ∈ (univ ×ˢ {y | s y = 0 ∧ ∀ i t, k i ≠ 0 →
          y ≠ T i (t, 0)} : Set (ℝ × Y)) → q ∈ Z := h3.eventually_eq_zero_iff.mono fun q hq hqs =>
        (hq.1 hqs.2.1).resolve_right fun ⟨i, t, hi, ht⟩ => hqs.2.2 i t hi ht
      refine ⟨h3.eventually_contMDiffAt, h3.eventually_imQ_mul,
        h3.eventually_eq_zero_iff.mono fun q hq => ⟨fun h0 => or_iff_not_imp_right.2 fun h5 =>
          ⟨trivial, h0, fun i t hi ht => h5 ⟨i, t, hi, ht⟩⟩,
          fun h5 => h5.elim (fun h5 => h5.2.1) fun h5 => hq.2 (.inr h5)⟩,
        (h3.eventually_defect.and h4).mono fun q hq h5 => hq.1 (hq.2 h5),
        fun h5 => h3.exists_ne_zero (h4.self_of_nhds h5), h3.exists_eq⟩)
    (fun y hy hy0 w hw hw0 => norm_le_zero_iff.1 <| by
      have h3 := h1 0 y (fun i hi => disjoint_left.1 (h.disjoint_domain i) (.inl hy)
        ((T i).image_subset (by linarith [hR i]) hi)) (by simpa [hy0] using hc) w hw
      rw [hw0, norm_zero] at h3
      exact nonpos_of_mul_nonpos_right h3 hc)
    (fun y hy => hy.2)
    (fun i => ⟨d i, fun p hp => tendsto_nhds_unique tendsto_const_nhds
      (hd i p (lt_of_lt_of_le hp (hrT i)))⟩)
    fun i hi => h.rotation_eq i (.inl hi)
  exact { h2, h.toIsContinued with
    isClosed := h.isClosed
    subset_interior := h.subset_interior
    isSteady_length := h.isSteady_length
    exists_pos := h.exists_pos
    exists_abs_sub_le := h.exists_abs_sub_le
    isAdapted := fun i t => (h.isAdapted i t).shrink hr (hrT' i)
    length_eq_one := fun i t p hp => h.length_eq_one i t p (lt_of_lt_of_le hp (hrT' i))
    disjoint_tube := fun i j hij => (h.disjoint_tube hij).mono (hT i) (hT j)
    disjoint_domain := fun i => (h.disjoint_domain i).mono_right (hT i)
    exists_norm_sub_line_le := h.exists_norm_sub_line_le }

omit [CompactSpace Y] in
/-- Limits of sections that continue the vacuum. -/
private theorem StillSet.IsJoined.limit {N : StillSet he u J} {σ P B : ℝ → Y → ℍ[ℝ]}
    (h : N.IsJoined V (fun _ => v) (fun _ => μ) σ P B) {x y z : Y → ℍ[ℝ]}
    (hx : ∀ q, Tendsto (fun t => σ t q) atTop (𝓝 (x q)))
    (hy : ∀ q, Tendsto (fun t => P t q) atTop (𝓝 (y q)))
    (hz : ∀ q, Tendsto (fun t => B t q) atTop (𝓝 (z q))) :
    N.IsJoined V (fun _ => v) (fun _ => μ) (fun _ => x) (fun _ => y) fun _ => z where
  exists_vacuum_eq := by
    obtain ⟨c, hc, h1⟩ := h.exists_vacuum_eq
    refine ⟨c, hc, h1.mono fun q hq _ => ?_⟩
    have h2 : c ≤ ‖x q‖ := ge_of_tendsto' (hx q).norm fun t => (hq t).1
    exact ⟨h2, tendsto_nhds_unique tendsto_const_nhds (((tendsto_const_nhds.div (hx q).norm
      (hc.trans_le h2).ne').smul (hx q)).congr fun t => (hq t).2.symm)⟩
  eventually_eq j p hp hV := (h.eventually_eq j p hp hV).mono fun q hq _ => ⟨(hq 0).1,
    tendsto_nhds_unique (hx q) (tendsto_const_nhds.congr fun t => (hq t).2.symm)⟩
  eventually_spinor_eq j p hp hV := (h.eventually_spinor_eq j p hp hV).mono fun q hq _ =>
    ⟨tendsto_nhds_unique (hy q) (tendsto_const_nhds.congr fun t => (hq t).1.symm),
      tendsto_nhds_unique (hz q) (tendsto_const_nhds.congr fun t => (hq t).2.symm)⟩

/-- **Normal sections that do not move**, of a surface that does not move. They continue the
vacuum. -/
theorem StillSet.HasSurface.exists_isJoined_const [T2Space Y] [Finite J]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' fun _ => s) (hN : N.IsSlow 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ V' : Set Y, V ⊆ V' ∧ closure V' ⊆ interior N.carrier ∧
      let Ω : Set (ℝ × Y) := univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image r}
      ∃ (σ P B : Y → ℍ[ℝ]) (d : ℝ) (foot : Y → Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        IsTransverseSection he u (fun _ => v) (fun _ => σ) ∧
        IsCurveSetting he u (fun _ => v) Ω (fun _ => σ) (fun _ => P) (fun _ => B) d
          (fun p => (p.1, foot p.2)) R ∧ IsPositiveMultiple Ω ε (fun _ => s) (fun _ => σ) ∧
        N.IsJoined (interior N.carrier) (fun _ => v) (fun _ => μ) (fun _ => σ) (fun _ => P)
          fun _ => B := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field.toHasBoundedDerivs
  -- smaller tubes
  obtain ⟨r₁, hr₁, hr₁r, hr₁T⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ i, r₁ ≤ (T i).radius / 2 := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ r ∧ ∀ i, t ≤ (T i).radius / 2 :=
      ((eventually_le_nhds hr).and (eventually_all.2 fun i =>
        eventually_le_nhds (half_pos (T i).radius_pos))).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h1).exists
  obtain ⟨V', hVV', hV'N, S₀, h1⟩ := (h.shrink hn hr₁ hr₁T).exists_isJoined_isFitted hu hu0 hN 0
  refine ⟨V', hVV', hV'N, ?_⟩
  intro Ω
  obtain ⟨r₀, hr₀, h1⟩ := h1 S₀ le_rfl
  obtain ⟨-, σ, P, B, h2, h3, h4, h5, hj, -⟩ :=
    h1 (min r₀ r₁) (lt_min hr₀ hr₁) (min_le_left _ _) ε hε
  obtain ⟨d, foot, R, hR⟩ := h2.exists_isRetraction hn hn1 hv h.dotProduct_self
  obtain ⟨d', -, hR, hR'⟩ := hR.exists_coordinate hn hn1 hv.contMDiff hv.exists_norm_le
    h.dotProduct_self h3.contMDiff (fun l => (h3.exists_norm_le l).imp fun C hC t y => (hC t y).1)
    h3.imQ_mul
  have hΩ (p : ℝ × Y) (hp : p ∈ Ω) : p ∈ simpleRegion
      (fun i => (T i).shrink hr₁ ((hr₁T i).trans (half_le_self (T i).radius_pos.le))) k k k (S₀ + 0)
      (min r₀ r₁) (2 / 5) \ {p | p.2 ∈ V'} := by
    have h6 (i : ι) (hi : 1 < k i) {a : ℝ} (ha : a ≤ r₁) : p.2 ∉ (T i).image a := fun h =>
      hp.2.2 i hi ((T i).image_subset (ha.trans hr₁r) h)
    have h7 : 2 / 5 * r₁ ≤ r₁ := by linarith
    exact ⟨fun i => ⟨fun hi => h6 i hi (min_le_right _ _), fun hi _ => h6 i hi h7,
      fun hi _ => h6 i hi h7⟩, hp.2.1⟩
  have hst (i : Fin 4) : IsSteady e (![σ, P, B, fun _ y => imQ (v y)] i) := by
    fin_cases i
    exacts [h4 0, h4 1, h4 2, h.isSteady_field.clm he imQCLM]
  choose x hx hx' using fun i => (hst i).exists_hasEnd_mul (he := he) (ς := 1) (.inl rfl)
  obtain ⟨d₀, foot₀, R₀, h6, h7⟩ := IsCurveSetting.exists_static (ς := 1) (v₀ := v)
    (U := {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image r})
    ⟨hu, hu0, hv.contMDiff, h.dotProduct_self, hv.exists_norm_le, h3, hR, hR'⟩ h2 abs_one
    (fun i => ⟨hx i, hx' i⟩) (fun y => tendsto_nhds_unique tendsto_const_nhds ((hx' 3).tendsto y))
    fun y hy => .of_forall fun t => hΩ _ ⟨trivial, hy⟩
  have hlim (i : Fin 4) (y : Y) :
      Tendsto (fun t => ![σ, P, B, fun _ y => imQ (v y)] i t y) atTop (𝓝 (x i y)) := by
    simpa using (hx' i).tendsto y
  exact ⟨x 0, x 1, x 2, d₀, foot₀, R₀, h7, h6, isPositiveMultiple_limit h5 (hlim 0) hΩ,
    hj.limit (hlim 0) (hlim 1) (hlim 2)⟩

/-- **Normal sections that do not move**, of a surface that does not move, with a retraction to
their zeros that keeps the time. -/
theorem StillSet.HasSurface.exists_isCurveSetting_const [T2Space Y] [Finite J]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' fun _ => s) (hN : N.IsSlow 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    let Ω : Set (ℝ × Y) := univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image r}
    ∃ (σ P B : Y → ℍ[ℝ]) (d : ℝ) (foot : Y → Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      IsTransverseSection he u (fun _ => v) (fun _ => σ) ∧
      IsCurveSetting he u (fun _ => v) Ω (fun _ => σ) (fun _ => P) (fun _ => B) d
        (fun p => (p.1, foot p.2)) R ∧ IsPositiveMultiple Ω ε (fun _ => s) fun _ => σ := by
  obtain ⟨V', -, hV', σ, P, B, d, foot, R, h1, h2, h3, -⟩ :=
    h.exists_isJoined_const hu hu0 hN hr hε
  have hΩ : univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image r} ⊆
      (univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image r} : Set (ℝ × Y)) :=
    prod_mono_right fun y hy => ⟨fun h => hy.1 (hV' (subset_closure h)), hy.2⟩
  exact ⟨σ, P, B, d, foot, R, h1, { h2 with isNormalSection := h2.isNormalSection.mono hΩ },
    h3.mono hΩ le_rfl fun _ _ => rfl⟩

end SeibergWitten.VortexEnd
