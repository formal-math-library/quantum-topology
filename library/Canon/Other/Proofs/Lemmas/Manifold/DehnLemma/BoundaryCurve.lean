import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.SingularDisc
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.Untwist
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveStrip
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# Dehn's lemma for a null-homotopic curve in the boundary

Where handles can be straightened, an embedded circle in the boundary of a three-manifold which is
null-homotopic in the manifold bounds an embedded disc: the circle is the core of a strip of the
boundary, untwisted because the null homotopy makes its thickening in a collar orientable, and a
vertical annulus in the collar with the null homotopy pushed under it is a singular disc which is
nonsingular near its boundary.

## Main results

* `Canon.DehnLemma.hasPlaneCharts_manifoldBoundary`
* `Canon.DehnLemma.exists_collar_retraction`
* `Canon.DehnLemma.exists_isEmbedding_of_band_disc`
* `Canon.DehnLemma.exists_isEmbedding_of_nullhomotopic_boundary`
-/

noncomputable section

open Set Metric Filter Topology
open scoped unitInterval

namespace Canon.DehnLemma

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev D2 : Set E2 := closedBall 0 1
private abbrev S1 : Set E2 := sphere 0 1

/-- The point of the circle at a given number of turns. -/
private abbrev turn (t : ℝ) : S1 := ⟨turnPolar (t, 1), turnPolar_one_mem_sphere t⟩

variable {M : Type*} [TopologicalSpace M]

/-- The boundary of a three-manifold has plane charts. -/
theorem hasPlaneCharts_manifoldBoundary (hM : IsTopologicalManifoldWithBoundary 3 M) :
    HasPlaneCharts (manifoldBoundary 3 M) := fun x ↦ by
  classical
  obtain ⟨e, he⟩ := hM.exists_chart (x : M)
  let point : ℂ → EuclideanHalfSpace 3 := fun z ↦ ⟨!₂[0, z.re, z.im], by simp⟩
  let flatPart : EuclideanHalfSpace 3 → ℂ := fun p ↦ ⟨p.val 1, p.val 2⟩
  have hb : ∀ z, point z ∈ e.target → e.symm (point z) ∈ manifoldBoundary 3 M := fun z hz ↦ by
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e (e.map_target hz), e.right_inv hz,
      mem_manifoldBoundary_halfSpace_iff]
    simp [point]
  have hflat : ∀ y : manifoldBoundary 3 M, (y : M) ∈ e.source → point (flatPart (e y)) = e y :=
    fun y hy ↦ by
    have h0 := mem_manifoldBoundary_halfSpace_iff.1
      ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e hy).1 y.2)
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    fin_cases i <;> simp [point, flatPart, h0]
  have hpc : Continuous point := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> simp <;> fun_prop)).subtype_mk _
  have hfc : Continuous flatPart := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : EuclideanHalfSpace 3 ↦ (p.val 1, p.val 2))
    (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
      ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val))
  refine ⟨{
    toFun := fun y ↦ flatPart (e y)
    invFun := fun z ↦ if hz : point z ∈ e.target then ⟨_, hb z hz⟩ else x
    source := Subtype.val ⁻¹' e.source
    target := point ⁻¹' e.target
    map_source' := fun y hy ↦ by
      rw [mem_preimage, hflat y hy]
      exact e.map_source hy
    map_target' := fun z hz ↦ by
      simp only [mem_preimage, dif_pos (show point z ∈ e.target from hz)]
      exact e.map_target hz
    left_inv' := fun y hy ↦ by
      refine Subtype.ext ?_
      simp only [hflat y hy, e.map_source hy, dite_true, e.left_inv hy]
    right_inv' := fun z hz ↦ by
      simp only [dif_pos (show point z ∈ e.target from hz), e.right_inv hz]
      simp [point, flatPart]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage hpc
    continuousOn_toFun := hfc.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy ↦ hy)
    continuousOn_invFun := by
      refine (IsEmbedding.subtypeVal.isInducing.continuousOn_iff).2 ?_
      refine (e.continuousOn_symm.comp hpc.continuousOn fun z hz ↦ hz).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, dif_pos (show point z ∈ e.target from hz)] }, he⟩

/-- A compact part of the base of a collar is lifted to half height by a map of the manifold into
itself whose values avoid the collar below half height over it. -/
theorem exists_collar_retraction (hM : IsTopologicalManifoldWithBoundary 3 M)
    {U : Set (manifoldBoundary 3 M)} {c : U × Ico (0 : ℝ) 1 → M} (hc : IsOpenEmbedding c)
    (hfoot : ∀ x : U, c (x, ⟨0, by simp⟩) = x.1.1) (hU : IsOpen U)
    {C : Set (manifoldBoundary 3 M)} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ q : C(M, M), (∀ x : U, x.1 ∈ C → q x.1.1 = c (x, ⟨1 / 2, by norm_num⟩)) ∧
      ∀ m, ∀ p : U × Ico (0 : ℝ) 1, p.1.1 ∈ C → (p.2 : ℝ) < 1 / 2 → q m ≠ c p := by
  classical
  have := hM.t2Space
  have := hM.locallyCompactSpace
  have : LocallyCompactSpace (manifoldBoundary 3 M) :=
    isClosed_manifoldBoundary.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between hC hU hCU
  obtain ⟨φ, hφ1, hφ0, -, hφI⟩ := exists_continuous_one_zero_of_isCompact hC
    isOpen_interior.isClosed_compl
    (disjoint_compl_right.mono_left hCL)
  let lift : U × Ico (0 : ℝ) 1 → U × Ico (0 : ℝ) 1 := fun p ↦
    (p.1, ⟨max (p.2 : ℝ) (φ p.1.1 / 2), le_max_of_le_left p.2.2.1,
      max_lt p.2.2.2 (by linarith [(hφI p.1.1).2])⟩)
  let q : M → M := fun m ↦ if h : ∃ p, c p = m then c (lift h.choose) else m
  have hqc : ∀ p, q (c p) = c (lift p) := fun p ↦ by
    have h : ∃ p', c p' = c p := ⟨p, rfl⟩
    simp only [q, dif_pos h, hc.injective h.choose_spec]
  let Z : Set (U × Ico (0 : ℝ) 1) := {p | p.1.1 ∈ L ∧ (p.2 : ℝ) ≤ 1 / 2}
  have hZ : IsClosed (c '' Z) := by
    refine (IsCompact.image ?_ hc.continuous).isClosed
    refine (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).isInducing.isCompact_preimage'
      (hL.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2))) ?_ |>.of_isClosed_subset
      ((hL.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const))
      fun p hp ↦ ⟨hp.1, p.2.2.1, hp.2⟩
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨(⟨x, hLU hx⟩, ⟨t, ht.1, ht.2.trans_lt (by norm_num)⟩), rfl⟩
  have hoff : ∀ m ∈ (c '' Z)ᶜ, q m = m := fun m hm ↦ by
    by_cases h : ∃ p, c p = m
    · obtain ⟨p, rfl⟩ := h
      rw [hqc]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      show max (p.2 : ℝ) (φ p.1.1 / 2) = p.2
      refine max_eq_left ?_
      by_cases hp : p.1.1 ∈ L
      · have h2 : ¬ (p.2 : ℝ) ≤ 1 / 2 := fun h ↦ hm ⟨p, ⟨hp, h⟩, rfl⟩
        linarith [(hφI p.1.1).2, not_le.1 h2]
      · rw [hφ0 (fun hi ↦ hp (interior_subset hi))]
        simpa using p.2.2.1
    · exact dif_neg h
  have hlc : Continuous lift := continuous_fst.prodMk
    (((continuous_subtype_val.comp continuous_snd).max ((φ.continuous.comp
      (continuous_subtype_val.comp continuous_fst)).div_const 2)).subtype_mk _)
  have hq : Continuous q := continuous_iff_continuousAt.2 fun m ↦ by
    by_cases hm : m ∈ c '' Z
    · obtain ⟨p, -, rfl⟩ := hm
      rw [hc.continuousAt_iff.symm]
      exact (hc.continuous.comp hlc).continuousAt.congr (Eventually.of_forall fun p ↦ (hqc p).symm)
    · exact continuousAt_id.congr ((eventually_of_mem (hZ.isOpen_compl.mem_nhds hm) hoff).mono
        fun _ h ↦ h.symm)
  refine ⟨⟨q, hq⟩, fun x hx ↦ ?_, fun m p hp ht ↦ ?_⟩
  · rw [ContinuousMap.coe_mk, ← hfoot x, hqc]
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [lift, hφ1 hx]
  · by_cases h : ∃ p', c p' = m
    · obtain ⟨p', rfl⟩ := h
      rw [ContinuousMap.coe_mk, hqc]
      intro he
      have he' := hc.injective he
      have h1 : p'.1 = p.1 := (congrArg Prod.fst he' :)
      have h2 : max (p'.2 : ℝ) (φ p'.1.1 / 2) = p.2 := congrArg
        (fun r ↦ ((r.2 : Ico (0 : ℝ) 1) : ℝ)) he'
      rw [h1, hφ1 hp] at h2
      have := le_max_right (p'.2 : ℝ) ((1 : ℝ) / 2)
      simp only [Pi.one_apply] at h2
      linarith
    · rw [ContinuousMap.coe_mk, show q m = m from dif_neg h]
      exact fun he ↦ h ⟨p, he.symm⟩

private theorem continuous_turn : Continuous turn :=
  (contDiff_turnPolar.continuous.comp (by fun_prop : Continuous fun t : ℝ ↦ (t, (1 : ℝ)))
    ).subtype_mk _

private theorem turn_add_one (t : ℝ) : turn (t + 1) = turn t :=
  Subtype.ext (turnPolar_add_one t 1)

private theorem exists_eq_add_of_turn_eq {s t : ℝ} (h : turn s = turn t) : ∃ n : ℤ, t = s + n :=
  (turnPolar_eq (p := (s, 1)) (q := (t, 1)) one_pos one_pos (congrArg Subtype.val h)).2

private theorem exists_turn_eq (v : S1) : ∃ t ∈ Icc (0 : ℝ) 1, turn t = v := by
  obtain ⟨t, ht⟩ : ∃ t, turnPolar (t, 1) = (v : E2) := ⟨_, by
    have := turnPolar_arg (v : E2)
    rwa [mem_sphere_zero_iff_norm.1 v.2] at this⟩
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  have h := Function.Periodic.sub_int_mul_eq (f := turn) (c := 1) turn_add_one ⌊t⌋ (x := t)
  rw [mul_one, Int.self_sub_floor] at h
  exact h.trans (Subtype.ext ht)

/-- A periodic strip is a band about the circle. -/
private theorem exists_circle_band {X : Type*} [TopologicalSpace X] {Θ : ℝ × Icc (-1 : ℝ) 1 → X}
    (hΘ : Continuous Θ) (hper : ∀ x y, Θ (x + 1, y) = Θ (x, y))
    (hinj : ∀ p q, Θ p = Θ q → ∃ n : ℤ, q = (p.1 + n, p.2)) :
    ∃ band : C(S1 × Icc (-1 : ℝ) 1, X), Function.Injective band ∧
      ∀ t y, band (turn t, y) = Θ (t, y) := by
  choose θ hθI hθ using exists_turn_eq
  let band : S1 × Icc (-1 : ℝ) 1 → X := fun p ↦ Θ (θ p.1, p.2)
  have hband : ∀ t y, band (turn t, y) = Θ (t, y) := fun t y ↦ by
    obtain ⟨n, hn⟩ := exists_eq_add_of_turn_eq (hθ (turn t)).symm
    have h := Function.Periodic.int_mul (f := fun x ↦ Θ (x, y)) (c := 1) (fun x ↦ hper x y) n t
    simp only [mul_one] at h
    simp only [band, hn, h]
  have hbandc : Continuous band := by
    have hq : IsQuotientMap fun p : Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1 ↦
        ((turn p.1, p.2) : S1 × _) :=
      IsQuotientMap.of_surjective_continuous
        (fun p ↦ ⟨(⟨θ p.1, hθI _⟩, p.2), Prod.ext (hθ p.1) rfl⟩)
        ((continuous_turn.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
    refine hq.continuous_iff.2 ?_
    rw [show (band ∘ fun p : Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1 ↦ (turn p.1, p.2)) =
      fun p : Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1 ↦ Θ ((p.1 : ℝ), p.2) from
        funext fun p ↦ hband p.1 p.2]
    exact hΘ.comp (by fun_prop)
  refine ⟨⟨band, hbandc⟩, fun p p' he ↦ ?_, hband⟩
  obtain ⟨n, hn⟩ := hinj _ _ he
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hn
  refine Prod.ext ?_ e1.symm
  have h := Function.Periodic.int_mul (f := turn) (c := 1) turn_add_one n (θ p.1)
  rw [mul_one, ← show θ p'.1 = θ p.1 + n from e0, hθ p'.1, hθ p.1] at h
  exact h.symm

/-- A band in the base of a collar, with a disc about its lift to half height which avoids the
collar below half height over the band, gives an embedded disc on the core of the band. -/
theorem exists_isEmbedding_of_band_disc {V : Type*} [TopologicalSpace V]
    (H : ∀ k ≤ 3, Smoothing.HandleStraightens k) (hM : IsTopologicalManifoldWithBoundary 3 M)
    {c : V × Ico (0 : ℝ) 1 → M} (hc : IsEmbedding c) (band : C(S1 × Icc (-1 : ℝ) 1, V))
    (hbandi : Function.Injective band) (F₁ : C(D2, M))
    (hrim : ∀ v : S1, F₁ ⟨v, sphere_subset_closedBall v.2⟩ =
      c (band (v, ⟨0, by norm_num⟩), ⟨1 / 2, by norm_num⟩))
    (havoid : ∀ z, ∀ p : V × Ico (0 : ℝ) 1, p.1 ∈ range band → (p.2 : ℝ) < 1 / 2 → F₁ z ≠ c p) :
    ∃ g : D2 → M, IsEmbedding g ∧ ∀ v : S1,
      g ⟨v, sphere_subset_closedBall v.2⟩ = c (band (v, ⟨0, by norm_num⟩), ⟨0, by simp⟩) := by
  classical
  have := hM.t2Space
  have : CompactSpace D2 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hbandc := band.continuous
  let mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let ht : ℝ → Ico (0 : ℝ) 1 := fun z ↦
    if h : z ∈ Ico (0 : ℝ) 1 then ⟨z, h⟩ else ⟨0, le_rfl, one_pos⟩
  have hhtid : ∀ z ∈ Ico (0 : ℝ) 1, (ht z : ℝ) = z := fun z hz ↦ by simp [ht, hz.1, hz.2]
  have hhtc : ContinuousOn ht (Ico 0 1) :=
    IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 (continuousOn_id.congr hhtid)
  let dir : E2 → S1 := fun z ↦
    if h : z = 0 then turn 0 else ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩
  have hdir : ∀ z, z ≠ 0 → ((dir z : S1) : E2) = ‖z‖⁻¹ • z := fun z hz ↦ by simp [dir, hz]
  have hne : ∀ z : D2, 1 / 2 ≤ ‖(z : E2)‖ → (z : E2) ≠ 0 := fun z hz h ↦ by norm_num [h] at hz
  have hdirc : ContinuousOn (fun z : D2 ↦ dir z) {z | 1 / 2 ≤ ‖(z : E2)‖} :=
    IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2
      ((ContinuousOn.smul (continuous_subtype_val.norm.continuousOn.inv₀
        fun z hz ↦ norm_ne_zero_iff.2 (hne z hz)) continuous_subtype_val.continuousOn).congr
        fun z hz ↦ hdir _ (hne z hz))
  have hle : ∀ z : D2, ‖(z : E2)‖ ≤ 1 := fun z ↦ mem_closedBall_zero_iff.1 z.2
  have hdep : ∀ z : D2, 1 / 2 ≤ ‖(z : E2)‖ → 1 - ‖(z : E2)‖ ∈ Ico (0 : ℝ) 1 := fun z hz ↦
    ⟨sub_nonneg.2 (hle z), by linarith⟩
  let wall : D2 → M := fun z ↦ c (band (dir z, mid), ht (1 - ‖(z : E2)‖))
  have hwall : ContinuousOn wall {z | 1 / 2 ≤ ‖(z : E2)‖} :=
    hc.continuous.comp_continuousOn ((hbandc.comp_continuousOn
      (hdirc.prodMk continuousOn_const)).prodMk
      (hhtc.comp (Continuous.continuousOn (by fun_prop)) hdep))
  let twice : D2 → D2 := fun z ↦ if h : ‖(z : E2)‖ ≤ 1 / 2 then
    ⟨(2 : ℝ) • (z : E2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]; linarith⟩ else z
  have htw : ∀ z : D2, ‖(z : E2)‖ ≤ 1 / 2 → (twice z : E2) = (2 : ℝ) • (z : E2) := fun z hz ↦ by
    simp only [twice, dif_pos hz]
  have htwc : ContinuousOn twice {z | ‖(z : E2)‖ ≤ 1 / 2} :=
    IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2
      ((continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr htw)
  let f₀ : D2 → M := fun z ↦ if ‖(z : E2)‖ ≤ 1 / 2 then F₁ (twice z) else wall z
  have hf₀ : Continuous f₀ := by
    refine continuous_if_le (f := fun z : D2 ↦ ‖(z : E2)‖) (g := fun _ ↦ 1 / 2) (by fun_prop)
      continuous_const (F₁.continuous.comp_continuousOn htwc) hwall fun z hz ↦ ?_
    have h2 : twice z = ⟨dir z, sphere_subset_closedBall (dir z).2⟩ := Subtype.ext (by
      rw [htw z hz.le, hdir _ (hne z hz.ge), hz]
      norm_num)
    rw [h2, hrim]
    simp only [wall, mid]
    congr 2
    exact Subtype.ext (by rw [hhtid _ (hdep z hz.ge), hz]; norm_num)
  let f : C(D2, M) := ⟨f₀, hf₀⟩
  have hfA : ∀ z : D2, 3 / 4 ≤ ‖(z : E2)‖ → f z = wall z := fun z hz ↦ by
    show f₀ z = _
    exact if_neg (by linarith)
  set A : Set D2 := {z | 3 / 4 ≤ ‖(z : E2)‖} with hA
  have hwalleq : ∀ z z' : D2, 1 / 2 ≤ ‖(z : E2)‖ → 1 / 2 ≤ ‖(z' : E2)‖ → ∀ y y',
      c (band (dir z, y), ht (1 - ‖(z : E2)‖)) = c (band (dir z', y'), ht (1 - ‖(z' : E2)‖)) →
      z = z' ∧ y = y' := fun z z' hz hz' y y' he ↦ by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective he)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hbandi h1)
    have h2' := congrArg Subtype.val h2
    rw [hhtid _ (hdep z hz), hhtid _ (hdep z' hz')] at h2'
    have hn : ‖(z : E2)‖ = ‖(z' : E2)‖ := by linarith
    have h3' := congrArg Subtype.val h3
    rw [hdir _ (hne z hz), hdir _ (hne z' hz'), hn] at h3'
    exact ⟨Subtype.ext (smul_right_injective E2
      (inv_ne_zero (norm_ne_zero_iff.2 (hne z' hz'))) h3'), h4⟩
  have hinj : InjOn f A := fun z hz z' hz' he ↦ by
    have hz1 : 3 / 4 ≤ ‖(z : E2)‖ := hz
    have hz2 : 3 / 4 ≤ ‖(z' : E2)‖ := hz'
    rw [hfA z hz, hfA z' hz'] at he
    exact (hwalleq z z' (by linarith) (by linarith) mid mid he).1
  have hpre : f ⁻¹' (f '' A) = A := by
    refine Subset.antisymm (fun z hz ↦ ?_) (subset_preimage_image f A)
    obtain ⟨a, ha, he⟩ := hz
    have ha' : 3 / 4 ≤ ‖(a : E2)‖ := ha
    rw [hfA a ha] at he
    show 3 / 4 ≤ ‖(z : E2)‖
    by_contra! hz
    by_cases h2 : ‖(z : E2)‖ ≤ 1 / 2
    · refine havoid (twice z) _ ⟨(dir a, mid), rfl⟩ ?_ ((?_ : _ = _).trans he.symm)
      · rw [hhtid _ (hdep a (by linarith))]
        linarith
      · show F₁ (twice z) = f₀ z
        simp only [f₀, if_pos h2]
    · have := (hwalleq a z (by linarith) (not_le.1 h2).le mid mid
        (he.trans (show f₀ z = wall z from if_neg h2))).1
      subst this
      linarith
  have htame : ∃ h : A × Icc (-1 : ℝ) 1 → M,
      IsEmbedding h ∧ ∀ a : A, h (a, ⟨0, by norm_num⟩) = f a := by
    have : CompactSpace A := isCompact_iff_compactSpace.1
      (isClosed_le continuous_const (by fun_prop : Continuous fun z : D2 ↦ ‖(z : E2)‖)).isCompact
    have hhalf : ∀ a : A, 1 / 2 ≤ ‖((a : D2) : E2)‖ := fun a ↦ by
      have h : 3 / 4 ≤ ‖((a : D2) : E2)‖ := a.2
      linarith
    refine ⟨fun p ↦ c (band (dir (p.1 : D2), p.2), ht (1 - ‖((p.1 : D2) : E2)‖)),
      (Continuous.isClosedEmbedding ?_ fun p p' he ↦ ?_).isEmbedding, fun a ↦ (hfA a.1 a.2).symm⟩
    · refine hc.continuous.comp ((hbandc.comp ((hdirc.comp_continuous
        (continuous_subtype_val.comp continuous_fst) fun p ↦ hhalf p.1).prodMk
          continuous_snd)).prodMk (hhtc.comp_continuous (by fun_prop) fun p ↦ hdep _ (hhalf p.1)))
    · obtain ⟨h1, h2⟩ := hwalleq _ _ (hhalf p.1) (hhalf p'.1) _ _ he
      exact Prod.ext (Subtype.ext h1) h2
  obtain ⟨g, hg, hgf⟩ := exists_isEmbedding_of_nonsingular_annulus H hM f
    (r := 3 / 4) (by norm_num) (by norm_num) hA hinj hpre htame
  have hfrim : ∀ v : S1, f ⟨v, sphere_subset_closedBall v.2⟩ =
      c (band (v, mid), ⟨0, by simp⟩) := fun v ↦ by
    have hv := mem_sphere_zero_iff_norm.1 v.2
    have hv0 : (v : E2) ≠ 0 := fun h ↦ by simp [h] at hv
    rw [hfA ⟨v, sphere_subset_closedBall v.2⟩
      (show (3 : ℝ) / 4 ≤ ‖(v : E2)‖ by rw [hv]; norm_num)]
    have hd : dir v = v := Subtype.ext (by rw [hdir _ hv0, hv]; simp)
    have h0 : ht 0 = (⟨0, by simp⟩ : Ico (0 : ℝ) 1) := Subtype.ext (hhtid 0 ⟨le_rfl, one_pos⟩)
    show c (band (dir v, mid), ht (1 - ‖(v : E2)‖)) = _
    rw [hd, hv, sub_self, h0]
  exact ⟨g, hg, fun v ↦
    (hgf ⟨v, sphere_subset_closedBall v.2⟩ (mem_sphere_zero_iff_norm.1 v.2)).trans (hfrim v)⟩

/-- Dehn's lemma for an embedded circle in the boundary, where handles can be straightened. -/
theorem exists_isEmbedding_of_nullhomotopic_boundary
    (H : ∀ k ≤ 3, Smoothing.HandleStraightens k) (hM : IsTopologicalManifoldWithBoundary 3 M)
    (γ : C(S1, M)) (hγ : IsEmbedding γ) (hγb : range γ ⊆ manifoldBoundary 3 M)
    (hnull : γ.Nullhomotopic) :
    ∃ g : D2 → M, IsEmbedding g ∧ g '' {x | ‖(x : E2)‖ = 1} = range γ := by
  classical
  have := hM.t2Space
  have huc := continuous_turn
  -- the strip about the curve and its collar
  let γS : ℝ → manifoldBoundary 3 M := fun t ↦ ⟨γ (turn t), hγb (mem_range_self _)⟩
  obtain ⟨ε, hε, Θ, hΘ, hΘ0, hΘp, hΘi⟩ := exists_curveStrip (hasPlaneCharts_manifoldBoundary hM)
    (γ := γS) ((γ.continuous.comp huc).subtype_mk _)
    (fun t ↦ Subtype.ext (congrArg γ (turn_add_one t)))
    fun s t h ↦ exists_eq_add_of_turn_eq (hγ.injective (congrArg Subtype.val h))
  have hεabs : |ε| = 1 := (abs_eq zero_le_one).2 hε
  have hΘz : ∀ (n : ℤ) x y, |y| ≤ 1 → ∃ y', |y'| ≤ 1 ∧ Θ (x + n, y) = Θ (x, y') := fun n ↦ by
    induction n with
    | zero => exact fun x y hy ↦ ⟨y, hy, by simp⟩
    | succ n ih =>
      intro x y hy
      obtain ⟨y', hy', he⟩ := ih x (ε * y) (by rwa [abs_mul, hεabs, one_mul])
      exact ⟨y', hy', by rw [← he, ← hΘp]; push_cast; ring_nf⟩
    | pred n ih =>
      intro x y hy
      obtain ⟨y', hy', he⟩ := ih x (ε * y) (by rwa [abs_mul, hεabs, one_mul])
      refine ⟨y', hy', ?_⟩
      have h := hΘp (x + ((-(n : ℤ) - 1 : ℤ) : ℝ)) (ε * y)
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, he,
        ← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul] at h
      exact h.symm
  set Cs : Set (manifoldBoundary 3 M) := Θ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hCs : IsCompact Cs := (isCompact_Icc.prod isCompact_Icc).image hΘ
  have hmemCs : ∀ x y, |y| ≤ 1 → Θ (x, y) ∈ Cs := fun x y hy ↦ by
    obtain ⟨y', hy', he⟩ := hΘz ⌊x⌋ (Int.fract x) y hy
    rw [Int.fract_add_floor] at he
    exact ⟨(Int.fract x, y'), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, abs_le.1 hy'⟩,
      he.symm⟩
  obtain ⟨U, c, hU, hCU, hc, hfoot, -, -⟩ := hM.exists_collar (hCs.image continuous_subtype_val)
  have hsub : Cs ⊆ U := fun x hx ↦ hCU x (mem_image_of_mem _ hx)
  obtain ⟨q, hq, hqoff⟩ := exists_collar_retraction hM hc hfoot hU hCs hsub
  -- collar coordinates over the strip
  let cy : ℝ → ℝ := fun y ↦ (projIcc (-1 : ℝ) 1 (by norm_num) y : ℝ)
  have hcy : ∀ y, |cy y| ≤ 1 := fun y ↦ abs_le.2 (projIcc (-1 : ℝ) 1 (by norm_num) y).2
  have hcyid : ∀ y, |y| ≤ 1 → cy y = y := fun y hy ↦
    congrArg Subtype.val (projIcc_of_mem (show (-1 : ℝ) ≤ 1 by norm_num) (abs_le.1 hy))
  let ht : ℝ → Ico (0 : ℝ) 1 := fun z ↦
    if h : z ∈ Ico (0 : ℝ) 1 then ⟨z, h⟩ else ⟨0, le_rfl, one_pos⟩
  have hhtid : ∀ z ∈ Ico (0 : ℝ) 1, (ht z : ℝ) = z := fun z hz ↦ by simp [ht, hz.1, hz.2]
  have hhtc : ContinuousOn ht (Ico 0 1) :=
    IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 (continuousOn_id.congr hhtid)
  let base : ℝ × ℝ → U := fun p ↦ ⟨Θ (p.1, cy p.2), hsub (hmemCs _ _ (hcy _))⟩
  have hbase : Continuous base :=
    (hΘ.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_projIcc).comp
      continuous_snd))).subtype_mk _
  have hbinj : ∀ p p' : ℝ × ℝ, |p.2| ≤ 1 → |p'.2| ≤ 1 → base p = base p' →
      ∃ n : ℤ, p' = (p.1 + n, ε ^ n * p.2) := fun p p' h h' he ↦ by
    have := congrArg (fun x : U ↦ x.1) he
    simp only [base, hcyid _ h, hcyid _ h'] at this
    exact hΘi _ _ h h' this
  -- the null homotopy, lifted to half height
  obtain ⟨y₀, ⟨Hn⟩⟩ := hnull
  obtain ⟨D, hD⟩ := exists_disc_lift
    (⟨fun w ↦ Hn (unitInterval.symm w.1, turn w.2),
      Hn.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (huc.comp (continuous_subtype_val.comp continuous_snd)))⟩ : C(I × I, M))
    (fun θ ↦ by simp)
    fun ρ ↦ congrArg (fun v ↦ Hn (unitInterval.symm ρ, v)) (by simpa using turn_add_one 0)
  have hDrim : ∀ v : S1, D ⟨v, sphere_subset_closedBall v.2⟩ = γ v := fun v ↦ by
    obtain ⟨t, ht, rfl⟩ := exists_turn_eq v
    rw [show (⟨turn t, sphere_subset_closedBall (turn t).2⟩ : D2) = discPolar (1, ⟨t, ht⟩) from
      Subtype.ext rfl, hD]
    simp
  have hγC : ∀ t, γS t ∈ Cs := fun t ↦ by
    have := hmemCs t 0 (by simp)
    rwa [hΘ0] at this
  let F₁ : C(D2, M) := q.comp D
  have hF₁rim : ∀ t, F₁ ⟨turn t, sphere_subset_closedBall (turn t).2⟩ =
      c (base (t, 0), ⟨1 / 2, by norm_num⟩) := fun t ↦ by
    have hb : base (t, 0) = ⟨γS t, hsub (hγC t)⟩ :=
      Subtype.ext (by simp only [base, hcyid 0 (by simp), hΘ0])
    rw [hb]
    show q (D _) = _
    rw [hDrim]
    exact hq ⟨γS t, _⟩ (hγC t)
  -- the strip is untwisted
  have hε1 : ε = 1 := by
    refine eq_one_of_core_disc H hM hε (J := fun p ↦ c (base (p 0, p 1), ht (p 2)))
      (hc.continuous.comp_continuousOn ((hbase.comp (by fun_prop)).continuousOn.prodMk
        (hhtc.comp (PiLp.continuous_apply 2 _ 2).continuousOn fun p hp ↦ ⟨hp.2.1.le, hp.2.2⟩)))
      (fun p hp ↦ ?_) (fun p hp p' hp' he ↦ ?_) F₁ fun t h ↦ ?_
    · have he : |ε * p 1| ≤ 1 := by
        rw [abs_mul, hεabs, one_mul]
        exact hp.1.le
      congr 1
      refine Prod.ext (Subtype.ext ?_) (by simp [deckMap])
      simp only [base, deckMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hcyid _ he, hcyid _ hp.1.le, hΘp, ← mul_assoc,
        show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective he)
      obtain ⟨n, hn⟩ := hbinj _ _ hp.1.le hp'.1.le h1
      have h2' := congrArg Subtype.val h2
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hn
      have hz : p 2 = p' 2 := by
        have a := hp.2.1
        have b := hp.2.2
        have a' := hp'.2.1
        have b' := hp'.2.2
        rwa [hhtid _ ⟨a.le, b⟩, hhtid _ ⟨a'.le, b'⟩] at h2'
      refine ⟨n, PiLp.ext fun i ↦ ?_⟩
      fin_cases i <;> simp [deckMap]
      · exact e0
      · exact e1
      · exact hz.symm
    · exact (hF₁rim t).trans (by
        congr 2
        · exact Subtype.ext (Eq.symm (hhtid _ ⟨by simp, by simp; norm_num⟩)))
  subst hε1
  -- the band about the circle, and the disc
  obtain ⟨band, hbandi, hband⟩ := exists_circle_band
    (Θ := fun p : ℝ × Icc (-1 : ℝ) 1 ↦ base (p.1, (p.2 : ℝ)))
    (hbase.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun x y ↦ Subtype.ext (by simpa [base] using hΘp x (cy y)))
    (fun p p' he ↦ by
      obtain ⟨n, hn⟩ := hbinj (p.1, (p.2 : ℝ)) (p'.1, (p'.2 : ℝ)) (abs_le.2 p.2.2)
        (abs_le.2 p'.2.2) he
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hn
      exact ⟨n, Prod.ext e0 (Subtype.ext (by simpa using e1))⟩)
  obtain ⟨g, hg, hgv⟩ := exists_isEmbedding_of_band_disc H hM hc.isEmbedding band hbandi F₁
    (fun v ↦ by
      obtain ⟨t, -, rfl⟩ := exists_turn_eq v
      rw [hband]
      exact hF₁rim t)
    (fun z p ⟨w, hw⟩ hp ↦ hqoff (D z) p (by
      obtain ⟨t, -, ht'⟩ := exists_turn_eq w.1
      rw [← hw, show w = (turn t, w.2) from Prod.ext ht'.symm rfl, hband]
      exact hmemCs _ _ (hcy _)) hp)
  have hgγ : ∀ v : S1, g ⟨v, sphere_subset_closedBall v.2⟩ = γ v := fun v ↦ by
    obtain ⟨t, -, rfl⟩ := exists_turn_eq v
    rw [hgv, hband, hfoot]
    simp only [base, hcyid 0 (by simp), hΘ0, γS]
  refine ⟨g, hg, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, (hgγ _).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨⟨v, sphere_subset_closedBall v.2⟩, mem_sphere_zero_iff_norm.1 v.2, hgγ v⟩

end Canon.DehnLemma
