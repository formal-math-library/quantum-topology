/-
An isotopy brings two maps into general position.
-/
import Canon.Lemmas.Published5.Coincidence.Homotopy
import Canon.Manifold.CompactIsotopy
import Mathlib.Topology.Maps.Proper.Basic

/-!
# General position by an isotopy

Let two maps of complementary dimensions into a manifold meet in a compact set.  Translations in
finitely many charts, small and generic by Sard's theorem, make the coincidences in one ball after
another regular and keep those which are regular already.  Together they are the end of a compactly
supported isotopy.

## Main results

* `Published5.exists_isotopy_coincidence`: the coincidences of two maps on one manifold.
* `Published5.exists_isotopy_transverse`: the points where two maps meet.
-/

open scoped Manifold ContDiff Topology
open Module Function Filter Set Metric Manifold MeasureTheory

noncomputable section

namespace Published5

section Coincidence

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {f g : X → N}

/-- **General position for coincidences**: if the coincidences of `f` and `g` form a compact set,
and the points which both maps send into a compact set do too, a compactly supported isotopy moves
`g` to a map which has finitely many coincidences with `f`, each with a sign. -/
theorem exists_isotopy_coincidence [IX.Boundaryless] [T2Space X] [T2Space N]
    (oX : Manifold.Orientation IX X) (oN : Manifold.Orientation IN N)
    (hdim : finrank ℝ EX = finrank ℝ EN) (hf : ContMDiff IX IN ∞ f)
    (hg : ContMDiff IX IN ∞ g) (hc : IsCompact {x | f x = g x})
    (hS : ∀ S : Set N, IsCompact S → IsCompact {x | f x ∈ S ∧ g x ∈ S}) :
    ∃ ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N, IsCompactlySupportedIsotopy IN ψ ∧
      {x | f x = ψ 1 (g x)}.Finite ∧
        ∀ x, f x = ψ 1 (g x) → coincidenceSign oX oN f (ψ 1 ∘ g) x ≠ 0 := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) IX
  let L : EN ≃L[ℝ] EX := ContinuousLinearEquiv.ofFinrankEq hdim.symm
  let : MeasurableSpace EX := borel EX
  have : BorelSpace EX := ⟨rfl⟩
  -- balls about the coincidences, in charts with translations
  have hloc : ∀ a : {x | f x = g x}, ∃ χ : EN → N, IsLocalDiffeomorph 𝓘(ℝ, EN) IN ∞ χ ∧
      Injective χ ∧ ∃ r > (0 : ℝ),
        closedBall (extChartAt IX (a : X) a) r ⊆ (extChartAt IX (a : X)).target ∧
        MapsTo (fun z => f ((extChartAt IX (a : X)).symm z))
          (closedBall (extChartAt IX (a : X) a) r) (range χ) ∧
        MapsTo (fun z => g ((extChartAt IX (a : X)).symm z))
          (closedBall (extChartAt IX (a : X) a) r) (χ '' ball 0 1) := by
    intro a
    obtain ⟨χ, hχ, hχi, r, hr, hrV, -, hrg, η, hη, hd⟩ := exists_ball_dichotomy (IX := IX)
      (IN := IN) (F := fun z => f z.2) (L := univ) (hf.continuous.comp continuous_snd)
      hg.continuous (a := (a : X)) (by simp)
    refine ⟨χ, hχ, hχi, r, hr, hrV, fun z hz => ?_, hrg⟩
    rcases hd 0 (left_mem_Icc.2 zero_le_one) with h | h
    · exact h 0 (by simpa using hη.le) z hz
    · have hz₀ := mem_closedBall_self (x := extChartAt IX (a : X) a) hr.le
      have h1 := hrg hz₀
      have h2 := h 0 (by simpa using hη.le) _ hz₀
      simp only [(extChartAt IX (a : X)).left_inv (mem_extChartAt_source _)] at h1 h2
      exact absurd (a.2 ▸ h1) h2
  choose χ hχ hχi r hr hrV hrf hrg using hloc
  choose T hT hT0 hTq S hSc hTS using fun a =>
    exists_supported_chartTranslations (I := IN) (hχ a) (hχi a) 1
  let ψ : {x | f x = g x} → EX → X := fun a => (extChartAt IX (a : X)).symm
  let B : {x | f x = g x} → Set EX := fun a => closedBall (extChartAt IX (a : X) a) (r a)
  let U : {x | f x = g x} → Set X := fun a => (extChartAt IX (a : X)).source ∩
    extChartAt IX (a : X) ⁻¹' ball (extChartAt IX (a : X) a) (r a)
  have hU : ∀ a, IsOpen (U a) := fun a => isOpen_extChartAt_preimage' _ isOpen_ball
  obtain ⟨t, ht⟩ := hc.elim_nhds_subcover' (fun a ha => U ⟨a, ha⟩) fun a ha =>
    (hU _).mem_nhds ⟨mem_extChartAt_source _, mem_ball_self (hr _)⟩
  let W : Set X := ⋃ a ∈ t, U a
  have hW : IsOpen W := isOpen_biUnion fun a _ => hU a
  let S' : Set N := ⋃ a ∈ t, S a
  have hS' : IsCompact S' := t.isCompact_biUnion fun a _ => hSc a
  obtain ⟨C, hC, hQC⟩ := exists_compact_superset (hc.union (hS S' hS'))
  have hB : ∀ a, IsCompact (ψ a '' B a) := fun a => (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm _).mono (hrV a))
  -- what the isotopies have to preserve, and what they achieve
  let P : (X → N) → Prop := fun q => (∀ a ∈ t, MapsTo q (ψ a '' B a) (χ a '' ball 0 1)) ∧
    ∀ x ∈ C \ W, f x ≠ q x
  let R : {x | f x = g x} → (X → N) → Prop := fun a q => ∀ x ∈ ψ a '' B a, f x = q x →
    x ∈ interior (ψ a '' B a) ∧ coincidenceSign oX oN f q x ≠ 0
  have hP : ∀ Q : EN → X → N, ContMDiff (𝓘(ℝ, EN).prod IX) IN ∞ (uncurry Q) → P (Q 0) →
      ∀ᶠ v in 𝓝 0, P (Q v) := by
    rintro Q hQ ⟨h1, h2⟩
    have hQc : Continuous fun z : EN × X => Q z.1 z.2 := hQ.continuous
    refine ((Finset.eventually_all t).2 fun a ha => ?_).and ?_
    · exact (hB a).eventually_forall_of_forall_eventually fun x hx =>
        (((hχ a).isOpenMap _ isOpen_ball).preimage hQc).mem_nhds (h1 a ha hx)
    · exact (hC.diff hW).eventually_forall_of_forall_eventually fun x hx =>
        (isOpen_ne_fun (hf.continuous.comp continuous_snd) hQc).mem_nhds (h2 x hx)
  have key : ∀ s ⊆ t, ∃ Ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N,
      ContMDiff (𝓘(ℝ, ℝ).prod IN) IN ∞ (fun p : ℝ × N => Ψ p.1 p.2) ∧
        Ψ 0 = Diffeomorph.refl IN N ∞ ∧ (∀ τ, ∀ x ∉ S', Ψ τ x = x) ∧ P (Ψ 1 ∘ g) ∧
          ∀ a ∈ s, R a (Ψ 1 ∘ g) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨fun _ => Diffeomorph.refl IN N ∞, contMDiff_snd, rfl, fun _ _ _ => rfl,
        ⟨fun a _ => ?_, fun x hx he => hx.2 (ht he)⟩, fun a ha => absurd ha (Finset.notMem_empty a)⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hrg a hz
    | insert a s _ ih =>
      intro hs
      obtain ⟨Ψ, hΨ, hΨ0, hΨS, hΨP, hΨR⟩ := ih fun b hb => hs (Finset.mem_insert_of_mem hb)
      have hg' : ContMDiff IX IN ∞ (Ψ 1 ∘ g) := (Ψ 1).contMDiff.comp hg
      let Q : EN → X → N := fun v x => T a v (Ψ 1 (g x))
      have hQ : ContMDiff (𝓘(ℝ, EN).prod IX) IN ∞ (uncurry Q) :=
        (hT a).comp (contMDiff_fst.prodMk (hg'.comp contMDiff_snd))
      have hQ0 : Q 0 = Ψ 1 ∘ g := funext fun x => hT0 a _
      have hloc : ∀ z ∈ B a, IsLocalDiffeomorphAt 𝓘(ℝ, EX) IX ∞ (ψ a) z := fun z hz =>
        isLocalDiffeomorphAt_extChartAt_symm _ (by
          rw [(isOpen_extChartAt_target (I := IX) (a : X)).interior_eq]
          exact hrV a hz)
      have hta : a ∈ t := hs (Finset.mem_insert_self a s)
      obtain ⟨Z, hZ, hZw⟩ := exists_null_coincidence (Measure.addHaar (G := EX)) oX oN L hf hg'
        (hr a) hloc (hχ a) (hχi a) (hrf a) (fun z hz => hΨP.1 a hta (mem_image_of_mem _ hz)) (hTq a)
      have hstable := (hP Q hQ (hQ0 ▸ hΨP)).and (((Finset.eventually_all s).2 fun b hb =>
        eventually_coincidence (p₀ := 0) hdim (hf.of_le (by simp)) (hQ.of_le (by simp)) (hB b)
          (hQ0 ▸ hΨR b hb)).and (closedBall_mem_nhds (0 : EN) one_pos))
      have hev : ∀ᶠ w in 𝓝 (0 : EX), _ :=
        (L.symm.continuous.tendsto' 0 0 (map_zero _)).eventually hstable
      obtain ⟨w, ⟨hPw, hRw, hw⟩, hwZ⟩ : ∃ w ∈ {w : EX | _}, w ∉ Z := by
        by_contra hall
        push Not at hall
        exact (Measure.measure_pos_of_mem_nhds Measure.addHaar hev).ne' (measure_mono_null hall hZ)
      obtain ⟨hsphere, hball⟩ := hZw w hwZ (mem_closedBall_zero_iff.1 hw)
      have h1 : ⇑((Ψ 1).trans (T a ((1 : ℝ) • L.symm w))) ∘ g = Q (L.symm w) := by
        rw [one_smul]
        rfl
      refine ⟨fun τ => (Ψ τ).trans (T a (τ • L.symm w)), ?_, ?_, fun τ x hx => ?_, h1 ▸ hPw,
        fun b hb => h1 ▸ ?_⟩
      · exact (hT a).comp ((contMDiff_fst.smul contMDiff_const).prodMk hΨ)
      · ext x
        simp [hΨ0, hT0]
      · simp only [Diffeomorph.coe_trans, comp_apply, hΨS τ x hx]
        exact hTS a _ x fun h => hx (mem_biUnion hta h)
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · rintro _ ⟨z, hz, rfl⟩ he
          have hzb : z ∈ ball (extChartAt IX (b : X) b) (r b) :=
            mem_ball.2 ((mem_closedBall.1 hz).lt_of_ne fun h => hsphere z h he)
          refine ⟨mem_interior_iff_mem_nhds.2 ?_, hball z hzb he⟩
          have h := (show IsLocalDiffeomorphOn 𝓘(ℝ, EX) IX ∞ (ψ b) (B b) from
            fun z => hloc z z.2).isLocalHomeomorphOn.map_nhds_eq hz
          rw [← h]
          exact image_mem_map (mem_of_superset (isOpen_ball.mem_nhds hzb) ball_subset_closedBall)
        · exact (hRw b hb).1
  obtain ⟨Ψ, hΨ, hΨ0, hΨS, hΨP, hΨR⟩ := key t subset_rfl
  have hin : ∀ x, f x = Ψ 1 (g x) → x ∈ interior C := by
    intro x hx
    by_cases hgx : g x ∈ S'
    · refine hQC (Or.inr ⟨by_contra fun h => h ?_, hgx⟩)
      rw [hx] at h ⊢
      have e : Ψ 1 (g x) = g x := (Ψ 1).injective (hΨS 1 _ h)
      rwa [e]
    · exact hQC (Or.inl (hx.trans (hΨS 1 _ hgx)))
  have hreg : ∀ x, f x = Ψ 1 (g x) → coincidenceSign oX oN f (Ψ 1 ∘ g) x ≠ 0 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (by_contra fun h =>
      hΨP.2 x ⟨interior_subset (hin x hx), h⟩ hx : x ∈ W)
    exact (hΨR a ha x
      ⟨_, ball_subset_closedBall hxa.2, (extChartAt IX (a : X)).left_inv hxa.1⟩ hx).2
  refine ⟨Ψ, ⟨hΨ, hΨ0, S', hS', hΨS⟩, ?_, hreg⟩
  refine (finite_setOf_coincidence (oX := oX) (oN := oN) hdim hf ((Ψ 1).contMDiff.comp hg) hC
    fun x _ hx => ⟨hin x hx, hreg x hx⟩).subset fun x hx => ⟨interior_subset (hin x hx), hx⟩

end Coincidence

section Transverse

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {f : A → N} {g : B → N}

/-- **General position**: if the points where two proper maps of complementary dimensions meet form
a compact set, a compactly supported isotopy makes the maps transverse, with finitely many such
points. -/
theorem exists_isotopy_transverse [IA.Boundaryless] [IB.Boundaryless] [T2Space A] [T2Space B]
    [T2Space N] (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
    (oN : Manifold.Orientation IN N) (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    (hf : ContMDiff IA IN ∞ f) (hg : ContMDiff IB IN ∞ g) (hfp : IsProperMap f)
    (hgp : IsProperMap g) (hc : IsCompact {p : A × B | f p.1 = g p.2}) :
    ∃ ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N, IsCompactlySupportedIsotopy IN ψ ∧
      Transverse IA IB IN (ψ 1 ∘ f) g ∧ {p : A × B | ψ 1 (f p.1) = g p.2}.Finite := by
  obtain ⟨ψ, hψ, hfin, hreg⟩ := exists_isotopy_coincidence (IX := IA.prod IB)
    (f := fun p : A × B => g p.2) (g := fun p => f p.1) (oA.prod oB) oN (by rw [finrank_prod, hdim])
    (hg.comp contMDiff_snd) (hf.comp contMDiff_fst) (by simpa only [eq_comm] using hc)
    fun S hS => by
      convert (hfp.isCompact_preimage hS).prod (hgp.isCompact_preimage hS) using 1
      ext p
      exact and_comm
  refine ⟨ψ, hψ, fun a b he => ?_, by simpa only [eq_comm] using hfin⟩
  have h := (coincidenceSign_ne_zero_iff
    ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp (a, b) (hasMFDerivAt_snd (a, b)))
    ((((ψ 1).contMDiff.comp hf).mdifferentiableAt (by simp)).hasMFDerivAt.comp (a, b)
      (hasMFDerivAt_fst (a, b)))).1 (hreg (a, b) he.symm)
  intro y
  obtain ⟨⟨u, w⟩, hu⟩ := h.2.2 y
  refine ⟨(-u, w), Eq.trans ?_ hu⟩
  let dh : EA →L[ℝ] EN := mfderiv IA IN (ψ 1 ∘ f) a
  let dk : EB →L[ℝ] EN := mfderiv IB IN g b
  change dh (-u) + dk w = dk w - dh u
  rw [map_neg, neg_add_eq_sub]

end Transverse

end Published5
