/-
The zeros of a section on a surface and the intersections with the surfaces that others follow.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.Index.CommonCopy
import Canon.Lemmas.SeibergWitten.SpinorFlow.DiscRetraction
import Canon.Lemmas.SeibergWitten.SpinorFlow.EndOrder
import Canon.Lemmas.SeibergWitten.SpinorFlow.ProductSection
import Canon.Lemmas.SeibergWitten.SpinorFlow.PushedCopy
import Canon.Lemmas.SeibergWitten.VortexLine.CutVacuum
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# Zeros on a surface and intersections

Let `a` be sections of the first line of spinors that follow surfaces with multiplicities, and `b` a
section of the second line. Their product gives a section of the contact planes along a surface. So
the number of zeros of `b` on this surface is its relative Chern number plus the number of its
intersections with the other surfaces, and the turns of `a` against `b` at the ends.

## Main results

* `SeibergWitten.SpinorFlow.Follows.eventually_crossingCount_eq`: this number.
* `SeibergWitten.SpinorFlow.crossingCount_eq`: sections that do not turn at the ends.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexLine (LinearTube)
open SeibergWitten.VortexSurface (IsReebFrame orbitSpinor)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v n : Y → Fin 3 → ℝ}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e.toFun} {K : Type*}
  {u : K → Parametrisation Y} {w : Parametrisation Y} {b : ℝ × Y → ℍ[ℝ]} {N : Type*} {l : Filter N}
  {a : N → ℝ × Y → ℍ[ℝ]}

/-- The common points of a surface with others, if over each there is one point of these. -/
theorem exists_places [Fintype K] {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    {g : D → ℝ × Y} {I : Set D} (hI : ∀ z ∈ I, (fibre u (g z)).Subsingleton)
    (hf : ∀ k, {r ∈ (u k).interior ×ˢ I | (u k).map r.1 = g r.2}.Finite) {q : K → ℤ}
    (hq : ∀ k, intersectionCount α (u k).map g ((u k).interior ×ˢ I) = q k) (d : K → ℕ) :
    ∃ (A : Finset D) (m : D → ℤ), ↑A ⊆ I ∧ (∀ z ∈ I, z ∉ A → fibre u (g z) = ∅) ∧
      (∀ z ∈ A, ∃ k, ∃ x ∈ (u k).interior, (u k).map x = g z ∧
        m z = d k * EmbeddedContact.intersectionSign α (u k).map g x z) ∧
      ∑ z ∈ A, m z = ∑ k, d k * q k := by
  classical
  let S : Finset (Σ k, (u k).Domain × D) := Finset.univ.sigma fun k => (hf k).toFinset
  have hS (s) : s ∈ S ↔ s.2.1 ∈ (u s.1).interior ∧ s.2.2 ∈ I ∧ (u s.1).map s.2.1 = g s.2.2 := by
    simp [S, and_assoc]
  let π : (Σ k, (u k).Domain × D) → D := fun s => s.2.2
  let f : (Σ k, (u k).Domain × D) → ℤ := fun s =>
    d s.1 * EmbeddedContact.intersectionSign α (u s.1).map g s.2.1 s.2.2
  have hπ : InjOn π S := by
    rintro ⟨k, x, z⟩ hs ⟨k', x', z'⟩ hs' (rfl : z = z')
    obtain ⟨h1, h2, h3⟩ := (hS _).1 hs
    obtain ⟨h1', -, h3'⟩ := (hS _).1 hs'
    have h4 : (⟨k, x⟩ : Σ k, (u k).Domain) = ⟨k', x'⟩ := hI z h2 ⟨h1, h3⟩ ⟨h1', h3'⟩
    cases h4
    rfl
  let m (z : D) : ℤ := if h : ∃ s ∈ S, π s = z then f h.choose else 0
  have hm (s) (hs : s ∈ S) : m (π s) = f s := by
    have h : ∃ s' ∈ S, π s' = π s := ⟨s, hs, rfl⟩
    simp only [m, dif_pos h]
    rw [hπ h.choose_spec.1 hs h.choose_spec.2]
  refine ⟨S.image π, m, fun z hz => ?_, fun z hz hzA => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    exact ((hS s).1 hs).2.1
  · refine eq_empty_of_forall_notMem fun x hx => hzA (Finset.mem_image.2 ⟨⟨x.1, x.2, z⟩, ?_, rfl⟩)
    exact (hS _).2 ⟨hx.1, hz, hx.2⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨s.1, s.2.1, ((hS s).1 hs).1, ((hS s).1 hs).2.2, hm s hs⟩
  · rw [Finset.sum_image hπ, Finset.sum_congr rfl hm, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (Finset.mul_sum _ _ (d k : ℤ)).symm.trans (congrArg _ ?_)
    exact (finsum_mem_eq_finite_toFinset_sum _ (hf k)).symm.trans (hq k)

/-- A retraction of a surface without the points `A` onto the complement of small discs. -/
theorem exists_retraction (hv : Continuous v) (hn : Continuous n) (hw : IsFramedSurface α ψ w)
    {g : w.Domain → ℝ × Y} (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g w.interior)
    (hgW : ∀ z ∈ w.interior, lineDist v n (w.map z).2 (g z).2 < 1 / 4) {A : Finset w.Domain}
    (hA : ↑A ⊆ w.interior) :
    ∃ (r : ℝ) (ρ : w.Domain → w.Domain) (S : Set w.Domain), 0 < r ∧ S ⊆ w.interior ∧
      (∀ z ∈ closure S, z ∉ A) ∧ (∀ z ∈ w.interior \ A, ContinuousAt ρ z ∧ ρ z ∈ S ∧
        lineDist v n (w.map z).2 (g (ρ z)).2 < 1 / 4) ∧
      (∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, lineDist v n (w.map z).2 (g (ρ z')).2 < 1 / 4) ∧
      (∀ p ∈ w.punctures, ∀ᶠ z in 𝓝 p, ρ z = z) ∧ ∀ c ∈ A,
        (∀ x, ‖x‖ ≤ 2 * r → chartAt ℂ c c + x ∈ (chartAt ℂ c).target ∧
          chartPoint c x ∈ w.interior) ∧
        (∀ x, ‖x‖ ≤ r → lineDist v n (w.map c).2 (g (chartPoint c x)).2 < 1 / 4 ∧
          (chartPoint c x ∈ A → x = 0)) ∧
        ∀ x, x ≠ 0 → ‖x‖ ≤ r → ρ (chartPoint c x) = chartPoint c ((r / ‖x‖ : ℝ) • x) := by
  obtain ⟨hw1, hw2, hw3, hws, -⟩ := id hw
  have hint := w.isOpen_interior
  have hL := continuous_lineDist hv hn
  have hgc {z} (hz : z ∈ w.interior) : ContinuousAt g z :=
    hg.continuousOn.continuousAt (hint.mem_nhds hz)
  have hwc {z} (hz : z ∈ w.interior) : ContinuousAt w.map z :=
    hws.continuousOn.continuousAt (hint.mem_nhds hz)
  -- small discs
  have h1 (c) (hc : c ∈ A) : ∀ᶠ x : ℂ × ℂ in 𝓝 0, chartPoint c x.1 ∈ w.interior ∧
      lineDist v n (w.map (chartPoint c x.1)).2 (g (chartPoint c x.2)).2 < 1 / 4 := by
    have h2 : ContinuousAt (fun x : ℂ × ℂ => chartPoint c x.1) 0 :=
      ContinuousAt.comp (g := chartPoint c) (f := Prod.fst) (continuousAt_chartPoint c)
        continuousAt_fst
    have h3 : ContinuousAt (fun x : ℂ × ℂ => chartPoint c x.2) 0 :=
      ContinuousAt.comp (g := chartPoint c) (f := Prod.snd) (continuousAt_chartPoint c)
        continuousAt_snd
    have h4 : chartPoint c (0 : ℂ × ℂ).1 = c := chartPoint_zero c
    have h5 : chartPoint c (0 : ℂ × ℂ).2 = c := chartPoint_zero c
    have h6 : ContinuousAt (fun x : ℂ × ℂ =>
        lineDist v n (w.map (chartPoint c x.1)).2 (g (chartPoint c x.2)).2) 0 :=
      hL.continuousAt.comp (f := fun x : ℂ × ℂ =>
        ((w.map (chartPoint c x.1)).2, (g (chartPoint c x.2)).2))
          ((continuousAt_snd.comp ((hwc (hA hc)).comp_of_eq h2 h4)).prodMk
            (continuousAt_snd.comp ((hgc (hA hc)).comp_of_eq h3 h5)))
    refine (h2.eventually (hint.mem_nhds ?_)).and (h6.eventually (gt_mem_nhds ?_))
    · exact (congrArg (· ∈ w.interior) h4).mpr (hA hc)
    · dsimp only
      rw [h4, h5]
      exact hgW c (hA hc)
  obtain ⟨R, ⟨⟨ht, hinj⟩, hR⟩, hR0⟩ := (((eventually_chartPoint_injective A).and
    ((Finset.eventually_all A).2 fun c hc => eventually_forall_norm_lt (h1 c hc))).and
      self_mem_nhdsWithin).exists
  obtain ⟨r, ⟨ρ, hρ, hρA, hρ0, hρr⟩, hr, hrR⟩ := ((eventually_exists_retraction A).and
    (Ioo_mem_nhdsGT (by have : 0 < R := hR0; positivity : 0 < R / 2))).exists
  have hR' {c} (hc : c ∈ A) {x y : ℂ} (hx : ‖x‖ < R) (hy : ‖y‖ < R) :=
    hR c hc (x, y) (max_lt hx hy)
  have hnorm {x : ℂ} (hx : x ≠ 0) : ‖(r / ‖x‖ : ℝ) • x‖ = r := by
    rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx),
      Real.norm_of_nonneg hr.le]
  have hd (z : w.Domain) : ∀ᶠ z' in 𝓝 z, ∃ x, ‖x‖ < r ∧ chartPoint z x = z' := by
    have h2 := (((chartAt ℂ z).continuousAt (mem_chart_source ℂ z)).sub
      (continuousAt_const (y := chartAt ℂ z z))).norm
    filter_upwards [(chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z),
      h2.eventually (gt_mem_nhds (by simpa using hr))] with z' h3 h4
    exact ⟨chartAt ℂ z z' - chartAt ℂ z z, h4, by
      rw [chartPoint, add_sub_cancel, (chartAt ℂ z).left_inv h3]⟩
  have hcase (z) (hz : z ∈ w.interior \ A) : ρ z ∈ w.interior ∧
      lineDist v n (w.map z).2 (g (ρ z)).2 < 1 / 4 := by
    by_cases h2 : ∃ c ∈ A, ∃ x, ‖x‖ ≤ r ∧ chartPoint c x = z
    · obtain ⟨c, hc, x, hx, rfl⟩ := h2
      have hx0 : x ≠ 0 := fun h => hz.2 (by rw [h, chartPoint_zero]; exact hc)
      rw [hρr c hc x hx0 hx]
      have h3 : ‖(r / ‖x‖ : ℝ) • x‖ < R := by linarith [hnorm hx0]
      exact ⟨(hR' hc h3 h3).1, (hR' hc (by linarith) h3).2⟩
    · have h3 := (hρ0 z fun c hc x hx h => h2 ⟨c, hc, x, hx, h⟩).self_of_nhds
      rw [h3]
      exact ⟨hz.1, hgW z hz.1⟩
  refine ⟨r, ρ, {z ∈ w.interior | ∀ c ∈ A, ∀ x, ‖x‖ < r → z ≠ chartPoint c x}, hr, sep_subset _ _,
    fun z hz hzA => ?_, fun z hz => ⟨hρ z hz.2, ⟨(hcase z hz).1, hρA z hz.2⟩, (hcase z hz).2⟩,
    fun z hz => ?_, fun p hp => hρ0 p fun c hc x hx h => ?_, fun c hc => ⟨fun x hx => ?_,
      fun x hx => ⟨?_, fun h => ?_⟩, hρr c hc⟩⟩
  · obtain ⟨z', ⟨x, hx, h2⟩, h3⟩ := mem_closure_iff_nhds.1 hz _ (hd z)
    exact h3.2 z hzA x hx h2.symm
  · by_cases hzA : z ∈ A
    · filter_upwards [nhdsWithin_le_nhds (hd z), self_mem_nhdsWithin] with z' h2 h3
      obtain ⟨x, hx, rfl⟩ := h2
      have hx0 : x ≠ 0 := fun h => h3 (by rw [h, chartPoint_zero]; rfl)
      rw [hρr z hzA x hx0 hx.le]
      have h4 := (hR' hzA (x := 0) (by simpa using hR0) (by linarith [hnorm hx0] :
        ‖(r / ‖x‖ : ℝ) • x‖ < R)).2
      rwa [chartPoint_zero] at h4
    · have h2 := hcase z ⟨hz, hzA⟩
      have h3 : ContinuousAt (fun z' => lineDist v n (w.map z).2 (g (ρ z')).2) z :=
        hL.continuousAt.comp (f := fun z' => ((w.map z).2, (g (ρ z')).2))
          (continuousAt_const.prodMk (continuousAt_snd.comp ((hgc h2.1).comp (hρ z hzA))))
      exact nhdsWithin_le_nhds (h3.eventually (gt_mem_nhds h2.2))
  · exact (hR' hc (x := x) (y := x) (by linarith) (by linarith)).1 (h ▸ hp)
  · exact ⟨ht c hc x (by linarith), (hR' hc (x := x) (y := x) (by linarith) (by linarith)).1⟩
  · have h2 := (hR' hc (x := 0) (y := x) (by simpa using hR0) (by linarith)).2
    rwa [chartPoint_zero] at h2
  · exact (hinj c hc _ h x 0 (by linarith) (by simpa using hR0) (chartPoint_zero _).symm).2

/-- A copy of a surface that is pushed along the second field of the frame. -/
theorem exists_near_copy [CompactSpace Y] [T2Space Y] (hα : IsReebFrame o e.isFrame α v)
    (hJ : IsCompatibleStructure α J) (hn : Continuous n) (hψα : ∀ y, α y (fun _ => ψ y) = 0)
    (hψT : ∀ i, ∀ y ∈ (T i).orbit, ψ y = e.toFun 1 y) [Finite ι] [Finite K]
    (hu' : {q | ¬ (fibre u q).Subsingleton}.Finite)
    (hend : ∀ k, ∀ z ∈ (u k).punctures, ∃ σ i m, (u k).IsEnd α z σ (T i).orbit m)
    (hwe : ∀ z ∈ w.punctures, ∃ σ i m, w.IsEnd α z σ (T i).orbit m) (hw : IsFramedSurface α ψ w)
    {q : K → ℤ} (hq : ∀ k, HasRelativeIntersection α ψ (u k) w (q k)) :
    ∃ (P : ℝ → Y → Y) (ε : ℝ) (g : w.Domain → ℝ × Y), Continuous (fun q : ℝ × Y => P q.1 q.2) ∧
      (∀ i (t : ℝ) (z : ℂ) (ε : ℝ), ‖z‖ + |ε| < (T i).radius → P ε (T i (t, z)) = T i (t, z + ε)) ∧
      0 < ε ∧ (∀ i, ε < (T i).radius / 3) ∧
      (∀ κ ∈ Icc 0 ε, ∀ y, ‖imQ (n (P κ y)) - imQ (n (P ε y))‖ < 2) ∧ IsPushed w (P ε) g ∧
      (∀ z ∈ w.interior, lineDist v n (w.map z).2 (g z).2 < 1 / 4 ∧ (fibre u (g z)).Subsingleton) ∧
      ∀ k, {r ∈ (u k).interior ×ˢ w.interior | (u k).map r.1 = g r.2}.Finite ∧
        TransverseOn α (u k).map g ((u k).interior ×ˢ w.interior) ∧
        intersectionCount α (u k).map g ((u k).interior ×ˢ w.interior) = q k := by
  obtain ⟨P, hP, hPT⟩ := exists_tubeMotion e.isFrame
  have hPc := hP.contMDiff.continuous
  have hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y =>
      (⟨y, e.toFun 1 y⟩ : TangentBundle (𝓡 3) Y) := contMDiffOn_univ.1 (e.isFrame.contMDiffOn 1)
  have h𝒞 : ∀ C ∈ range fun i => (T i).orbit, IsFrameOn α ψ C ∧ ∀ y ∈ C, e.toFun 1 y = ψ y := by
    rintro _ ⟨i, rfl⟩
    refine ⟨fun y hy => ⟨hψα y, ?_⟩, fun y hy => (hψT i y hy).symm⟩
    rw [hψT i y hy]
    exact (e.isFrame.linearIndependent (mem_univ y)).ne_zero 1
  have hend' (k) (z) (hz : z ∈ (u k).punctures) :
      ∃ σ, ∃ C ∈ range fun i => (T i).orbit, ∃ m, (u k).IsEnd α z σ C m :=
    let ⟨σ, i, m, h⟩ := hend k z hz
    ⟨σ, _, ⟨i, rfl⟩, m, h⟩
  have hwe' (z) (hz : z ∈ w.punctures) :
      ∃ σ, ∃ C ∈ range fun i => (T i).orbit, ∃ m, w.IsEnd α z σ C m :=
    let ⟨σ, i, m, h⟩ := hwe z hz
    ⟨σ, _, ⟨i, rfl⟩, m, h⟩
  have hW : {x : Y × Y | lineDist v n x.1 x.2 < 1 / 4} ∈ 𝓝ˢ (diagonal Y) := by
    refine (isOpen_lt (continuous_lineDist hα.contMDiff.continuous hn)
      continuous_const).mem_nhdsSet.2 ?_
    rintro ⟨y, y'⟩ (rfl : y = y')
    simp [lineDist]
  have h1 := exists_isPushed_of_hasRelativeIntersection hα.isContactForm e.isFrame hJ hu'
    (isFramedSurface_of_eq hψ' hw h𝒞 hwe') (fun k => hasRelativeIntersection_of_eq hα.isContactForm
      hJ e.isFrame hψ' (hq k) h𝒞 (hend' k) hwe') hP hW
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ κ ∈ Icc 0 ε, ∀ y,
      ‖imQ (n (P κ y)) - imQ (n (P ε y))‖ < 2 := by
    have h3 := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_univ (X := Y))).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun ε q => ‖imQ (n (P (q.1 * ε) q.2)) - imQ (n (P ε q.2))‖ < 2) fun q _ => by
          have h4 := continuous_imQ.comp (hn.comp hPc)
          have h5 : Continuous fun x : ℝ × ℝ × Y =>
              ‖imQ (n (P (x.2.1 * x.1) x.2.2)) - imQ (n (P x.1 x.2.2))‖ :=
            ((h4.comp (f := fun x : ℝ × ℝ × Y => (x.2.1 * x.1, x.2.2)) (by fun_prop)).sub
              (h4.comp (f := fun x : ℝ × ℝ × Y => (x.1, x.2.2)) (by fun_prop))).norm
          exact h5.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with ε h4 (hε : 0 < ε) κ hκ y
    simpa [div_mul_cancel₀ κ hε.ne'] using
      h4 (κ / ε, y) ⟨⟨div_nonneg hκ.1 hε.le, (div_le_one₀ hε).2 hκ.2⟩, mem_univ y⟩
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have h4 (i : ι) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < (T i).radius / 3 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by have := (T i).radius_pos; positivity))
  obtain ⟨ε, ⟨g, hg, hgW, hgk⟩, h5, hε, hεT⟩ :=
    (h1.and (h2.and (h3.and (eventually_all.2 h4)))).exists
  exact ⟨P, ε, g, hPc, fun i => hPT (T i), hε, hεT, h5, hg, hgW, hgk⟩

/-- The orbits of disjoint tubes are different. -/
theorem orbit_injective
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)) :
    Function.Injective fun i => (T i).orbit := by
  have h1 (i : ι) : T i 0 ∈ (T i).image (T i).radius :=
    ⟨0, by simpa using (T i).radius_pos, rfl⟩
  refine fun i j hij => by_contra fun h => disjoint_left.1 (hd h) (h1 i) ?_
  have h2 : T i 0 ∈ (T i).orbit := ⟨0, rfl, rfl⟩
  rw [show (T i).orbit = (T j).orbit from hij] at h2
  obtain ⟨q, hq, h2⟩ := h2
  exact ⟨q, by simpa [show q.2 = 0 from hq] using (T j).radius_pos, h2⟩

/-- Near the ends of the line sections that follow surfaces have no zeros in the tubes away from the
orbits. -/
theorem Follows.exists_forall_tube_ne_zero [T2Space Y] [Finite ι] [Finite K]
    (hα : IsContactForm o α) {d : K → ℕ} (ha : Follows α v n d u l a)
    (hu : ∀ k, IsFramedSurface α ψ (u k))
    (hend : ∀ k, ∀ z ∈ (u k).punctures, ∃ σ i m, (u k).IsEnd α z σ (T i).orbit m)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ᶠ j in l, ∀ i (s t : ℝ) (z : ℂ), R ≤ |s| → ε ≤ ‖z‖ →
      ‖z‖ ≤ (T i).radius / 2 → a j (s, T i (t, z)) ≠ 0 := by
  choose Q hQ hQT hTQ using fun i => (T i).exists_isCompact (half_lt_self (T i).radius_pos)
  have h1 (i) : IsOpen ((T i).image (min ε (T i).radius)) :=
    (T i).isOpen_image e.isFrame (min_le_right _ _)
  have h2 : ∀ C ∈ range fun i => (T i).orbit,
      Disjoint (⋃ i, Q i \ (T i).image (min ε (T i).radius)) C := by
    rintro _ ⟨j, rfl⟩
    refine disjoint_left.2 fun y hy hyj => ?_
    obtain ⟨i, hyi, hyε⟩ := mem_iUnion.1 hy
    obtain ⟨q, hq, rfl⟩ := hQT i hyi
    exact VortexLine.notMem_orbits hd (fun h => hyε ⟨q, by
      simpa [h] using lt_min hε (T i).radius_pos, rfl⟩) hq (mem_iUnion.2 ⟨j, hyj⟩)
  obtain ⟨R, hR⟩ := ha.exists_forall_ne_zero hα hu (𝒞 := range fun i => (T i).orbit)
    (fun k z hz => let ⟨σ, i, m, h⟩ := hend k z hz; ⟨σ, _, ⟨i, rfl⟩, m, h⟩)
    (isCompact_iUnion fun i => (hQ i).diff (h1 i)) h2
  refine ⟨R, hR.mono fun j hj i s t z hs hz hz' => hj s hs _ (mem_iUnion.2 ⟨i, hTQ i _ hz', ?_⟩)⟩
  rintro ⟨q, hq, h2⟩
  have h3 : ‖q.2‖ < min ε (T i).radius := hq
  have h4 := ((T i).eq_iff q (t, z) (h3.trans_le (min_le_right _ _))
    (hz'.trans_lt (half_lt_self (T i).radius_pos))).1 h2
  rw [h4.1] at h3
  exact (h3.trans_le (min_le_left _ _)).not_ge hz

/-- **The number of zeros of a section on a surface** is the relative Chern number of the surface,
plus the number of its intersections with the surfaces that the sections `a` follow, plus the turns
of these sections at the ends. -/
theorem Follows.eventually_crossingCount_eq [CompactSpace Y] [T2Space Y]
    (hα : IsReebFrame o e.isFrame α v) (hJ : IsCompatibleStructure α J) (hn : Continuous n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) Y))
    (hψα : ∀ y, α y (fun _ => ψ y) = 0) [Fintype ι]
    (hψT : ∀ i, ∀ y ∈ (T i).orbit, ψ y = e.toFun 1 y)
    (hT : ∀ i, ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0])
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    [Fintype K] (hu : ∀ k, IsFramedSurface α ψ (u k))
    (hu' : {q | ¬ (fibre u q).Subsingleton}.Finite)
    (hend : ∀ k, ∀ z ∈ (u k).punctures, ∃ σ i m, (u k).IsEnd α z σ (T i).orbit m)
    (hwe : ∀ z ∈ w.punctures, ∃ σ i m, w.IsEnd α z σ (T i).orbit m)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2)))
    (hbT : ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → ∀ s : ℝ, 1 ≤ |s| → b (s, T i p) ≠ 0)
    (hbw : ∀ z ∈ w.interior, b (w.map z) = 0 → crossingSign n b w z ≠ 0) {c : ℤ}
    (hc : HasRelativeChernNumber α ψ w c) {q : K → ℤ}
    (hq : ∀ k, HasRelativeIntersection α ψ (u k) w (q k)) {d : K → ℕ} (ha : Follows α v n d u l a)
    {p m : Set Y →₀ ℕ} (hpm : w.HasEnds α p m) : ∀ᶠ j in l, ∀ x y : ι → ℤ,
      (∀ i, ∀ᶠ s in atBot, Ends.HasWinding (fun t =>
        spinorInner (n (T i (t, ((T i).radius / 3 : ℝ)))) (a j (s, T i (t, ((T i).radius / 3 : ℝ))))
          (orbitSpinor 1 * b (s, T i (t, ((T i).radius / 3 : ℝ))))) (T i).period (x i)) →
      (∀ i, ∀ᶠ s in atTop, Ends.HasWinding (fun t =>
        spinorInner (n (T i (t, ((T i).radius / 3 : ℝ)))) (a j (s, T i (t, ((T i).radius / 3 : ℝ))))
          (orbitSpinor 1 * b (s, T i (t, ((T i).radius / 3 : ℝ))))) (T i).period (y i)) →
      crossingCount n b w = c + ∑ k, d k * q k +
        ∑ i, ((m (T i).orbit : ℤ) * x i - p (T i).orbit * y i) := by
  classical
  have hw := hc.1
  have hv := hα.contMDiff.continuous
  have hv1 := hα.dotProduct_self
  obtain ⟨P, ε, g, hP, hPT, hε, hεT, hPn, hg, hgW, hgk⟩ :=
    exists_near_copy hα hJ hn hψα hψT hu' hend hwe hw hq
  obtain ⟨A, mA, hA, hA0, hAm, hsum⟩ := exists_places (I := w.interior)
    (fun z hz => (hgW z hz).2) (fun k => (hgk k).1) (fun k => (hgk k).2.2) d
  obtain ⟨r, ρ, S, hr, hS, hSA, hρ, hρ', hρp, hρA⟩ :=
    exists_retraction hv hn hw hg.1 (fun z hz => (hgW z hz).1) hA
  have hend' (k) (z) (hz : z ∈ (u k).punctures) :
      ∃ σ, ∃ C ∈ range fun i => (T i).orbit, ∃ m, (u k).IsEnd α z σ C m :=
    let ⟨σ, i, m, h⟩ := hend k z hz
    ⟨σ, _, ⟨i, rfl⟩, m, h⟩
  have hwe' (z) (hz : z ∈ w.punctures) :
      ∃ σ, ∃ C ∈ range fun i => (T i).orbit, ∃ m, w.IsEnd α z σ C m :=
    let ⟨σ, i, m, h⟩ := hwe z hz
    ⟨σ, _, ⟨i, rfl⟩, m, h⟩
  have ht2 : T2Space w.Domain := hw.2.2.1
  have hws := hw.2.2.2.1
  have hint := w.isOpen_interior
  have hPε : Continuous (P ε) := hP.comp (f := fun y => (ε, y)) (by fun_prop)
  -- the sections have no zeros on the copy without discs
  have hP𝒞 : ∀ C ∈ range fun i => (T i).orbit, ∀ C' ∈ range fun i => (T i).orbit, ∀ y ∈ C',
      P ε y ∉ C := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨q, hq, rfl⟩ h
    have h1 : ‖q.2‖ + |ε| < (T j).radius := by
      rw [show q.2 = 0 from hq, norm_zero, zero_add, abs_of_pos hε]
      linarith [hεT j]
    rw [hPT j q.1 q.2 ε h1] at h
    refine VortexLine.notMem_orbits hd (p := (q.1, q.2 + ε)) ?_ ?_ (mem_iUnion.2 ⟨i, h⟩)
    · simp [show q.2 = 0 from hq, hε.ne']
    · refine (norm_add_le _ _).trans_lt ?_
      rwa [norm_real, Real.norm_eq_abs]
  have h1 := ha.eventually_ne_zero_of_isPushed hα.isContactForm hu hend' hw hwe' hPε hP𝒞 hg hS
    fun z hz hzw => hA0 z hzw (hSA z hz)
  -- the orders at the common points
  have h2 : ∀ᶠ j in l, ∀ z ∈ A, ∃ φ : ℍ[ℝ], ‖φ‖ = 1 ∧
      imQ (v (w.map z).2) * φ = φ * imQ (n (w.map z).2) ∧
        HasOrder (fun ζ => spinorInner (n (w.map z).2) (a j (g (ρ ((chartAt ℂ z).symm ζ)))) φ)
          (chartAt ℂ z z) (mA z) := by
    refine (Finset.eventually_all A).2 fun z hz => ?_
    obtain ⟨φ, hφ1, hφ⟩ := exists_unit_spinor (hv1 (w.map z).2) (hn1 (w.map z).2)
    obtain ⟨k, x, hx, hxz, hm⟩ := hAm z hz
    obtain ⟨h3, h4, h5⟩ := hρA z hz
    have : IsManifold 𝓘(ℂ) ω w.Domain := hw.1
    have h6 := ha.eventually_hasOrder (g := g) (c := z) hn hv1 hn1 hr (fun x hx => ⟨(h3 x hx).1,
      hg.1.contMDiffAt (hint.mem_nhds (h3 x hx).2)⟩) hφ hφ1 (fun x hx => (h4 x hx).1) hx hxz
        (fun x' hx' y hy => ?_) ((hgk k).2.1 (x, z) ⟨hx, hA hz⟩ hxz) (G := fun z => g (ρ z))
          fun x hx0 hx => congrArg g (h5 x hx0 hx)
    · exact h6.mono fun j hj => ⟨φ, hφ1, hφ, hm ▸ hj⟩
    · have h7 := (h3 x' (by linarith)).2
      have h8 : x' = 0 := (h4 x' hx').2 (by_contra fun h => by
        rw [hA0 _ h7 h] at hy
        exact hy)
      rw [h8, chartPoint_zero] at hy
      exact ⟨h8, (hgW z (hA hz)).2 hy ⟨hx, hxz⟩⟩
  obtain ⟨R, hR⟩ := ha.exists_forall_tube_ne_zero hα.isContactForm hu hend hd (half_pos hε)
  filter_upwards [h1, h2, hR] with j h3 h4 h5 x y hx hy
  obtain ⟨σ, C, k, hk, rfl, rfl⟩ := hpm
  have hC (z) (hz : z ∈ w.punctures) : ∃ i, C z = (T i).orbit :=
    let ⟨_, i, _, h⟩ := hwe z hz
    ⟨i, ((hk z hz).unique h).2.1⟩
  let W (z : w.Domain) : ℤ :=
    ∑ i, if C z = (T i).orbit then (if σ z = 1 then y i else x i) else 0
  have hbP (z) (hz : z ∈ w.punctures) : ∀ᶠ y in 𝓝[≠] z, b (w.map y) ≠ 0 :=
    let ⟨_, i, _, h⟩ := hwe z hz
    eventually_ne_zero_of_isEnd e hα.isContactForm (hbT i) h
  have h6 := relativeChernNumber_eq hα hJ hn hn1 hb hbv hbP hbw hc hA
    (a := fun z => a j (g (ρ z))) (x := fun z => (g (ρ z)).2) (fun z hz => ⟨?_, ?_, (hρ z hz).2.2⟩)
    (fun z => ha.imQ_mul j _) hρ' h4 (m' := fun z => σ z * (k z * W z)) fun z hz => ?_
  · have h7 : ∑ i,
        (((∑ z ∈ w.punctures with σ z = -1, Finsupp.single (C z) (k z)) (T i).orbit : ℤ) * x i -
          ((∑ z ∈ w.punctures with σ z = 1, Finsupp.single (C z) (k z)) (T i).orbit : ℤ) * y i) =
            -∑ z ∈ w.punctures, (σ z : ℤ) * ((k z : ℤ) * W z) := by
      simp only [sum_filter_single_apply, Finset.sum_mul, ← Finset.sum_sub_distrib, W,
        Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Int.units_eq_one_or (σ z) with h | h <;> by_cases h' : C z = (T i).orbit <;>
        simp [h, h']
    rw [h7, ← hsum]
    linarith
  · exact (ha.continuous j).continuousAt.comp ((hg.1.continuousOn.continuousAt
      (hint.mem_nhds (hS (hρ z hz).2.1))).comp (hρ z hz).1)
  · exact h3 _ (hρ z hz).2.1
  · obtain ⟨i, hi⟩ := hC z hz
    have hW : W z = if σ z = 1 then y i else x i := by
      refine (Finset.sum_eq_single i (fun i' _ h => if_neg fun h' => h ?_) (by simp)).trans
        (if_pos hi)
      exact orbit_injective hd (h'.symm.trans hi)
    have hE := hk z hz
    rw [hi] at hE
    obtain ⟨s, hs₀, hs⟩ : ∃ s, max R 1 ≤ (σ z : ℤ) * s ∧ Ends.HasWinding (fun t =>
        spinorInner (n (T i (t, ((T i).radius / 3 : ℝ)))) (a j (s, T i (t, ((T i).radius / 3 : ℝ))))
          (orbitSpinor 1 * b (s, T i (t, ((T i).radius / 3 : ℝ))))) (T i).period (W z) := by
      rw [hW]
      rcases Int.units_eq_one_or (σ z) with h | h
      · obtain ⟨s₀, h7, h8⟩ := ((hy i).and (eventually_ge_atTop (max R 1))).exists
        exact ⟨s₀, by simpa [h] using h8, by simpa [h] using h7⟩
      · obtain ⟨s₀, h7, h8⟩ := ((hx i).and (eventually_le_atBot (-max R 1))).exists
        exact ⟨s₀, by simpa [h] using le_neg.2 h8, by simpa [h] using h7⟩
    refine hasOrder_puncture hα hJ hn1 hψ hψα (hψT i) (hT i) hws.continuousOn hE hP (hPT i) hε
      (hεT i) hPn (ha.continuous j) hb.continuous (ha.imQ_mul j) hbv (R := max R 1)
      (fun s t z h => h5 i s t z ((le_max_left _ _).trans h))
      (fun s t z h h' => hbT i (t, z) h' s ((le_max_right _ _).trans h)) hs₀ hs
      (s := fun z => contactVector e.toFun α v (w.map z).2 (b (w.map z) * star (a j (g (ρ z))))) ?_
    filter_upwards [nhdsWithin_le_nhds (hρp z hz), hg.eventually_eq hz] with z' h7 h8
    rw [h7, h8.2]

/-- A closed curve in the right half-plane does not turn round zero. -/
theorem hasWinding_zero {f : ℝ → ℂ} {T : ℝ} (hf : Continuous f) (hT : f T = f 0)
    (h : ∀ t, 0 < (f t).re) : Ends.HasWinding f T 0 := by
  refine ⟨fun t ht => (h t).ne' (by rw [ht, zero_re]), fun t => arg (f t) / (2 * Real.pi),
    (continuous_iff_continuousAt.2 fun t => (continuousAt_arg (.inl (h t))).comp
      hf.continuousAt).div_const _, fun t => ?_, by simp [hT]⟩
  have h1 : 2 * Real.pi * (arg (f t) / (2 * Real.pi) : ℝ) * I = arg (f t) * I := by
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [h1, norm_mul_exp_arg_mul_I]

/-- **The number of zeros of a section on a surface** if the sections `a` do not turn at the
ends. -/
theorem crossingCount_eq [CompactSpace Y] [T2Space Y]
    (hα : IsReebFrame o e.isFrame α v) (hJ : IsCompatibleStructure α J) (hn : Continuous n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) Y))
    (hψα : ∀ y, α y (fun _ => ψ y) = 0) [Fintype ι]
    (hψT : ∀ i, ∀ y ∈ (T i).orbit, ψ y = e.toFun 1 y)
    (hT : ∀ i, ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0])
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    [Fintype K] (hu : ∀ k, IsFramedSurface α ψ (u k))
    (hu' : {q | ¬ (fibre u q).Subsingleton}.Finite)
    (hend : ∀ k, ∀ z ∈ (u k).punctures, ∃ σ i m, (u k).IsEnd α z σ (T i).orbit m)
    (hwe : ∀ z ∈ w.punctures, ∃ σ i m, w.IsEnd α z σ (T i).orbit m)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2)))
    (hbT : ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → ∀ s : ℝ, 1 ≤ |s| → b (s, T i p) ≠ 0)
    (hbw : ∀ z ∈ w.interior, b (w.map z) = 0 → crossingSign n b w z ≠ 0) {c : ℤ}
    (hc : HasRelativeChernNumber α ψ w c) {q : K → ℤ}
    (hq : ∀ k, HasRelativeIntersection α ψ (u k) w (q k)) {d : K → ℕ} [l.NeBot]
    (ha : Follows α v n d u l a)
    (hab : ∀ᶠ j in l, ∀ i, ∀ᶠ s in cocompact ℝ, ∀ (t : ℝ) (y : Y),
      y = T i (t, ((T i).radius / 3 : ℝ)) →
        ‖a j (s, y) - orbitSpinor 1 * b (s, y)‖ < ‖b (s, y)‖) :
    crossingCount n b w = c + ∑ k, d k * q k := by
  choose! σ C m hm using hc.1.2.2.2.2
  obtain ⟨j, h1, h2⟩ := ((ha.eventually_crossingCount_eq hα hJ hn hn1 hψ hψα hψT hT hd hu hu' hend
    hwe hb hbv hbT hbw hc hq ⟨σ, C, m, fun z hz => (hm z hz).1, rfl, rfl⟩).and hab).exists
  have h3 (i) : ∀ᶠ s in cocompact ℝ, Ends.HasWinding (fun t =>
      spinorInner (n (T i (t, ((T i).radius / 3 : ℝ)))) (a j (s, T i (t, ((T i).radius / 3 : ℝ))))
        (orbitSpinor 1 * b (s, T i (t, ((T i).radius / 3 : ℝ))))) (T i).period 0 := by
    have h4 : ‖(((T i).radius / 3 : ℝ) : ℂ)‖ < (T i).radius := by
      have := (T i).radius_pos
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    let γ (t : ℝ) : Y := T i (t, ((T i).radius / 3 : ℝ))
    have hγ : Continuous γ :=
      (T i).contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun _ => h4
    have hγT : γ (T i).period = γ 0 := ((T i).eq_iff _ _ h4 h4).2 ⟨rfl, -1, by simp⟩
    filter_upwards [h2 i] with s hs
    let f (y : Y) : ℂ := spinorInner (n y) (a j (s, y)) (orbitSpinor 1 * b (s, y))
    have hf : Continuous f := by
      have h5 : Continuous fun y => a j (s, y) := (ha.continuous j).comp (by fun_prop)
      have h6 : Continuous fun y => orbitSpinor 1 * b (s, y) :=
        continuous_const.mul (hb.continuous.comp (by fun_prop))
      have h7 := (h6.inner h5 (𝕜 := ℝ)).prodMk
        ((h6.mul (continuous_imQ.comp hn)).inner h5 (𝕜 := ℝ)).neg
      refine (equivRealProdCLM.symm.continuous.comp h7).congr fun y => ?_
      simp only [f, spinorInner_eq_spinorQuotient]
      rfl
    refine hasWinding_zero (hf.comp hγ) (congrArg f hγT) fun t => ?_
    have h5 : ‖a j (s, γ t) - orbitSpinor 1 * b (s, γ t)‖ < ‖b (s, γ t)‖ := hs t _ rfl
    have h6 : ‖orbitSpinor 1 * b (s, γ t)‖ = ‖b (s, γ t)‖ := by
      rw [norm_mul, VortexSurface.norm_orbitSpinor, norm_one, one_mul]
    have h7 : (f (γ t)).re = ⟪orbitSpinor 1 * b (s, γ t), a j (s, γ t)⟫ := by
      simp only [f, spinorInner_eq_spinorQuotient]
      rfl
    have h8 := neg_le_of_abs_le (abs_real_inner_le_norm (orbitSpinor 1 * b (s, γ t))
      (a j (s, γ t) - orbitSpinor 1 * b (s, γ t)))
    rw [inner_sub_right, real_inner_self_eq_norm_sq, h6] at h8
    have h9 : 0 < ‖b (s, γ t)‖ := (norm_nonneg _).trans_lt h5
    refine lt_of_lt_of_eq ?_ h7.symm
    nlinarith
  simp only [cocompact_eq_atBot_atTop, eventually_sup] at h3
  simpa using h1 0 0 (fun i => (h3 i).1) fun i => (h3 i).2

end SeibergWitten.SpinorFlow
