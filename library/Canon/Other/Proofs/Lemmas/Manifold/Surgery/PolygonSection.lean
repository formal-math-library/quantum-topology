import Canon.Other.Proofs.Lemmas.Manifold.Simplex.Derivative
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Polygonal sections of tubes in a triangulated three-manifold

Almost every parallel of the core of a smooth periodic tube avoids the edges of a triangulation and
crosses its triangles finitely often, so it runs piecewise in closed simplices. Such a parallel is
followed, in the coordinates of the simplices, by a fine polygon, which is again a section of the
tube.

## Main results

* `Canon.exists_parallel_in_simplices`
* `Canon.exists_polygon_section`
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology NNReal

namespace Canon

section Simplex

variable {V : Type*} [Fintype V]

private theorem convex_closedSimplex' (s : Finset V) : Convex ℝ (closedSimplex s) :=
  fun p hp q hq a b ha hb hab =>
    ⟨convex_stdSimplex ℝ _ hp.1 hq.1 ha hb hab, fun w hw => by simp [hp.2 w hw, hq.2 w hw]⟩

/-- A simplex on at most three vertices is parametrised by an open set of the plane; if it has at
most two, the parametrisation is constant in some direction. -/
private theorem exists_planeParam [DecidableEq V] {s : Finset V} (hne : s.Nonempty)
    (hs : s.card ≤ 3) :
    ∃ (A : ℂ → V → ℝ) (D : Set ℂ) (r : (V → ℝ) → ℂ), ContDiff ℝ 1 A ∧ IsOpen D ∧
      MapsTo A D (closedSimplex s) ∧ Continuous r ∧
      (∀ x ∈ openSimplex s, r x ∈ D ∧ A (r x) = x) ∧
      (s.card ≤ 2 → ∃ v : ℂ, v ≠ 0 ∧ ∀ a (c : ℝ), A (a + c • v) = A a) := by
  let D : Set ℂ := {a | 0 < a.re ∧ 0 < a.im ∧ a.re + a.im < 1}
  have hDo : IsOpen D := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  let A : V → V → V → ℂ → V → ℝ := fun p q w a =>
    (1 - a.re - a.im) • Pi.single p (1 : ℝ) + a.re • Pi.single q (1 : ℝ) +
      a.im • Pi.single w (1 : ℝ)
  have hA : ∀ p q w, ContDiff ℝ 1 (A p q w) := fun p q w => by
    have h1 : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
    have h2 : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
    exact ((((contDiff_const.sub h1).sub h2).smul contDiff_const).add
      (h1.smul contDiff_const)).add (h2.smul contDiff_const)
  have hmap : ∀ {p q w}, p ∈ s → q ∈ s → w ∈ s → MapsTo (A p q w) D (closedSimplex s) := by
    intro p q w hp hq hw a ⟨h1, h2, h3⟩
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · simp only [A, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> linarith
    · simp [A, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single']
      ring
    · have : v ≠ p ∧ v ≠ q ∧ v ≠ w := ⟨fun h => hv (h ▸ hp), fun h => hv (h ▸ hq),
        fun h => hv (h ▸ hw)⟩
      simp [A, this]
  have hsum : ∀ x ∈ openSimplex s, ∑ v ∈ s, x v = 1 := fun x hx =>
    (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hx.1.2 v hv).trans hx.1.1.2
  obtain h1 | h2 | h3 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by
    have := Finset.card_pos.2 hne
    omega
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
    refine ⟨A p p p, D, fun _ => ⟨1 / 3, 1 / 3⟩, hA p p p, hDo,
      hmap (by simp) (by simp) (by simp), continuous_const, fun x hx => ⟨?_, ?_⟩,
      fun _ => ⟨1, one_ne_zero, fun a c => ?_⟩⟩
    · norm_num [D]
    · funext v
      have := hsum x hx
      rcases eq_or_ne v p with rfl | hv
      · simp_all [A]
      · simp [A, hv, hx.1.2 v (by simpa using hv)]
    · funext v
      rcases eq_or_ne v p with rfl | hv
      · simp [A]
        ring
      · simp [A, hv]
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
    refine ⟨A p q q, D, fun x => (x q / 2 : ℝ) + (x q / 2 : ℝ) * Complex.I, hA p q q, hDo,
      hmap (by simp) (by simp) (by simp), by fun_prop, fun x hx => ?_,
      fun _ => ⟨⟨1, -1⟩, fun h => by simpa using congrArg Complex.re h, fun a c => ?_⟩⟩
    · have := hsum x hx
      rw [Finset.sum_pair hpq] at this
      have hp := hx.2 p (by simp)
      have hq := hx.2 q (by simp)
      refine ⟨by simp [D]; constructor <;> linarith, funext fun v => ?_⟩
      rcases eq_or_ne v p with rfl | hvp
      · simp [A, hpq]; linarith
      rcases eq_or_ne v q with rfl | hvq
      · simp [A, hvp]
      · simp [A, hvp, hvq, hx.1.2 v (by simp [hvp, hvq])]
    · funext v
      simp [A, Pi.single_apply]
      split_ifs <;> ring
  · obtain ⟨p, q, w, hpq, hpw, hqw, rfl⟩ := Finset.card_eq_three.1 h3
    refine ⟨A p q w, D, fun x => (x q : ℝ) + (x w : ℝ) * Complex.I, hA p q w, hDo,
      hmap (by simp) (by simp) (by simp), by fun_prop, fun x hx => ?_, fun h => by omega⟩
    have := hsum x hx
    rw [Finset.sum_insert (by simp [hpq, hpw]), Finset.sum_pair hqw] at this
    have hp := hx.2 p (by simp)
    have hq := hx.2 q (by simp)
    have hw := hx.2 w (by simp)
    refine ⟨by simp [D]; exact ⟨hq, hw, by linarith⟩, funext fun v => ?_⟩
    rcases eq_or_ne v p with rfl | hvp
    · simp [A, hpq, hpw]; linarith
    rcases eq_or_ne v q with rfl | hvq
    · simp [A, hvp, hqw]
    rcases eq_or_ne v w with rfl | hvw
    · simp [A, hvp, hvq]
    · simp [A, hvp, hvq, hvw, hx.1.2 v (by simp [hvp, hvq, hvw])]

end Simplex

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (T : SmoothTriangulation 3 M) {σ : ℝ × ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- For almost every parallel of a tube, the meetings with a surface parametrised in the plane are
locally unique in the plane. -/
private theorem exists_null_regular {h : ℂ → M} {D : Set ℂ} (hD : IsOpen D)
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 h D)
    (hσd : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ p) :
    ∃ N : Set ℂ, volume N = 0 ∧ ∀ z ∉ N, ∀ (t : ℝ), ∀ a ∈ D, h a = σ (t, z) →
      ∀ᶠ p : ℂ × ℝ in 𝓝 (a, t), h p.1 = σ (p.2, z) → p.1 = a := by
  choose Φ hΦ hΦσ using hσd
  obtain ⟨Q, hQc, hQ⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun q => (Φ q).source) fun q => (Φ q).open_source
  let E : ℝ × ℂ → Set ℂ := fun q => D ∩ h ⁻¹' (Φ q).target
  let g : ℝ × ℂ → ℂ → ℂ := fun q a => ((Φ q).symm (h a)).2
  have hE : ∀ q, IsOpen (E q) := fun q =>
    hh.continuousOn.isOpen_inter_preimage hD (Φ q).open_target
  have hg : ∀ q, ContDiffOn ℝ 1 (g q) (E q) := fun q => by
    have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) 1 (fun a => (Φ q).symm (h a)) (E q) :=
      ((Φ q).symm.contMDiffOn.of_le (by simp)).comp (hh.mono inter_subset_left) fun a ha => ha.2
    exact contDiff_snd.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hc)
  refine ⟨⋃ q ∈ Q, g q '' {a ∈ E q | (fderiv ℝ (g q) a).det = 0}, ?_, ?_⟩
  · refine (measure_biUnion_null_iff hQc).2 fun q _ => ?_
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ (g q))
      (fun a ha => ?_) fun a ha => ha.2
    exact (((hg q).differentiableOn one_ne_zero).differentiableAt
      ((hE q).mem_nhds ha.1)).hasFDerivAt.hasFDerivWithinAt
  intro z hz t a ha hat
  obtain ⟨q, hq, htz⟩ : ∃ q ∈ Q, (t, z) ∈ (Φ q).source := by
    have : (t, z) ∈ ⋃ q ∈ Q, (Φ q).source := hQ ▸ mem_iUnion.2 ⟨_, hΦ (t, z)⟩
    simpa using this
  have hgz : ∀ {a : ℂ} {t : ℝ}, (t, z) ∈ (Φ q).source → h a = σ (t, z) → g q a = z :=
    fun {a t} ht he => by
      show ((Φ q).toPartialEquiv.symm (h a)).2 = z
      rw [he, hΦσ q ht]
      exact congrArg Prod.snd ((Φ q).toPartialEquiv.left_inv ht)
  have haE : a ∈ E q := ⟨ha, by
    show h a ∈ (Φ q).target
    rw [hat, hΦσ q htz]
    exact (Φ q).toPartialEquiv.map_source htz⟩
  have hdet : (fderiv ℝ (g q) a).det ≠ 0 := fun h0 =>
    hz (mem_biUnion hq ⟨a, ⟨haE, h0⟩, hgz htz hat⟩)
  have hst : HasStrictFDerivAt (g q)
      ((fderiv ℝ (g q) a).toContinuousLinearEquivOfDetNeZero hdet : ℂ →L[ℝ] ℂ) a :=
    ((hg q).contDiffAt ((hE q).mem_nhds haE)).hasStrictFDerivAt one_ne_zero
  filter_upwards [(continuous_fst.tendsto (a, t)).eventually hst.eventually_left_inverse,
    ((continuous_snd.prodMk continuous_const).tendsto (a, t)).eventually
      ((Φ q).open_source.mem_nhds htz)] with p hp hps he
  rw [hgz hps he, ← hgz htz hat] at hp
  exact hp.symm.trans hst.eventually_left_inverse.self_of_nhds

variable (hσd : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ p)
include hσd

omit [IsManifold (𝓡 3) ∞ M] in
private theorem continuous_tube : Continuous σ :=
  continuous_iff_continuousAt.2 fun p => (hσd p).contMDiffAt.continuousAt

omit hσd in
/-- A face of a smooth triangulation of a three-manifold has at most four vertices. -/
private theorem card_le_four [Nonempty M] {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) :
    s.card ≤ 4 := by
  obtain ⟨v₀, hv₀⟩ : s.Nonempty := (T.complex.isRelLowerSet_faces hs).1
  let x : Fin T.numVertices → ℝ := Pi.single v₀ 1
  have hx : x ∈ closedSimplex s :=
    ⟨single_mem_stdSimplex ℝ v₀, fun w hw => Pi.single_eq_of_ne (fun h => hw (by rwa [h])) _⟩
  let D₀ : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex s) x
  let ι : (↥(s.erase v₀) → ℝ) →ₗ[ℝ] Fin T.numVertices → ℝ :=
    Fintype.linearCombination ℝ fun v : ↥(s.erase v₀) =>
      Pi.single (v : Fin T.numVertices) (1 : ℝ) - Pi.single v₀ 1
  have hι : ∀ c v, ι c v = ∑ u : ↥(s.erase v₀),
      c u * ((if v = (u : Fin T.numVertices) then 1 else 0) - if v = v₀ then 1 else 0) :=
    fun c v => by simp [ι, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply]
  have hinj : Function.Injective (D₀.toLinearMap.comp ι) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun u => ?_
    have hzero : ι c = 0 := T.injective_mfderivWithin s hs x hx (ι c) (by
        simp_rw [hι]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum])
      (fun v hv => by
        rw [hι]
        refine Finset.sum_eq_zero fun u _ => ?_
        have h1 : v ≠ (u : Fin T.numVertices) :=
          fun h => hv (h ▸ Finset.mem_of_mem_erase u.2)
        have h2 : v ≠ v₀ := fun h => hv (by rwa [h])
        simp [h1, h2]) hc
    have := congrFun hzero u
    rw [hι, Finset.sum_eq_single u (fun w _ hw => by
      simp [Subtype.coe_injective.ne hw.symm, Finset.ne_of_mem_erase u.2]) (by simp)] at this
    simpa [Finset.ne_of_mem_erase u.2] using this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, finrank_euclideanSpace_fin, Fintype.card_coe,
    Finset.card_erase_of_mem hv₀] at this
  omega

/-- A nearby parallel of the core meets the triangulation so that a partition of the period takes
each piece into one closed simplex. -/
theorem exists_parallel_in_simplices {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, ‖z‖ < ε ∧ ∃ (m : ℕ) (u : Fin (m + 1) → ℝ), StrictMono u ∧
      u (Fin.last m) = u 0 + 1 ∧ ∀ k : Fin m, ∃ s ∈ T.complex.faces,
        ∀ t ∈ Icc (u k.castSucc) (u k.succ), σ (t, z) ∈ T.simplex s := by
  classical
  have : Nonempty M := ⟨σ 0⟩
  let low := {s : Finset (Fin T.numVertices) | s ∈ T.complex.faces ∧ s.card ≤ 3}
  have hlow : low.Finite := Set.toFinite _
  have hne : ∀ s ∈ T.complex.faces, s.Nonempty := fun s hs => (T.complex.isRelLowerSet_faces hs).1
  choose A D r hA hD hAD hr hrA hdeg using
    fun s : low => exists_planeParam (hne _ s.2.1) s.2.2
  have hh : ∀ s : low, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (fun a => T.extend (A s a)) (D s) :=
    fun s => (T.contMDiffOn _ s.2.1).comp
      (contMDiff_iff_contDiff.2 (hA s)).contMDiffOn (hAD s)
  choose N hN hreg using fun s : low => exists_null_regular (hD s) (hh s) hσd
  have : Finite low := hlow.to_subtype
  obtain ⟨z, hz, hzN⟩ : ∃ z ∈ ball (0 : ℂ) ε, z ∉ ⋃ s, N s := by
    by_contra! hsub
    exact (measure_ball_pos volume (0 : ℂ) hε).ne'
      (measure_mono_null hsub (measure_iUnion_null hN))
  refine ⟨z, mem_ball_zero_iff.1 hz, ?_⟩
  let x : ℝ → Fin T.numVertices → ℝ := fun t => (T.homeo.symm (σ (t, z))).1
  have hxc : Continuous x := continuous_subtype_val.comp (T.homeo.symm.continuous.comp
    ((continuous_tube hσd).comp (continuous_id.prodMk continuous_const)))
  have hTx : ∀ t, T.extend (x t) = σ (t, z) := fun t =>
    (T.extend_apply _).trans (T.homeo.apply_symm_apply _)
  have hsupp : ∀ t, ∃ s ∈ T.complex.faces, x t ∈ openSimplex s := fun t => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (T.homeo.symm (σ (t, z))).2
    obtain ⟨s', hsub, hne', hx'⟩ := exists_subset_mem_openSimplex hxs
    exact ⟨s', (T.complex.isRelLowerSet_faces hs).2 hsub hne', hx'⟩
  choose S hS hxS using hsupp
  have hcard : ∀ t, (S t).card = 3 ∨ (S t).card = 4 := fun t => by
    have h4 := card_le_four T (hS t)
    by_contra! hc
    have h2 : (S t).card ≤ 2 := by omega
    let s : low := ⟨S t, hS t, by omega⟩
    obtain ⟨v, hv, hAv⟩ := hdeg s h2
    obtain ⟨ha, hAa⟩ := hrA s _ (hxS t)
    have he : T.extend (A s (r s (x t))) = σ (t, z) := by rw [hAa, hTx]
    have hev := hreg s z (fun h => hzN (mem_iUnion_of_mem _ h)) t _ ha he
    have hlim : Tendsto (fun c : ℝ => (r s (x t) + c • v, t)) (𝓝[≠] 0) (𝓝 (r s (x t), t)) :=
      ((Continuous.tendsto (by fun_prop) 0).mono_left inf_le_left).trans (by simp)
    obtain ⟨c, hc', hc0⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
    exact hc0 (by simpa [hv] using hc' (by rw [hAv]; exact he))
  have hiso : ∀ t, (S t).card = 3 → ∀ᶠ t' in 𝓝 t, (S t').card = 3 → t' = t := fun t h3 => by
    let s : low := ⟨S t, hS t, h3.le⟩
    obtain ⟨ha, hAa⟩ := hrA s _ (hxS t)
    have he : T.extend (A s (r s (x t))) = σ (t, z) := by rw [hAa, hTx]
    have hev := hreg s z (fun h => hzN (mem_iUnion_of_mem _ h)) t _ ha he
    have hsame : ∀ᶠ t' in 𝓝 t, ∀ v ∈ S t, 0 < x t' v :=
      (S t).eventually_all.2 fun v hv =>
        ((continuous_apply v).comp hxc).tendsto t |>.eventually (lt_mem_nhds ((hxS t).2 v hv))
    obtain ⟨Φ, hΦ, hΦσ⟩ := hσd (t, z)
    have hlim : Tendsto (fun t' => (r s (x t'), t')) (𝓝 t) (𝓝 (r s (x t), t)) :=
      (((hr s).comp hxc).prodMk continuous_id).tendsto t
    filter_upwards [hsame, hlim.eventually hev,
      (Continuous.tendsto (f := fun t' : ℝ => (t', z)) (by fun_prop) t).eventually
        (Φ.open_source.mem_nhds hΦ)] with t' hpos hu hsrc h3'
    have hSS : S t ⊆ S t' := fun v hv =>
      by_contra fun h => (hpos v hv).ne' ((hxS t').1.2 v h)
    have hx' : x t' ∈ openSimplex (s : Finset _) := by
      rw [show (s : Finset _) = S t from rfl, Finset.eq_of_subset_of_card_le hSS (by omega)]
      exact hxS t'
    have hat : r s (x t') = r s (x t) := hu (by rw [(hrA s _ hx').2, hTx])
    have heq : σ (t', z) = σ (t, z) := by
      rw [← hTx, ← hTx, ← (hrA s _ hx').2, hat, hAa]
    rw [hΦσ hsrc, hΦσ hΦ] at heq
    exact congrArg Prod.fst (Φ.toPartialEquiv.injOn hsrc hΦ heq)
  have hopen : ∀ t, (S t).card = 4 → ∀ᶠ t' in 𝓝 t, S t' = S t := fun t h4 => by
    have hsame : ∀ᶠ t' in 𝓝 t, ∀ v ∈ S t, 0 < x t' v :=
      (S t).eventually_all.2 fun v hv =>
        ((continuous_apply v).comp hxc).tendsto t |>.eventually (lt_mem_nhds ((hxS t).2 v hv))
    filter_upwards [hsame] with t' hpos
    have hSS : S t ⊆ S t' := fun v hv =>
      by_contra fun h => (hpos v hv).ne' ((hxS t').1.2 v h)
    exact (Finset.eq_of_subset_of_card_le hSS (by have := hcard t'; omega)).symm
  let H := {t ∈ Icc (0 : ℝ) 1 | (S t).card = 3}
  have hHc : IsClosed H := by
    refine isClosed_Icc.inter (show IsClosed {t | (S t).card = 3} from
      isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_))
    filter_upwards [hopen t ((hcard t).resolve_left ht)] with t' ht'
    show ¬(S t').card = 3
    rw [ht']
    exact ht
  have hHf : H.Finite := by
    have hHk : IsCompact H := isCompact_Icc.of_isClosed_subset hHc (sep_subset _ _)
    obtain ⟨F, hFH, hF⟩ := hHk.elim_nhds_subcover (fun t => {t' | (S t').card = 3 → t' = t})
      fun t ht => hiso t ht.2
    refine F.finite_toSet.subset fun t ht => ?_
    obtain ⟨t₀, ht₀, htt⟩ := mem_iUnion₂.1 (hF ht)
    exact (htt ht.2).symm ▸ ht₀
  let P : Finset ℝ := insert 0 (insert 1 hHf.toFinset)
  obtain ⟨m, hm⟩ : ∃ m, P.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨0, Finset.mem_insert_self _ _⟩)
  let u := P.orderEmbOfFin hm
  have hP : ∀ t ∈ P, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    simp only [P, Finset.mem_insert, Set.Finite.mem_toFinset] at ht
    rcases ht with rfl | rfl | ht
    exacts [by simp, by simp, ht.1]
  have hmem : ∀ i, u i ∈ Icc (0 : ℝ) 1 := fun i => hP _ (P.orderEmbOfFin_mem hm i)
  have hsurj : ∀ t ∈ P, ∃ i, u i = t := fun t ht => by
    rwa [← Finset.mem_coe, ← P.range_orderEmbOfFin hm] at ht
  have hu0 : u 0 = 0 := by
    obtain ⟨i, hi⟩ := hsurj 0 (Finset.mem_insert_self _ _)
    exact le_antisymm (hi ▸ u.monotone (Fin.zero_le i)) (hmem 0).1
  have hu1 : u (Fin.last m) = 1 := by
    obtain ⟨i, hi⟩ := hsurj 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact le_antisymm (hmem _).2 (hi ▸ u.monotone (Fin.le_last i))
  refine ⟨m, u, u.strictMono, by simp [hu0, hu1], fun k => ?_⟩
  set a := u k.castSucc
  set b := u k.succ
  have hab : a < b := u.strictMono Fin.castSucc_lt_succ
  have hgap : ∀ t ∈ Ioo a b, (S t).card = 4 := fun t ht => by
    refine (hcard t).resolve_left fun h3 => ?_
    have htI : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(hmem _).1.trans ht.1.le, ht.2.le.trans (hmem _).2⟩
    obtain ⟨i, hi⟩ := hsurj t
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hHf.mem_toFinset.2 ⟨htI, h3⟩)))
    have h1 := u.lt_iff_lt.1 (hi ▸ ht.1 : a < u i)
    have h2 := u.lt_iff_lt.1 (hi ▸ ht.2 : u i < b)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hlc : IsLocallyConstant fun t : Ioo a b => S t :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      (continuous_subtype_val.tendsto t).eventually (hopen t (hgap t t.2))
  obtain ⟨c, hc⟩ := nonempty_Ioo.2 hab
  refine ⟨S c, hS c, fun t ht => ⟨T.homeo.symm (σ (t, z)), ?_, T.homeo.apply_symm_apply _⟩⟩
  rw [← closure_Ioo hab.ne] at ht
  refine closure_minimal (fun t' ht' => ?_) ((isClosed_closedSimplex _).preimage hxc) ht
  exact (hlc.apply_eq_of_preconnectedSpace ⟨c, hc⟩ ⟨t', ht'⟩).symm ▸ (hxS t').1

omit hσd [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A function Lipschitz on two adjacent intervals is Lipschitz on their union. -/
private theorem lipschitzOnWith_Icc_trans {f : ℝ → ℂ} {K : ℝ≥0} {a b c : ℝ}
    (h₁ : LipschitzOnWith K f (Icc a b)) (h₂ : LipschitzOnWith K f (Icc b c)) :
    LipschitzOnWith K f (Icc a c) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y hy x hx (not_le.1 hxy).le
  rcases le_total y b with hyb | hby
  · exact h₁.dist_le_mul x ⟨hx.1, hxy.trans hyb⟩ y ⟨hy.1, hyb⟩
  rcases le_total b x with hbx | hxb
  · exact h₂.dist_le_mul x ⟨hbx, hx.2⟩ y ⟨hby, hy.2⟩
  refine (dist_triangle _ (f b) _).trans ((add_le_add
    (h₁.dist_le_mul x ⟨hx.1, hxb⟩ b ⟨hx.1.trans hxb, le_rfl⟩)
    (h₂.dist_le_mul b ⟨le_rfl, hby.trans hy.2⟩ y ⟨hby, hy.2⟩)).trans_eq ?_)
  simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxb), abs_of_nonpos (sub_nonpos.2 hby),
    abs_of_nonpos (sub_nonpos.2 hxy)]
  ring

/-- The parallel at height `z` over the interval is followed by a section which is a polygon in
the coordinates of the simplices and agrees with it at both ends. -/
private def IsFollowed [Nonempty M] (σ : ℝ × ℂ → M) (z : ℂ) (a b : ℝ) : Prop :=
  ∃ (f : ℝ → ℂ) (S : Finset (Finset (Fin T.numVertices → ℝ))),
    LipschitzOnWith 1 f (Icc a b) ∧ f a = z ∧ f b = z ∧ (∀ t ∈ Icc a b, ‖f t‖ < 1) ∧
      (∀ e ∈ S, e.card ≤ 2 ∧ ∃ s ∈ T.complex.faces, (e : Set _) ⊆ closedSimplex s) ∧
      (fun t => σ (t, f t)) '' Icc a b = T.extend '' ⋃ e ∈ S, convexHull ℝ (e : Set _)

omit hσd in
private theorem IsFollowed.trans [Nonempty M] {z : ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : IsFollowed T σ z a b) (h₂ : IsFollowed T σ z b c) : IsFollowed T σ z a c := by
  classical
  obtain ⟨f, S, hf, hfa, hfb, hfn, hS, hfi⟩ := h₁
  obtain ⟨g, S', hg, hga, hgb, hgn, hS', hgi⟩ := h₂
  let k := fun t => if t ≤ b then f t else g t
  have h1 : EqOn k f (Icc a b) := fun t ht => if_pos ht.2
  have h2 : EqOn k g (Icc b c) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · exact (if_pos le_rfl).trans (hfb.trans hga.symm)
    · exact if_neg h.not_ge
  refine ⟨k, S ∪ S', ?_, (h1 ⟨le_rfl, hab⟩).trans hfa, (h2 ⟨hbc, le_rfl⟩).trans hgb, ?_, ?_, ?_⟩
  · exact lipschitzOnWith_Icc_trans
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [h1 hx, h1 hy]; exact hf.dist_le_mul x hx y hy)
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [h2 hx, h2 hy]; exact hg.dist_le_mul x hx y hy)
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    rintro t (ht | ht)
    exacts [h1 ht ▸ hfn t ht, h2 ht ▸ hgn t ht]
  · intro e he
    exact (Finset.mem_union.1 he).elim (hS e) (hS' e)
  · rw [← Icc_union_Icc_eq_Icc hab hbc, image_union, Finset.set_biUnion_union, image_union,
      ← hfi, ← hgi]
    congr 1
    exacts [image_congr fun t ht => by rw [h1 ht], image_congr fun t ht => by rw [h2 ht]]

/-- Short chords of a parallel in a closed simplex are sections of the tube. -/
private theorem exists_chord_radius [Nonempty M] {z : ℂ} (hz : ‖z‖ < 1 / 2)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) {t₀ : ℝ}
    (ht₀ : σ (t₀, z) ∈ T.simplex s) :
    ∃ δ > 0, ∀ a b, a < b → a ∈ ball t₀ δ → b ∈ ball t₀ δ →
      σ (a, z) ∈ T.simplex s → σ (b, z) ∈ T.simplex s → IsFollowed T σ z a b := by
  classical
  let x : ℝ → Fin T.numVertices → ℝ := fun t => (T.homeo.symm (σ (t, z))).1
  have hxc : Continuous x := continuous_subtype_val.comp (T.homeo.symm.continuous.comp
    ((continuous_tube hσd).comp (continuous_id.prodMk continuous_const)))
  have hTx : ∀ t, T.extend (x t) = σ (t, z) := fun t =>
    (T.extend_apply _).trans (T.homeo.apply_symm_apply _)
  have hxs : ∀ t, σ (t, z) ∈ T.simplex s → x t ∈ closedSimplex s := fun t ht => by
    obtain ⟨p, hp, hpe⟩ := ht
    simpa [x, ← hpe] using hp
  let y := x t₀
  have hy : y ∈ closedSimplex s := hxs _ ht₀
  obtain ⟨Φ, hΦ, hΦσ⟩ := hσd (t₀, z)
  let G : (Fin T.numVertices → ℝ) → ℝ × ℂ := fun p => Φ.symm (T.extend p)
  let C := closedSimplex s ∩ T.extend ⁻¹' Φ.target
  have hyC : y ∈ C := ⟨hy, by
    show T.extend y ∈ Φ.target
    rw [hTx, hΦσ hΦ]
    exact Φ.toPartialEquiv.map_source hΦ⟩
  have hG : ContDiffOn ℝ 1 G C := contMDiffOn_iff_contDiffOn.1
    ((Φ.symm.contMDiffOn.of_le (by simp)).comp ((T.contMDiffOn s hs).mono inter_subset_left)
      fun p hp => hp.2)
  have hGC : ∀ p ∈ C, σ (G p) = T.extend p := fun p hp =>
    (hΦσ (Φ.toPartialEquiv.map_target hp.2)).trans (Φ.toPartialEquiv.right_inv hp.2)
  have hGx : ∀ t, (t, z) ∈ Φ.source → G (x t) = (t, z) := fun t ht => by
    show Φ.toPartialEquiv.symm (T.extend (x t)) = (t, z)
    rw [hTx, hΦσ ht]
    exact Φ.toPartialEquiv.left_inv ht
  have hw : T.extend ⁻¹' Φ.target ∈ 𝓝[closedSimplex s] y :=
    (T.contMDiffOn s hs).continuousOn y hy (Φ.open_target.mem_nhds hyC.2)
  have hCn : C ∈ 𝓝[closedSimplex s] y := inter_mem self_mem_nhdsWithin hw
  have hG1 : ContDiffWithinAt ℝ ((0 : ℕ∞ω) + 1) G C y := by simpa using hG y hyC
  obtain ⟨u, hu, -, f', hf', hf'c⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)).1 hG1
  rw [insert_eq_of_mem hyC] at hu
  have hu' : u ∈ 𝓝[closedSimplex s] y := nhdsWithin_le_of_mem hCn hu
  let W : Submodule ℝ (Fin T.numVertices → ℝ) :=
    { carrier := {w | ∑ v, w v = 0 ∧ ∀ v ∉ s, w v = 0}
      add_mem' := fun {a b} ha hb => ⟨by simp [Finset.sum_add_distrib, ha.1, hb.1],
        fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
      zero_mem' := by simp
      smul_mem' := fun c a ha => ⟨by simp [← Finset.mul_sum, ha.1],
        fun v hv => by simp [ha.2 v hv]⟩ }
  have hyu : y ∈ u := mem_of_mem_nhdsWithin hy hu'
  have hd : HasFDerivWithinAt G (f' y) (closedSimplex s) y :=
    (hf' y hyu).mono_of_mem_nhdsWithin hu'
  have hker : LinearMap.ker ((f' y).toLinearMap.comp W.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw0 => Subtype.ext ?_
    refine T.injective_mfderivWithin s hs y hy w w.2.1 w.2.2 ?_
    have hσy : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex s) y
        ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ (G y)).comp (f' y)) := by
      refine (((hσd (G y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt y
        hd.hasMFDerivWithinAt).congr_of_eventuallyEq ?_ (hGC y hyC).symm
      filter_upwards [hCn] with p hp using (hGC p hp).symm
    have h1 := hσy.2
    have h2 := ((T.contMDiffOn s hs y hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt.2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2
    refine (hasFDerivWithinAt_closedSimplex_unique hy h2 h1 w.2.1 w.2.2).trans ?_
    show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ (G y) (f' y w) = 0
    rw [show f' y (w : Fin T.numVertices → ℝ) = 0 from hw0]
    exact map_zero _
  obtain ⟨K, hK0, hK⟩ := ((f' y).toLinearMap.comp W.subtype).exists_antilipschitzWith hker
  have hK' : (0 : ℝ) < K := hK0
  set η : ℝ := 1 / (8 * K)
  have hη : 0 < η := by positivity
  obtain ⟨ρ, hρ, hρu⟩ : ∃ ρ > 0, ball y ρ ∩ closedSimplex s ⊆
      u ∩ C ∩ {p | ‖f' p - f' y‖ < η} ∩ {p | dist (G p).2 z < 1 / 2} := by
    refine mem_nhdsWithin_iff.1 (inter_mem (inter_mem (inter_mem hu' hCn) ?_) ?_)
    · have := (nhdsWithin_le_of_mem hu') (hf'c.continuousWithinAt (ball_mem_nhds (f' y) hη))
      simpa [preimage, dist_eq_norm] using this
    · have h2 : ContinuousWithinAt (fun p => (G p).2) (closedSimplex s) y :=
        continuous_snd.continuousAt.comp_continuousWithinAt hd.continuousWithinAt
      have := h2 (ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))
      simpa [preimage, y, hGx t₀ hΦ] using this
  let B := ball y ρ ∩ closedSimplex s
  have hBc : Convex ℝ B := (convex_ball _ _).inter (convex_closedSimplex' s)
  have hmv : ∀ p ∈ B, ∀ q ∈ B, ‖G q - G p - f' y (q - p)‖ ≤ η * ‖q - p‖ := fun p hp q hq =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun p hp => (hf' p (hρu hp).1.1.1).mono fun q hq => (hρu hq).1.1.1)
      (fun p hp => (hρu hp).1.2.le) hBc hp hq
  obtain ⟨δ, hδ, hδx⟩ := Metric.mem_nhds_iff.1 (inter_mem (hxc.tendsto t₀ (ball_mem_nhds y hρ))
    (((continuous_id.prodMk continuous_const).tendsto t₀) (Φ.open_source.mem_nhds hΦ)))
  refine ⟨δ, hδ, fun a b hab ha hb has hbs => ?_⟩
  have hX : x a ∈ B := ⟨(hδx ha).1, hxs a has⟩
  have hY : x b ∈ B := ⟨(hδx hb).1, hxs b hbs⟩
  set d := x b - x a
  have hdW : d ∈ W := ⟨by simp [d, Finset.sum_sub_distrib, hX.2.1.2, hY.2.1.2],
    fun v hv => by simp [d, hX.2.2 v hv, hY.2.2 v hv]⟩
  have hdK : ‖d‖ ≤ K * ‖f' y d‖ := by simpa using hK.le_mul_dist (⟨d, hdW⟩ : W) 0
  have habd : ‖((b - a, 0) : ℝ × ℂ) - f' y d‖ ≤ η * ‖d‖ := by
    simpa [d, hGx a (hδx ha).2, hGx b (hδx hb).2] using hmv _ hX _ hY
  have hKη : K * η = 1 / 8 := by simp only [η]; field_simp
  have hd2 : η * ‖d‖ ≤ (b - a) / 4 := by
    have h1 : ‖f' y d‖ ≤ (b - a) + η * ‖d‖ := by
      have h0 : ‖((b - a, 0) : ℝ × ℂ)‖ = b - a := by
        simp [Prod.norm_def, abs_of_pos (sub_pos.2 hab), hab.le]
      have := norm_sub_norm_le (f' y d) ((b - a, 0) : ℝ × ℂ)
      rw [norm_sub_rev, h0] at this
      linarith [habd]
    have h2 := mul_le_mul_of_nonneg_left (hdK.trans (mul_le_mul_of_nonneg_left h1 hK'.le)) hη.le
    nlinarith [mul_nonneg hη.le (norm_nonneg d)]
  let p : ℝ → Fin T.numVertices → ℝ := fun c => x a + c • d
  have hseg : p '' Icc 0 1 = segment ℝ (x a) (x b) := (segment_eq_image' ℝ _ _).symm
  have hpB : ∀ c ∈ Icc (0 : ℝ) 1, p c ∈ B := fun c hc =>
    hBc.segment_subset hX hY (hseg ▸ mem_image_of_mem p hc)
  have hp0 : G (p 0) = (a, z) := by simpa [p] using hGx a (hδx ha).2
  have hp1 : G (p 1) = (b, z) := by simpa [p, d] using hGx b (hδx hb).2
  have hmono : StrictMonoOn (fun c => (G (p c)).1) (Icc 0 1) := fun c hc c' hc' hcc => by
    have h := (norm_fst_le _).trans (hmv _ (hpB c hc) _ (hpB c' hc'))
    have hpp : p c' - p c = (c' - c) • d := by simp [p, sub_smul]
    have h' := (norm_fst_le _).trans habd
    rw [hpp, map_smul, norm_smul, Real.norm_eq_abs (c' - c), abs_of_pos (sub_pos.2 hcc)] at h
    simp only [Prod.fst_sub, Prod.smul_fst, Real.norm_eq_abs, smul_eq_mul, abs_le] at h h'
    show (G (p c)).1 < (G (p c')).1
    nlinarith [mul_le_mul_of_nonneg_left h'.2 (sub_pos.2 hcc).le,
      mul_le_mul_of_nonneg_left hd2 (sub_pos.2 hcc).le, mul_pos (sub_pos.2 hcc) (sub_pos.2 hab)]
  have hGp : ContinuousOn (fun c => G (p c)) (Icc 0 1) :=
    (hG.continuousOn.mono fun q hq => (hρu hq).1.1.2).comp
      (by fun_prop : Continuous p).continuousOn hpB
  have himg : (fun c => (G (p c)).1) '' Icc 0 1 = Icc a b := by
    refine ((continuous_fst.comp_continuousOn hGp).image_Icc_of_monotoneOn zero_le_one
      hmono.monotoneOn).trans ?_
    simp [hp0, hp1]
  let θ : Icc (0 : ℝ) 1 ≃ Icc a b :=
    ((hmono.injOn.bijOn_image).equiv _).trans (Equiv.setCongr himg)
  have hθc : Continuous θ :=
    (continuousOn_iff_continuous_domRestrict.1 (continuous_fst.comp_continuousOn hGp)).subtype_mk _
  let e := hθc.homeoOfEquivCompactToT2
  let g : Icc a b → ℂ := fun t => (G (p (e.symm t))).2
  have hg : Continuous g := continuous_snd.comp
    ((continuousOn_iff_continuous_domRestrict.1 hGp).comp e.symm.continuous)
  let f := IccExtend hab.le g
  have hfG : ∀ c : Icc (0 : ℝ) 1, ((θ c : ℝ), f (θ c)) = G (p c) := fun c => by
    refine Prod.ext rfl ?_
    simp only [f, IccExtend_val, g]
    rw [show e.symm (θ c) = c from e.symm_apply_apply c]
  have hf0 : ∀ c : Icc (0 : ℝ) 1, f ((G (p c)).1) = (G (p c)).2 := fun c => by
    have := congrArg Prod.snd (hfG c)
    exact this
  have hlip : LipschitzOnWith 1 f (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
    obtain ⟨c, hc, rfl⟩ := himg.symm ▸ ht
    obtain ⟨c', hc', rfl⟩ := himg.symm ▸ ht'
    rw [hf0 ⟨c, hc⟩, hf0 ⟨c', hc'⟩, NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    -- the second coordinate moves no faster than the first
    suffices ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, c ≤ c' →
        ‖(G (p c')).2 - (G (p c)).2‖ ≤ (G (p c')).1 - (G (p c)).1 by
      rcases le_total c c' with h | h
      · rw [norm_sub_rev, abs_sub_comm]
        exact (this c hc c' hc' h).trans (le_abs_self _)
      · exact (this c' hc' c hc h).trans (le_abs_self _)
    intro c hc c' hc' hcc
    have h := hmv _ (hpB c hc) _ (hpB c' hc')
    have hpp : p c' - p c = (c' - c) • d := by simp [p, sub_smul]
    rw [hpp, map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hcc)] at h
    set D := G (p c') - G (p c)
    have h1 : ‖D - (c' - c) • ((b - a, 0) : ℝ × ℂ)‖ ≤ 2 * ((c' - c) * ((b - a) / 4)) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((c' - c) • f' y d) _).trans ?_
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hcc), norm_sub_rev (f' y d)]
      have h2 : η * ((c' - c) * ‖d‖) ≤ (c' - c) * ((b - a) / 4) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hd2 (sub_nonneg.2 hcc)
      linarith [mul_le_mul_of_nonneg_left (habd.trans hd2) (sub_nonneg.2 hcc)]
    have h3 := (norm_snd_le _).trans h1
    have h4 := (norm_fst_le _).trans h1
    simp only [D, Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero] at h3
    simp only [D, Prod.fst_sub, Prod.smul_fst, Real.norm_eq_abs, smul_eq_mul, abs_le] at h4
    nlinarith [mul_nonneg (sub_nonneg.2 hcc) (sub_nonneg.2 hab.le)]
  refine ⟨f, {{x a, x b}}, hlip, ?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · simpa [hp0] using hf0 ⟨0, left_mem_Icc.2 zero_le_one⟩
  · simpa [hp1] using hf0 ⟨1, right_mem_Icc.2 zero_le_one⟩
  · obtain ⟨c, hc, rfl⟩ := himg.symm ▸ ht
    rw [hf0 ⟨c, hc⟩]
    have h1 : dist (G (p c)).2 z < 1 / 2 := (hρu (hpB c hc)).2
    rw [dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (G (p c)).2 z]
  · intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact ⟨Finset.card_le_two, s, hs, by simp [Set.insert_subset_iff, hX.2, hY.2]⟩
  · rw [Finset.set_biUnion_singleton, Finset.coe_pair, convexHull_pair, ← hseg, image_image,
      ← himg, image_image]
    refine image_congr fun c hc => ?_
    rw [hf0 ⟨c, hc⟩]
    exact hGC _ (hρu (hpB c hc)).1.1.2

/-- A parallel lying piecewise in closed simplices is followed by a polygon which is a section of
the tube. -/
theorem exists_polygon_section (hσp : ∀ t z, σ (t + 1, z) = σ (t, z))
    {z : ℂ} (hz : ‖z‖ < 1 / 2) {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : StrictMono u)
    (hu₁ : u (Fin.last m) = u 0 + 1)
    (hs : ∀ k : Fin m, ∃ s ∈ T.complex.faces,
      ∀ t ∈ Icc (u k.castSucc) (u k.succ), σ (t, z) ∈ T.simplex s) :
    ∃ (f : C(ℝ, ℂ)) (S : Finset (Finset (Fin T.numVertices → ℝ))),
      (∀ t, f (t + 1) = f t) ∧ (∀ t, ‖f t‖ < 1) ∧ LipschitzWith 1 f ∧
      (∀ e ∈ S, e.card ≤ 2 ∧ ∃ s ∈ T.complex.faces, (e : Set _) ⊆ closedSimplex s) ∧
      range (fun t => σ (t, f t)) =
        T.homeo '' (Subtype.val ⁻¹' ⋃ e ∈ S, convexHull ℝ (e : Set _)) := by
  classical
  have : Nonempty M := ⟨σ 0⟩
  have hpiece : ∀ k : Fin m, IsFollowed T σ z (u k.castSucc) (u k.succ) := fun k => by
    obtain ⟨s, hsf, hst⟩ := hs k
    set p := u k.castSucc
    set q := u k.succ
    have hpq : p < q := hu Fin.castSucc_lt_succ
    choose δ hδ hchord using fun t : Icc p q =>
      exists_chord_radius T hσd hz hsf (hst t t.2)
    obtain ⟨δ₀, hδ₀, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := p) (b := q))
      (c := fun t : Icc p q => ball (t : ℝ) (δ t)) (fun _ => isOpen_ball)
      fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (hδ _)⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((q - p) / δ₀)
    have hn0 : (0 : ℝ) < n := (div_pos (sub_pos.2 hpq) hδ₀).trans hn
    set h := (q - p) / n
    have hh : 0 < h := div_pos (sub_pos.2 hpq) hn0
    have hhδ : h < δ₀ := by
      rw [div_lt_iff₀ hn0]
      linarith [(div_lt_iff₀ hδ₀).1 hn]
    have hi : ∀ i : ℕ, i + 1 ≤ n → IsFollowed T σ z p (p + (i + 1 : ℕ) * h) := by
      intro i hin
      have hstep : ∀ j : ℕ, j + 1 ≤ n →
          IsFollowed T σ z (p + j * h) (p + (j + 1 : ℕ) * h) := fun j hj => by
        have hj' : ((j + 1 : ℕ) : ℝ) * h ≤ q - p := by
          calc ((j + 1 : ℕ) : ℝ) * h ≤ n * h := by gcongr
            _ = q - p := by simp only [h]; field_simp
        push_cast at hj' ⊢
        have hj0 : 0 ≤ (j : ℝ) * h := by positivity
        have hA : p + j * h ∈ Icc p q := ⟨by linarith, by linarith⟩
        have hB : p + (j + 1) * h ∈ Icc p q := ⟨by linarith, by linarith⟩
        obtain ⟨t, ht⟩ := hcov _ hA
        refine hchord t _ _ (by linarith) (ht (mem_ball_self hδ₀)) (ht ?_) (hst _ hA) (hst _ hB)
        rw [mem_ball, Real.dist_eq, show p + ((j : ℝ) + 1) * h - (p + j * h) = h by ring,
          abs_of_pos hh]
        exact hhδ
      induction i with
      | zero => simpa using hstep 0 hin
      | succ i ih =>
        refine IsFollowed.trans T ?_ ?_ (ih (by omega)) (hstep (i + 1) hin)
        · exact le_add_of_nonneg_right (by positivity)
        · gcongr
          omega
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    have := hi (n - 1) (by omega)
    rwa [Nat.sub_add_cancel hn1, show p + (n : ℝ) * h = q by simp only [h]; field_simp; ring]
      at this
  have hall : ∀ k : Fin m, IsFollowed T σ z (u 0) (u k.succ) := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact hpiece ⟨0, hi⟩
    | succ i ih =>
      exact IsFollowed.trans T (hu.monotone (Fin.zero_le _))
        (hu.monotone (Fin.le_def.2 (by simp))) (ih (by omega)) (hpiece ⟨i + 1, hi⟩)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    subst h
    simp at hu₁
  obtain ⟨f, S, hfc, hfa, hfb, hfn, hS, hfi⟩ :=
    Fin.succ_last m' ▸ hall (Fin.last m')
  rw [hu₁] at hfc hfb hfn hfi
  let F : C(ℝ, ℂ) := ⟨fun t => AddCircle.liftIco 1 (u 0) f (t : AddCircle (1 : ℝ)),
    (AddCircle.liftIco_continuous (hfa.trans hfb.symm) hfc.continuousOn).comp
        (AddCircle.continuous_mk' 1)⟩
  have hF : EqOn F f (Icc (u 0) (u 0 + 1)) := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · simp [F, AddCircle.liftIco_coe_apply (show u 0 ∈ Ico (u 0) (u 0 + 1) by simp), hfa, hfb]
    · exact AddCircle.liftIco_coe_apply ⟨ht.1, h⟩
  have hper : ∀ t, F (t + 1) = F t := fun t => by simp [F]
  have hlip : LipschitzWith 1 F := by
    have hstep : ∀ k : ℤ, LipschitzOnWith 1 F (Icc (u 0 + k) (u 0 + k + 1)) := fun k => by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have hF' : ∀ t ∈ Icc (u 0 + k) (u 0 + k + 1), F t = f (t - k) := fun t ht => by
        have hp : Function.Periodic F 1 := hper
        rw [← hF (⟨by linarith [ht.1], by linarith [ht.2]⟩ :
          t - k ∈ Icc (u 0) (u 0 + 1))]
        simpa using (hp.sub_int_mul_eq k (x := t)).symm
      rw [hF' x hx, hF' y hy]
      refine (hfc.dist_le_mul _ ⟨by linarith [hx.1], by linarith [hx.2]⟩ _
        ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans ?_
      rw [dist_sub_right]
    have hrun : ∀ (k : ℤ) (n : ℕ), LipschitzOnWith 1 F (Icc (u 0 + k) (u 0 + k + n + 1)) := by
      intro k n
      induction n with
      | zero => simpa using hstep k
      | succ n ih =>
        refine lipschitzOnWith_Icc_trans ih ?_
        have := hstep (k + n + 1)
        push_cast at this ⊢
        simpa [add_assoc] using this
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    obtain ⟨k, hk⟩ : ∃ k : ℤ, u 0 + k ≤ min x y :=
      ⟨⌊min x y - u 0⌋, by linarith [Int.floor_le (min x y - u 0)]⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max x y - (u 0 + k))
    exact (hrun k n).dist_le_mul x ⟨hk.trans (min_le_left _ _), by linarith [le_max_left x y]⟩
      y ⟨hk.trans (min_le_right _ _), by linarith [le_max_right x y]⟩
  refine ⟨F, S, hper, fun t => ?_, hlip, hS, ?_⟩
  · have hq : Function.Periodic (fun t => F (t + u 0)) 1 := fun t => by
      show F (t + 1 + u 0) = F (t + u 0)
      rw [add_right_comm]
      exact hper _
    obtain ⟨t', ht', he⟩ := hq.exists_mem_Ico₀ one_pos (t - u 0)
    have hm : t' + u 0 ∈ Icc (u 0) (u 0 + 1) := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    simp only [sub_add_cancel] at he
    rw [he, hF hm]
    exact hfn _ hm
  have hp : Function.Periodic (fun t => σ (t, F t)) 1 := fun t => by simp [hper, hσp]
  rw [← hp.image_Icc one_pos (u 0), image_congr fun t ht => by rw [hF ht], hfi]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨e, he, hwe⟩ := mem_iUnion₂.1 hw
    obtain ⟨-, s, hsf, hes⟩ := hS e he
    have hw' : w ∈ geometricRealization T.complex :=
      mem_biUnion hsf (convexHull_min hes (convex_closedSimplex' s) hwe)
    exact ⟨⟨w, hw'⟩, hw, (T.extend_apply ⟨w, hw'⟩).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw, T.extend_apply w⟩

end Canon

end
