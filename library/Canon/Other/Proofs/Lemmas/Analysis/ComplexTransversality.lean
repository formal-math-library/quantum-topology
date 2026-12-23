import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Transversality to a finite complex in a family of functions

In a smooth family of functions whose derivative in the parameter does not vanish at the zeros on
a finite complex, the parameters near the origin for which the zeros cross every face transversally
are open and dense: on each line in a coordinate direction the others are, by Morse and Sard,
critical values of a smooth function. Near a parameter at which the zeros cross the edges
transversally and miss the vertices, there are no more zeros on the edges.

## Main results

* `Canon.exists_dense_transverse`
* `Canon.eventually_ncard_zeros_edges_le`
-/

noncomputable section

open Set Metric Filter Topology Geometry MeasureTheory Function
open scoped ContDiff

namespace Canon

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : P → E → ℝ}

private theorem fderiv_slice (hf : ContDiff ℝ ∞ (uncurry f)) (v : P) (x : E) (w : E) :
    fderiv ℝ (f v) x w = fderiv ℝ (uncurry f) (v, x) (0, w) := by
  rw [show f v = uncurry f ∘ fun y => (v, y) from rfl,
    fderiv_comp x (hf.differentiable (by simp) _) (hasFDerivAt_prodMk_right v x).differentiableAt,
    (hasFDerivAt_prodMk_right v x).fderiv]
  simp

private theorem fderiv_param (hf : ContDiff ℝ ∞ (uncurry f)) (v : P) (x : E) (b : P) :
    fderiv ℝ (fun u => f u x) v b = fderiv ℝ (uncurry f) (v, x) (b, 0) := by
  rw [show (fun u => f u x) = uncurry f ∘ fun u => (u, x) from rfl,
    fderiv_comp v (hf.differentiable (by simp) _) (hasFDerivAt_prodMk_left v x).differentiableAt,
    (hasFDerivAt_prodMk_left v x).fderiv]
  simp

/-- The parameters with a zero on a face at which the derivative vanishes on the face, with the
pair in a closed set, form a closed set. -/
private theorem isClosed_bad (hf : ContDiff ℝ ∞ (uncurry f)) (s : Finset E) {C : Set (P × E)}
    (hC : IsClosed C) :
    IsClosed {v | ∃ x ∈ convexHull ℝ (s : Set E), f v x = 0 ∧
      (∀ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f v) x w = 0) ∧ (v, x) ∈ C} := by
  have : CompactSpace (convexHull ℝ (s : Set E)) :=
    isCompact_iff_compactSpace.1 (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hdf := hf.continuous_fderiv (by simp)
  have hf0 := hf.continuous
  let T : Set (P × convexHull ℝ (s : Set E)) := {p | uncurry f (p.1, (p.2 : E)) = 0} ∩
    (⋂ w ∈ (vectorSpan ℝ (s : Set E) : Set E),
      {p | fderiv ℝ (uncurry f) (p.1, (p.2 : E)) (0, w) = 0}) ∩
      {p | (p.1, (p.2 : E)) ∈ C}
  have hT : IsClosed T := (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    (isClosed_biInter fun w _ => isClosed_eq (by fun_prop) continuous_const)).inter
      (hC.preimage (by fun_prop))
  convert isClosedMap_fst_of_compactSpace T hT using 1
  ext v
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  refine ⟨fun ⟨x, hx, h0, hw, hc⟩ => ⟨⟨x, hx⟩,
      ⟨h0, mem_iInter₂.2 fun w hw' => (fderiv_slice hf v x w).symm.trans (hw w hw')⟩, hc⟩,
    fun ⟨⟨x, hx⟩, ⟨h0, hw⟩, hc⟩ =>
      ⟨x, hx, h0, fun w hw' => (fderiv_slice hf v x w).trans (mem_iInter₂.1 hw w hw'), hc⟩⟩

/-- On a line of parameters in the direction `b` the bad ones at pairs where the derivative along
`b` does not vanish are critical values of a function. -/
private theorem volume_bad_line [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ (uncurry f))
    {s : Finset E} {a : E} (ha : a ∈ s) (v₀ b : P) :
    volume {t : ℝ | ∃ x ∈ convexHull ℝ (s : Set E), f (v₀ + t • b) x = 0 ∧
      (∀ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f (v₀ + t • b)) x w = 0) ∧
      fderiv ℝ (uncurry f) (v₀ + t • b, x) (b, 0) ≠ 0} = 0 := by
  set V := vectorSpan ℝ (s : Set E) with hV
  let pt : V × ℝ → P × E := fun p => (v₀ + p.2 • b, a + (p.1 : E))
  let ι : V × ℝ →L[ℝ] P × E :=
    ((ContinuousLinearMap.snd ℝ V ℝ).smulRight b).prod (V.subtypeL.comp (.fst ℝ V ℝ))
  have hpt : ∀ p, HasFDerivAt pt ι p := fun p =>
    (ι.hasFDerivAt.const_add (v₀, a)).congr_of_eventuallyEq (.of_eq <| funext fun q => by
      simp [pt, ι])
  have hpts : ContDiff ℝ ∞ pt :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk
      (contDiff_const.add (V.subtypeL.contDiff.comp contDiff_fst))
  let D : V × ℝ → ℝ := fun p => fderiv ℝ (uncurry f) (pt p) (b, 0)
  have hD : ContDiff ℝ ∞ D :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp hpts).clm_apply contDiff_const
  let Q : V × ℝ → ℝ := fun p => p.2 - uncurry f (pt p) * (D p)⁻¹
  have hQ : ContDiffOn ℝ ∞ Q {p | D p ≠ 0} := contDiff_snd.contDiffOn.sub
    ((hf.comp hpts).contDiffOn.mul (hD.contDiffOn.inv fun p hp => hp))
  refine measure_mono_null ?_
    (volume_image_critical_eq_zero (isOpen_ne_fun hD.continuous continuous_const) hQ)
  rintro t ⟨x, hx, h0, hw, hb⟩
  have hxa : x - a ∈ V := by
    rw [hV, ← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hx)
      (subset_affineSpan ℝ _ (Finset.mem_coe.2 ha))
  have hp : pt (⟨x - a, hxa⟩, t) = (v₀ + t • b, x) := by simp [pt]
  set p : V × ℝ := (⟨x - a, hxa⟩, t)
  have hDp : D p ≠ 0 := show fderiv ℝ (uncurry f) (pt p) (b, 0) ≠ 0 by rw [hp]; exact hb
  have hfp : uncurry f (pt p) = 0 := by rw [hp]; exact h0
  refine ⟨p, ⟨hDp, ?_⟩, by simp [Q, hfp]; rfl⟩
  have h1 := ((hf.differentiable (by simp) (pt p)).hasFDerivAt.comp p (hpt p)).mul
    (((hD.differentiable (by simp) p).inv hDp).hasFDerivAt)
  have h2 : HasFDerivAt Q _ p := (hasFDerivAt_snd (p := p)).sub h1
  rw [h2.fderiv]
  refine ContinuousLinearMap.ext fun u => ?_
  have h3 : fderiv ℝ (uncurry f) (pt p) (0, (u.1 : E)) = 0 := by
    rw [hp, ← fderiv_slice hf]
    exact hw _ u.1.2
  have h4 : fderiv ℝ (uncurry f) (pt p) (ι u) = u.2 * D p := by
    rw [show ι u = (0, (u.1 : E)) + u.2 • ((b, 0) : P × E) by simp [ι], map_add, map_smul, h3]
    simp [D]
  simp [hfp, h4]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] {K : SimplicialComplex ℝ E}

/-- If the derivative in the parameter does not vanish at the zeros on a finite complex, then near
the origin the parameters for which the zeros cross all faces transversally are open and dense. -/
theorem exists_dense_transverse (hf : ContDiff ℝ ∞ (uncurry f)) (hK : K.faces.Finite)
    (hreg : ∀ x ∈ K.space, f 0 x = 0 → fderiv ℝ (fun u => f u x) 0 ≠ 0) :
    IsOpen {v | ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), f v x = 0 →
      ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f v) x w ≠ 0} ∧
    ∃ r > (0 : ℝ), Dense ({v | ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), f v x = 0 →
      ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f v) x w ≠ 0} ∪ (closedBall 0 r)ᶜ) := by
  let good : Finset E → Set P := fun s => {v | ∀ x ∈ convexHull ℝ (s : Set E), f v x = 0 →
    ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f v) x w ≠ 0}
  have hopen : ∀ s, IsOpen (good s) := fun s => by
    rw [← isClosed_compl_iff]
    convert isClosed_bad hf s isClosed_univ using 1
    ext v
    simp [good]
  have : Finite K.faces := hK
  have heq : {v | ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), f v x = 0 →
      ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f v) x w ≠ 0} = ⋂ s : K.faces, good s := by
    ext v
    simp [good]
  have hKc : IsCompact K.space :=
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hdf := hf.continuous_fderiv (by simp)
  let b := Module.finBasis ℝ P
  have hnear : ∀ᶠ v in 𝓝 (0 : P), ∀ x ∈ K.space, f v x = 0 →
      ∃ i, fderiv ℝ (uncurry f) (v, x) (b i, 0) ≠ 0 := by
    refine hKc.eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases h0 : f 0 x = 0
    · obtain ⟨i, hi⟩ : ∃ i, fderiv ℝ (uncurry f) (0, x) (b i, 0) ≠ 0 := by
        by_contra! h
        exact hreg x hx h0 (ContinuousLinearMap.coe_injective (b.ext fun i => by
          simpa [fderiv_param hf] using h i))
      have hc : Continuous fun q : P × E => fderiv ℝ (uncurry f) q (b i, 0) := by fun_prop
      exact (hc.continuousAt.eventually_ne hi).mono fun q hq _ => ⟨i, hq⟩
    · exact ((hf.continuous.continuousAt (x := (0, x))).eventually_ne h0).mono
        fun q hq h => absurd h hq
  obtain ⟨r, hr, hball⟩ := (Metric.nhds_basis_closedBall.eventually_iff).1 hnear
  refine ⟨heq ▸ isOpen_iInter_of_finite fun s => hopen s, r, hr, ?_⟩
  have hdense : ∀ s : K.faces, Dense (good s ∪ (closedBall 0 r)ᶜ) := fun ⟨s, hs⟩ => by
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hs
    let G : Fin (Module.finrank ℝ P) × ℕ → Set P := fun i => {v | ∃ x ∈ convexHull ℝ (s : Set E),
      f v x = 0 ∧ (∀ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f v) x w = 0) ∧
        (v, x) ∈ {q | 1 / (i.2 + 1 : ℝ) ≤ |fderiv ℝ (uncurry f) q (b i.1, 0)|}}
    have hGc : ∀ i, IsClosed (G i) := fun i => isClosed_bad hf s
      (isClosed_le continuous_const ((hdf.clm_apply continuous_const).abs))
    have hG : ∀ i, Dense (G i)ᶜ := fun i => by
      rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
      intro v₀ hv₀
      have hI : {t : ℝ | v₀ + t • b i.1 ∈ interior (G i)} ⊆
          {t : ℝ | ∃ x ∈ convexHull ℝ (s : Set E), f (v₀ + t • b i.1) x = 0 ∧
            (∀ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f (v₀ + t • b i.1)) x w = 0) ∧
            fderiv ℝ (uncurry f) (v₀ + t • b i.1, x) (b i.1, 0) ≠ 0} := fun t ht => by
        obtain ⟨x, hx, h0, hw, hb⟩ := interior_subset ht
        exact ⟨x, hx, h0, hw, fun he => by
          have hb' : 1 / (i.2 + 1 : ℝ) ≤
              |fderiv ℝ (uncurry f) (v₀ + t • b i.1, x) (b i.1, 0)| := hb
          rw [he, abs_zero] at hb'
          exact absurd hb' (not_le.2 (by positivity))⟩
      exact ((isOpen_interior.preimage (by fun_prop : Continuous fun t : ℝ => v₀ + t • b i.1)
        ).measure_pos volume ⟨0, by simpa using hv₀⟩).ne'
        (measure_mono_null hI (volume_bad_line hf ha v₀ (b i.1)))
    refine (dense_iInter_of_isOpen (fun i => (hGc i).isOpen_compl) hG).mono fun v hv => ?_
    refine or_iff_not_imp_right.2 fun hvr x hx h0 => ?_
    by_contra! hw
    obtain ⟨i, hi⟩ := hball (notMem_compl_iff.1 hvr) x (K.convexHull_subset_space hs hx) h0
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 hi)
    exact mem_iInter.1 hv (i, m) ⟨x, hx, h0, hw, show (v, x) ∈ {q | _ ≤ |_|} from hm.le⟩
  refine (dense_iInter_of_isOpen (fun s : K.faces =>
    (hopen s).union isClosed_closedBall.isOpen_compl) hdense).mono fun v hv => ?_
  refine or_iff_not_imp_right.2 fun hvr s hs => ?_
  exact (mem_iInter.1 hv ⟨s, hs⟩).resolve_right hvr

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- If at the origin the zeros cross the edges of a finite complex transversally and miss its
vertices, then near it there are no more zeros on the edges. -/
theorem eventually_ncard_zeros_edges_le (hf : ContDiff ℝ ∞ (uncurry f)) (hK : K.faces.Finite)
    (ht : ∀ s ∈ K.faces, s.card ≤ 2 → ∀ x ∈ convexHull ℝ (s : Set E), f 0 x = 0 →
      ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (f 0) x w ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : P),
      {x | f v x = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.ncard ≤
        {x | f 0 x = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.ncard := by
  classical
  set L : Set E := ⋃ s ∈ {s ∈ K.faces | s.card = 2}, convexHull ℝ (s : Set E) with hLdef
  have hL : IsCompact L :=
    (hK.subset (sep_subset _ _)).isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hmem : ∀ v, {x | f v x = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧
      x ∈ convexHull ℝ (s : Set E)} = {x ∈ L | f v x = 0} := fun v => by
    ext x
    simp only [hLdef, mem_ofPred_eq, mem_iUnion₂, exists_prop]
    exact ⟨fun ⟨h0, s, hs, h2, hx⟩ => ⟨⟨s, ⟨hs, h2⟩, hx⟩, h0⟩,
      fun ⟨⟨s, ⟨hs, h2⟩, hx⟩, h0⟩ => ⟨h0, s, hs, h2, hx⟩⟩
  have hdf := hf.continuous_fderiv (by simp)
  have hf0 : Continuous fun x => f 0 x :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  -- about each zero there is a ball in which every nearby function has one zero at most
  have hloc : ∀ p ∈ L, f 0 p = 0 → ∃ r > (0 : ℝ), ∀ v ∈ ball (0 : P) r,
      {x ∈ L | x ∈ ball p r ∧ f v x = 0}.Subsingleton := by
    intro p hp h0
    obtain ⟨s, ⟨hs, hs2⟩, hps⟩ := mem_iUnion₂.1 hp
    obtain ⟨u, hu, hne⟩ := ht s hs hs2.le p hps h0
    rw [fderiv_slice hf] at hne
    obtain ⟨a, a', haa, rfl⟩ := Finset.card_eq_two.1 hs2
    have huniq : ∀ t ∈ K.faces, t.card = 2 → p ∈ convexHull ℝ (t : Set E) → t = {a, a'} := by
      intro t ht' ht2 hpt
      by_contra htne
      have hp' := K.inter_subset_convexHull hs ht' ⟨hps, hpt⟩
      have hne' : (({a, a'} : Finset E) ∩ t).Nonempty := by
        rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), Finset.coe_inter]
        exact ⟨p, hp'⟩
      have hcard : (({a, a'} : Finset E) ∩ t).card ≤ 1 := by
        by_contra! h
        have h1 := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_left (s₁ := ({a, a'} : Finset E)) (s₂ := t)) (by omega)
        exact htne (Finset.eq_of_subset_of_card_le (h1 ▸ Finset.inter_subset_right) (by omega)).symm
      have hface := K.down_closed hs Finset.inter_subset_left hne'
      obtain ⟨w, hw, hw'⟩ := ht _ hface (hcard.trans one_le_two) p
        (by rwa [Finset.coe_inter]) h0
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (le_antisymm hcard hne'.card_pos)
      rw [hc, Finset.coe_singleton, vectorSpan_singleton, Submodule.mem_bot] at hw
      exact hw' (by rw [hw, map_zero])
    obtain ⟨r₁, hr₁, hsub⟩ := Metric.mem_nhds_iff.1 <|
      (isOpen_ne_fun (hdf.clm_apply continuous_const) continuous_const).mem_nhds
        (show ((0, p) : P × E) ∈ {q : P × E | fderiv ℝ (uncurry f) q (0, u) ≠ 0} from hne)
    have hC : IsClosed (⋃ t ∈ {t ∈ K.faces | t.card = 2 ∧ t ≠ {a, a'}},
        convexHull ℝ (t : Set E)) :=
      (hK.subset (sep_subset _ _)).isClosed_biUnion fun t _ =>
        (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.1 (hC.isOpen_compl.mem_nhds fun h => by
      obtain ⟨t, ⟨ht', ht2, htne⟩, hpt⟩ := mem_iUnion₂.1 h
      exact htne (huniq t ht' ht2 hpt))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v hv x ⟨hxL, hx, hfx⟩ y ⟨hyL, hy, hfy⟩ => ?_⟩
    have hedge : ∀ z ∈ L, z ∈ ball p (min r₁ r₂) → z ∈ segment ℝ a a' := fun z hzL hz => by
      obtain ⟨t, ⟨ht', ht2⟩, hzt⟩ := mem_iUnion₂.1 hzL
      by_contra hzs
      refine hsub₂ (ball_subset_ball (min_le_right _ _) hz) (mem_iUnion₂.2 ⟨t, ⟨ht', ht2, ?_⟩, hzt⟩)
      rintro rfl
      rw [Finset.coe_pair, convexHull_pair] at hzt
      exact hzs hzt
    by_contra hxy
    obtain ⟨c, hc⟩ : ∃ c : ℝ, y - x = c • u := by
      rw [Finset.coe_pair, vectorSpan_pair, Submodule.mem_span_singleton] at hu
      obtain ⟨d, rfl⟩ := hu
      have hd : d ≠ 0 := fun h => hne (by
        rw [h, zero_smul]
        exact map_zero (fderiv ℝ (uncurry f) (0, p)))
      obtain ⟨α, β, -, -, hαβ, rfl⟩ := hedge x hxL hx
      obtain ⟨γ, δ, -, -, hγδ, rfl⟩ := hedge y hyL hy
      refine ⟨(γ - α) / d, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ hd, vsub_eq_sub]
      obtain rfl : β = 1 - α := by linarith
      obtain rfl : δ = 1 - γ := by linarith
      module
    let φ : ℝ → ℝ := fun t => f v (x + t • (y - x))
    have hfv : ContDiff ℝ ∞ (f v) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hφ : ∀ t, HasDerivAt φ (fderiv ℝ (f v) (x + t • (y - x)) (y - x)) t := fun t =>
      (hfv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x)
    obtain ⟨t, htI, hd⟩ := exists_hasDerivAt_eq_zero zero_lt_one
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (show φ 0 = φ 1 by simp [φ, hfx, show x + (y - x) = y by abel, hfy])
      fun t _ => hφ t
    have hz : x + t • (y - x) ∈ ball p (min r₁ r₂) :=
      (convex_ball p _).add_smul_sub_mem hx hy ⟨htI.1.le, htI.2.le⟩
    have := hsub (show (v, x + t • (y - x)) ∈ ball ((0, p) : P × E) r₁ from by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (min_le_left _ _) hv, ball_subset_ball (min_le_left _ _) hz⟩)
    rw [hc, map_smul, smul_eq_mul, ← hc, mul_eq_zero, fderiv_slice hf] at hd
    rcases hd with rfl | hd
    · exact hxy (sub_eq_zero.1 (by rw [hc, zero_smul])).symm
    · exact this hd
  choose! r hr hrs using hloc
  obtain ⟨A, hAL, hAcov⟩ := (hL.inter_right (isClosed_eq hf0 continuous_const)
    (t := {x | f 0 x = 0})).elim_nhds_subcover (fun p => ball p (r p))
      fun p hp => ball_mem_nhds p (hr p hp.1 hp.2)
  have hfin : {x ∈ L | f 0 x = 0}.Finite := by
    refine (A.finite_toSet.biUnion fun p hp => (?_ : {x ∈ L | x ∈ ball p (r p) ∧ f 0 x = 0}.Finite))
      |>.subset fun x hx => ?_
    · exact (hrs p (hAL p hp).1 (hAL p hp).2 0
        (mem_ball_self (hr p (hAL p hp).1 (hAL p hp).2))).finite
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hAcov hx)
      exact mem_iUnion₂.2 ⟨p, hp, hx.1, hxp, hx.2⟩
  set W : Set E := ⋃ p ∈ {x ∈ L | f 0 x = 0}, ball p (r p) with hW
  have hWo : IsOpen W := isOpen_biUnion fun p _ => isOpen_ball
  have h1 : ∀ᶠ v in 𝓝 (0 : P), ∀ x ∈ L \ W, f v x ≠ 0 := by
    refine (hL.diff hWo).eventually_forall_of_forall_eventually fun x hx => ?_
    exact (hf.continuous.continuousAt (x := (0, x))).eventually_ne fun h0 =>
      hx.2 (mem_biUnion (x := x)
      ⟨hx.1, h0⟩ (mem_ball_self (hr x hx.1 h0)))
  have h2 : ∀ᶠ v in 𝓝 (0 : P), ∀ p ∈ {x ∈ L | f 0 x = 0}, v ∈ ball (0 : P) (r p) :=
    (eventually_all_finite hfin).2 fun p hp => ball_mem_nhds 0 (hr p hp.1 hp.2)
  filter_upwards [h1, h2] with v hv1 hv2
  rw [hmem 0, hmem]
  have hnear : ∀ x ∈ {x ∈ L | f v x = 0}, ∃ p ∈ {x ∈ L | f 0 x = 0}, x ∈ ball p (r p) :=
    fun x hx => by_contra fun h => hv1 x ⟨hx.1, fun hxW => h (by simpa [hW] using hxW)⟩ hx.2
  choose! π hπ hπb using hnear
  refine ncard_le_ncard_of_injOn π hπ (fun x hx y hy he => ?_) hfin
  exact hrs (π x) (hπ x hx).1 (hπ x hx).2 v (hv2 _ (hπ x hx)) ⟨hx.1, hπb x hx, hx.2⟩
    ⟨hy.1, he ▸ hπb y hy, hy.2⟩

end Canon

end
