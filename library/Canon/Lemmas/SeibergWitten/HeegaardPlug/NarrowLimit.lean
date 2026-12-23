/-
The ends of a narrow disc in coordinates.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.SeparatedPoints
import Canon.Lemmas.FloerAnalysis.Transverse.SectionEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExpLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField

/-!
# The ends of a narrow disc

Between the pages a disc that converges exponentially does so with all derivatives, in all
coordinates near the limit.

## Main results

* `SeibergWitten.HeegaardPlug.exists_derivBoundOn_narrowDisc`: the ends of a disc in coordinates.
* `SeibergWitten.HeegaardPlug.exists_points_narrowDisc`: the points of a disc near its ends.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves Function Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The points of a narrow strip as points of the strip. -/
theorem narrowDisc_stripForm {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))
    (ε μ s t : ℝ) : narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ⟨s, t⟩ =
      stripForm u ((s - ε + μ) / (1 - 2 * ε + 2 * μ), t / (1 - 2 * ε + 2 * μ)) := by
  rw [narrowDisc]
  congr 2
  · rw [div_ofReal_re, sub_re, ofReal_re]
    ring
  · rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]

/-- Near its ends a narrow disc is near its limits. -/
theorem exists_forall_narrowDisc_mem {X : Type*} [TopologicalSpace X]
    {u : C(closedBall (0 : ℂ) 1, X)} {ς ε μ : ℝ} (hμ : 0 < μ) (hε : ε < 1 / 2) {W : Set X}
    (h : ∃ R, MapsTo (fun q => stripForm u (q.1, ς * q.2)) (halfStrip R) W) :
    ∃ R, ∀ s ∈ Icc ε (1 - ε), ∀ t ≥ R,
      narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ⟨s, ς * t⟩ ∈ W := by
  obtain ⟨R, hR⟩ := h
  have hL0 : 0 < 1 - 2 * ε + 2 * μ := by linarith
  refine ⟨R * (1 - 2 * ε + 2 * μ), fun s hs t ht => ?_⟩
  rw [narrowDisc_stripForm, mul_div_assoc]
  exact hR (x := (_, _)) ⟨⟨div_nonneg (by linarith [hs.1]) hL0.le, (div_le_one hL0).2
    (by linarith [hs.2])⟩, (le_div_iff₀ hL0).2 ht⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {u : C(closedBall (0 : ℂ) 1, X)} {z : X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The ends of a narrow disc** in coordinates. -/
theorem exists_derivBoundOn_narrowDisc {ς ε μ : ℝ} (hς : ς = 1 ∨ ς = -1) (hμ : 0 < μ)
    (hε : ε < 1 / 2) (hu : ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm u (p.1, ς * p.2)) z)
    {O : Set X} (hO : IsOpen O) (hz : z ∈ O) {Φ : X → V} (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ O) :
    let v (x : ℝ × ℝ) : V :=
      Φ (narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ⟨2 - x.2, x.1⟩)
    ∃ κ₀ > 0, ∃ R, ∀ κ ≤ κ₀, ∀ N,
      ContDiffOn ℝ ∞ v ({t | R < ς * t} ×ˢ Ioo (1 + ε) (2 - ε)) ∧
        DerivBoundOn N (fun x => Real.exp (-(κ * (ς * x.1)))) (fun x => v x - Φ z)
          ({t | R < ς * t} ×ˢ Ioo (1 + ε) (2 - ε)) := by
  intro v
  have hςς (t : ℝ) : ς * (ς * t) = t := by rcases hς with rfl | rfl <;> ring
  set L := 1 - 2 * ε + 2 * μ with hL
  have hL0 : 0 < L := by linarith
  obtain ⟨T, C, δ, hδ, hb, h0⟩ := Transverse.exists_end_bounds hu (Ψ := fun q => Φ q.2 - Φ z)
    (W := univ ×ˢ O) (isOpen_univ.prod hO)
    ((hΦ.comp contMDiffOn_snd fun q hq => hq.2).sub contMDiffOn_const)
    (fun s _ => ⟨trivial, hz⟩) fun s _ => sub_self _
  obtain ⟨δ', hδ', h1⟩ := exists_rate_forall_iteratedFDerivWithin_le hb hδ
    (C := C * Real.exp (-δ * T)) fun p hp => (h0 p hp).trans_eq (by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf)
  let ℓ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-L⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((ς / L) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let A (x : ℝ × ℝ) : ℝ × ℝ := ((2 - ε + μ) / L, 0) + ℓ x
  have hA : ContDiff ℝ ∞ A := contDiff_const.add ℓ.contDiff
  have hA' : fderiv ℝ A = fun _ => ℓ := funext fun x => (ℓ.hasFDerivAt.const_add _).fderiv
  have h2 (x : ℝ × ℝ) : A x = ((2 - x.2 - ε + μ) / L, ς * x.1 / L) := by
    refine Prod.ext ?_ ?_
    · simp only [A, ℓ, Prod.fst_add, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    · simp only [A, ℓ, Prod.snd_add, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul]
      ring
  set Ψ : ℝ × ℝ → V := fun p => Φ (stripForm u (p.1, ς * p.2)) - Φ z
  have hvΨ (x : ℝ × ℝ) : v x - Φ z = Ψ (A x) := by
    rw [h2]
    simp only [v, Ψ, narrowDisc_stripForm, mul_div_assoc, hςς]
    rfl
  have hO' : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioi T) := isOpen_Ioo.prod isOpen_Ioi
  have hOT : Ioo (0 : ℝ) 1 ×ˢ Ioi T ⊆ halfStrip T :=
    prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self
  have hS : IsOpen ({t | L * |T| < ς * t} ×ˢ Ioo (1 + ε) (2 - ε)) :=
    (isOpen_lt continuous_const (by fun_prop)).prod isOpen_Ioo
  have hm : MapsTo A ({t | L * |T| < ς * t} ×ˢ Ioo (1 + ε) (2 - ε)) (Ioo (0 : ℝ) 1 ×ˢ Ioi T) := by
    rintro x ⟨h3, h4, h5⟩
    rw [h2]
    refine ⟨⟨div_pos (by linarith) hL0, (div_lt_one hL0).2 (by linarith)⟩, ?_⟩
    exact (le_abs_self T).trans_lt ((lt_div_iff₀' hL0).2 h3)
  have hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (0 : ℝ) 1 ×ˢ Ioi T) := hb.1.mono hOT
  refine ⟨δ' / L, div_pos hδ' hL0, L * |T|, fun κ hκ N => ⟨?_, ?_⟩⟩
  · refine ((hΨ.comp hA.contDiffOn hm).add (contDiffOn_const (c := Φ z))).congr fun x _ => ?_
    exact sub_eq_iff_eq_add.1 (hvΨ x)
  · simp only [hvΨ]
    refine .comp hS subset_rfl hO' subset_rfl hΨ hA.contDiffOn hm hm
      (v := fun p => Real.exp (-δ' * p.2)) (fun _ _ => (Real.exp_pos _).le) (K := 1)
      (fun x hx => ?_) ⟨fun k _ => ?_⟩ (hA' ▸ .const ℓ _)
    · rw [h2, one_mul]
      refine Real.exp_le_exp.2 ?_
      have h3 : 0 ≤ ς * x.1 := (mul_nonneg hL0.le (abs_nonneg T)).trans (le_of_lt hx.1)
      have h4 := mul_le_mul_of_nonneg_right hκ h3
      have h5 : δ' * (ς * x.1 / L) = δ' / L * (ς * x.1) := by ring
      simp only [neg_mul, h5]
      linarith
    · obtain ⟨D, hD⟩ := h1 k
      refine ⟨D, fun p hp => ?_⟩
      have h3 : iteratedFDerivWithin ℝ k Ψ (halfStrip T) p = iteratedFDeriv ℝ k Ψ p := by
        rw [← iteratedFDerivWithin_univ]
        refine iteratedFDerivWithin_congr_set ?_ k
        exact eventuallyEq_univ.2 (mem_of_superset (hO'.mem_nhds hp) hOT)
      exact h3 ▸ hD p (hOT hp)

/-- **The points of a narrow disc** near an end at which they are distinct. -/
theorem exists_points_narrowDisc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {g : ℕ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {ς ε μ : ℝ} (hς : ς = 1 ∨ ς = -1) (hμ : 0 < μ) (hε : ε < 1 / 2) {p : Fin g → S}
    (hp : Injective p) {O : Set S} (hO : IsOpen O) (hpO : ∀ i, p i ∈ O)
    (hu : ConvergesExponentially 𝓘(ℝ, Fin g → ℂ) (fun q => stripForm u (q.1, ς * q.2))
      (SymmetricProductSpace.mk p))
    (hu' : ∀ W ∈ 𝓝 (SymmetricProductSpace.mk p), ∃ R,
      MapsTo (fun q => stripForm u (q.1, ς * q.2)) (halfStrip R) W) :
    ∃ (W : Fin g → Set S) (P : Fin g → ℝ × ℝ → S) (κ₀ R : ℝ), 0 < κ₀ ∧
      (∀ i, IsOpen (W i) ∧ p i ∈ W i ∧ W i ⊆ O ∩ (chartAt ℂ (p i)).source) ∧
      Pairwise (Disjoint on W) ∧
      (∀ x : ℝ × ℝ, R < ς * x.1 → x.2 ∈ Icc (1 + ε) (2 - ε) → (∀ i, P i x ∈ W i) ∧
        SymmetricProductSpace.mk (fun i => P i x) =
          narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ⟨2 - x.2, x.1⟩) ∧
      ∀ i, ∀ κ ≤ κ₀, ∀ N, ContDiffOn ℝ ∞ (fun x => chartAt ℂ (p i) (P i x))
          ({t | R < ς * t} ×ˢ Ioo (1 + ε) (2 - ε)) ∧
        DerivBoundOn N (fun x => Real.exp (-(κ * (ς * x.1))))
          (fun x => chartAt ℂ (p i) (P i x) - chartAt ℂ (p i) (p i))
          ({t | R < ς * t} ×ˢ Ioo (1 + ε) (2 - ε)) := by
  obtain ⟨U, hU, hUd⟩ := (finite_range p).t2_separation
  let W (i : Fin g) : Set S := U (p i) ∩ (O ∩ (chartAt ℂ (p i)).source)
  have hW (i : Fin g) : IsOpen (W i) := (hU _).2.inter (hO.inter (chartAt ℂ (p i)).open_source)
  have hpW (i : Fin g) : p i ∈ W i := ⟨(hU _).1, hpO i, mem_chart_source ℂ _⟩
  have hd : Pairwise (Disjoint on W) := fun i j hij =>
    (hUd (mem_range_self i) (mem_range_self j) (hp.ne hij)).mono inter_subset_left
      inter_subset_left
  obtain ⟨π, hπ⟩ := exists_contMDiffAt_points hW hd
  have hN : IsOpen (SymmetricProductSpace.mk '' univ.pi W) :=
    isOpenMap_mk _ (isOpen_set_pi finite_univ fun i _ => hW i)
  have hz : SymmetricProductSpace.mk p ∈ SymmetricProductSpace.mk '' univ.pi W :=
    mem_image_of_mem _ fun i _ => hpW i
  obtain ⟨R₀, hR₀⟩ := exists_forall_narrowDisc_mem hμ hε (hu' _ (hN.mem_nhds hz))
  have hπ0 : π (SymmetricProductSpace.mk p) = p := (hπ p fun i _ => hpW i).1
  choose κ₀ hκ₀ R h using fun i => exists_derivBoundOn_narrowDisc (ε := ε) hς hμ hε hu hN hz
    (Φ := fun s => chartAt ℂ (p i) (π s i)) (by
      rintro _ ⟨q, hq, rfl⟩
      have h1 : π (SymmetricProductSpace.mk q) i ∈ (chartAt ℂ (p i)).source := by
        rw [(hπ q hq).1]
        exact (hq i trivial).2.2
      have h2 := (hπ q hq).2 i
      have h3 : ContMDiffAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) ∞ (fun s => π s i)
          (SymmetricProductSpace.mk q) := ⟨h2.1, (h2.2.restrict_scalars ℝ).of_le le_top⟩
      exact (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
        ((chartAt ℂ (p i)).open_source.mem_nhds h1)).comp (SymmetricProductSpace.mk q)
          (f := fun s => π s i) h3).contMDiffWithinAt)
  obtain ⟨κ, hκ, hκ0⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (hκ₀ i)).and
    self_mem_nhdsWithin).exists
  obtain ⟨R', hR', hR'0⟩ := ((eventually_all.2 fun i => eventually_ge_atTop (R i)).and
    (eventually_ge_atTop R₀)).exists
  refine ⟨W, fun i x => π (narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ⟨2 - x.2, x.1⟩) i,
    κ, R', hκ0, fun i => ⟨hW i, hpW i, inter_subset_right⟩, hd, fun x hx hx' => ?_,
    fun i κ' hκ' N => ?_⟩
  · have h1 : narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ⟨2 - x.2, x.1⟩ ∈
        SymmetricProductSpace.mk '' univ.pi W := by
      have h2 := hR₀ (2 - x.2) ⟨by linarith [hx'.2], by linarith [hx'.1]⟩ (ς * x.1)
        (hR'0.trans hx.le)
      rwa [show ς * (ς * x.1) = x.1 by rcases hς with rfl | rfl <;> ring] at h2
    obtain ⟨q, hq, h1⟩ := h1
    simp only [← h1, (hπ q hq).1]
    exact ⟨fun i => hq i trivial, trivial⟩
  · have h1 := h i κ' (hκ'.trans (hκ i).2) N
    have h2 : {t | R' < ς * t} ×ˢ Ioo (1 + ε) (2 - ε) ⊆ {t | R i < ς * t} ×ˢ Ioo (1 + ε) (2 - ε) :=
      prod_mono_left fun t ht => (hR' i).trans_lt ht
    rw [hπ0] at h1
    exact ⟨h1.1.mono h2, h1.2.mono_set h2⟩

end SeibergWitten.HeegaardPlug
