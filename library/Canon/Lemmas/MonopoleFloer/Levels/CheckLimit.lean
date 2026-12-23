/-
The “to” homology is that of a complex near those for large times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CheckHomology
import Canon.Lemmas.MonopoleFloer.Levels.LargeTimes
import Canon.Lemmas.MonopoleFloer.Levels.OtherDegrees
import Canon.Lemmas.MonopoleFloer.Push.CheckComplexes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Unique

/-!
# The “to” homology and the complexes at large times

The perturbation grows along a path of data with constant frames.  Then there is one complex with
the “to” homology which is close to the complexes at all large times, up to each level.  If the
first Chern class is torsion the latter are parts of the “to” complexes in low degrees.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isClose_check`: torsion classes.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isClose_of_isCheckHomology`: **all classes**.
-/

open Filter Manifold MonopoleFloer MonopoleFloer.LevelComplex Set
open FarTopology.InstantonClosed (symmOps zero_mem_symmOps)
open SeibergWitten (imQCLM)
open scoped ContDiff Manifold Polynomial Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- A finite complex with degrees in the integers is graded. -/
theorem _root_.MonopoleFloer.LevelComplex.isGradedComplex {R : Type*} [CommRing R]
    (K : LevelComplex 0 R) [Finite K.Generator] :
    IsGradedComplex K.intDegree K.differential K.action where
  finite _ := Set.toFinite _
  hasDegree_differential := K.differential_mem
  hasDegree_action := K.action_mem
  differential_apply_differential := K.differential_differential
  commute := LinearMap.ext K.action_differential

/-- **The “to” homology** is that of the “to” complex of a datum. -/
theorem exists_checkComplex_of_isCheckHomology {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {V : ModuleCat.{0} ℤ[X]} (hV : IsCheckHomology o s V) :
    ∃ (D : SliceDatum) (f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y), D.IsOver o s f ∧
      (HasFlatConnection D.isLocalFrameOn D.field ∨
        ∃ (θ : Y → ℂ) (k : ℤ), k ≠ 0 ∧ HasChernValue o s θ k) ∧
      IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation ∧
      ∃ (d : D.OrientationData) (p : D.Slice)
        (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}),
        Nonempty (HeegaardFloer.polynomialHomology (D.checkAction d σ) (D.checkDifferential d)
          ≃ₗ[ℤ[X]] V) := by
  obtain ⟨_, e, he, u, q, ⟨ho, ⟨hu, hs⟩, hu', hq, ha⟩, d, p, σ, h⟩ := hV
  let D : SliceDatum := ⟨Y, e, he, u, hu', hu.2.1, q, hq, univ, fun _ _ _ _ => trivial⟩
  exact ⟨D, .refl (𝓡 3) Y ∞, hs ▸ D.isOver_refl ho hu,
    hasFlatConnection_or_exists_hasChernValue he ho hu hs hu', ha, d, p, σ, h⟩

/-- **The “to” homology of torsion classes** is that of a complex which agrees in low degrees with
those of all data whose reducible classes have large degrees. -/
theorem exists_isClose_check {D : SliceDatum} {o : Manifold.Orientation (𝓡 3) D.Slice}
    {s : Manifold.VectorFieldClass (𝓡 3) D.Slice} (hs : D.IsOver o s (.refl (𝓡 3) D.Slice ∞))
    (hc : ¬ ∃ (θ : D.Slice → ℂ) (k : ℤ), k ≠ 0 ∧ HasChernValue o s θ k) {V : ModuleCat.{0} ℤ[X]}
    (hV : IsCheckHomology o s V) : ∃ K₀ : LevelComplex 0 ℤ,
      Nonempty (HeegaardFloer.polynomialHomology K₀.action K₀.differential ≃ₗ[ℤ[X]] V) ∧
      (∀ x k, K₀.level x k = 0) ∧
      ∀ {b : D.Slice → Fin 3 → ℝ} (hb : IsTame D.isLocalFrameOn D.field fun _ => (b, 0)) {m : ℤ},
        (D.perturb hb).HasHighReducibles m → ∀ κ c,
          ∀ K ∈ (D.perturb hb).complexes κ c m 0 ℤ (3 + ‖imQCLM‖)⁻¹, ∀ S : Set ℤ, S.Finite →
            (∀ k ∈ S, k < m - 1) → ∃ B ≥ 0, ∀ a, IsClose S a B K₀ K := by
  obtain ⟨D₀, f₀, h₀, hf₀, ha, d, p, σ, hφ⟩ := exists_checkComplex_of_isCheckHomology hV
  replace hf₀ := hf₀.resolve_right hc
  have hf : HasFlatConnection D.isLocalFrameOn D.field := (hasFlatConnection_iff hs).2 hc
  obtain ⟨c₀, hc₀⟩ := exists_isEquivalenceBelow_checkComplex h₀ hs hf₀ hf (.id ℤ)
  obtain ⟨k₀, hk₀⟩ := D.exists_hasFlow zero_mem_symmOps
  obtain ⟨deg, hdeg, -, hD⟩ := hc₀ D₀.isTame ha d σ
  have hC : IsGradedComplex (fun x : D₀.CheckClass => deg x) (D₀.checkDifferential d)
      (D₀.checkAction d σ) := isGradedComplex_of_hasFlatConnection hf₀ ha d σ hdeg
  refine ⟨(hC.add_const (k₀ - c₀)).levelComplex 0, hφ, fun _ _ => rfl, ?_⟩
  intro b hb m hm κ c K hK S hS hSm
  obtain ⟨q', hq', hch, ha', hr, d', p', σ', i, hK⟩ := hK
  let D' : SliceDatum := D.perturb hq'
  obtain ⟨deg', hdeg', h1, N₀, hN⟩ := hD hq' ha' d' σ'
  have hC' : IsGradedComplex (fun x : D'.CheckClass => deg' x) (D'.checkDifferential d')
      (D'.checkAction d' σ') := isGradedComplex_of_hasFlatConnection (D := D') hf ha' d' σ' hdeg'
  obtain ⟨g, hg⟩ := IsComplex.exists_isEquivalenceBelow (D := D') hK hf hk₀
    (fun a ha => hm.lt_degree rfl hf hq' hch ha' hk₀ ha) hdeg' h1 hC'
  obtain ⟨f, hf⟩ := hN (max N₀ (m - k₀ + c₀)) (le_max_left _ _)
  simp only [mapEntries_ringHomId] at hf
  have hf' := hf.add_const (k₀ - c₀)
  have h2 : (fun x : D'.CheckClass => deg' x + c₀ + (k₀ - c₀)) =
      fun x : D'.CheckClass => deg' x + k₀ := funext fun x => by omega
  rw [h2] at hf'
  have := hr.finite_criticalClass
  have : Finite K.Generator := .of_equiv _ i.symm
  obtain ⟨B, hB⟩ := ((hS.prod (finite_univ (α := K.Generator))).image
    fun p : ℤ × K.Generator => |K.level p.2 p.1|).bddAbove
  have hB' : ∀ k ∈ S, ∀ x, K.degree x = k → |K.level x k| ≤ max B 0 := fun k hk x _ =>
    (hB ⟨(k, x), ⟨hk, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)
  refine ⟨0 + 2 * max B 0, by positivity, fun a => ?_⟩
  have h3 := isClose_of_isEquivalenceBelow (K := (hC.add_const (k₀ - c₀)).levelComplex 0)
    (K' := (hC'.add_const k₀).levelComplex 0) (hC.add_const _) (hC'.add_const _) hf' (S := S)
    (B := 0) (fun k hk => by
      have h3 := hSm k hk
      have h4 := le_max_right N₀ (m - k₀ + c₀)
      omega) le_rfl (fun _ _ _ _ => abs_zero.le) (fun _ _ _ _ => abs_zero.le) a
  have h4 := isClose_of_isEquivalenceBelow (K := K) (K' := (hC'.add_const k₀).levelComplex 0)
    K.isGradedComplex (hC'.add_const _) hg (S := S) (fun k hk => hSm k hk) (le_max_right B 0)
      hB' (fun _ _ _ _ => abs_zero.le.trans (le_max_right B 0)) a
  exact (mul_zero (2 : ℝ) ▸ h3).trans le_rfl (by positivity) h4.symm

end FurtherProofs.MonopoleKnot.SliceDatum

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- Data with constant frames differ by their perturbations only. -/
theorem exists_datum_eq_perturb {t : ℝ} (h : P.frame t = P.frame 0) :
    ∃ hb : IsTame (P.datum 0).isLocalFrameOn (P.datum 0).field fun _ => (P.form t, 0),
      P.datum t = (P.datum 0).perturb hb := by
  have key : ∀ (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (he : IsLocalFrameOn (𝓡 3) _ ∞ e univ)
      (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        fun y => (⟨y, ∑ k, P.direction y k • e k y⟩ : TangentBundle (𝓡 3) Y))
      (hu0 : ∀ y, ∑ k, P.direction y k • e k y ≠ 0)
      (hT : letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        IsTame he (fun y => ∑ k, P.direction y k • e k y) fun _ => (P.form t, 0)),
      e = P.frame 0 → ∃ hb : IsTame (P.datum 0).isLocalFrameOn (P.datum 0).field
        fun _ => (P.form t, 0), (⟨Y, e, he, _, hu, hu0, _, hT, univ, fun _ _ _ _ => trivial⟩ :
          SliceDatum) = (P.datum 0).perturb hb := by
    rintro _ he hu hu0 hT rfl
    exact ⟨hT, rfl⟩
  exact key _ (P.isLocalFrameOn t) (P.datum t).contMDiff_field (P.datum t).field_ne_zero
    (P.isTame t) h

/-- **The “to” homology** is that of a complex close to those for large times. -/
theorem exists_isClose_of_isCheckHomology (hP : ∀ t, P.frame t = P.frame 0)
    (hs : (P.datum 0).IsOver o s (.refl (𝓡 3) Y ∞)) {V : ModuleCat.{0} ℤ[X]}
    (hV : IsCheckHomology o s V) {p : ℝ} (hp : 1 < p) (hslope : ∀ S : Set ℤ, S.Finite → ∀ c₀ : ℝ,
      ∃ C, ∀ t ≥ C, ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (P.datum t).perturbation x → ∀ T ∈ symmOps _, ‖T - (P.datum t).zeroPart x‖ ≤ 1 →
      ∀ m, (P.datum t).HasFlow T m → ∀ k ∈ S,
        let w := P.levelAt (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) t x (m - k)
        |w t| ≤ C * t ∧ |deriv w t| ≤ C * (max (w t) 0 + 1) / t ^ p)
    (hhigh : ∀ᶠ t in atTop, (P.datum t).HasHighReducibles ⌊t⌋) :
    ∃ N : ℕ, Even N ∧ (P.datum 0).HasDegreePeriod N ∧ ((P.datum 0).HasDegreePeriod 0 → N = 0) ∧ ∀ c,
      let D := P.complexes (fun r => (Real.pi * r)⁻¹) (fun _ => c) (⌊·⌋) N ℤ
      ∃ K₀ : LevelComplex N ℤ,
        Nonempty (HeegaardFloer.polynomialHomology K₀.action K₀.differential ≃ₗ[ℤ[X]] V) ∧
        (∀ S : Set ℤ, S.Finite → ∃ b, ∀ k ∈ S, ∀ x, K₀.degree x = k → |K₀.level x k| ≤ b) ∧
        (∀ᶠ t in atTop, ∀ δ > 0, (D t δ).Nonempty) ∧
        ∀ S : Set ℤ, S.Finite → ∀ b, ∃ η ≥ 0, ∀ᶠ t in atTop, ∃ δ > 0, ∀ K ∈ D t δ,
          IsClose S (b + 2 * η) η K₀ K := by
  by_cases hc : ∃ (θ : Y → ℂ) (k : ℤ), k ≠ 0 ∧ HasChernValue o s θ k
  · obtain ⟨θ, k, hk, hθ⟩ := hc
    have hf : ¬ HasFlatConnection (P.datum 0).isLocalFrameOn (P.datum 0).field := fun hf =>
      (SliceDatum.hasFlatConnection_iff hs).1 hf ⟨θ, k, hk, hθ⟩
    have hf' (t : ℝ) : ¬ HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field := by
      obtain ⟨hb, h⟩ := exists_datum_eq_perturb (hP t)
      rwa [h]
    have hN (t : ℝ) := SliceDatum.hasDegreePeriod_two (P.datum t)
    refine ⟨2, even_two, hN 0, fun h => (hf (SliceDatum.hasDegreePeriod_zero_iff.1 h)).elim,
      fun c => ?_⟩
    obtain ⟨C, hC⟩ := hslope (Icc (-2) 2) (Set.finite_Icc _ _) c
    obtain ⟨r, ⟨δ, hδ, h1⟩, hr, hr1⟩ := ((eventually_forall_isClose hN
      (fun t h => (hf' t h).elim) hhigh (Set.finite_Icc (-2 : ℤ) 2) hp hC).and
      (hhigh.and (eventually_ge_atTop (1 : ℝ)))).exists
    obtain ⟨K, hK⟩ := complexes_nonempty (κ := fun r => (Real.pi * r)⁻¹) (c := fun _ => c)
      (m := (⌊·⌋)) (R := ℤ) (hN r) hr hδ
    obtain ⟨hb, hr'⟩ := exists_datum_eq_perturb (hP r)
    have := SliceDatum.finite_generator hK
    have hK' : K ∈ (P.datum r).complexes (Real.pi * r)⁻¹ c ⌊r⌋ 2 ℤ δ := hK
    rw [hr'] at hK'
    refine ⟨K, nonempty_linearEquiv_of_hasChernValue hk hθ
      (SliceDatum.isCheckHomology_of_mem_complexes (D := (P.datum 0).perturb hb)
        ⟨hs.orientation_eq, hs.exists_field⟩ hf hK') hV, fun S hS => ?_, ?_, fun S hS b => ?_⟩
    · obtain ⟨B, -, hB⟩ := K.exists_abs_level_le hS
      exact ⟨B, fun k hk x _ => hB k hk x⟩
    · filter_upwards [hhigh] with t ht δ hδ
      exact complexes_nonempty (hN t) ht hδ
    obtain ⟨M, hM⟩ := (hS.image fun k : ℤ => |(k : ℝ)|).bddAbove
    have hM' (k : ℤ) (hk : k ∈ S) : |(k : ℝ)| ≤ max M 0 := (hM ⟨k, hk, rfl⟩).trans (le_max_left _ _)
    set B := 2 * Real.pi ^ 2 * (2 + max M 0)
    have hB : 0 ≤ B := by positivity
    have hl {t : ℝ} (ht : r ≤ t) {δ : ℝ} {K : LevelComplex 2 ℤ}
        (hK : K ∈ P.complexes (fun r => (Real.pi * r)⁻¹) (fun _ => c) (⌊·⌋) 2 ℤ t δ) :
        ∀ k ∈ S, ∀ l ∈ Icc (-2 : ℤ) 2, (k : ZMod 2) = l → ∀ x, K.degree x = k →
          |K.level x k - K.level x l| ≤ B := by
      intro k hk l hl _ x _
      have h3 : (Real.pi * t)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three, hr1.trans ht])
      have h4 : |(l : ℝ) - k| ≤ 2 + max M 0 := (abs_sub _ _).trans (add_le_add
        (abs_le.2 ⟨by exact_mod_cast hl.1, by exact_mod_cast hl.2⟩) (hM' k hk))
      have h5 : 0 ≤ (Real.pi * t)⁻¹ := inv_nonneg.2 (by nlinarith [Real.pi_pos, hr1.trans ht])
      rw [SliceDatum.level_sub_level (D := P.datum t) hK, abs_mul, abs_mul, abs_of_nonneg h5,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2)]
      exact (mul_le_of_le_one_left (by positivity) h3).trans
        (mul_le_mul_of_nonneg_left h4 (by positivity))
    obtain ⟨η, hη, h2⟩ := h1 K hK (b + 4 * B)
    refine ⟨η + 2 * B, by positivity, (eventually_ge_atTop r).mono fun t ht => ?_⟩
    obtain ⟨δ', hδ', h3⟩ := h2 t ht
    refine ⟨δ', hδ', fun K' hK' => ?_⟩
    have h4 := (h3 K' hK').of_degrees (S := S) (fun k hk => ?_) (hl le_rfl hK) (hl ht hK') hB
    · convert h4 using 1
      ring
    · have h5 := Int.emod_nonneg k two_ne_zero
      have h6 := Int.emod_lt_of_pos k two_pos
      refine ⟨k % 2, (ZMod.intCast_mod k 2).symm, ?_⟩
      simp only [mem_Icc]
      omega
  have hf : HasFlatConnection (P.datum 0).isLocalFrameOn (P.datum 0).field :=
    (SliceDatum.hasFlatConnection_iff hs).2 hc
  have hN (t : ℝ) : (P.datum t).HasDegreePeriod 0 := by
    obtain ⟨hb, h⟩ := exists_datum_eq_perturb (hP t)
    rw [h]
    exact SliceDatum.hasDegreePeriod_zero_iff.2 hf
  refine ⟨0, .zero, hN 0, fun _ => rfl, fun c => ?_⟩
  obtain ⟨K₀, hK₀, hl, hclose⟩ := SliceDatum.exists_isClose_check hs hc hV
  refine ⟨K₀, hK₀, fun S _ => ⟨0, fun k _ x _ => by rw [hl, abs_zero]⟩, ?_, fun S hS b => ?_⟩
  · filter_upwards [hhigh] with t ht δ hδ
    exact complexes_nonempty (hN t) ht hδ
  obtain ⟨M, hM⟩ := hS.bddAbove
  obtain ⟨C, hC⟩ := hslope S hS c
  obtain ⟨r, ⟨δ, hδ, h1⟩, hr, hrM⟩ := ((eventually_forall_isClose hN (fun _ _ => rfl)
    hhigh hS hp hC).and (hhigh.and (eventually_ge_atTop (M + 2 : ℝ)))).exists
  obtain ⟨K, hK⟩ := complexes_nonempty (κ := fun r => (Real.pi * r)⁻¹) (c := fun _ => c)
    (m := (⌊·⌋)) (R := ℤ) (hN r) hr (lt_min hδ (by positivity : 0 < (3 + ‖SeibergWitten.imQCLM‖)⁻¹))
  obtain ⟨hb, hr'⟩ := exists_datum_eq_perturb (hP r)
  obtain ⟨B, hB, h2⟩ := hclose hb (hr' ▸ hr) _ c K (hr' ▸
    (P.datum r).monotone_complexes _ _ _ _ _ (min_le_right _ _) hK) S hS fun k hk => by
      have h3 : (k : ℝ) ≤ M := by exact_mod_cast hM hk
      have h4 := Int.lt_floor_add_one r
      have h5 : (k : ℝ) < ⌊r⌋ - 1 := by linarith
      exact_mod_cast h5
  obtain ⟨η, hη, h3⟩ := h1 K (P.monotone_complexes _ _ _ _ _ _ (min_le_left _ _) hK) (b + 2 * B)
  refine ⟨B + η, by positivity, (eventually_ge_atTop r).mono fun t ht => ?_⟩
  obtain ⟨δ', hδ', h4⟩ := h3 t ht
  refine ⟨δ', hδ', fun K' hK' => ?_⟩
  have h5 := h4 K' hK'
  rw [add_assoc, ← mul_add] at h5
  exact (h2 _).trans hB hη h5

end FurtherProofs.MonopoleKnot.DataPath
