/-
The parts of a band below a level, saturated by the flow.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Band
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Homotopy.Equiv

/-!
# The parts of a band below a level

Let the flow of a gradient-like field of a Morse function cross a band.  The points whose orbits
come below a level inside the band are the orbits through the band, less those coming from the
critical points of the band not below the level.  This description does not mention the values, so
it compares different orders of the same critical points.  An open set which each orbit meets in
one interval of times is a deformation retract of its saturation.

## Main definitions

* `FloerAnalysis.bandBelow φ g O s`: the orbits which come below `s` inside `O`.
* `FloerAnalysis.bandAvoiding φ O C`: the orbits through `O` which do not come from `C`.

## Main results

* `FloerAnalysis.bandBelow_eq`: the description by critical points.
* `FloerAnalysis.exists_homotopyEquiv_saturation`: an open set and its saturation.
* `FloerAnalysis.ordConnected_setOf_mem_band_below`: orbits meet the band below a level once.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon

noncomputable section

namespace FloerAnalysis

variable {X : Type*} (φ : ℝ → X → X)

/-- The points whose orbits come below the level `s` inside `O`. -/
def bandBelow (g : X → ℝ) (O : Set X) (s : ℝ) : Set X := {x | ∃ t, φ t x ∈ O ∧ g (φ t x) < s}

/-- The points whose orbits meet `O` and do not come from a point of `C`. -/
def bandAvoiding [TopologicalSpace X] (O C : Set X) : Set X :=
  {x | (∃ t, φ t x ∈ O) ∧ ∀ q ∈ C, ¬Tendsto (fun t => φ t x) atBot (𝓝 q)}

variable {φ} {n : ℕ} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] [T2Space X]
  {g : X → ℝ} {O : Set X} {b c : ℝ} {V : X → EuclideanSpace ℝ (Fin n)}
  (hband : HandleCalculus.IsHeightBand n g O b c) (hg : IsMorseFunction (𝓡 n) g)
  (hG : IsGradientLike g V) (hF : IsFlowOf φ V)
include hband hg hG hF

omit [T2Space X] hG in
/-- The parts below levels are open. -/
theorem isOpen_bandBelow (s : ℝ) : IsOpen (bandBelow φ g O s) := by
  have h : bandBelow φ g O s = ⋃ t, φ t ⁻¹' (O ∩ g ⁻¹' Iio s) := by
    ext x
    simp [bandBelow]
  rw [h]
  exact isOpen_iUnion fun t => (hband.isOpen.inter (isOpen_Iio.preimage hg.1.continuous)).preimage
    (hF.continuous.comp (continuous_const.prodMk continuous_id))

/-- **An orbit meets the band below a level in one interval of times.** -/
theorem ordConnected_setOf_mem_band_below (s : ℝ) (x : X) :
    OrdConnected {t | φ t x ∈ O ∧ g (φ t x) < s} := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ u hu => ?_⟩
  have hm := hG.monotone_height hF hg.1 x
  refine ⟨?_, (hm hu.2).trans_lt ht₂.2⟩
  refine hband.subset_of_isPreconnected ((isPreconnected_Icc (a := t₁) (b := t₂)).image
    (fun t => φ t x) (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
    ?_ ⟨_, mem_image_of_mem _ (left_mem_Icc.2 (hu.1.trans hu.2)), ht₁.1⟩ (mem_image_of_mem _ hu)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(hband.mem_Ioo _ ht₁.1).1.trans_le (hm ht.1),
    (hm ht.2).trans_lt (hband.mem_Ioo _ ht₂.1).2⟩

variable [CompactSpace X]

/-- **The part below a level** consists of the orbits through the band which come from none of
its critical points at or above the level. -/
theorem bandBelow_eq {s : ℝ} (hs : b < s) :
    bandBelow φ g O s =
      bandAvoiding φ O {q | q ∈ O ∧ IsCriticalPoint (𝓡 n) g q ∧ s ≤ g q} := by
  have hgc := hg.1.continuous
  ext x
  have hm := hG.monotone_height hF hg.1 x
  have hc : Continuous fun t => φ t x :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  constructor
  · rintro ⟨t, ht, hts⟩
    exact ⟨⟨t, ht⟩, fun q hq hlim =>
      ((hm.le_of_tendsto ((hgc.tendsto q).comp hlim) t).trans_lt hts).not_ge hq.2.2⟩
  rintro ⟨⟨t, ht⟩, hav⟩
  by_cases hall : ∀ u ≤ t, φ u x ∈ O
  · obtain ⟨q, hq, hlim⟩ := hG.exists_tendsto_atBot hF hg x
    have hqO : q ∈ O := hband.mem_of_isCriticalPoint
      (mem_closure_of_tendsto hlim ((eventually_le_atBot t).mono hall)) hq
    have hqs : g q < s := not_le.1 fun h => hav q ⟨hqO, hq, h⟩ hlim
    obtain ⟨u, hu, hus⟩ := ((eventually_le_atBot t).and
      (((hgc.tendsto q).comp hlim).eventually (eventually_lt_nhds hqs))).exists
    exact ⟨u, hall u hu, hus⟩
  push Not at hall
  obtain ⟨u, hu, huO⟩ := hall
  set S := {u | u ≤ t ∧ φ u x ∉ O}
  have hS : IsClosed S := isClosed_Iic.inter (hband.isOpen.isClosed_compl.preimage hc)
  obtain ⟨hu₀t, hu₀O⟩ := hS.csSup_mem ⟨u, hu, huO⟩ ⟨t, fun _ h => h.1⟩
  set u₀ := sSup S
  have hlt : u₀ < t := hu₀t.lt_of_ne fun e => hu₀O (e ▸ ht)
  have hin : ∀ v ∈ Ioc u₀ t, φ v x ∈ O := fun v hv => by_contra fun hn =>
    (le_csSup ⟨t, fun _ h => h.1⟩ ⟨hv.2, hn⟩ : v ≤ u₀).not_gt hv.1
  have hcl : φ u₀ x ∈ closure O := map_mem_closure (f := fun v => φ v x) hc
    (show u₀ ∈ closure (Ioc u₀ t) by rw [closure_Ioc hlt.ne]; exact left_mem_Icc.2 hlt.le) hin
  have hub : g (φ u₀ x) = b := (hband.eq_or_eq _ hcl hu₀O).resolve_right fun e =>
    ((hm hlt.le).trans_lt (hband.mem_Ioo _ ht).2).ne e
  have h1 : ∀ᶠ v in 𝓝[>] u₀, v ∈ Ioc u₀ t := Ioc_mem_nhdsGT hlt
  have h2 : ∀ᶠ v in 𝓝[>] u₀, g (φ v x) < s := nhdsWithin_le_nhds <|
    (hgc.comp hc).continuousAt.eventually (eventually_lt_nhds (hub.trans_lt hs))
  obtain ⟨v, hv, hvs⟩ := (h1.and h2).exists
  exact ⟨v, hin v hv, hvs⟩

omit hband hg hG in
/-- **An open set and its saturation.**  If every orbit of a set `Q` meets the open subset `P` in
one non-empty interval of times and `Q` is invariant, the inclusion of `P` in `Q` is a homotopy
equivalence: each point moves along its orbit for a time chosen continuously. -/
theorem exists_homotopyEquiv_saturation {P Q : Set X} (hP : IsOpen P) (hPQ : P ⊆ Q)
    (hinv : ∀ x ∈ Q, ∀ t, φ t x ∈ Q) (hne : ∀ x ∈ Q, ∃ t, φ t x ∈ P)
    (hconn : ∀ x ∈ Q, OrdConnected {t | φ t x ∈ P}) :
    ∃ e : ContinuousMap.HomotopyEquiv P Q, ∀ x : P, (e x : X) = x := by
  have : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace (𝓡 n) X
  let _ := TopologicalSpace.metrizableSpaceMetric Q
  have hc : ∀ t, Continuous fun y : Q => φ t y := fun t =>
    hF.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  obtain ⟨T, hT⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : Q => {t | φ t (x : X) ∈ P}) (fun x => (hconn x x.2).convex) fun x =>
    let ⟨t, ht⟩ := hne x x.2
    ⟨t, (hc t).continuousAt.eventually_mem (hP.mem_nhds ht)⟩
  have hmem : ∀ (x : Q) (u : unitInterval), φ ((u : ℝ) * T x) x ∈ Q := fun x u => hinv x x.2 _
  have hP' : ∀ (x : P) (u : unitInterval),
      φ ((u : ℝ) * T (inclusion hPQ x)) (x : X) ∈ P := fun x u => by
    have := (hconn x (hPQ x.2)).convex.segment_subset
      (show (0 : ℝ) ∈ {t | φ t (x : X) ∈ P} by simp [hF.map_zero]) (hT (inclusion hPQ x))
      ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.2 u.2.2, u.2.1, sub_add_cancel _ _, rfl⟩
    simpa [smul_eq_mul] using this
  refine ⟨{
    toFun := ⟨inclusion hPQ, continuous_inclusion hPQ⟩
    invFun := ⟨fun x => ⟨φ (T x) x, hT x⟩,
      (hF.continuous.comp (T.continuous.prodMk continuous_subtype_val)).subtype_mk _⟩
    left_inv := .symm ⟨{
      toFun := fun p => ⟨_, hP' p.2 p.1⟩
      continuous_toFun := (hF.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
        ((T.continuous.comp (continuous_inclusion hPQ)).comp continuous_snd)).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by simp [hF.map_zero])
      map_one_left := fun x => Subtype.ext (by simp [inclusion]) }⟩
    right_inv := .symm ⟨{
      toFun := fun p => ⟨_, hmem p.2 p.1⟩
      continuous_toFun := (hF.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
        (T.continuous.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by simp [hF.map_zero])
      map_one_left := fun x => Subtype.ext (by simp [inclusion]) }⟩ }, fun x => rfl⟩

end FloerAnalysis

end
