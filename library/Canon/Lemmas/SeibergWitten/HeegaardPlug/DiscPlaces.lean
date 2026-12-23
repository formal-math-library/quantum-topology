/-
The places of a wide strip where the tuples of a disc are not simple.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.BadPoints
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeOverlap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale

/-!
# The bad places of a wide strip

A holomorphic disc has finitely many places where its tuples are not simple, or contain the
basepoint. We look at them on the wide strips of the disc.

## Main result

* `SeibergWitten.HeegaardPlug.holds_exists_finite_places`: there are finitely many such places, far
  from the edges and from the clocks, and they have small closed neighbourhoods.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The bad places of the wide strip of a disc**, where its tuples are not simple or contain the
basepoint, are in a finite set far from the edges and from the clocks of the disc, and in the
interiors of small closed neighbourhoods of this set. -/
theorem holds_exists_finite_places (hD : IsPlugDiagram a b c T)
    (hA : IsAligning F w A P ν ε δ δ₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {m : ℕ}
    (D : RegularDisc p a b (c.symm 0) x y u m) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ μ _} _ _ _ =>
      let q (ζ : ℂ) := stripForm u (ζ.re, ζ.im)
      ∃ Z₁ : Set ℂ, Z₁.Finite ∧ (∀ z ∈ Z₁, z.re ∈ Icc (ε n * δ n / 5) (1 - ε n * δ n / 5)) ∧
        (∀ C : StripClock q (c.symm '' closedBall 0 1), ∃ t > 0, Disjoint ((fun ζ : ℂ =>
          (-μ / (1 - 2 * ε n) : ℝ) + ((1 - 2 * ε n + 2 * μ) / (1 - 2 * ε n) : ℝ) * ζ) ''
            (tsupport C.re ×ℂ tsupport C.im)) (thickening t Z₁)) ∧
        ∀ t > 0, ∃ Z ⊆ thickening t Z₁, IsClosed Z ∧
          (∀ z ∈ Z, z.re ∈ Icc (ε n * δ n / 10) (1 - ε n * δ n / 10)) ∧
          ∀ z : ℂ, discPlace (ε n) μ z ∈ verticalStrip 0 1 →
            ¬((points (q (discPlace (ε n) μ z))).Nodup ∧
              c.symm 0 ∉ points (q (discPlace (ε n) μ z))) → z ∈ interior Z := by
  -- the places of the disc
  let q (ζ : ℂ) := stripForm u (ζ.re, ζ.im)
  set B := {ζ ∈ verticalStrip 0 1 | ¬((points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ))}
  have hB : B.Finite := by
    have h0 : c.symm 0 ∈ c.symm '' closedBall 0 2 := mem_image_of_mem _ (by simp)
    obtain ⟨Z, hZ, -, h1⟩ := exists_finite_forall_nodup hD.isCurveFamily_lower
      hD.isCurveFamily_upper D.isWhitneyDisk D.isHolomorphicDisk (z := c.symm 0) fun i hi =>
        hi.elim (fun h => disjoint_left.1 (hD.disjoint_lower i) h h0)
          fun h => disjoint_left.1 (hD.disjoint_upper i) h h0
    refine (hZ.preimage (f := fun ζ : ℂ => (ζ.re, ζ.im)) fun ζ _ ξ _ h => Complex.ext
      (congrArg Prod.fst h) (congrArg Prod.snd h)).subset fun ζ hζ => ?_
    exact not_not.1 fun h => hζ.2 (h1 ζ hζ.1 h)
  obtain ⟨k, hk, hk0⟩ : ∃ k : ℝ, (∀ ζ ∈ B, ζ.re ∈ Icc k (1 - k)) ∧ 0 < k := by
    refine (((eventually_all_finite hB).2 fun ζ hζ => ?_).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have h1 : 0 < ζ.re ∧ ζ.re < 1 := hζ.1
    filter_upwards [Ioo_mem_nhdsGT (lt_min h1.1 (sub_pos.2 h1.2))] with k hk
    have h2 := lt_min_iff.1 hk.2
    exact ⟨h2.1.le, by linarith [h2.2]⟩
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ hH _ _ => ?_⟩
  have hεδ : ∀ᶠ n in atTop, ε n * δ n < k ∧ ε n < 1 / 4 :=
    ((by simpa using hA.tendsto.mul hA.tendsto_right : Tendsto (fun n => ε n * δ n) atTop
      (𝓝 0)).eventually_lt_const hk0).and (hA.tendsto.eventually_lt_const (by norm_num))
  filter_upwards [hεδ] with n ⟨hn, hε⟩
  refine .of_forall fun _ => .of_forall fun _ H' _ _ => .of_forall fun _ => .of_forall fun _ => ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < k / 4 by positivity)] with μ hμ N _
  have hε0 := hA.pos_left n
  have hc₁ : 0 < 1 - 2 * ε n := by linarith
  have hc₂ : 0 < 1 - 2 * ε n + 2 * μ := by linarith [hμ.1]
  have hZ : (discPlace (ε n) μ ⁻¹' B).Finite := hB.preimage fun z _ z' _ h => by
    rw [← add_mul_discPlace hc₁.ne' hc₂.ne' z, h, add_mul_discPlace hc₁.ne' hc₂.ne']
  have hZk (z : ℂ) (hz : discPlace (ε n) μ z ∈ B) : z.re ∈ Icc (k / 2) (1 - k / 2) := by
    have h1 := hk _ hz
    rw [re_discPlace, mem_Icc, le_div_iff₀ hc₂, div_le_iff₀ hc₂] at h1
    constructor
    · nlinarith [h1.1, hμ.1, hμ.2]
    · nlinarith [h1.2, hμ.1, hμ.2]
  refine ⟨_, hZ, fun z hz => ?_, fun C => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := hZk z hz
    constructor <;> linarith
  · -- the clocks
    have h := C.isStripClock
    have h1 : IsCompact (tsupport C.re ×ℂ tsupport C.im) := (isCompact_Icc.of_isClosed_subset
      (isClosed_tsupport _) (h.tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm
        h.hasCompactSupport
    set f := fun ζ : ℂ =>
      (-μ / (1 - 2 * ε n) : ℝ) + ((1 - 2 * ε n + 2 * μ) / (1 - 2 * ε n) : ℝ) * ζ
    have h2 : Disjoint (f '' (tsupport C.re ×ℂ tsupport C.im)) (discPlace (ε n) μ ⁻¹' B) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨ζ, ⟨h2, h3⟩, rfl⟩ h4
      rw [mem_preimage, discPlace_add_mul hc₁.ne' hc₂.ne'] at h4
      exact h4.2 ⟨h.nodup ζ h2 h3, fun h0 => h.notMem ζ h2 h3 _ h0 (mem_image_of_mem _ (by simp))⟩
    obtain ⟨t, ht, h3⟩ := h2.exists_thickenings (h1.image (by fun_prop)) hZ.isClosed
    exact ⟨t, ht, h3.mono_left (self_subset_thickening ht _)⟩
  · -- the neighbourhoods
    have h0 : 0 < min (t / 2) (k / 4) := lt_min (half_pos ht) (by linarith)
    refine ⟨cthickening (min (t / 2) (k / 4)) (discPlace (ε n) μ ⁻¹' B),
      cthickening_subset_thickening' ht ((min_le_left _ _).trans_lt (half_lt_self ht)) _,
      isClosed_cthickening, fun z hz => ?_, fun z h1 h2 =>
        interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening
          (self_subset_thickening h0 _ ⟨h1, h2⟩)⟩
    rw [hZ.isCompact.cthickening_eq_biUnion_closedBall h0.le] at hz
    obtain ⟨z₀, hz₀, hz⟩ := mem_iUnion₂.1 hz
    have h1 := (abs_re_le_norm (z - z₀)).trans
      ((mem_closedBall_iff_norm.1 hz).trans (min_le_right _ _))
    rw [sub_re, abs_le] at h1
    constructor <;> linarith [(hZk z₀ hz₀).1, (hZk z₀ hz₀).2]

end SeibergWitten.HeegaardPlug
