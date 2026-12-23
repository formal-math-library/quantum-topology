/-
Sections near a rigid one keep its sign for settled families whose equations converge.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledCut
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.ChartLimit
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.NearSign

/-!
# Signs for converging settled families

Let settled families over the triangle, whose rotations are tamed, have in one chart family
coefficients that converge to those of a settled family, and let sections converge to a rigid one of
the limit.  In the end the empty border frames these sections, with the sign of the limit: the sign
moves with the family at the section of the limit, and then along the segment to the other section.

## Main results

* `RefinedNotions.IsChartLimit.eventually_sign_noBorder_eq`: the signs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (PuncturedSections rep)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms)
open FloerTheory.RectangleSigns

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ r : ℝ}

/-- The coefficients along a section are in the end as near as wished. -/
theorem IsChartLimit.eventually_areNearAlong {ι : Type*} {l : Filter ι}
    {K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (h : IsChartLimit Φ ρ K l K₀) {f : ℝ × ℝ → Fin d → ℂ} (hr : r < ρ) (hf : ∀ q, ‖f q‖ ≤ r) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n in l, AreNearAlong Φ f K₀ (K n) δ := by
  filter_upwards [h.close r hr δ hδ] with n hn q hq
  obtain ⟨h₁, h₂, -, h₃⟩ := hn q (Punctured.interior_strip_subset hq) (f q)
    (mem_closedBall_zero_iff.2 (hf q))
  refine ⟨h₁, h₂, le_of_eq_of_le ?_ h₃⟩
  rw [← norm_smul_of_nonneg (Punctured.scale_spec ({0} : Finset ℝ) q).1.le]
  congr 1
  module

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {F : FramedTriple (d := d) Tα Tβ Tγ}

/-- **The signs of sections that converge** to a rigid one. -/
theorem IsChartLimit.eventually_sign_noBorder_eq {ι : Type*} {l : Filter ι}
    {K K' : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (h : IsChartLimit Φ ρ K l K₀) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)
    (ht : IsTriangleSignSystem s sgn) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ) (hv : v ∈ Tα ∩ Tγ)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    {f₀ : ℝ × ℝ → Fin d → ℂ} (hu₀ : IsTriangleSection Φ ρ f₀ u)
    (hK₀ : IsSettledTriangleFamily Tα Tβ Tγ K₀) (hK : ∀ n, IsSettledTriangleFamily Tα Tβ Tγ (K n))
    (hKK' : ∀ n, IsRotatedFamily (K n) (K' n)) (hK' : ∀ n, IsTamedTriangleFamily Tγ Tα Tβ (K' n))
    {ξ₀ : PuncturedSections d isSpaced_zero p} (hf : rep ξ₀ ∈ triangleSections d) (hr : r < ρ)
    (hξ₀ : ∀ q, ‖rep ξ₀ q‖ ≤ r)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K₀) ξ₀))
    {ξ : ι → PuncturedSections d isSpaced_zero p} (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    ∀ᶠ n in l, rep (ξ n) ∈ triangleSections d →
      (noBorder d).IsFraming (triangleOperator (triangleRep Φ (K n) (rep (ξ n))) (K n))
          (triangleSections d) (triangleTargets d) (triangleForms d) ∧
        triangleOrientationSign sgn F x y v (K n) (triangleRep Φ (K n) (rep (ξ n))) (noBorder d) =
          triangleOrientationSign sgn F x y v K₀ (triangleRep Φ K₀ (rep ξ₀)) (noBorder d) := by
  obtain ⟨R', hab₀, hab⟩ := h.exists_isPuncturedCoeff
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := exists_between hr
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the sign at the section of the limit
  obtain ⟨δ, hδ, hnear⟩ := exists_sign_eq_of_near hF ht.isModelSign hK₀ hf
    (hK₀.isOverTriangle_of_section hp hp' hc hab₀ hx hy hv hu hu₀ hf hr fun q _ => hξ₀ q)
    (hK₀.isFraming_noBorder hp hp' hc hab₀ hx hy hv hu hu₀ hF hf ⟨r, hr, hξ₀⟩ hb).1
  -- the values of the sections
  obtain ⟨C, hC0, hC⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  have hsmall : ∀ᶠ n in l, C * ‖ξ n - ξ₀‖ ≤ r₁ - r :=
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hξ).const_mul C :
      Tendsto (fun n => C * ‖ξ n - ξ₀‖) l (𝓝 0)).eventually_le_const (sub_pos.2 hr₁)
  filter_upwards [h.eventually_areNearAlong hr hξ₀ hδ, hsmall, eventually_prod_principal_iff.1
    ((h.comp tendsto_fst).eventually_bijective hp hp' hb hr hξ₀ (tendsto_segment hξ))]
    with n hn hsm hbn hg
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, rep ((1 - t) • ξ₀ + t • ξ n) ∈ triangleSections d ∧
      ∀ q, ‖rep ((1 - t) • ξ₀ + t • ξ n) q‖ ≤ r₁ := fun t ht => by
    have hrep : rep ((1 - t) • ξ₀ + t • ξ n) = (1 - t) • rep ξ₀ + t • rep (ξ n) := by
      funext q; simp
    refine ⟨hrep ▸ (triangleSectionSubmodule d).add_mem ((triangleSectionSubmodule d).smul_mem _ hf)
      ((triangleSectionSubmodule d).smul_mem _ hg), fun q => ?_⟩
    have e : rep ((1 - t) • ξ₀ + t • ξ n) q = rep ξ₀ q + t • rep (ξ n - ξ₀) q := by
      rw [show (1 - t) • ξ₀ + t • ξ n = ξ₀ + t • (ξ n - ξ₀) by module]
      simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    linarith [hξ₀ q, mul_le_of_le_one_left (norm_nonneg (rep (ξ n - ξ₀) q)) ht.2, hC (ξ n - ξ₀) q]
  let S : Icc (0 : ℝ) 1 → ℤ := fun t => triangleOrientationSign sgn F x y v (K n)
    (triangleRep Φ (K n) (rep ((1 - t.1) • ξ₀ + t.1 • ξ n))) (noBorder d)
  have hS : IsLocallyConstant S := (IsLocallyConstant.iff_eventually_eq S).2 fun t => by
    obtain ⟨ε, hε, hloc⟩ := (hK n).exists_sign_near (hKK' n) (hK' n) hF hs hins ht hp hp' hc (hab n)
      hx hy hv hu hu₀ (hseg t t.2).1 hr₁ρ (hseg t t.2).2 (hbn t t.2)
    have hcont : Continuous fun t : Icc (0 : ℝ) 1 => (1 - t.1) • ξ₀ + t.1 • ξ n := by fun_prop
    filter_upwards [(hcont.tendsto t).eventually (closedBall_mem_nhds _ hε)] with t' ht'
    exact (hloc _ (hseg t' t'.2).1 (hseg t' t'.2).2 (mem_closedBall_iff_norm.1 ht')).2
  have h01 := hS.apply_eq_of_preconnectedSpace ⟨1, m1⟩ ⟨0, m0⟩
  have hfr := fun t ht => ((hK n).isFraming_noBorder hp hp' hc (hab n) hx hy hv hu hu₀ hF
    (hseg t ht).1 ⟨r₁, hr₁ρ, (hseg t ht).2⟩ (hbn t ht)).1
  have h0 := hfr 0 m0
  have h1 := hfr 1 m1
  simp only [S, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at h01 h0 h1
  exact ⟨h1, h01.trans (hnear _ (hK n) ((hK n).isOverTriangle_of_section hp hp' hc (hab n) hx hy hv
    hu hu₀ hf hr fun q _ => hξ₀ q) h0 hn)⟩

end RefinedNotions

end
