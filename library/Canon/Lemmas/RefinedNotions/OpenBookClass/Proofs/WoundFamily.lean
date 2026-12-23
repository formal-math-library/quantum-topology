/-
Thin circles of discs of the tunnels of a book are wound below the page.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LowerWinding
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinFamily

/-!
# Thin circles are wound below the page

Circles of discs of the tunnels of a book are transverse to the curves of the frame.  If they are
thin and in general position, an isotopy below the page gives them tips of fingers at a point of the
longitude.

## Main results

* `RefinedNotions.OpenBookClass.crosses_lower_of_isDiscFamily`,
  `RefinedNotions.OpenBookClass.crosses_core_of_isDiscFamily`: the circles are transverse to the
  curves of the frame.
* `RefinedNotions.OpenBookClass.IsThinFamily.exists_isotopy_hasTips`: thin circles are wound.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
  {h x : Fin B.number → ℝ}

/-- Circles of discs of the tunnels are transverse to the lower circles. -/
theorem crosses_lower_of_isDiscFamily (H : IsDiscFamily F V T h x) : Crosses F.lower V := by
  refine fun i j s t e => ?_
  induction j using Fin.lastCases with
  | last =>
    rw [H.last_eq] at e ⊢
    exact F.im_lower_graph_ne_zero F.μ contDiff_const (fun _ => rfl) (by norm_num [abs_lt]) e
  | cast j =>
    exact MOV.crosses_symm (a := fun _ => V j.castSucc) (fun _ => H.crosses_lower j) i i s t e

/-- The circle parallel to the meridian misses the cores. -/
theorem disjoint_last_core (H : IsDiscFamily F V T h x) (j : Fin (B.number + 1)) :
    Disjoint (range (V (Fin.last B.number))) (range (F.core j)) := by
  rw [disjoint_left, H.last_eq]
  rintro _ ⟨u, rfl⟩ ⟨v, e⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective v
  have h1 : F.band j (r, 0) = F.band F.μ (s, 1 / 64) :=
    ((Manifold.circleDescent_exp ((F.isBand j).periodic_graph fun _ => rfl) r).symm.trans e).trans
      (Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s)
  obtain rfl := F.band_disjoint _ _ (r, 0) (s, 1 / 64) (by norm_num) (by norm_num [abs_lt]) h1
  exact absurd ((F.isBand _).injective _ _ (by norm_num) (by norm_num [abs_lt]) h1).1 (by norm_num)

/-- Circles of discs of the tunnels are transverse to the cores. -/
theorem crosses_core_of_isDiscFamily (H : IsDiscFamily F V T h x) : Crosses V F.core := by
  refine fun i j s t e => ?_
  induction i using Fin.lastCases with
  | last => exact absurd ⟨t, e.symm⟩ (disjoint_left.1 (disjoint_last_core H j) ⟨s, rfl⟩)
  | cast i => exact H.crosses_core i j s t e

/-- **Thin circles are wound below the page.** -/
theorem IsThinFamily.exists_isotopy_hasTips {w : B.Surface} {t τ : Fin (B.number + 1) → ℝ}
    {P : Fin (B.number + 1) → Set ℝ} {r : Fin (B.number + 1) → SignType → ℝ}
    (hV : IsThinFamily F V T h x w t τ P r) (hF : B.IsFrame F) (hw : w ∈ range F.long)
    (hwV : w ∉ circleSet V) {U : Set B.Surface} (hU : IsOpen U) (hwU : w ∈ U) (N : ℕ) :
    ∃ D : AmbientIsotopy 𝓘(ℝ, ℂ)
        ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0}ᶜ ∪ range (V F.μ)),
      Crosses F.lower (fun i => D.map 1 ∘ V i) ∧ Crosses (fun i => D.map 1 ∘ V i) F.core ∧
      Disjoint (circleSet fun i => D.map 1 ∘ V i) (circleSet F.lower ∩ circleSet F.core) ∧
      HasTips (fun i => D.map 1 ∘ V i) F.μ U w N := by
  have hH := hV.toIsDiscFamily
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hno : Disjoint (circleSet V) (circleSet F.lower ∩ circleSet F.core) :=
    disjoint_left.2 fun p hp hp' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp'.1
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp'.2
      induction i using Fin.lastCases with
      | last => exact disjoint_left.1 (disjoint_last_core hH k) hi hk
      | cast i => exact hV.notMem_core i j k p hi hj hk
  have hmeet : ∀ i, i ≠ F.μ → ∃ u, pageAngle ρ (B.inclusion (V i u)) ∈ Ioo (-B.angle) 0 :=
    fun i hi => by
      rw [hT.index_eq] at hi
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      exact ⟨_, hV.angle_bottom j⟩
  obtain ⟨D, hD, hD'⟩ := OpenBookClass.exists_isotopy_hasTips hF hH.isSmoothEmbedding hH.disjoint
    (MOV.crosses_symm (crosses_lower_of_isDiscFamily hH)) (crosses_core_of_isDiscFamily hH) hno
    hV.isPreconnected_bottom hmeet hw hwV hU hwU N
  exact ⟨D, MOV.crosses_symm hD, hD'⟩

end RefinedNotions.OpenBookClass

end
