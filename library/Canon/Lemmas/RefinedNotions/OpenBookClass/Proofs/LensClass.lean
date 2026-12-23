/-
The class of the disc between the falling and the returning longitude.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Variation
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopSides
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensDomain
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensIndex
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensVariation
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LensUnique

/-!
# The class of a lens

A pointed diagram has the lower circles of a frame and its longitudes, the first of them wound
forth and back.  The disc of a lens leads there from the generator where the wound longitude falls
to the radius to the one where it returns.  Its class has the lens as domain and index one.

## Main results

* `RefinedNotions.OpenBookClass.IsLensDisc.injOn`: lens discs are injective.
* `RefinedNotions.OpenBookClass.exists_isDomain_lens`: the class of a lens and its disc.
-/

open Set Metric Function HeegaardFloer FloerAnalysis FloerAnalysis.Surgery Manifold3
open Complex (I)
open scoped Manifold Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {n k : ℕ} {v : ℝ} {w : ℂ → ℝ × ℝ}

/-- **Lens discs are injective.** -/
theorem IsLensDisc.injOn (hv : v ∈ Ioo (0 : ℝ) n) (hw : IsLensDisc F n v w) :
    InjOn w (ball 0 1) := by
  obtain ⟨w₀, -, hw₀, hb, -⟩ := exists_lensDisc F hv
  obtain ⟨c, hc, hcw⟩ := hw₀.exists_translate hv hw
  have key : ∀ z ∈ ball (0 : ℂ) 1, diskTranslationFun c z ∈ ball (0 : ℂ) 1 ∧
      diskTranslationFun c z * (1 + I * c * z) = z - I * c ∧ w z = w₀ (diskTranslationFun c z) :=
    fun z hz => by
      have hz1 := mem_ball_zero_iff.1 hz
      have h1 := mem_ball_zero_iff.2 (norm_diskTranslationFun_lt hc hz1)
      have h2 : diskTranslationFun c z * (1 + I * c * z) = z - I * c :=
        div_mul_cancel₀ _ (one_add_I_mul_ne_zero hc hz1.le)
      exact ⟨h1, h2, hcw z (ball_subset_closedBall hz) _ (ball_subset_closedBall h1) h2⟩
  intro z hz z' hz' h
  obtain ⟨h1, h2, h3⟩ := key z hz
  obtain ⟨h4, h5, h6⟩ := key z' hz'
  rw [← hb.injOn h1 h4 (h3.symm.trans (h.trans h6))] at h5
  have h7 := one_add_I_mul_ne_zero (c := -c) (by rwa [abs_neg]) (mem_ball_zero_iff.1 h1).le
  refine mul_right_cancel₀ h7 ?_
  push_cast
  linear_combination h5 - h2

/-- The point of the tori on the wound family determines its angles. -/
theorem eq_of_mk_wound {τ τ' : Fin d → Circle}
    (h : SymmetricProductSpace.mk (fun j => F.wound (bumpShift n) j (τ j)) =
      SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ' j)) : τ = τ' := by
  have hc := F.isCurveFamily_wound (isShift_bumpShift n)
  have h1 := eq_of_mk_eq_mk_of_mem hc.disjoint (fun k => mem_range_self (τ k))
    (fun k => mem_range_self (τ' k)) h
  exact funext fun j => hc.injective j (congrFun h1 j)

section Diagram

variable {D : PointedDiagram} {F : WindingFrame D.Surface D.d} (hl : D.lower = F.lower)
  (hu : D.upper = F.wound (bumpShift n)) {σ : Fin D.d → Circle}
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n) {x y : D.Generator}
  (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
  (hy : y.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j))

include hl hu hσ hk

/-- The index of a disc of a lens in the diagram. -/
theorem isMaslovIndex_of_isLensDisc {w : ℂ → ℝ × ℝ} (hw : IsLensDisc F n (F.turnsAt (σ F.μ) k) w)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (huw : ∀ z, u z = SymmetricProductSpace.mk
      (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z))))
    {p q : SymmetricProductSpace D.Surface D.d}
    (hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q u) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hW⟩ :
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q) 1 := by
  have hW' := hw.isWhitneyDisk hσ hk huw
  obtain rfl : p = _ := (hW.1 ⟨-I, by simp⟩ rfl).symm.trans (hW'.1 ⟨-I, by simp⟩ rfl)
  obtain rfl : q = _ := (hW.2.1 ⟨I, by simp⟩ rfl).symm.trans (hW'.2.1 ⟨I, by simp⟩ rfl)
  refine ⟨u, hW, rfl, ?_⟩
  rw [hl, hu]
  exact hw.hasMaslovIndex hσ hk huw

include hx hy in
/-- **The class of the lens.** -/
theorem exists_isDomain_lens :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ
        (lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k)) ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      ∃ (w : ℂ → ℝ × ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        IsLensDisc F n (F.turnsAt (σ F.μ) k) w ∧ (∀ z, u z = SymmetricProductSpace.mk
          (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z)))) ∧
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ := by
  obtain ⟨e, he⟩ := id hσ
  obtain ⟨w, -, hw, hb, -⟩ := exists_lensDisc F (F.turnsAt_mem_Ioo (he F.μ) hk)
  obtain ⟨u, huw, hJ⟩ := hw.exists_disc σ
  have hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
    rw [hx, hy, hl, hu]
    exact hw.isWhitneyDisk hσ hk huw
  refine ⟨Quot.mk _ ⟨u, hW⟩, fun p hp m => ?_, isMaslovIndex_of_isLensDisc hl hu hσ hk hw huw hW,
    w, u, hw, huw, GenericCurves.isAlmostComplexPath_complexStructurePath, hW, rfl, hJ⟩
  have hp' : p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) := by
    rw [← hl, ← hu]
    exact hp
  have h1 : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p
      (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k) p) :=
    ⟨u, hW, rfl, hw.hasMultiplicity hσ hk hb huw hp'⟩
  exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique
    (fun j hj => hp (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
    (fun j hj => hp (Or.inr (mem_iUnion.2 ⟨j, hj⟩))) h h1, fun h => h ▸ h1⟩

end Diagram

end RefinedNotions.OpenBookClass

end
