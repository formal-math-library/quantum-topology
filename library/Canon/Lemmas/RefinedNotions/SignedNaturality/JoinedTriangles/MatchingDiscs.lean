/-
Static representatives of discs with the frame of a static triangle at a corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerAgree
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.StaticFrames

/-!
# Discs that meet a triangle at a corner

Every class of discs that begins or ends at a corner of a static triangle has a representative that
stands still and meets the triangle there with the same frame.

## Main results

* `RefinedNotions.exists_disc_first`, `RefinedNotions.exists_disc_last`: discs with given frames.
* `RefinedNotions.exists_matching_first`, `RefinedNotions.exists_matching_second`,
  `RefinedNotions.exists_matching_third`: the representatives at the three corners.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs SeidelSmith
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleStatic cornerRep)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

section Disc

variable {Tα Tβ : Set X} {x y z w : X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {φ₀ : WhitneyClass Tα Tβ z w} {q : StripRep d X} {t : ℝ}

/-- A class of discs has a representative that stands still, with the frame at the last end that
another disc has at a time at which it stands there. -/
theorem exists_disc_last (h : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x y)
    (hq : q.IsOver φ₀) (hm : ∀ s ∈ Icc (0 : ℝ) 1, q.map (s, t) = y) (R₀ : ℝ) :
    ∃ (r : StripRep d X) (R : ℝ), R₀ ≤ R ∧ r.IsOver φ ∧ r.IsStaticBeyond R ∧
      ∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, R) = q.frame (u, t) := by
  obtain ⟨r₀, R₁, hR₁, hr₀, hend⟩ := h.exists_isOver_still hα hβ hJ hx hy φ
  obtain ⟨l₁, l₂, l₃, l₄⟩ := frame_of_map_eq hq hm
  obtain ⟨r, hr, hst, hfr⟩ := exists_isStaticBeyond_last hr₀ (hR₁.trans (le_max_right R₀ R₁))
    (fun p hp => ⟨fun ht => (hend p hp).1 (ht.trans (neg_le_neg (le_max_right _ _))),
      fun ht => (hend p hp).2 ((le_max_right _ _).trans ht)⟩) l₁ l₂ l₃ l₄
  exact ⟨r, _, (le_max_left R₀ R₁).trans (le_add_of_nonneg_right zero_le_one), hr, hst, hfr⟩

/-- The same at the first end. -/
theorem exists_disc_first (h : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x y)
    (hq : q.IsOver φ₀) (hm : ∀ s ∈ Icc (0 : ℝ) 1, q.map (s, t) = x) (R₀ : ℝ) :
    ∃ (r : StripRep d X) (R : ℝ), R₀ ≤ R ∧ r.IsOver φ ∧ r.IsStaticBeyond R ∧
      ∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, -R) = q.frame (u, t) := by
  obtain ⟨r₀, R₁, hR₁, hr₀, hend⟩ := h.exists_isOver_still hα hβ hJ hx hy φ
  obtain ⟨l₁, l₂, l₃, l₄⟩ := frame_of_map_eq hq hm
  obtain ⟨r, hr, hst, hfr⟩ := exists_isStaticBeyond hr₀ (hR₁.trans (le_max_right R₀ R₁))
    (fun p hp => ⟨fun ht => (hend p hp).1 (ht.trans (neg_le_neg (le_max_right _ _))),
      fun ht => (hend p hp).2 ((le_max_right _ _).trans ht)⟩) l₁ l₂ l₃ l₄
  exact ⟨r, _, (le_max_left R₀ R₁).trans (le_add_of_nonneg_right zero_le_one), hr, hst,
    fun u hu => (hfr u hu).1⟩

end Disc

variable {Tα Tβ Tγ : Set X} {x x' y y' v v' : X} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {J Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R₀ : ℝ}

/-- **A disc that ends at the first corner** of a static triangle meets it there with its frame. -/
theorem exists_matching_first (h : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hJ : IsTamedPath Tα Tβ J) (hx : x' ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x' x) (hr : IsOverTriangle r K ψ)
    (hst : ∀ R ≥ R₀, IsTriangleStatic r K Jab Jbc Jac R) :
    ∃ (r' : StripRep d X) (R : ℝ), R₀ ≤ R ∧ r'.IsOver φ ∧ r'.IsStaticBeyond R ∧
      ∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, R) = r.frame (u, -R) := by
  have h₀ := hst R₀ le_rfl
  have h1 : 1 ≤ R₀ := h₀.1
  obtain ⟨φl, hφl⟩ := exists_isOver_leftFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hl : ∀ s : ℝ, leftFold (1 / 4) (s, -R₀) = (s, -R₀) := fun s =>
    (leftFold_eq (by norm_num) (by norm_num) _).1 (Or.inl (by show -R₀ ≤ _; linarith))
  obtain ⟨r', R, hR, hr', hst', hfr⟩ := exists_disc_last h hα hβ hJ hx
    (mem_inter_of_isOverTriangle hr).1 φ hφl (t := -R₀) (fun s hs => (congrArg r.map (hl s)).trans
      (map_eq_of_isTriangleStatic hr h₀ ⟨s, hs⟩ le_rfl).1) R₀
  exact ⟨r', R, hR, hr', hst', fun u hu => ((hfr u hu).trans (congrArg r.frame (hl u))).trans
    (h₀.2 u hu (-R) (neg_le_neg hR)).1.2.1.symm⟩

/-- **A disc that begins at the last corner** of a static triangle meets it there with its frame. -/
theorem exists_matching_third (h : IsStraightPair (d := d) Tα Tγ) (hα : IsClosed Tα)
    (hγ : IsClosed Tγ) (hJ : IsTamedPath Tα Tγ J) (hv : v' ∈ Tα ∩ Tγ)
    (φ : WhitneyClass Tα Tγ v v') (hr : IsOverTriangle r K ψ)
    (hst : ∀ R ≥ R₀, IsTriangleStatic r K Jab Jbc Jac R) :
    ∃ (r' : StripRep d X) (R : ℝ), R₀ ≤ R ∧ r'.IsOver φ ∧ r'.IsStaticBeyond R ∧
      ∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, R) = r'.frame (u, -R) := by
  have h₀ := hst R₀ le_rfl
  have h1 : 1 ≤ R₀ := h₀.1
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hl : ∀ s : ℝ, rightFold (1 / 4) (s, R₀) = (s, R₀) := fun s =>
    (rightFold_eq (by norm_num) (by norm_num) _).1 (Or.inl (by show _ ≤ R₀; linarith))
  obtain ⟨r', R, hR, hr', hst', hfr⟩ := exists_disc_first h hα hγ hJ
    (mem_inter_of_isOverTriangle hr).2.2 hv φ hφr (t := R₀) (fun s hs => (congrArg r.map
      (hl s)).trans (by simpa using (map_eq_of_isTriangleStatic hr h₀ ⟨s, hs⟩ le_rfl).2.1)) R₀
  exact ⟨r', R, hR, hr', hst', fun u hu => (by
    simpa using (h₀.2 u hu (-R) (neg_le_neg hR)).2.1.2.1 : r.frame (u, R) = r.frame (u, R₀)).trans
      ((hfr u hu).trans (congrArg r.frame (hl u))).symm⟩

/-- **A disc that ends at the middle corner** of a static triangle meets it there with its frame. -/
theorem exists_matching_second (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (h : IsStraightPair (d := d) Tβ Tγ) (hβ : IsClosed Tβ) (hγ : IsClosed Tγ)
    (hJ : IsTamedPath Tβ Tγ J) (hy : y' ∈ Tβ ∩ Tγ) (φ : WhitneyClass Tβ Tγ y' y)
    (hr : IsOverTriangle r K ψ) (hst : ∀ R ≥ R₀, IsTriangleStatic r K Jab Jbc Jac R) :
    ∃ (r' : StripRep d X) (R : ℝ), R₀ ≤ R ∧ r'.IsOver φ ∧ r'.IsStaticBeyond R ∧
      ∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, R) = (cornerRep r K).frame (u, -R) := by
  obtain ⟨M, hRM, hM2⟩ : ∃ M, R₀ ≤ M ∧ 2 ≤ M := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h₀ := hst M hRM
  obtain ⟨φc, hφc⟩ := hK.exists_isOver_cornerFold hr
  have hl : ∀ s : ℝ, cornerFold (s, -M) = (s, -M) := fun s =>
    Prod.ext rfl (foldTime_of_le one_pos (by linarith))
  obtain ⟨r', R, hR, hr', hst', hfr⟩ := exists_disc_last h hβ hγ hJ hy
    (mem_inter_of_isOverTriangle hr).2.1 φ hφc (t := -M) (fun s hs => (congrArg (cornerRep r K).map
      (hl s)).trans (map_eq_of_isTriangleStatic hr h₀ ⟨s, hs⟩ le_rfl).2.2) M
  exact ⟨r', R, hRM.trans hR, hr', hst', fun u hu => ((hfr u hu).trans
    (congrArg (cornerRep r K).frame (hl u))).trans
      (h₀.2 u hu (-R) (neg_le_neg hR)).2.2.2.1.symm⟩

end RefinedNotions

end
