/-
Framed closed curves over a plane region and their isotopy classes.
-/
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.Homfly.EmbeddingPath

/-!
# Classes of framed closed curves over a plane region

Disjoint embedded closed curves of period `1` in the thickening of `F`, with nowhere tangent
fields, form a framed link over `F`.  Its class depends only on the framed points, is unchanged
by smooth families and does not see a change of the fields through nowhere tangent ones.

## Main definitions and results

* `SkeinStructure.BandBridge.curveClass F γ f h`: the class.
* `SkeinStructure.BandBridge.curveClass_eq_of_family`: invariance in families.
* `SkeinStructure.BandBridge.curveClass_eq_of_segment`: change of the fields.
* `SkeinStructure.BandBridge.curveClass_eq_of_points`: dependence on the framed points only.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ} {F : Set ℂ}

/-- The curves `γ i` with the fields `f i` as a system of framed closed curves without arcs. -/
def closedCurves (γ f : Fin n → ℝ → R3) : FramedCurves :=
  ⟨0, n, fun i => i.elim0, fun j => (γ j, f j)⟩

/-- The curves are disjoint embedded closed curves with nowhere tangent fields in the thickened
interior of `F`. -/
def IsCurvesIn (F : Set ℂ) (γ f : Fin n → ℝ → R3) : Prop :=
  IsFramed γ f ∧ ∀ i t, γ i t ∈ thickening F

/-- Such curves form a framed link over `F`. -/
theorem IsCurvesIn.isSurfaceTangle {γ f : Fin n → ℝ → R3} (h : IsCurvesIn F γ f) :
    IsSurfaceTangle F ∅ ∅ (closedCurves γ f) := by
  refine ⟨fun i => i.elim0, fun j => ⟨h.1.contDiff j, h.1.contDiff_field j, h.1.periodic j,
    h.1.periodic_field j, fun t => ⟨h.1.deriv_ne j t, fun a ha => ?_⟩⟩, fun i => i.elim0,
    fun j j' t ht t' ht' hjj => ?_, fun i => i.elim0, fun i => i.elim0, fun j t => h.2 j t,
    (range_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))).trans (image_empty _).symm,
    (range_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))).trans (image_empty _).symm,
    fun i => i.elim0⟩
  · exact (LinearIndependent.pair_iff' (h.1.deriv_ne j t)).1 (h.1.indep j t) a ha.symm
  · obtain ⟨hij, k, hk⟩ := h.1.inj j j' t t' hjj
    have hlt : |(k : ℝ)| < 1 := by
      rw [← hk, abs_lt]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [Int.cast_zero, sub_eq_zero] at hk
    exact ⟨hij, hk⟩

/-- The isotopy class over `F` of the framed closed curves. -/
def curveClass (F : Set ℂ) (γ f : Fin n → ℝ → R3) (h : IsCurvesIn F γ f) :
    Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) :=
  Quot.mk _ ⟨closedCurves γ f, h.isSurfaceTangle⟩

/-- The framed points of framed closed curves. -/
theorem points_closedCurves (γ f : Fin n → ℝ → R3) :
    (closedCurves γ f).points = ⋃ j, framedPointsOn (γ j) (f j) univ := by
  show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin n, framedPointsOn (γ j) (f j) univ) = _
  rw [iUnion_of_empty, empty_union]

/-- The class depends on the framed points only. -/
theorem curveClass_eq_of_points {γ f : Fin n → ℝ → R3} {γ' f' : Fin m → ℝ → R3}
    {h : IsCurvesIn F γ f} {h' : IsCurvesIn F γ' f'}
    (e : (⋃ j, framedPointsOn (γ j) (f j) univ) = ⋃ j, framedPointsOn (γ' j) (f' j) univ) :
    curveClass F γ f h = curveClass F γ' f' h' :=
  IsSurfaceTangle.mk_eq_of_points_eq _ _
    ((points_closedCurves γ f).trans (e.trans (points_closedCurves γ' f').symm))

/-- Equal curves with equal fields have one class. -/
theorem curveClass_congr {γ f γ' f' : Fin n → ℝ → R3} {h : IsCurvesIn F γ f}
    {h' : IsCurvesIn F γ' f'} (e : γ = γ') (e' : f = f') :
    curveClass F γ f h = curveClass F γ' f' h' := by
  subst e e'; rfl

/-- A renumbering does not change the class. -/
theorem curveClass_reindex {γ f : Fin n → ℝ → R3} {γ' f' : Fin m → ℝ → R3}
    {h : IsCurvesIn F γ f} {h' : IsCurvesIn F γ' f'} (σ : Fin n ≃ Fin m)
    (e : ∀ i, γ' (σ i) = γ i) (e' : ∀ i, f' (σ i) = f i) :
    curveClass F γ f h = curveClass F γ' f' h' :=
  curveClass_eq_of_points (iUnion_congr_of_surjective σ σ.surjective fun i => by rw [e, e'])

/-- A smooth family of framed closed curves over `F` keeps the class. -/
theorem curveClass_eq_of_family {γ f γ' f' : Fin n → ℝ → R3} (h : IsCurvesIn F γ f)
    (h' : IsCurvesIn F γ' f') (C V : ℝ → Fin n → ℝ → R3)
    (hC : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 i p.2)
    (hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2)
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, IsCurvesIn F (C u) (V u))
    (h0 : C 0 = γ) (hv0 : V 0 = f) (h1 : C 1 = γ') (hv1 : V 1 = f') :
    curveClass F γ f h = curveClass F γ' f' h' := by
  refine Quot.sound ⟨0, n, fun _ i => i.elim0, fun _ i => i.elim0, C, V, fun i => i.elim0,
    fun j => ⟨hC j, hV j⟩, fun u hu' => ?_, ?_, ?_⟩
  · have e : closedCurves (C u) (V u) =
        ⟨0, n, fun i => (i.elim0, i.elim0), fun j => (C u j, V u j)⟩ :=
      congrArg (fun g => (⟨0, n, g, fun j => (C u j, V u j)⟩ : FramedCurves))
        (funext fun i => i.elim0)
    exact e ▸ (hu u hu').isSurfaceTangle
  · subst h0 hv0
    show _ = (closedCurves (C 0) (V 0)).points
    rw [points_closedCurves]
    show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin n, framedPointsOn (C 0 j) (V 0 j) univ) = _
    rw [iUnion_of_empty, empty_union]
  · subst h1 hv1
    show _ = (closedCurves (C 1) (V 1)).points
    rw [points_closedCurves]
    show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin n, framedPointsOn (C 1 j) (V 1 j) univ) = _
    rw [iUnion_of_empty, empty_union]

/-- Fields joined by segments of nowhere tangent fields give one class. -/
theorem curveClass_eq_of_segment {γ f g : Fin n → ℝ → R3} (h : IsCurvesIn F γ f)
    (h' : IsCurvesIn F γ g)
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      LinearIndependent ℝ ![deriv (γ i) t, (1 - u) • f i t + u • g i t]) :
    curveClass F γ f h = curveClass F γ g h' := by
  refine curveClass_eq_of_family h h' (fun _ => γ) (fun u i t => (1 - u) • f i t + u • g i t)
    (fun i => (h.1.contDiff i).comp contDiff_snd)
    (fun i => ((contDiff_const.sub contDiff_fst).smul
        ((h.1.contDiff_field i).comp contDiff_snd)).add
      (contDiff_fst.smul ((h'.1.contDiff_field i).comp contDiff_snd)))
    (fun u hu => ⟨⟨h.1.contDiff,
      fun i => ((h.1.contDiff_field i).const_smul _).add ((h'.1.contDiff_field i).const_smul _),
      h.1.periodic, fun i t => by simp [h.1.periodic_field i t, h'.1.periodic_field i t],
      h.1.inj, hs u hu⟩, h.2⟩) rfl ?_ rfl ?_ <;> funext i t <;> simp

end SkeinStructure.BandBridge
