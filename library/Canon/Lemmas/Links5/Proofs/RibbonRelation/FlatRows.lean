/-
The framings of two straight rows put into the plane of the drawing.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SlabPersist
import Canon.Lemmas.Links5.Proofs.RibbonRelation.FlatRow
import Canon.Lemmas.Links5.Proofs.RibbonRelation.GlueCube
import Canon.Lemmas.Links5.Proofs.RibbonRelation.SameRow

/-!
# Two rows with framings in the plane

The framings of the rows below and above the cube of a chart can be put into the plane of the
drawing near the cube, without any other change.

## Main results

* `Links5.RibbonRelation.exists_flatRows`
-/

universe u v w

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph ManifoldOrientation TangleEnd)
open Canon.Skein (IsPositiveEmbedding IsStraightRow RibbonPicture RibbonPoint columnBox
  columnBox_subset)
open RibbonSkein.OtherBridge

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {δ a b : ℝ}
  {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M} {s t : List (TangleEnd κ)}

omit [FiniteDimensional ℝ E] in
/-- Straight rows do not depend on how the framings leave the plane. -/
theorem isNestRow_of_flatten_eq (h : IsNestRow φ T s a b)
    (e : flatten (spacePicture φ T') = flatten (spacePicture φ T)) : IsNestRow φ T' s a b := by
  unfold IsNestRow slabPicture at h ⊢
  rwa [flatten_restrict, e, ← flatten_restrict]

/-- Keeping off the sides does not depend on the framings. -/
theorem keepsOffSides_of_flatten_eq (hφ : IsPositiveEmbedding o φ) (h : KeepsOffSides φ δ T.1)
    (hc : (RibbonPicture.ofGraph T'.1).coupons = (RibbonPicture.ofGraph T.1).coupons)
    (e : flatten (spacePicture φ T') = flatten (spacePicture φ T)) : KeepsOffSides φ δ T'.1 := by
  refine h.of_subset h (fun z ⟨d, hd, hdz⟩ => .inl ?_) (by rw [hc, union_self])
  obtain ⟨d₀, rfl, rfl⟩ := exists_mapPoint hφ ((isDirected_ofGraph T'.1).proj d hd) hdz.symm
  obtain ⟨d₁, hd₁, he⟩ := (congrArg RibbonPicture.ribbons e).subset ⟨d₀, hd, rfl⟩
  exact ⟨mapPoint φ d₁, hd₁, (congrArg (fun d => φ (RibbonPoint.framed d).proj) he :)⟩

omit [FiniteDimensional ℝ E] in
/-- Coupons are shown in the embedded space when those of a graph with the same coupons are. -/
theorem couponsShown_of_coupons_eq {C : Set (EuclideanSpace ℝ (Fin 3))} (h : CouponsShown φ T C)
    (hc : (RibbonPicture.ofGraph T'.1).coupons = (RibbonPicture.ofGraph T.1).coupons) :
    CouponsShown φ T' C := by
  intro c p hp hm p' hp'
  obtain ⟨k, hk⟩ := hc.subset ⟨c, rfl⟩
  have e : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon k p = T'.1.coupon c p := fun p hp =>
    congrFun (congrArg Prod.fst hk) ⟨p, hp⟩
  exact e p' hp' ▸ h k p hp (e p hp ▸ hm) p' hp'

/-- **The framings of two rows can be put into the plane** near the cube. -/
theorem exists_flatRows [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (hs : IsNestRow φ T s (-(1 + 1 / 3)) 0) (ht : IsNestRow φ T t (2 / 3) (1 + 1 / 3))
    (hc : CouponsShown φ T (columnBox (-(1 + 1 / 3)) (1 + 1 / 3)))
    (hk : KeepsOffSides φ (1 / 3) T.1) :
    ∃ T₂ : ClosedEmbeddedRibbonGraph κ Coupon I M,
      (RibbonPicture.ofGraph T₂.1).restrict (φ '' columnBox (-(1 + 1 / 3)) (1 + 1 / 3))ᶜ =
        (RibbonPicture.ofGraph T.1).restrict (φ '' columnBox (-(1 + 1 / 3)) (1 + 1 / 3))ᶜ ∧
      KeepsOffSides φ (1 / 3) T₂.1 ∧
      IsNestRow φ T₂ s (-(1 + 1 / 3)) 0 ∧ IsNestRow φ T₂ t (2 / 3) (1 + 1 / 3) ∧
      IsStraightRow (spacePicture φ T₂) s (fun k => nestPlace k) (-(1 + 1 / 6)) (-1) ∧
      IsStraightRow (spacePicture φ T₂) t (fun k => nestPlace k) 1 (1 + 1 / 6) := by
  have hlo : columnBox (-(1 + 1 / 3)) 0 ⊆ columnBox (-(1 + 1 / 3)) (1 + 1 / 3) :=
    columnBox_subset le_rfl (by norm_num)
  have hhi : columnBox (2 / 3) (1 + 1 / 3) ⊆ columnBox (-(1 + 1 / 3)) (1 + 1 / 3) :=
    columnBox_subset (by norm_num) le_rfl
  obtain ⟨T₁, hc₁, hout₁, hf₁, hrow₁⟩ := exists_flatRow hφ hs (hc.mono hlo)
    (a := -(1 + 1 / 6)) (b := -1) (by norm_num) (by norm_num)
  obtain ⟨T₂, hc₂, hout₂, hf₂, hrow₂⟩ := exists_flatRow hφ (isNestRow_of_flatten_eq ht hf₁)
    ((couponsShown_of_coupons_eq hc hc₁).mono hhi) (a := 1) (b := 1 + 1 / 6) (by norm_num)
    (by norm_num)
  have hf := hf₂.trans hf₁
  refine ⟨T₂, ?_, keepsOffSides_of_flatten_eq hφ hk (hc₂.trans hc₁) hf,
    isNestRow_of_flatten_eq hs hf, isNestRow_of_flatten_eq ht hf, hrow₁.congr ?_, hrow₂⟩
  · have key : ∀ {D : Set (EuclideanSpace ℝ (Fin 3))} {P Q : RibbonPicture κ Coupon I M},
        D ⊆ columnBox (-(1 + 1 / 3)) (1 + 1 / 3) → P.restrict (φ '' D)ᶜ = Q.restrict (φ '' D)ᶜ →
          P.restrict (φ '' columnBox (-(1 + 1 / 3)) (1 + 1 / 3))ᶜ =
            Q.restrict (φ '' columnBox (-(1 + 1 / 3)) (1 + 1 / 3))ᶜ := fun hD h => by
      rw [← RibbonPicture.restrict_restrict _ (compl_subset_compl.2 (image_mono hD)), h,
        RibbonPicture.restrict_restrict _ (compl_subset_compl.2 (image_mono hD))]
    exact (key hhi hout₂).trans (key hlo hout₁)
  · have hdis : ∀ z ∈ columnBox (-(1 + 1 / 6)) (-1), z ∉ columnBox (2 / 3) (1 + 1 / 3) :=
      fun z hz hz' => by linarith [hz.2.2.2, hz'.2.2.1]
    exact restrict_spacePicture_eq_of_restrict_eq hφ hout₂ (fun q hq hq' => absurd hq' (hdis q hq))
      (fun c ⟨_, p, hp⟩ => ⟨p, hdis _ hp⟩) fun c ⟨_, p, hp⟩ => ⟨p, hdis _ hp⟩

end Links5.RibbonRelation

end
