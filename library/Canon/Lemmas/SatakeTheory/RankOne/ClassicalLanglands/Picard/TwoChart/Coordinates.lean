import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.TwistSpace
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.TorusTorsor.CurveCharts

/-!
# Two charts with étale coordinates

Finitely many closed points of a smooth projective connected curve lie in an affine open with an
étale map to the line. If `U` is one such open and `V` another, containing the points `Z` outside
`U`, then a rational function with poles at `Z` and zeros outside `V` has a regular locus inside
`U` and a non-vanishing locus inside `V`. So the curve has a two-chart cover both whose charts,
and their intersection, have étale coordinates.

## Main results

* `ClassicalLanglands.CurveBridge.exists_isAffineOpen_etale`: étale coordinates at finitely many
  points.
* `ClassicalLanglands.Picard.exists_twoChartCover_etale`: the cover.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial AlgebraicSet CurveField
open ClassicalLanglands.CurveBridge SatakeTheory.RankOne.ClassicalLanglands.CurveBridge

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.CurveBridge

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A coordinate stays étale on an affine open inside its domain. -/
theorem etale_eval₂_map {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {y : Γ(X, U)} (hy : (eval₂RingHom (constants f U) y).Etale) :
    (eval₂RingHom (constants f V) (X.presheaf.map (homOfLE h).op y)).Etale := by
  have e := HasRingHomProperty.appLE @Etale (𝟙 X) inferInstance ⟨U, hU⟩ ⟨V, hV⟩
    (show V ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U from h)
  rw [show Scheme.Hom.appLE (𝟙 X) U V h = X.presheaf.map (homOfLE h).op from
    Category.id_comp _] at e
  have : eval₂RingHom (constants f V) (X.presheaf.map (homOfLE h).op y) =
      (X.presheaf.map (homOfLE h).op).hom.comp (eval₂RingHom (constants f U) y) :=
    Polynomial.ringHom_ext (fun c => by simpa using (map_constants f h c).symm) (by simp)
  rw [this]
  exact RingHom.Etale.stableUnderComposition _ _ hy e

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f]

/-- **Finitely many closed points of a curve lie in an affine open with an étale coordinate.** -/
theorem exists_isAffineOpen_etale (s : Finset (closedPoints X)) :
    ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U ∧ (∀ x ∈ s, x.1 ∈ U) ∧
      ∃ y : Γ(X, U), (eval₂RingHom (constants f U) y).Etale := by
  classical
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨f⟩
  have := CurveBridge.isIntegral f
  have : SmoothOfRelativeDimension 1 (BeilinsonDrinfeldGrassmannian.toBase k X) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : IsProper f := IsSmoothProjectiveCurve.toIsProper
  have : IsSeparated (BeilinsonDrinfeldGrassmannian.toBase k X) :=
    inferInstanceAs (IsSeparated f)
  have : LocallyOfFiniteType (BeilinsonDrinfeldGrassmannian.toBase k X) :=
    inferInstanceAs (LocallyOfFiniteType f)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  choose p hp hsp using
    fun x : X => BeilinsonDrinfeldGrassmannian.exists_rationalPoint_specializes (k := k) x
  let F : Finset {p : Spec (CommRingCat.of k) ⟶ X //
      p ≫ BeilinsonDrinfeldGrassmannian.toBase k X = 𝟙 _} :=
    insert ⟨p (genericPoint X), hp _⟩ (s.image fun x => ⟨p x.1, hp x.1⟩)
  obtain ⟨N, W, y, hW, hy, hF⟩ :=
    BeilinsonDrinfeldGrassmannian.exists_chart_family (k := k) (X := X) F.card
  obtain ⟨h, hmem, -⟩ := hF F (Finset.insert_nonempty _ _) le_rfl
  refine ⟨W h, (hW h).1, (hW h).2, fun x hx => ?_, y h,
    RingHom.Etale.iff_flat_and_formallyUnramified.2 ⟨(hy h).1, (hy h).2, ?_⟩⟩
  · have hpx : p x.1 default = x.1 := (hsp x.1).mem_closed x.2 rfl
    have := (BeilinsonDrinfeldGrassmannian.top_le_preimage_iff _ _).1 (hmem ⟨p x.1, hp x.1⟩
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
    rwa [← hpx]
  · refine RingHom.FinitePresentation.of_finiteType.1
      (RingHom.FiniteType.of_comp_finiteType (f := Polynomial.C) ?_)
    rw [show (eval₂RingHom (constants f (W h)) (y h)).comp Polynomial.C = constants f (W h) from
      RingHom.ext fun c => eval₂_C _ _]
    exact finiteType_constants f (hW h).1

end SatakeTheory.RankOne.ClassicalLanglands.CurveBridge

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard

open _root_.ClassicalLanglands _root_.ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f]

/-- **A curve has a two-chart cover with an étale coordinate on each chart.** -/
theorem exists_twoChartCover_etale :
    ∃ (C : TwoChartCover f) (y₀ : Γ(X, C.U₀)) (y₁ : Γ(X, C.U₁)),
      (eval₂RingHom (constants f C.U₀) y₀).Etale ∧
        (eval₂RingHom (constants f C.U₁) y₁).Etale := by
  classical
  have := CurveBridge.isIntegral f
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨a₀, ha₀⟩ := exists_isClosed_singleton f
  let a : closedPoints X := ⟨a₀, ha₀⟩
  obtain ⟨U, hU, hne, -, y, hy⟩ := exists_isAffineOpen_etale f ∅
  have hfin (W : X.Opens) [Nonempty W] : {x : closedPoints X | x.1 ∉ W}.Finite := by
    refine Set.Finite.subset ((finite_compl_of_nonempty f W ?_).preimage
      Subtype.val_injective.injOn) fun x hx => ⟨trivial, hx⟩
    exact ‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩
  let Z := insert a (hfin U).toFinset
  obtain ⟨V, hV, hne', hZV, y', hy'⟩ := exists_isAffineOpen_etale f Z
  obtain ⟨t, ht0, ht⟩ := CurveBridge.exists_ord_eq f (Z ∪ (hfin V).toFinset)
    fun x => if x ∈ Z then -1 else 1
  have htZ {x : closedPoints X} (hx : x ∈ Z) : ord (toPlace f x) t = -1 :=
    (ht x (Finset.mem_union_left _ hx)).trans (if_pos hx)
  have htV {x : closedPoints X} (hx : x.1 ∉ V) : ord (toPlace f x) t = 1 :=
    (ht x (Finset.mem_union_right _ ((hfin V).mem_toFinset.2 hx))).trans
      (if_neg fun h => hx (hZV x h))
  have htr : Transcendental k t := fun h => by
    obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible k
      (minpoly.irreducible h.isIntegral))
    have := htZ (Finset.mem_insert_self a _)
    rw [← hc, CurveField.ord_algebraMap] at this
    omega
  obtain ⟨C, hC₀, hC₁⟩ := exists_twoChartCover_regular_iff f htr
  have hgen (W : X.Opens) [Nonempty W] : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.2).2
      (by simpa using ‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩)
  have h₀ : C.U₀ ≤ U := fun x hx => by
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact hgen U
    · by_contra hxU
      have := (mem_ring_iff _ ht0).1 ((hC₀ ⟨x, hcl⟩).1 hx)
      rw [htZ (Finset.mem_insert_of_mem ((hfin U).mem_toFinset.2 hxU))] at this
      omega
  have h₁ : C.U₁ ≤ V := fun x hx => by
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact hgen V
    · by_contra hxV
      have := (mem_ring_iff _ (inv_ne_zero ht0)).1 ((hC₁ ⟨x, hcl⟩).1 hx)
      rw [ord_inv, htV (x := ⟨x, hcl⟩) hxV] at this
      omega
  exact ⟨C, _, _, etale_eval₂_map f hU C.isAffineOpen₀ h₀ hy,
    etale_eval₂_map f hV C.isAffineOpen₁ h₁ hy'⟩

end SatakeTheory.RankOne.ClassicalLanglands.Picard

end
