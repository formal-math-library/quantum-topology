import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartSupport

/-!
# Direct images of crystals from charts

Let a point `b` of a prestack have smooth coproducts with all points. Then crystals on the chart of
`b` have direct images, which change base to the charts of other points. So the direct image of a
crystal with support is zero on charts that do not meet the support.

A map from the top cohomology module of a crystal `F` on the chart to a module with support gives a
map from `F` to such a direct image.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_chartPushforward`: direct images.
* `SatakeTheory.CoarseFunctor.Joint.exists_map_ne_zero_of_chartCohomology`: maps to them.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits Opposite Triangulated
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {b : X.obj}
  (hb : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : b ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hb in
/-- Restriction to the chart of `b` has a right adjoint, and on the chart of another point it is the
direct image from the fibre product. -/
theorem exists_chartPushforward {x c : X.obj} {n : b ⟶ c} {m : x ⟶ c}
    (hc : ∀ {y : X.obj} (f : b ⟶ y) (g : x ⟶ y), ∃! t : c ⟶ y, n ≫ t = f ∧ m ≫ t = g)
    (W : ChartCrystal b) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (toChart b).obj G ⟶ W),
      (∀ N, Function.Bijective fun φ : N ⟶ G => (toChart b).map φ ≫ ε) ∧
      ∀ N : ChartCrystal x, Function.Bijective fun φ : N ⟶ (toChart x).obj G =>
        (chartPull m).map φ ≫ eqToHom (Functor.congr_obj
          ((toChart_chartPull m).trans (toChart_chartPull n).symm) G) ≫ (chartPull n).map ε := by
  have := quasicategory_dgAlgebra k
  have w : deRhamMap (chartMap n) ≫ deRhamMap (elementsProj X (coyoneda.obj (op b))) =
      deRhamMap (chartMap m) ≫ deRhamMap (elementsProj X (coyoneda.obj (op x))) :=
    (deRhamMap_chartMap_comp n).trans (deRhamMap_chartMap_comp m).symm
  exact exists_couniversal_of_leftFibration
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj X _))
    (hasPointwisePushforward_elementsProj X hb)
    (Prestack.isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap
      (isPullback_pointsMap_chartMap hc) w) w) w W

include hb in
/-- The direct image of a crystal on a chart is zero on another chart if the crystal is zero on the
fibre product. -/
theorem isZero_toChart_of_isZero_chartPull {x c : X.obj} {n : b ⟶ c} {m : x ⟶ c}
    (hc : ∀ {y : X.obj} (f : b ⟶ y) (g : x ⟶ y), ∃! t : c ⟶ y, n ≫ t = f ∧ m ≫ t = g)
    {G : StableHomotopy (isStableCategory_qcoh X.deRham)} {W : ChartCrystal b}
    {ε : (toChart b).obj G ⟶ W}
    (hε : ∀ N, Function.Bijective fun φ : N ⟶ G => (toChart b).map φ ≫ ε)
    (hW : IsZero ((chartPull n).obj W)) : IsZero ((toChart x).obj G) := by
  obtain ⟨G', ε', h₁, h₂⟩ := exists_chartPushforward hb hc W
  have h₀ : IsZero ((toChart x).obj G') := (IsZero.iff_id_eq_zero _).2
    ((h₂ ((toChart x).obj G')).1 (hW.eq_of_tgt _ _))
  obtain ⟨φ, hφ⟩ := (hε G').2 ε'
  obtain ⟨ψ, hψ⟩ := (h₁ G).2 ε
  have h : ψ ≫ φ = 𝟙 G := (hε G).1 (by
    simp only at hφ hψ ⊢
    rw [Functor.map_comp, Category.assoc, hφ, hψ, (toChart b).map_id, Category.id_comp])
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← (toChart x).map_id, ← h, Functor.map_comp, h₀.eq_of_tgt ((toChart x).map ψ) 0, zero_comp]

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k (X.p.obj b)] (hl : X.HasInfinitesimalLifting b)
  {t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham))}
  (ht : ∀ n F, t.le n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
    X.HasInfinitesimalLifting w → ∀ m > n, IsZero ((chartCohomology w m).obj F))

include hl hb ht in
/-- A map `r` from the top cohomology of a crystal on a chart to a module supported on the zeros of
an ideal gives a map to a crystal in nonnegative degrees, which is zero on the charts that do not
meet the zeros. -/
theorem exists_map_ne_zero_of_chartCohomology {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hF : t.le 0 F) {I : Ideal (X.p.obj b)}
    {Q : ModuleCat.{u} (differentialOperators k (X.p.obj b))}
    {r : (chartCohomology b 0).obj F ⟶ Q} (hr : r ≠ 0) (hI : ∀ q : Q, ∃ r : ℕ, ∀ f ∈ I ^ r,
      (mulOperator f : differentialOperators k (X.p.obj b)) • q = 0) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham)) (φ : F ⟶ G), φ ≠ 0 ∧ t.ge 0 G ∧
      ∀ {x c : X.obj} {n : b ⟶ c} {m : x ⟶ c},
        (∀ {y : X.obj} (f : b ⟶ y) (g : x ⟶ y), ∃! t : c ⟶ y, n ≫ t = f ∧ m ≫ t = g) →
          I.map (X.p.map n).hom = ⊤ → IsZero ((toChart x).obj G) := by
  have hL (N : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : ℤ) (hN : t.le i N) :
      ((chartComplex b).obj N).IsLE i :=
    (DerivedCategory.isLE_iff _ _).2 fun j hj => (ht i N).1 hN b hl j hj
  have := hL F 0 hF
  obtain ⟨f, hf⟩ := DerivedCategory.exists_map_singleFunctor_of_isLE (L := (chartComplex b).obj F) r
  obtain ⟨e⟩ := nonempty_chartOperators_iso b
  obtain ⟨W, ⟨j⟩⟩ : ∃ W, Nonempty ((chartOperators b).obj W ≅
      (DerivedCategory.singleFunctor _ 0).obj Q) := ⟨_, ⟨(chartOperators b).objObjPreimageIso _⟩⟩
  obtain ⟨f', hf'⟩ := (chartOperators b).map_surjective (e.hom.app F ≫ f ≫ j.inv)
  obtain ⟨c, m, n, -, hc⟩ := hb b
  obtain ⟨G, ε, hε, -⟩ := exists_chartPushforward hb hc W
  obtain ⟨φ, hφ⟩ := (hε F).2 f'
  refine ⟨G, φ, ?_, ?_, fun hc h => isZero_toChart_of_isZero_chartPull hb hc hε
    (isZero_chartPull_of_map_eq_top (fun i q => ?_) h)⟩
  · rintro rfl
    have h₁ : f' = 0 :=
      hφ.symm.trans ((congrArg (· ≫ ε) ((toChart b).map_zero _ _)).trans zero_comp)
    rw [h₁, Functor.map_zero] at hf'
    have h₂ : f = 0 := zero_of_comp_mono j.inv (zero_of_epi_comp (e.hom.app F) hf'.symm)
    rw [h₂, Functor.map_zero, zero_comp] at hf
    exact hr hf.symm
  · refine ((t.isGE_iff_orthogonal (-1) 0 rfl G).2 fun N g hN => (hε N).1 ?_).ge
    have := hL N (-1) hN.le
    have h₀ (u : (toChart b).obj N ⟶ W) : u = 0 :=
      Functor.eq_zero_of_forall_eq_zero (chartOperators b) (e.app N) j (fun v =>
        DerivedCategory.TStructure.t.zero v (-1) 0) u
    exact (h₀ _).trans (h₀ _).symm
  · obtain ⟨r, hr⟩ := DerivedCategory.exists_forall_smul_eq_zero j
      (S := fun r => {a | ∃ f ∈ I ^ r, mulOperator f = a})
        (fun q => (hI q).imp fun r hr _ ⟨f, hf, hfa⟩ => hfa ▸ hr f hf) i q
    exact ⟨r, fun f hf => hr _ ⟨f, hf, rfl⟩⟩

end SatakeTheory.CoarseFunctor.Joint
