import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart

/-!
# Charts of the stack of bundles

Bundles on a curve are the families of torsors on the two charts of a cover. So a smooth chart of
the prestack of these families is one of the stack of bundles.

## Main results

* `SatakeTheory.CoarseFunctor.exists_bundleScaling`: actions of the multiplicative group on families
  are actions on bundles.
* `SatakeTheory.CoarseFunctor.exists_bundleSliceChart`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (chartFamilies)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **Actions of the multiplicative group** on families of torsors are actions on bundles. -/
theorem exists_bundleScaling {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (B : Restriction C b) : ∃ τ : Scaling (X := chartFamilies H C.toTwoChartCurve) B.obj →
        Scaling (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) b,
      (∀ s n, ∀ r ∈ s.functionWeight n, r ∈ (τ s).functionWeight n) ∧
        (∀ s s', s.Commutes s' → (τ s).Commutes (τ s')) ∧
          ∀ (s : Scaling (X := chartFamilies H C.toTwoChartCurve) B.obj)
            {d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (D : Restriction C d)
            (a : (d.algebra)ˣ) (g : b ⟶ d),
            B.arrow D ((τ s).smul (y := d) a g) = s.smul (y := D.obj) a (B.arrow D g) := by
  let e {d} (D : Restriction C d) := Equiv.ofBijective _ (B.arrow_bijective D)
  let R (d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) := restriction C d
  refine ⟨fun s => ⟨fun y a g => (e (R y)).symm (s.smul a (e (R y) g)), fun y g => ?_,
    fun y r r' g => ?_, fun y z r g h => ?_⟩, fun s n r hr y a g => ?_,
    fun s s' h y r r' g => congrArg (e (R y)).symm ?_, fun s d D a g => ?_⟩
  · exact (e _).symm_apply_eq.2 (s.one_smul _)
  · exact congrArg (e (R y)).symm ((s.mul_smul (y := (R y).obj) r r' _).trans
      (congrArg (s.smul (y := (R y).obj) r) ((e _).apply_symm_apply _).symm))
  · refine (e (R z)).eq_symm_apply.2 ((B.arrow_comp (R y) (R z) _ h).trans ?_)
    refine (congrArg (· ≫ (R y).arrow (R z) h) ((e (R y)).apply_symm_apply _)).trans ?_
    exact (s.smul_comp (y := (R y).obj) r _ _).trans
      (congrArg (s.smul (y := (R z).obj) _) (B.arrow_comp _ _ g h).symm)
  · exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (congrArg
      (chartFamilies H C.toTwoChartCurve).p.map ((e (R y)).apply_symm_apply _))) _).trans
        (hr (y := (R y).obj) a _)
  · exact (congrArg (s.smul (y := (R y).obj) r) ((e (R y)).apply_symm_apply _)).trans
      ((h (y := (R y).obj) r r' _).trans
        (congrArg (s'.smul (y := (R y).obj) r') ((e (R y)).apply_symm_apply _).symm))
  · have h (f : b ⟶ d) : B.arrow D f = B.arrow (R d) f ≫ (R d).arrow D (𝟙 d) :=
      (congrArg (B.arrow D) (Category.comp_id f).symm).trans (B.arrow_comp (R d) D f (𝟙 d))
    refine (h _).trans ?_
    refine (congrArg (· ≫ (R d).arrow D (𝟙 d)) ((e (R d)).apply_symm_apply _)).trans ?_
    exact (s.smul_comp (y := (R d).obj) a _ _).trans (congrArg (s.smul (y := D.obj) a) (h g).symm)

variable (C) in
/-- **Charts of the prestack of families are charts of the stack of bundles**, with their actions of
the multiplicative group. -/
theorem exists_bundleSliceChart {a : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (A : Restriction C a) {n : ℕ}
    (S : AffineSpaceChart (chartFamilies H C.toTwoChartCurve) A.obj n) :
    ∃ (S' : AffineSpaceChart (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) a n)
      (B : Restriction C S'.point) (m : S.point ⟶ B.obj), S'.weight = S.weight ∧
      (∀ i, ((chartFamilies H C.toTwoChartCurve).p.map m).hom (S.coordinates.coord i) =
        S'.coordinates.coord i) ∧
      m ≫ B.arrow A S'.slice = S.slice ∧
      ∃ τ : Scaling S.point → Scaling S'.point,
        (∀ s i n, S.coordinates.coord i ∈ s.functionWeight n →
          S'.coordinates.coord i ∈ (τ s).functionWeight n) ∧
        ∀ s s', s.Commutes s' → (τ s).Commutes (τ s') := by
  obtain ⟨w, smooth, lift, x, weight, i, hi, hb⟩ := S
  obtain ⟨b, B, rfl⟩ := Restriction.exists_obj_eq w
  let e {d} (D : Restriction C d) := Equiv.ofBijective _ (B.arrow_bijective D)
  have hm {d} (D : Restriction C d) (g : B.obj ⟶ D.obj) :
      (bunStack X _).p.map ((e D).symm g) = (chartFamilies H C.toTwoChartCurve).p.map g :=
    congrArg (chartFamilies H C.toTwoChartCurve).p.map ((e D).apply_symm_apply g)
  let R (d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) := restriction C d
  obtain ⟨τ, hτ, hτ'⟩ := exists_bundleScaling B
  refine ⟨⟨b, smooth, fun t t₀ p hp hp0 f => ?_, x, weight, (e A).symm i, ?_, ?_⟩, B, 𝟙 _, rfl,
    fun i => rfl, (Category.id_comp _).trans ((e A).apply_symm_apply i), τ,
    fun s i n h => hτ s n _ h, hτ'.1⟩
  · obtain ⟨g, hg⟩ := lift ((R t).arrow (R t₀) p) hp hp0 (e (R t₀) f)
    refine ⟨(e (R t)).symm g, (e (R t₀)).injective ((B.arrow_comp (R t) (R t₀) _ p).trans ?_)⟩
    exact (congrArg (· ≫ (R t).arrow (R t₀) p) ((e (R t)).apply_symm_apply g)).trans hg
  · exact (congrArg (fun f => RingHom.ker f.hom) (hm A i)).trans hi
  · exact hm A i ▸ hb

end SatakeTheory.CoarseFunctor
