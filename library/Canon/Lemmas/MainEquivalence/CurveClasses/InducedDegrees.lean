import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Discs
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps
import Canon.Lemmas.MainEquivalence.Regular.FramePoints
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces
import Canon.Lemmas.MainEquivalence.Uniformisation.ChartFrames
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedFrames
import Canon.MainEquivalence.BundleDegree

/-!
# Bundles of a subgroup with a given degree

A torsor on a curve maps to an induced one along a homomorphism of groups. Rational frames and
frames on discs go to such frames, and the loops between them to their images. If a torus of the
first group maps to that of the second, each cocharacter of the first torus is the degree of an
induced bundle.

## Main definitions and results

* `ClassicalLanglands.RationalFrame.along`, `SatakeTheory.MainEquivalence.DiscFrame.along`: the images
  of frames.
* `SatakeTheory.MainEquivalence.IsLoop.along`: the images of loops.
* `SatakeTheory.MainEquivalence.exists_torsorMapAlong_isDegree`: **induced bundles of given degrees.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  AlgebraicSet ClassicalLanglands LanglandsSpectral Opposite
open LanglandsStatement (hopfGroup)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Loops

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'}
  {T' : SchemeTorsor (hopfGroup k H') (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- The image of a rational frame in an induced bundle. -/
def _root_.ClassicalLanglands.RationalFrame.along (s : RationalFrame X ⟨.of k k, T'⟩)
    (w : TorsorMapAlong φ T' T) : RationalFrame X ⟨.of k k, T⟩ where
  hom := s.hom ≫ w.hom
  hom_proj := (Category.assoc _ _ _).trans ((congrArg (s.hom ≫ ·) w.hom_proj).trans s.hom_proj)

/-- The image of a frame on a disc in an induced bundle. -/
def DiscFrame.along (r : DiscFrame ht ⟨.of k k, T'⟩) (w : TorsorMapAlong φ T' T) :
    DiscFrame ht ⟨.of k k, T⟩ where
  hom := r.hom ≫ w.hom
  hom_proj := (Category.assoc _ _ _).trans ((congrArg (r.hom ≫ ·) w.hom_proj).trans r.hom_proj)

/-- **The loop between the images of two frames.** -/
theorem IsLoop.along {s : RationalFrame X ⟨.of k k, T'⟩} {r : DiscFrame ht ⟨.of k k, T'⟩}
    {g : LoopGroup k H' k} (h : IsLoop s r g) (w : TorsorMapAlong φ T' T) :
    IsLoop (s.along w) (r.along w) (Points.comap φ g) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, ?_⟩
  have e : loopSection k H (.of k k) (Points.comap φ g) =
      loopSection k H' (.of k k) g ≫ algHomEquivSpec (φ : H →ₐ[k] H') := algHomEquivSpec_comp _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w.hom) h).trans ?_)
  rw [e, Category.assoc, w.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  exact congrArg (fun p => lift p _ ≫ T.act) (Category.assoc _ _ _)

end Loops

variable [IsAlgClosed k] [Algebra.FiniteType k H] {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} (b : D.P.Base)

variable (X) in
/-- **Bundles of a subgroup with a given degree.** -/
theorem exists_torsorMapAlong_isDegree {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    [Algebra.FiniteType k H'] (φ : H →ₐc[k] H') {Λ' : Type*} [AddCommGroup Λ']
    (τ : H' →ₐc[k] AddMonoidAlgebra k Λ') {f : Λ →+ Λ'}
    (hf : ∀ a, τ (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (D.torus a)) (d : Λ' →+ ℤ) :
    ∃ (T' : SchemeTorsor (hopfGroup k H') (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))),
      Nonempty (TorsorMapAlong φ T' T) ∧ IsDegree b T (d.comp f) := by
  let F := FunctionField X
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  have : Infinite (Place k F) := CurveField.infinite_place
  obtain ⟨x, -⟩ := FunctionField.exists_place_eq (Classical.arbitrary (Place k F))
  obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer x
  have hu : (FunctionField.ofGerm t : F) ≠ 0 := fun h => by
    simpa [h] using FunctionField.ord_ofGerm ht
  let u : Fˣ := Units.mk0 _ hu
  let c (u : Fˣ) : Multiplicative Λ' →* F :=
    (Units.coeHom F).comp ((zpowersHom Fˣ u).comp (AddMonoidHom.toMultiplicative d))
  let c' (u : Fˣ) : Multiplicative Λ →* F := (c u).comp (AddMonoidHom.toMultiplicative f)
  have hc' : D.tor (c' u) = (D.tor (c' u⁻¹))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, CellDatum.tor, CellDatum.tor, ← torusPoint_mul]
    refine (congrArg _ (MonoidHom.ext fun χ => ?_)).trans (torusPoint_one D.torus)
    simpa [c', c] using mul_inv_cancel₀ (zpow_ne_zero _ u.ne_zero)
  have hφ : Points.comap φ (torusPoint (τ : H' →ₐ[k] AddMonoidAlgebra k Λ') (c u)) =
      D.tor (c' u) := by
    refine Points.toAlgHom_injective (AlgHom.ext fun a => ?_)
    have h : (AddMonoidAlgebra.lift k F Λ' (c u)).comp (AddMonoidAlgebra.mapDomainBialgHom k f :
        AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k Λ') = AddMonoidAlgebra.lift k F Λ (c' u) :=
      algHom_ext_single fun χ => by simp [c']
    have h₁ := DFunLike.congr_fun (Points.toAlgHom_ofAlgHom
      ((AddMonoidAlgebra.lift k F Λ' (c u)).comp (τ : H' →ₐ[k] AddMonoidAlgebra k Λ'))) (φ a)
    have h₂ := DFunLike.congr_fun (Points.toAlgHom_ofAlgHom
      ((AddMonoidAlgebra.lift k F Λ (c' u)).comp (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ))) a
    exact h₁.trans ((congrArg (AddMonoidAlgebra.lift k F Λ' (c u)) (hf a)).trans
      ((DFunLike.congr_fun h (D.torus a)).trans h₂.symm))
  let e := FunctionField.expansion ht
  obtain ⟨T', s', ⟨r', hr'⟩, hs'⟩ := exists_isLoop_eq_one_off ht
    (pointsMap k H' e (torusPoint (τ : H' →ₐ[k] AddMonoidAlgebra k Λ') (c u)))
  obtain ⟨T, ⟨w⟩⟩ := _root_.MainEquivalence.exists_torsorMapAlong φ T'
  classical
  let β : D.BorelForm F b :=
    { unipotent := 1
      torus y := if y = FunctionField.place x then c' u⁻¹ else 1
      unipotent_mem _ := one_mem _
      finite_unipotent := by simp
      finite_torus := (Set.finite_singleton (FunctionField.place x)).subset fun y hy => by
        by_contra h
        exact hy (if_neg h) }
  refine ⟨T', T, ⟨w⟩, s'.along w, β, ?_, fun {y v} hv => ?_⟩
  · ext χ
    have h : ∀ y ≠ FunctionField.place x,
        CurveField.ord y (β.torus y (Multiplicative.ofAdd χ)) = 0 := fun y hy => by simp [β, hy]
    refine (congrArg Neg.neg (finsum_eq_single _ _ h)).trans ?_
    simp [β, c', c, u, CurveField.ord_inv, CurveField.ord_zpow, FunctionField.ord_ofGerm ht]
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨p, hp⟩ := (bijective_ofPoint (restriction C ⟨.of k k, T⟩)).2 (s'.along w)
  by_cases hy : FunctionField.place y = FunctionField.place x
  · rw [← hp, ← isRegularAt_act_iff hv, hy, isRegularAt_act_iff ht, hp]
    have hβ : (β.point (FunctionField.place x))⁻¹ = D.tor (c' u) := by
      simp [CellDatum.BorelForm.point, β, hc']
    refine ⟨r'.along w, ?_⟩
    rw [← map_inv, hβ, ← hφ]
    exact hr'.along w
  · obtain ⟨r, hr⟩ := hs' hv fun h => hy (congrArg _ h)
    have hβ : β.point (FunctionField.place y) = 1 := by
      simp [CellDatum.BorelForm.point, β, hy, CellDatum.tor, torusPoint_one]
    refine ⟨r.along w, ?_⟩
    rw [hβ, map_one, inv_one]
    simpa using hr.along w

end SatakeTheory.MainEquivalence

end
