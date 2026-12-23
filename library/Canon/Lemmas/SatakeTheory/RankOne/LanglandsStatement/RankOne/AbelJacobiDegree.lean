import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.SumMapInput
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.DegreeIdempotents
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.Generation

/-!
# An Abel–Jacobi map lands in degree one

On a smooth projective curve over an algebraically closed field the dual of the ideal of the graph
of a point has degree one on the fibres: its degree is constant along the spectrum of a domain,
and at a rational point it is one.

## Main results

* `AlgebraicGeometry.Autoduality.hasFibreDegree_one_of_mul_graphIdealClass_eq_one`;
* `ClassicalLanglands.HasPointValues.hasFibreDegree_one`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands.Picard SatakeTheory.RankOne.ClassicalLanglands.Picard
  ClassicalLanglands.CurveBridge
open AlgebraicGeometry.Scheme.LineClass (along along_along along_mul along_one)

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Degrees on a curve over a field depend on the class alone. -/
theorem hasLineDegree_of_mk_eq {K : Type u} [Field K] {Y : Scheme.{u}}
    {f : Y ⟶ Spec (CommRingCat.of K)} {L M : Y.Modules} {hL : L.IsInvertible}
    {hM : M.IsInvertible} {d : ℤ} (h : Scheme.LineClass.mk L hL = Scheme.LineClass.mk M hM)
    (hd : L.HasLineDegree f d) : M.HasLineDegree f d :=
  hd.of_iso (Scheme.LineClass.mk_eq_mk_iff.1 h).some

/-- At a rational point the inverse of the ideal has degree one. -/
theorem eq_one_of_hasLineDegree (C : TwoChartCover X.hom) (y : specOver k k ⟶ X)
    (L : (X ⊗ specOver k k).left.LineBundle)
    (h : Scheme.LineClass.mk L.1 L.2 * graphIdealClass y = 1) {d : ℤ}
    (hd : Scheme.Modules.HasLineDegree (snd X (specOver k k)).left L.1 d) : d = 1 := by
  obtain ⟨hI, e⟩ := C.exists_bundleClass_idealModule_rationalPoint y
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1 h
  have hprod : C.bundleClass L * C.bundleClass ⟨_, hI⟩ = 1 := by
    rw [← C.bundleClass_tensorObj L ⟨_, hI⟩ (L.2.tensorObj hI)]
    exact ((C.bundleClass_eq_iff _ (Scheme.LineBundle.trivial _)).2 ⟨i⟩).trans
      (C.bundleClass_unit _)
  rw [e, mul_inv_eq_one] at hprod
  have h₁ := TwoChartCurve.BundleClass.euler_mul_ofPoint
    (1 : C.toTwoChartCurve.BundleClass k) (C.rationalPoint y)
  rw [one_mul, ← hprod, (C.hasLineDegree_iff L d).1 hd] at h₁
  omega

/-- **The inverse of the ideal of a graph has degree one on the fibres.** -/
theorem hasFibreDegree_one_of_mul_graphIdealClass_eq_one {S : Over (Spec (CommRingCat.of k))}
    (z : S ⟶ X) (L : (X ⊗ S).left.LineBundle)
    (h : Scheme.LineClass.mk L.1 L.2 * graphIdealClass z = 1) : HasFibreDegree L.1 1 := by
  intro K _ b s
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : Subsingleton (Over.mk b).left :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of K)))
  let y : Over.mk b ⟶ X := s ≫ z
  -- the chart through the point
  obtain ⟨U, hU, hy, e⟩ : ∃ (U : X.left.Opens) (_ : IsAffineOpen U),
      y.left (IsLocalRing.closedPoint K) ∈ U ∧
        Nonempty (letI := (constants X.hom U).toAlgebra; Γ(X.left, U) →ₐ[k] k) := by
    have := C.toTwoChartCurve.infinite_point
    obtain ⟨g⟩ : Nonempty (C.toTwoChartCurve.A →ₐ[k] k) := inferInstance
    have hm : y.left (IsLocalRing.closedPoint K) ∈ C.U₀ ⊔ C.U₁ := by
      rw [C.sup_eq_top]; trivial
    rcases hm with hm | hm
    · let := (constants X.hom C.U₀).toAlgebra
      exact ⟨C.U₀, C.isAffineOpen₀, hm, ⟨g.comp C.toTwoChartCurve.i₀⟩⟩
    · let := (constants X.hom C.U₁).toAlgebra
      exact ⟨C.U₁, C.isAffineOpen₁, hm, ⟨g.comp C.toTwoChartCurve.i₁⟩⟩
  let := (constants X.hom U).toAlgebra
  obtain ⟨e⟩ := e
  obtain ⟨y₀, hy₀, -⟩ := TwoChartCover.exists_point_of_algHom hU e
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : AlgebraicGeometry.IsIntegral X.left := isIntegral_of_connected X.hom
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  let A := Γ(X.left, U)
  have hι : hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    change _ = Spec.map (CommRingCat.ofHom (constants X.hom U))
    rw [← show (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ U le_top =
        CommRingCat.ofHom (constants X.hom U) from rfl, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      ← IsAffineOpen.fromSpec_top,
      (isAffineOpen_top (Spec (CommRingCat.of k))).SpecMap_appLE_fromSpec X.hom hU le_top]
  let ι : specOver k A ⟶ X := Over.homMk hU.fromSpec hι
  -- points in the chart factor through it
  have hfac : ∀ {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ X),
      (∀ p, t.left p ∈ U) → ∃ t' : T ⟶ specOver k A, t' ≫ ι = t := fun {T} t ht => by
    have hr : Set.range t.left ⊆ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      rintro _ ⟨p, rfl⟩
      exact ht p
    refine ⟨Over.homMk (IsOpenImmersion.lift hU.fromSpec t.left hr) ?_,
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)⟩
    change _ ≫ Spec.map _ = _
    rw [← hι, IsOpenImmersion.lift_fac_assoc]
    exact Over.w t
  obtain ⟨t, ht⟩ := hfac y fun p => Subsingleton.elim (IsLocalRing.closedPoint K) p ▸ hy
  obtain ⟨t₀, ht₀⟩ := hfac y₀ fun p => hy₀ (Set.mem_univ p)
  obtain ⟨M, hM⟩ : ∃ M : (X ⊗ specOver k A).left.LineBundle,
      Scheme.LineClass.mk M.1 M.2 = (graphIdealClass ι)⁻¹ := Quotient.exists_rep _
  -- one degree on the chart
  obtain ⟨n, ε, d, hε, hd⟩ := C.exists_degree_idempotents M
  obtain ⟨i, hi⟩ : ∃ i, ε i = 1 := by
    by_contra hne
    push Not at hne
    refine one_ne_zero (α := A) ?_
    rw [← hε.complete]
    exact Finset.sum_eq_zero fun i _ =>
      (IsIdempotentElem.iff_eq_zero_or_one.1 (hε.idem i)).resolve_right (hne i)
  have hdeg := hd i A (AlgHom.id k A) hi
  have hloc : ∀ {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ specOver k A),
      along (X ◁ t) (Scheme.LineClass.mk M.1 M.2) * graphIdealClass (t ≫ ι) = 1 := fun t => by
    rw [hM, ← along_graphIdealClass, ← along_mul, inv_mul_cancel, along_one]
  have hcls : ∀ {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ specOver k A),
      along (X ◁ t) (Scheme.LineClass.mk _ ((Scheme.LineBundle.pullback
        (X ◁ specOverMap (AlgHom.id k A)).left).obj M).2) =
        along (X ◁ t) (Scheme.LineClass.mk M.1 M.2) := fun t => by
    change along (X ◁ t) (along (X ◁ specOverMap (AlgHom.id k A)) (Scheme.LineClass.mk M.1 M.2)) = _
    rw [along_along, ← MonoidalCategory.whiskerLeft_comp, specOverMap_id, Category.comp_id]
  have h1 : d i = 1 := by
    refine eq_one_of_hasLineDegree C y₀
      ((Scheme.LineBundle.pullback (X ◁ t₀).left).obj
        ((Scheme.LineBundle.pullback (X ◁ specOverMap (AlgHom.id k A)).left).obj M))
      ?_ (hdeg k (specOver k k).hom t₀)
    rw [← ht₀]
    exact (congrArg (· * _) (hcls t₀)).trans (hloc t₀)
  have hs : along (X ◁ s) (Scheme.LineClass.mk L.1 L.2) * graphIdealClass y = 1 := by
    rw [show graphIdealClass y = along (X ◁ s) (graphIdealClass z) from
      (along_graphIdealClass s z).symm, ← along_mul, h, along_one]
  refine hasLineDegree_of_mk_eq (hL := Scheme.Modules.IsInvertible.pullback
      ((Scheme.LineBundle.pullback (X ◁ specOverMap (AlgHom.id k A)).left).obj M).2 _)
    (hM := L.2.pullback _) ?_ (h1 ▸ hdeg K b t)
  exact (hcls t).trans ((mul_eq_one_iff_eq_inv.1 (hloc t)).trans
    ((mul_eq_one_iff_eq_inv.1 (ht ▸ hs)).symm))

end SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

namespace SatakeTheory.RankOne.ClassicalLanglands.HasPointValues

open _root_.ClassicalLanglands
open SatakeTheory.RankOne.AlgebraicGeometry.Autoduality DerivedGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **The values of an Abel–Jacobi map have degree one on the fibres.** -/
theorem hasFibreDegree_one (ha : HasPointValues a) (p : (schemePrestack X).obj) :
    HasFibreDegree (bundleAt (a.obj p)) 1 :=
  hasFibreDegree_one_of_mul_graphIdealClass_eq_one _
    ⟨_, (a.obj p : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property⟩
    (Scheme.LineClass.mk_eq_mk_iff.2 ⟨(ha p).some⟩)

end SatakeTheory.RankOne.ClassicalLanglands.HasPointValues

end
