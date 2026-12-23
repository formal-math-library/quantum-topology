import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.SectionPoint
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.IdealPullback
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DetPushforward.SectionImage

/-!
# The ideal sheaf of a section of a constant family of curves

A section `i` of the projection `X × S → S` of a smooth projective curve `X` is a closed
immersion whose ideal sheaf is a line bundle, over any base `S`.

## Main statements

* `AlgebraicGeometry.DetCohomology.isClosedImmersion_section`.
* `AlgebraicGeometry.DetCohomology.isInvertible_idealModule_section`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard
open scoped TensorProduct

namespace SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.DetCohomology
open _root_.AlgebraicGeometry.Scheme.Modules (idealModule)

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {i : S.left ⟶ DetCohomology.Total f S}
  (hi : i ≫ pullback.snd f S.hom = 𝟙 _)

include hi in
/-- A section of the projection of a separated family is a closed immersion. -/
theorem isClosedImmersion_section [IsSeparated f] : IsClosedImmersion i := by
  have : IsClosedImmersion (i ≫ pullback.snd f S.hom) := by rw [hi]; infer_instance
  exact .of_comp i (pullback.snd f S.hom)

/-- Functions on a product of affine opens as a tensor product over the constants. -/
theorem exists_boxEquiv {U : X.Opens} {W : S.left.Opens} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) :
    letI := (constants f U).toAlgebra
    letI := (constants S.hom W).toAlgebra
    ∃ ε : Γ(S.left, W) ⊗[k] Γ(X, U) ≃+* Γ(DetCohomology.Total f S, box f S U W), ∀ r a,
      ε (r ⊗ₜ a) = (pullback.snd f S.hom).appLE W (box f S U W) (box_le_preimage U W) r *
        (pullback.fst f S.hom).appLE U (box f S U W) (box_le_preimage_fst U W) a := by
  let := (constants f U).toAlgebra
  let := (constants S.hom W).toAlgebra
  let := boxAlgebra (f := f) U W
  let : Algebra Γ(X, U) Γ(DetCohomology.Total f S, box f S U W) :=
    ((pullback.fst f S.hom).appLE U (box f S U W) (box_le_preimage_fst U W)).hom.toAlgebra
  let : Algebra k Γ(DetCohomology.Total f S, box f S U W) :=
    ((algebraMap Γ(S.left, W) Γ(DetCohomology.Total f S, box f S U W)).comp
      (constants S.hom W)).toAlgebra
  have hp := isPushout_box_constants (f := f) hU hW
  have : IsScalarTower k Γ(S.left, W) Γ(DetCohomology.Total f S, box f S U W) := .of_algebraMap_eq'
    rfl
  have : IsScalarTower k Γ(X, U) Γ(DetCohomology.Total f S, box f S U W) :=
    .of_algebraMap_eq fun c => (ConcreteCategory.congr_hom hp.w c).symm
  have : Algebra.IsPushout k Γ(S.left, W) Γ(X, U) Γ(DetCohomology.Total f S, box f S U W) :=
    CommRingCat.isPushout_iff_isPushout.1 hp.flip
  exact ⟨(Algebra.IsPushout.equiv k Γ(S.left, W) Γ(X, U) Γ(DetCohomology.Total f S,
    box f S U W)).toRingEquiv,
    fun r a => Algebra.IsPushout.equiv_tmul k Γ(S.left, W) Γ(X, U)
      Γ(DetCohomology.Total f S, box f S U W) r a⟩

include hi in
/-- A section composed with the projection to the curve is a map over the base field. -/
theorem section_fst_comp : (i ≫ pullback.fst f S.hom) ≫ f = S.hom := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, hi, Category.id_comp]

/-- The values on `W` of the functions on an open of the curve, along a section. -/
def sectionEval {U : X.Opens} {W : S.left.Opens}
    (hU : W ≤ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U) :
    letI := (constants f U).toAlgebra
    letI := (constants S.hom W).toAlgebra
    Γ(X, U) →ₐ[k] Γ(S.left, W) :=
  letI := (constants f U).toAlgebra
  letI := (constants S.hom W).toAlgebra
  { ((i ≫ pullback.fst f S.hom).appLE U W hU).hom with
    commutes' := fun c => by
      have key : ∀ (g : S.left ⟶ Spec (.of k)) (_ : g = S.hom) (h : W ≤ g ⁻¹ᵁ ⊤),
          g.appLE ⊤ W h = S.hom.appLE ⊤ W le_top := by
        rintro g rfl h
        rfl
      refine ConcreteCategory.congr_hom (?_ :
        (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top ≫
            (i ≫ pullback.fst f S.hom).appLE U W hU =
          (Scheme.ΓSpecIso (.of k)).inv ≫ S.hom.appLE ⊤ W le_top) c
      exact congrArg _ ((Scheme.Hom.appLE_comp_appLE (i ≫ pullback.fst f S.hom) f ⊤ U W le_top
        hU).trans (key _ (section_fst_comp hi) _)) }

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f]

omit [IsSmoothProjectiveCurve f] in
include hi in
/-- Over an affine open of the base that the section maps into a chart, its ideal has an
invertible module of sections over the product of the chart and the open. -/
theorem invertible_idealModule_box (C : TwoChartCurve k) {U : X.Opens} {W : S.left.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hUW : W ≤ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U)
    (ψ : letI := (constants f U).toAlgebra; C.A₁ ≃ₐ[k] Γ(X, U)) :
    Module.Invertible Γ(DetCohomology.Total f S, box f S U W) Γ(idealModule i, box f S U W) := by
  let := (constants f U).toAlgebra
  let := (constants S.hom W).toAlgebra
  obtain ⟨ε, hε⟩ := exists_boxEquiv (f := f) (S := S) hU hW
  let e : C.A₁ →ₐ[k] Γ(S.left, W) := (sectionEval hi hUW).comp ψ.toAlgHom
  let ε' : Γ(S.left, W) ⊗[k] C.A₁ ≃+* Γ(DetCohomology.Total f S, box f S U W) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := Γ(S.left, W))) ψ).toRingEquiv.trans
    ε
  have := C.invertible_sectionIdeal₁ e
  have hWbox : W ≤ i ⁻¹ᵁ box f S U W := le_preimage_box hi hUW
  have hres := Scheme.map_bijective_of_le S.left hWbox (preimage_box_le hi U W)
  have hev : ∀ x, S.left.presheaf.map (homOfLE hWbox).op (i.app (box f S U W) (ε' x)) =
      C.evalSection₁ e x := fun x => by
    refine RingHom.congr_fun (ringHom_tensor_ext (k := k)
      (φ := ((S.left.presheaf.map (homOfLE hWbox).op).hom.comp (i.app (box f S U W)).hom).comp
        ε'.toRingHom)
      (ψ := (C.evalSection₁ e).toRingHom) fun r a => ?_) x
    change S.left.presheaf.map (homOfLE hWbox).op (i.app (box f S U W) (ε' (r ⊗ₜ a))) =
      C.evalSection₁ e (r ⊗ₜ a)
    rw [TwoChartCurve.evalSection₁_tmul]
    change S.left.presheaf.map (homOfLE hWbox).op
      (i.app (box f S U W) (ε (r ⊗ₜ ψ a))) = _
    rw [hε, map_mul, map_mul, appLE_snd_comp hi U r]
    congr 1
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact DFunLike.congr_fun (congrArg ConcreteCategory.hom (S.left.presheaf.map_id _)) r
    · change _ = (i ≫ pullback.fst f S.hom).appLE U W hUW (ψ a)
      rw [← Scheme.Hom.appLE_comp_appLE i (pullback.fst f S.hom) U (box f S U W) W
        (box_le_preimage_fst U W) hWbox]
      rfl
  have hI : ∀ x, x ∈ C.sectionIdeal₁ e ↔ i.app (box f S U W) (ε' x) = 0 := fun x => by
    rw [TwoChartCurve.sectionIdeal₁, RingHom.mem_ker, ← hev]
    exact map_eq_zero_iff _ hres.1
  obtain ⟨φ, -⟩ := Scheme.Modules.exists_idealModule_equiv i ε' (C.sectionIdeal₁ e) hI
  let := Module.compHom Γ(idealModule i, box f S U W) ε'.toRingHom
  have : Module.Invertible (Γ(S.left, W) ⊗[k] C.A₁) Γ(idealModule i, box f S U W) :=
    .congr φ.symm
  refine .of_ringEquiv ε'.symm fun b m => ?_
  change b • m = ε' (ε'.symm b) • m
  rw [ε'.apply_symm_apply]

include hi in
/-- The ideal sheaf of a section of a constant family of smooth projective curves is a line
bundle. -/
theorem isInvertible_idealModule_section : (idealModule i).IsInvertible := by
  have := isClosedImmersion_section hi
  have := Scheme.Modules.isQuasicoherent_idealModule i
  refine Scheme.Modules.isInvertible_of_invertible_sections fun z => ?_
  set s := pullback.snd f S.hom z with hs
  obtain ⟨C⟩ := nonempty_twoChartCover f
  obtain ⟨U, hU, hsU, hinv⟩ : ∃ (U : X.Opens), IsAffineOpen U ∧
      (i ≫ pullback.fst f S.hom) s ∈ U ∧ ∀ W : S.left.Opens, IsAffineOpen W →
        W ≤ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U →
          Module.Invertible Γ(DetCohomology.Total f S, box f S U W) Γ(idealModule i, box f S U W) :=
            by
    rcases Opens.mem_sup.1 (C.sup_eq_top.ge
      (trivial : (i ≫ pullback.fst f S.hom) s ∈ (⊤ : X.Opens))) with h | h
    · exact ⟨_, C.isAffineOpen₀, h, fun W hW hWU =>
        invertible_idealModule_box hi C.toTwoChartCurve.swap C.isAffineOpen₀ hW hWU
          (letI := (constants f C.U₀).toAlgebra; AlgEquiv.refl)⟩
    · exact ⟨_, C.isAffineOpen₁, h, fun W hW hWU =>
        invertible_idealModule_box hi C.toTwoChartCurve C.isAffineOpen₁ hW hWU
          (letI := (constants f C.U₁).toAlgebra; AlgEquiv.refl)⟩
  obtain ⟨W, hW, hsW, hWU⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show s ∈ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U from hsU)
  by_cases hz : pullback.fst f S.hom z ∈ U
  · exact ⟨_, isAffineOpen_box hU hW, ⟨hz, hsW⟩, hinv W hW hWU⟩
  · have hzi : z ∈ (Set.range i)ᶜ := by
      rintro ⟨t, rfl⟩
      have hts : s = t := by
        change (i ≫ pullback.snd f S.hom) t = t
        rw [hi]
        rfl
      exact hz (hts ▸ hsU : (i ≫ pullback.fst f S.hom) t ∈ U)
    let O : (DetCohomology.Total f S).Opens :=
      ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨V, hV, hzV, hVO⟩ := Opens.isBasis_iff_nbhd.1
      (DetCohomology.Total f S).isBasis_affineOpens
      (show z ∈ O from hzi)
    obtain ⟨a, ha⟩ := Scheme.Modules.isGenerator_idealModule_of_preimage_eq_bot (i := i) (V := V)
      (eq_bot_iff.2 fun t ht => (hVO ht ⟨t, rfl⟩).elim)
    refine ⟨V, hV, hzV, ?_⟩
    exact Module.Invertible.congr (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton Γ(DetCohomology.Total f S, V) Γ(idealModule i, V) a)
      (by
        have := ha V le_rfl
        simp only [Scheme.Modules.res_self] at this
        exact this))

end SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology
