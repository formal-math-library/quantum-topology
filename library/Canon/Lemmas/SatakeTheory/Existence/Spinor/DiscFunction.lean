import Canon.Lemmas.LanglandsTheory.Tori.DiscParameters
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.SatakeTheory.LocalHecke.DiscToComplement

/-!
# The functions of the curve on discs

A punctured disc around moving points of a curve is a point of the curve over the functions on it,
so that the functions of the curve near the points become functions on the disc, compatibly with
restriction to smaller discs.

## Main definitions

* `SatakeTheory.curveValue`: the value of a function at a point over an algebra.
* `SatakeTheory.discCurvePoint`: a punctured disc as a point of the curve.

## Main results

* `SatakeTheory.testHom_discCurvePoint`: restriction.
* `SatakeTheory.le_preimage_discCurvePoint`: a disc lies in every open that contains its points.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands ClassicalLanglands.CurveBridge LanglandsStatement LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

section Value

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R R' : CommAlgCat.{u} k}
  (q : testScheme R ⟶ X) {V W : X.left.Opens}

/-- The value of a function at a point over an algebra. -/
def curveValue (h : ⊤ ≤ q.left ⁻¹ᵁ V) : Γ(X.left, V) →+* R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp (q.left.appLE V ⊤ h).hom

variable {q} in
/-- Values commute with maps of algebras. -/
theorem map_curveValue {φ : R ⟶ R'} {q' : testScheme R' ⟶ X} (e : testHom φ ≫ q = q')
    (h : ⊤ ≤ q.left ⁻¹ᵁ V) (h' : ⊤ ≤ q'.left ⁻¹ᵁ V) (a : Γ(X.left, V)) :
    φ.hom (curveValue q h a) = curveValue q' h' a := by
  subst e
  have h₁ : q.left.appLE V ⊤ h ≫ (testHom φ).left.appTop = (testHom φ ≫ q).left.appLE V ⊤ h' := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE ..
  have h₂ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.hom.toRingHom)
  refine (congrArg (fun ψ => ψ.hom (q.left.appLE V ⊤ h a)) h₂).symm.trans ?_
  exact congrArg (fun ψ => (Scheme.ΓSpecIso (CommRingCat.of R')).hom.hom (ψ.hom a)) h₁

/-- Values depend on the function near the point alone. -/
theorem curveValue_res (h : ⊤ ≤ q.left ⁻¹ᵁ W) (hW : W ≤ V) (a : Γ(X.left, V)) :
    curveValue q h (X.left.presheaf.map (homOfLE hW).op a) =
      curveValue q (h.trans (q.left.preimage_mono hW)) a :=
  congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (ConcreteCategory.congr_hom (q.left.map_appLE h (homOfLE hW).op) a)

/-- The value of a constant. -/
theorem curveValue_constants (h : ⊤ ≤ q.left ⁻¹ᵁ V) (c : k) :
    curveValue q h (constants X.hom V c) = algebraMap k R c := by
  refine (curveValue_res q h le_top _).trans ?_
  have h₁ : X.hom.appTop ≫ q.left.appLE ⊤ ⊤ le_top = (testScheme R).hom.appTop := by
    rw [← Over.w q, Scheme.Hom.comp_appTop, Scheme.Hom.appTop, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE (f := q.left)]
    rfl
  have h₂ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k R))
  have h₃ : (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
    c := by simp
  refine (congrArg (fun ψ => (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (ψ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) h₁).trans ?_
  exact (congrArg (fun ψ => ψ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) h₂).trans
    (congrArg (algebraMap k R) h₃)

end Value

section Disc

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (D : PuncturedDiscData X) {D' : PuncturedDiscData X}

/-- A punctured disc maps to the curve. -/
theorem exists_isDiscToCurve : ∃ g : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme D.algebra,
    IsDiscToCurve D (𝟙 D.algebra) g :=
  let ⟨_, h⟩ := exists_discToComplement (Fin.elim0 : Fin 0 → (testScheme D.algebra ⟶ X)) D (𝟙 _)
    fun l => l.elim0
  ⟨_, h⟩

/-- A punctured disc as a point of the curve over its functions. -/
def discCurvePoint : testScheme (functionsFunctor.obj D) ⟶ X :=
  (exists_isDiscToCurve D).choose ≫ fst X (testScheme D.algebra)

variable {D}

/-- Smaller punctured discs have the restricted point. -/
theorem testHom_discCurvePoint (f : D ⟶ D') :
    testHom (functionsFunctor.map f) ≫ discCurvePoint D = discCurvePoint D' := by
  have h₁ := (exists_isDiscToCurve D).choose_spec.functionsTestHom_comp f
  have h₂ := (exists_isDiscToCurve D').choose_spec.comp_testHom f.map
  rw [Category.comp_id] at h₂
  rw [Category.id_comp] at h₁
  have h := congrArg (· ≫ fst X (testScheme D.algebra)) (discToCurve_eq h₁ h₂)
  simpa [discCurvePoint] using h

variable (D) in
/-- The point of the curve in terms of an inclusion of the disc. -/
theorem exists_discCurvePoint_eq :
    ∃ (i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom)
      (hi : IsDiscInclusion D.tuple i),
      discCurvePoint D = (PuncturedDiscData.toDisc hi ≫ discTupleOverι i) ≫ fst X _ := by
  obtain ⟨i, hi, e⟩ := exists_eq_toDisc_comp (exists_isDiscToCurve D).choose_spec
  exact ⟨i, hi, by rw [discCurvePoint, e, Category.assoc, whiskerLeft_fst]⟩

omit [IsAlgClosed k] in
/-- The graphs of points in an open lie over it. -/
theorem support_graphsIdeal_subset {V : X.left.Opens} (h : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V) :
    ((graphsIdeal D.tuple).support : Set ↑(pullback X.hom (testScheme D.algebra).hom)) ⊆
      (pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V : Scheme.Opens _) := by
  rw [support_graphsIdeal]
  refine Set.iUnion_subset fun q => ?_
  rintro _ ⟨t, rfl⟩
  change (pullback.lift (f := X.hom) q.1.left (𝟙 _) _ ≫ pullback.fst X.hom _) t ∈ V
  rw [pullback.lift_fst]
  exact h q.1 q.2 trivial

/-- A disc lies in every open that contains its points. -/
theorem le_preimage_discCurvePoint {V : X.left.Opens} (h : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V) :
    ⊤ ≤ (discCurvePoint D).left ⁻¹ᵁ V := by
  obtain ⟨i, hi, e⟩ := exists_discCurvePoint_eq D
  intro p _
  rw [e]
  exact hi.top_le_preimage _ (support_graphsIdeal_subset h)
    (trivial : (PuncturedDiscData.toDisc hi).left p ∈ (⊤ : (Spec (discRing D.tuple)).Opens))

end Disc

end SatakeTheory
