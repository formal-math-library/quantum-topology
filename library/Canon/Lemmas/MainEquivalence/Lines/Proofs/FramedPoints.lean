import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusDescent
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClassPullback
import Canon.Lemmas.MainEquivalence.Lines.Proofs.PointTransition
import Canon.Lemmas.MainEquivalence.Lines.Transformations

/-!
# A prestack around two points that tells two lines apart

Let two lines on a prestack in groupoids have generators at two points that both map to a third one.
If the generators of the first line agree there and the transition of those of the second has a
logarithmic differential that is no sum of forms of the two points and an exact one, then the first
line has class zero and the second has not, on the points with a generator of the first line that
one of the two points maps to.

## Main results

* `LanglandsStatement.StackLine.exists_lineClass_ne_zero`, with
  `LanglandsStatement.StackLine.exists_lineClass_pullback_ne_zero` for inverse images.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1 ClassicalLanglands LanglandsTheory
open KaehlerDifferential (D)

noncomputable section

namespace LanglandsStatement.StackLine

attribute [local instance] DivisionRing.toRatAlgebra preadditive_hoSheaves hasShift_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L}

/-- **Near two points one line is trivial and another one is not.** -/
theorem exists_lineClass_ne_zero [IsAlgClosed k] {W : ClassicalPrestack k}
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) (hc : c ≠ 0) (M N : StackLine W) {z₁ z₂ z : W.obj}
    [Algebra.Smooth k (W.p.obj z₁)] [Algebra.Smooth k (W.p.obj z₂)] [Algebra.Smooth k (W.p.obj z)]
    [IsDomain (W.p.obj z)] (d₁ : CoordinateSystem k (W.p.obj z₁) (Fin 1))
    (d₂ : CoordinateSystem k (W.p.obj z₂) (Fin 1)) (d : CoordinateSystem k (W.p.obj z) (Fin 1))
    (m₁ : z₁ ⟶ z) (m₂ : z₂ ⟶ z) {a₁ : M.module z₁} {a₂ : M.module z₂}
    (ha₁ : Submodule.span (W.p.obj z₁) {a₁} = ⊤) (ha₂ : Submodule.span (W.p.obj z₂) {a₂} = ⊤)
    (ha : M.map m₁ a₁ = M.map m₂ a₂) {b₁ : N.module z₁} {b₂ : N.module z₂}
    (hb₁ : Submodule.span (W.p.obj z₁) {b₁} = ⊤) (hb₂ : Submodule.span (W.p.obj z₂) {b₂} = ⊤)
    (v : (W.p.obj z)ˣ) (hv : N.map m₂ b₂ = (v : W.p.obj z) • N.map m₁ b₁)
    (hne : letI := (W.p.map m₁).hom.toRingHom.toAlgebra
      letI := (W.p.map m₂).hom.toRingHom.toAlgebra
      ∀ (η₁ : Ω[W.p.obj z₁⁄k]) (η₂ : Ω[W.p.obj z₂⁄k]) (q : W.p.obj z),
        (↑v⁻¹ : W.p.obj z) • D k (W.p.obj z) v ≠
          KaehlerDifferential.map k k (W.p.obj z₁) (W.p.obj z) η₁ +
            KaehlerDifferential.map k k (W.p.obj z₂) (W.p.obj z) η₂ + D k (W.p.obj z) q) :
    ∃ (Z : ClassicalPrestack k) (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory),
      (M.pullback G).lineClass c = 0 ∧ (N.pullback G).lineClass c ≠ 0 ∧
        ∀ x : Z.obj, ∃ (y : Z.obj) (_ : y ⟶ x), G.obj y = z₁ ∨ G.obj y = z₂ := by
  let E := trivialisationPrestack M
  let e₁ : E.obj := ⟨z₁, a₁, ha₁⟩
  let e₂ : E.obj := ⟨z₂, a₂, ha₂⟩
  let e : E.obj := ⟨z, M.map m₁ a₁, M.span_map_eq_top ha₁ m₁⟩
  let f₁ : e₁ ⟶ e := CategoryOfElements.homMk e₁ e m₁ rfl
  let f₂ : e₂ ⟶ e := CategoryOfElements.homMk e₂ e m₂ (Subtype.ext ha.symm)
  let P : ObjectProperty E.obj := fun x => Nonempty (e₁ ⟶ x) ∨ Nonempty (e₂ ⟶ x)
  have hP {a b : E.obj} (φ : a ⟶ b) : P a → P b :=
    Or.imp (Nonempty.map (· ≫ φ)) (Nonempty.map (· ≫ φ))
  let Z := ClassicalPrestack.restrictPoints E P hP
  let G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory :=
    (ClassicalPrestack.restrictPointsι E P hP).comp (elementsProj W (trivialisations M))
  let y₁ : Z.obj := ⟨e₁, .inl ⟨𝟙 e₁⟩⟩
  let y₂ : Z.obj := ⟨e₂, .inr ⟨𝟙 e₂⟩⟩
  let y : Z.obj := ⟨e, .inl ⟨f₁⟩⟩
  refine ⟨Z, G, ?_, ?_, fun x => ?_⟩
  · let t : StackLine.Iso (StackLine.trivial Z) (M.pullback G) :=
      ⟨fun a => (universalTrivialisation M).app a.obj,
        fun φ x => (universalTrivialisation M).naturality φ.hom x⟩
    exact (lineClass_eq_of_iso c t).symm.trans (lineClass_trivial c i)
  · have : Algebra.Smooth k (Z.p.obj y₁) := inferInstanceAs (Algebra.Smooth k (W.p.obj z₁))
    have : Algebra.Smooth k (Z.p.obj y₂) := inferInstanceAs (Algebra.Smooth k (W.p.obj z₂))
    have : Algebra.Smooth k (Z.p.obj y) := inferInstanceAs (Algebra.Smooth k (W.p.obj z))
    have : IsDomain (Z.p.obj y) := inferInstanceAs (IsDomain (W.p.obj z))
    exact lineClass_ne_zero_of_points c i hc (N.pullback G) (z₁ := y₁) (z₂ := y₂) (z := y) d₁ d₂ d
      (P.homMk f₁) (P.homMk f₂) hb₁ hb₂ v hv hne
  · exact x.property.elim (fun ⟨φ⟩ => ⟨y₁, P.homMk φ, .inl rfl⟩)
      fun ⟨φ⟩ => ⟨y₂, P.homMk φ, .inr rfl⟩

/-- **Near two points one line is trivial and another one is not**, for inverse images. -/
theorem exists_lineClass_pullback_ne_zero [IsAlgClosed k] {W V₁ V₂ : ClassicalPrestack k}
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) (hc : c ≠ 0) (M : StackLine V₁) (N : StackLine V₂)
    (F₁ : W.toBasedCategory ⥤ᵇ V₁.toBasedCategory) (F₂ : W.toBasedCategory ⥤ᵇ V₂.toBasedCategory)
    {z₁ z₂ z : W.obj} [Algebra.Smooth k (W.p.obj z₁)] [Algebra.Smooth k (W.p.obj z₂)]
    [Algebra.Smooth k (W.p.obj z)] [IsDomain (W.p.obj z)]
    (d₁ : CoordinateSystem k (W.p.obj z₁) (Fin 1)) (d₂ : CoordinateSystem k (W.p.obj z₂) (Fin 1))
    (d : CoordinateSystem k (W.p.obj z) (Fin 1)) (m₁ : z₁ ⟶ z) (m₂ : z₂ ⟶ z)
    {a₁ : M.module (F₁.obj z₁)} {a₂ : M.module (F₁.obj z₂)}
    (ha₁ : Submodule.span (V₁.p.obj (F₁.obj z₁)) {a₁} = ⊤)
    (ha₂ : Submodule.span (V₁.p.obj (F₁.obj z₂)) {a₂} = ⊤)
    (ha : M.map (F₁.map m₁) a₁ = M.map (F₁.map m₂) a₂) {b₁ : N.module (F₂.obj z₁)}
    {b₂ : N.module (F₂.obj z₂)} (hb₁ : Submodule.span (V₂.p.obj (F₂.obj z₁)) {b₁} = ⊤)
    (hb₂ : Submodule.span (V₂.p.obj (F₂.obj z₂)) {b₂} = ⊤) (v : (W.p.obj z)ˣ)
    (hv : N.map (F₂.map m₂) b₂ = (eqToHom (F₂.w_obj z).symm).hom v.val • N.map (F₂.map m₁) b₁)
    (hne : letI := (W.p.map m₁).hom.toRingHom.toAlgebra
      letI := (W.p.map m₂).hom.toRingHom.toAlgebra
      ∀ (η₁ : Ω[W.p.obj z₁⁄k]) (η₂ : Ω[W.p.obj z₂⁄k]) (q : W.p.obj z),
        (↑v⁻¹ : W.p.obj z) • D k (W.p.obj z) v ≠
          KaehlerDifferential.map k k (W.p.obj z₁) (W.p.obj z) η₁ +
            KaehlerDifferential.map k k (W.p.obj z₂) (W.p.obj z) η₂ + D k (W.p.obj z) q) :
    ∃ (Z : ClassicalPrestack k) (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory),
      (M.pullback (G.comp F₁)).lineClass c = 0 ∧ (N.pullback (G.comp F₂)).lineClass c ≠ 0 ∧
        ∀ x : Z.obj, ∃ (y : Z.obj) (_ : y ⟶ x), G.obj y = z₁ ∨ G.obj y = z₂ := by
  obtain ⟨Z, G, h₁, h₂, h⟩ := exists_lineClass_ne_zero i hc (M.pullback F₁) (N.pullback F₂) d₁ d₂ d
    m₁ m₂ (span_transportModule_eq_top (F₁.w_obj z₁).symm _ ha₁)
    (span_transportModule_eq_top (F₁.w_obj z₂).symm _ ha₂) ha
    (span_transportModule_eq_top (F₂.w_obj z₁).symm _ hb₁)
    (span_transportModule_eq_top (F₂.w_obj z₂).symm _ hb₂) v hv hne
  exact ⟨Z, G, (lineClass_eq_of_iso c (M.pullbackCompIso G F₁)).symm.trans h₁,
    fun e => h₂ ((lineClass_eq_of_iso c (N.pullbackCompIso G F₂)).trans e), h⟩

end LanglandsStatement.StackLine

end
