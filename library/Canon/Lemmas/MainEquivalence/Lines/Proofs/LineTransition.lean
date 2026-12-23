import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.Proofs.CurveTransition
import Canon.Lemmas.MainEquivalence.Lines.FreePoint
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClass

/-!
# Lines on a curve with a class that is not zero

Let a line on a smooth projective curve have generators on two affine opens that cover it.  If the
logarithmic differential of the transition between them is no sum of forms of the two opens, the
class of the line is not zero.

See more: Hartshorne, *On the de Rham cohomology of algebraic varieties*, Chapter II.

## Main definitions and results

* `LanglandsStatement.StackLine.generatorHom`: generators of a line as morphisms from the free one.
* `LanglandsStatement.StackLine.lineClass_ne_zero_of_transition`: the class is not zero.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RK1 AlgebraicGeometry ClassicalLanglands LanglandsSpectral.CurveClasses
open KaehlerDifferential (D)
open LanglandsStatement.RankOne (gmPointsEquiv)

noncomputable section

namespace LanglandsStatement.StackLine

section

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} (M : StackLine Z) {a b : Z.obj}

/-- Morphisms keep generators of a line. -/
theorem span_map_eq_top {e : M.module a} (h : Submodule.span (Z.p.obj a) {e} = ⊤) (φ : a ⟶ b) :
    Submodule.span (Z.p.obj b) {M.map φ e} = ⊤ := by
  refine top_unique ((M.span_range_map φ).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (h.ge (Submodule.mem_top (x := x)))
  exact Submodule.mem_span_singleton.2 ⟨_, (M.map_smul φ r e).symm⟩

variable {M}

/-- The morphism from the free line given by a generator of a line at a point. -/
def generatorHom {e : M.module a} (h : Submodule.span (Z.p.obj a) {e} = ⊤) :
    (freeLine (CommRingCat.of k)).obj (Z.p.obj a) ⟶ M.toLines.obj a :=
  show LinePoint.Hom (LinePoint.free (Z.p.obj a)) (M.toLines.obj a) from
  { base := 𝟙 (Z.p.obj a)
    map := { (LinearMap.toSpanSingleton (Z.p.obj a) (M.module a) e) with
      map_smul' := (LinearMap.toSpanSingleton (Z.p.obj a) (M.module a) e).map_smul }
    span_range := top_unique (h.ge.trans (Submodule.span_mono
      (Set.singleton_subset_iff.2 ⟨(1 : Z.p.obj a), one_smul (Z.p.obj a) e⟩))) }

/-- The morphisms given by generators are natural. -/
theorem map_comp_generatorHom {e : M.module a} (h : Submodule.span (Z.p.obj a) {e} = ⊤)
    (φ : a ⟶ b) : (freeLine (CommRingCat.of k)).map (Z.p.map φ) ≫
      generatorHom (M.span_map_eq_top h φ) = generatorHom h ≫ M.toLines.map φ :=
  LinePoint.Hom.ext_apply ((Category.comp_id (Z.p.map φ)).trans (Category.id_comp (Z.p.map φ)).symm)
    fun x => (M.map_smul φ x e).symm

/-- Generators that differ by a unit. -/
theorem unitHom_comp_generatorHom {e e' : M.module a} (h : Submodule.span (Z.p.obj a) {e} = ⊤)
    (h' : Submodule.span (Z.p.obj a) {e'} = ⊤) (v : (Z.p.obj a)ˣ) (hv : e' = (v : Z.p.obj a) • e) :
    (LinePoint.unitHom (Z.p.obj a) v).1 ≫ generatorHom h = generatorHom h' :=
  LinePoint.Hom.ext_apply (Category.comp_id (𝟙 (Z.p.obj a))) fun x => by
    subst hv
    exact mul_smul (show Z.p.obj a from x) (v : Z.p.obj a) e

end

attribute [local instance] DivisionRing.toRatAlgebra preadditive_hoSheaves hasShift_hoSheaves
  sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L)

/-- **The class of a line on a curve is not zero** if the logarithmic differential of a transition
is no sum of forms of the two charts. -/
theorem lineClass_ne_zero_of_transition [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] [IsIntegral X.left]
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) (hc : c ≠ 0) (M : StackLine (schemePrestack X))
    {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)]
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    (hcov : U₁ ⊔ U₂ = ⊤)
    (d₁ : CoordinateSystem k Γ(X.left, U₁) (Fin 1)) (d₂ : CoordinateSystem k Γ(X.left, U₂) (Fin 1))
    (d : CoordinateSystem k Γ(X.left, U₁ ⊓ U₂) (Fin 1))
    {e₁ : M.module (chartPoint hU₁)} {e₂ : M.module (chartPoint hU₂)}
    (h₁ : Submodule.span ((schemePrestack X).p.obj (chartPoint hU₁)) {e₁} = ⊤)
    (h₂ : Submodule.span ((schemePrestack X).p.obj (chartPoint hU₂)) {e₂} = ⊤)
    (v : Γ(X.left, U₁ ⊓ U₂)ˣ)
    (hv : M.map (chartRestriction hU₂ hW inf_le_right) e₂ =
      (show (schemePrestack X).p.obj (chartPoint hW) from (v : Γ(X.left, U₁ ⊓ U₂))) •
        M.map (chartRestriction hU₁ hW inf_le_left) e₁)
    (hne : (↑v⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) v ∉
      LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
        LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂))) :
    M.lineClass (k := k) c ≠ 0 := by
  refine pointClassPullback_ne_zero_of_transition_aux (freeLine (CommRingCat.of k))
    (autFreeLineEquiv (k := CommRingCat.of k)) (autFreeLineEquiv_natural (k := CommRingCat.of k))
    (exists_smooth_reach_freeLine (k := CommRingCat.of k)) M.toLines i c hc hU₁ hU₂ hW hcov d₁ d₂ d
    (α₁ := generatorHom h₁) (α₂ := generatorHom h₂)
    (β₁ := generatorHom (M.span_map_eq_top h₁ (chartRestriction hU₁ hW inf_le_left)))
    (β₂ := generatorHom (M.span_map_eq_top h₂ (chartRestriction hU₂ hW inf_le_right)))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (map_comp_generatorHom h₁ _)
    (map_comp_generatorHom h₂ _) (LinePoint.unitHom _ v).1 (LinePoint.unitHom _ v).2
    ?_ v ?_ hne
  · exact unitHom_comp_generatorHom (M := M) (a := chartPoint hW) _ _ v hv
  · exact congrArg (gmPointsEquiv (k := CommRingCat.of k) _).symm
      (LinePoint.unitEquiv_unitHom (CommAlgCat.of k Γ(X.left, U₁ ⊓ U₂)) v)

end LanglandsStatement.StackLine

end
