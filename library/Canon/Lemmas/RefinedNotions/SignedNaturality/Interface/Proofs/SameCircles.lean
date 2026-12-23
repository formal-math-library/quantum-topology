/-
Vertices with the same circles in a transitive system of a theory of surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.Isotopies
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.SameCircles

/-!
# Vertices with the same circles

In a transitive system of a theory of surfaces the order and the parameters of the circles do not
matter: the morphism of the identity between two vertices with the same circles and the same path is
the identification.  When isotopies carry the system to itself, so are the morphisms of isotopies.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceTheory.carryVertex_refl`: the same circles.
* `RefinedNotions.SignedNaturality.SurfaceTheory.carryVertex_eq_of_isTrivial`: isotopies.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso
open FloerAnalysis.Isotopy (withCircles)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} [Fact (1 ≤ (3 : ℝ≥0∞))] {v w : CircleVertex m f S R a₀ b₀}
  (hS : DependsOnCircles S)
include hS

/-- The generators of two vertices with the same circles. -/
theorem mem_of_range_eq (hk : E.k = 1)
    (hl : range (range ∘ v.lower) = range (range ∘ w.lower))
    (hu : range (range ∘ v.upper) = range (range ∘ w.upper)) :
    ∀ x ∈ {x : (withCircles v.isLower v.isUpper v.crosses).Generator | x.1 ∈ S v.lower v.upper},
      (isCarriedDiagram_refl hk hl hu (hx' := w.crosses) (hb' := w.isUpper)
        (ha' := w.isLower)).generatorEquiv x ∈
        {x : (withCircles w.isLower w.isUpper w.crosses).Generator | x.1 ∈ S w.lower w.upper} :=
  hS.mem hk hl hu

variable {κ : H1 E.Surface} {C : Type u} [Category.{v} C] (T : SurfaceTheory f C)
  (hR : IsSidedClass m S R) (hE : HasReferences m R a₀ b₀)

/-- **The same circles**, in another order and with other parameters: the morphism of the identity
is the identification. -/
theorem SurfaceTheory.carryVertex_refl (h : IsCarried (.refl _ _ _) v.path w.path)
    (hκ : AgreeOn (.refl _ _ _) (circleSpan a₀ ⊓ circleSpan b₀) κ κ) :
    T.carryVertex hκ h = ((T.on E m κ).vertexIso hR hE v w).hom := by
  have hk : E.k = 1 := h.diagram.one
  have := hE.choose_spec.1
  have href := fun v : CircleVertex m f S R a₀ b₀ => (hE.choose_spec.2.2 f v.lower v.lower v.upper
    v.upper v.related_lower v.related_upper).1 v.isSetting
  obtain ⟨⟨a, b⟩, ⟨hra, hrb⟩, k, k'⟩ :=
    (hE.choose_spec.2.1.and ((href v).and (href w))).exists
  have H := (hR.isSided k.2).choose
  have hs := hR.pair k.2 (i := 0) (j := 2) (by decide) (by simp) (by simp)
  have hst := (hR.isSided hs).isStrong (i := 0) (j := 1) (ha := H.isDiagramFamily 0)
    (hb := H.isDiagramFamily 2) (hx := H.crosses 0 2 (by decide)) (by simp) (by simp)
  obtain ⟨t⟩ : Nonempty (CirclePath S (H.isDiagramFamily 0) (H.isDiagramFamily 2)
    (H.crosses 0 2 (by decide)) w.surface) := nonempty_pathDatum _ _
  let x : CircleVertex m f S R a₀ b₀ := ⟨a, b, _, _, _, hra, hrb, hR.of_minus hs, w.surface, t⟩
  have hx : IsCarried (.refl _ _ _) x.path x.path :=
    ⟨isCarriedDiagram_refl hk rfl rfl, mem_of_range_eq hS hk rfl rfl, hR.isClassClosed x, .refl _,
      ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl, intertwinesPaths_id x.path.2.1⟩
  have e : T.carryVertex hκ hx = 𝟙 _ := by
    refine (T.carry_eq_transport hx (hk := hk) (hS := hst.1) (hord := hst.2)).trans
      ((((T.on E m κ).isEdgeRelation_vertexIso hR hE).transport x t hs).symm.trans ?_)
    exact congrArg Iso.hom ((T.on E m κ).vertexIso_self hR hE x)
  have s := T.vertexIso_comp_carryVertex_reference hκ hR hE hR hE h hx k.1 k.2 k'.1 k'.2
    fun hy hyS hyz => (carries_id_iff _ _).1 hyz ▸ hS v.isLower x.isUpper w.isLower x.isUpper
      (H.crosses 1 2 (by decide)) h.diagram.lower rfl hyS
  rw [e, ← (T.on E m κ).vertexIso_comp hR hE v w x] at s
  exact (cancel_mono _).1 (s.symm.trans (Category.comp_id _))

/-- **Isotopies carry each vertex** by the identification, if the tuples of the system depend on the
circles only. -/
theorem SurfaceTheory.carryVertex_eq_of_isTrivial
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S R a₀ b₀ S R a₀ b₀)
    {X : SurfaceMotion E} (hX : X.IsTrivial) (hv : IsCarried X.map v.path w.path) :
    T.carryVertex (hX.agreeOn _ κ) hv = ((T.on E m κ).vertexIso hR hE v w).hom := by
  have hk : E.k = 1 := hv.diagram.one
  obtain ⟨-, y₀, i, -⟩ := exists_isImage (H X hX) hR hk v w.surface
  have hl : range (range ∘ y₀.lower) = range (range ∘ w.lower) := by
    rw [i.1]
    exact hv.diagram.lower
  have hu : range (range ∘ y₀.upper) = range (range ∘ w.upper) := by
    rw [i.2]
    exact hv.diagram.upper
  let y : CircleVertex m f S R a₀ b₀ := { y₀ with
    surface := w.surface
    path := (isCarriedDiagram_refl hk hl hu).datum (mem_of_range_eq hS hk hl hu) w.path }
  have h₁ : IsCarried (.refl _ _ _) y.path w.path :=
    isCarried_datum _ (mem_of_range_eq hS hk hl hu) (hR.isClassClosed y₀) w.path
  have h₂ : IsCarried X.map v.path y.path :=
    ⟨i.isCarriedDiagram hk, i.mem (H X hX) hk, hR.isClassClosed v, hv.path⟩
  have hκ : AgreeOn (.refl _ _ _) (circleSpan a₀ ⊓ circleSpan b₀) κ κ := fun l _ =>
    (congrArg l (pullback_id κ)).symm ▸ rfl
  have e : T.carryVertex (v := v) (w := y) (hX.agreeOn _ κ) h₂ ≫
      T.carryVertex (v := y) (w := w) hκ h₁ = T.carryVertex (hX.agreeOn _ κ) hv :=
    T.carry_comp h₂ h₁ hv _ _ _
  rw [← e, T.carryVertex_eq_vertexIso hR hE H hX (w := y) h₂ i,
    T.carryVertex_refl hS hR hE (v := y) h₁, (T.on E m κ).vertexIso_comp]

end RefinedNotions.SignedNaturality
