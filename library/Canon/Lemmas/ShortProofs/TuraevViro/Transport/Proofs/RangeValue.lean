/-
The values of triangulated cobordisms between the images of the projectors.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.ClassMap
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.MapInvariance

/-!
# The values between the images of the projectors

When state sums commute with the projectors, the values of triangulated cobordisms between the
images compose along vertical composites of classes, and when moreover the projectors absorb the
identity classes, a cylinder between two chord-free triangulations of one surface that agree on
the circles identifies their images.

## Main definitions

* `ShortProofs.TuraevViro.rangeValue`: the value between the images.

## Main results

* `ShortProofs.TuraevViro.rangeValue_comp`: the value of a composite.
* `ShortProofs.TuraevViro.bijective_rangeValue_cylinder`: the cylinder identifies the images.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory TensorCat BordismB
open _root_.TuraevViro

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' S'' : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {W' : TwoBordism S' S''} {W'' : TwoBordism S S''} {ι : Type} {p : ι → N.carrier}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {T'' : SurfaceTriangulation reversed S'' p}

/-- The value of a triangulated cobordism between the images of the projectors. -/
def rangeValue (K : CobordismTriangulation W T T') (Y : ι → Center C) :
    LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩) →ₗ[k]
      LinearMap.range (T'.closure.projector k Y ⟨r.1, r.2.1⟩) :=
  (K.value k Y r D).restrict fun x _ => ⟨K.relative.map k Y r D x, rfl⟩

/-- The value between the images is the value. -/
@[simp]
theorem coe_rangeValue (K : CobordismTriangulation W T T') (Y : ι → Center C)
    (x : LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)) :
    (rangeValue k r D K Y x : T'.closure.space k Y) = K.value k Y r D x.1 :=
  rfl

variable [Fintype ι] (hD₀ : D.1 ≠ 0) {Y : ι → Center C}

include hD₀ in
/-- **The values compose along vertical composites of classes.** -/
theorem rangeValue_comp (K : CobordismTriangulation W T T')
    (K' : CobordismTriangulation W' T' T'') (K'' : CobordismTriangulation W'' T T'')
    (hproj : T''.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K'.relative.map k Y r D =
      K'.relative.map k Y r D ∘ₗ T'.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hc : TwoBordism.Class.IsVComp (TwoBordism.Class.mk W) (TwoBordism.Class.mk W')
      (TwoBordism.Class.mk W'')) :
    rangeValue k r D K' Y ∘ₗ rangeValue k r D K Y = rangeValue k r D K'' Y := by
  have h := ShortProofs.TuraevViroExtended.map_eq_comp_of_isVComp r D
    (fun {_ _ _ _} hV {_ _} L L' Y => ShortProofs.TVInvariance.map_eq_of_mk_eq_mk Y r D hD₀ hV L L')
    hc K K' K'' Y
  refine LinearMap.ext fun x => Subtype.ext ?_
  let P := T''.closure.projector k Y ⟨r.1, r.2.1⟩
  show P (K'.relative.map k Y r D (T'.closure.projector k Y ⟨r.1, r.2.1⟩
    (K.relative.map k Y r D x.1))) = P (K''.relative.map k Y r D x.1)
  refine (congrArg P (LinearMap.congr_fun hproj (K.relative.map k Y r D x.1)).symm).trans ?_
  refine (LinearMap.congr_fun (ShortProofs.TuraevViroExtended.projector_comp_self k T''.closure _
    (ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀) Y) _).trans ?_
  exact congrArg P (LinearMap.congr_fun h x.1).symm

include hD₀ in
/-- The value between the images depends on the class only. -/
theorem rangeValue_eq_of_mk_eq_mk {W₂ : TwoBordism S S'}
    (h : TwoBordism.Class.mk W = TwoBordism.Class.mk W₂) (K : CobordismTriangulation W T T')
    (K₂ : CobordismTriangulation W₂ T T') : rangeValue k r D K Y = rangeValue k r D K₂ Y :=
  LinearMap.ext fun x => Subtype.ext (congrArg
    (fun g : T.closure.space k Y →ₗ[k] T'.closure.space k Y =>
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ (g x.1))
    (ShortProofs.TVInvariance.map_eq_of_mk_eq_mk Y r D hD₀ h K K₂))

include hD₀ in
omit [Fintype ι] in
/-- An absorbed triangulation acts as the identity on the image. -/
theorem rangeValue_eq_id {E : TwoBordism S S} (K : CobordismTriangulation E T T)
    (hid : T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      T.closure.projector k Y ⟨r.1, r.2.1⟩) :
    rangeValue k r D K Y = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext ((LinearMap.congr_fun hid x.1).trans
    ((ShortProofs.TuraevViroExtended.mem_range_projector_iff k _ _
      (ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀) Y _).1 x.2))

include hD₀ in
/-- **A cylinder between agreeing chord-free triangulations identifies the images**, when state
sums commute with the projectors and these absorb the identity class. -/
theorem bijective_rangeValue_cylinder {T₂ : SurfaceTriangulation reversed S p}
    (hproj : ∀ {W : TwoBordism S S} {A B : SurfaceTriangulation reversed S p}
      (K : CobordismTriangulation W A B),
      B.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ A.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hid : ∀ {W : TwoBordism S S}, TwoBordism.Class.mk W = TwoBordism.Class.id S →
      ∀ {A : SurfaceTriangulation reversed S p} (K : CobordismTriangulation W A A),
        A.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          A.closure.projector k Y ⟨r.1, r.2.1⟩)
    {E : TwoBordism S S} (hE : TwoBordism.Class.mk E = TwoBordism.Class.id S)
    (hT : T.IsChordFree) (hT₂ : T₂.IsChordFree) (K : CobordismTriangulation E T T₂) :
    Function.Bijective (rangeValue k r D K Y) := by
  obtain ⟨K'⟩ := ShortProofs.TuraevViroExtended.nonempty_cobordismTriangulation E
    K.agreeOnCircles.symm hT₂.haveNoCommonChord
  have hfix : ∀ {A B : SurfaceTriangulation reversed S p}, A.IsChordFree →
      ∀ (L : CobordismTriangulation E A B) (L' : CobordismTriangulation E B A),
        rangeValue k r D L' Y ∘ₗ rangeValue k r D L Y = LinearMap.id := by
    intro A B hA L L'
    obtain ⟨L₀⟩ := ShortProofs.TuraevViroExtended.nonempty_cobordismTriangulation E
      (SurfaceTriangulation.AgreeOnCircles.refl A) hA.haveNoCommonChord
    rw [rangeValue_comp k r D hD₀ L L' L₀ (hproj L') ?_]
    · exact rangeValue_eq_id k r D hD₀ L₀ (hid hE L₀)
    · rw [hE]
      exact (TwoBordism.Class.isVComp_id (TwoBordism.Class.id S)).1
  exact ⟨fun a b hab => (LinearMap.congr_fun (hfix hT K K') a).symm.trans
      ((congrArg (rangeValue k r D K' Y) hab).trans (LinearMap.congr_fun (hfix hT K K') b)),
    fun b => ⟨rangeValue k r D K' Y b, LinearMap.congr_fun (hfix hT₂ K' K) b⟩⟩

end ShortProofs.TuraevViro
