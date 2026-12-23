import Canon.Lemmas.FurtherNotions.RealScalars
import Canon.Lemmas.Supergeometry.Line.ClosedFamily
import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Lemmas.Supergeometry.Line.EmptyOver
import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# Values of field theories at circles

A field theory twisted by the constant twist gives a function on the parameter space to each family
of circles with a map to the target.

## Main definitions

* `Supermanifold.closedOver Y hY u`: circles with a map to the target as a bordism.
* `Supermanifold.LineFieldTheory.IsClosedValue`: the value of a field theory at circles.

## Main results

* `Supermanifold.LineFieldTheory.IsClosedValue.map`: values are natural in the parameter space.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open Supermanifold ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [SecondCountableTopology Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless]
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]
  {S' S : Supermanifold.{u}}

/-- A family of circles with a smooth map to a manifold as a bordism. -/
def closedOver (M : LineFamily S) (hM : IsProperMap M.proj) (u : MapToManifold I X M.total) :
    LineBordism.Over (emptyOver I X S) (emptyOver I X S) :=
  ⟨closedBordism M hM, u, Germ.isOver_of_isEmpty _ _ _, Germ.isOver_of_isEmpty _ _ _⟩

/-- An isometry of families of circles over a manifold as a map of bordisms. -/
def closedOverMap {f : Hom S' S} {M' : LineFamily S'} {hM' : IsProperMap M'.proj}
    {M : LineFamily S} {hM : IsProperMap M.proj} {u' : MapToManifold I X M'.total}
    {u : MapToManifold I X M.total} (φ : LineFamily.Isometry f M' M)
    (hφ : ∀ s, BijOn φ.map (M'.proj ⁻¹' {s}) (M.proj ⁻¹' {f s})) (hu : u.comp φ.map = u') :
    LineBordism.Over.Map f (closedOver M' hM' u') (closedOver M hM u) :=
  ⟨closedMap φ (hY' := hM') (hY := hM), isFibrewise_closedMap hφ, _, rfl,
    (u.comp_comp _ _).symm.trans (congrArg (MapToManifold.comp · _) hu)⟩

namespace LineFieldTheory

variable {g : C^∞⟮I, X; K, Z⟯}

/-- The function `r` is the value of a field theory at a family of circles. -/
def IsClosedValue (Φ : LineFieldTheory (constantTwist.{u} K Z) I X g) (M : LineFamily S)
    (hM : IsProperMap M.proj) (u : MapToManifold I X M.total) (r : S.functions ⊤) : Prop :=
  (Φ.act (closedOver M hM u)).app ⊤ (1 : S.functions ⊤)
    (Φ.unit (emptyOver I X S) inferInstance) = r • Φ.unit (emptyOver I X S) inferInstance

variable {Φ Ψ : LineFieldTheory (constantTwist.{u} K Z) I X g} {M : LineFamily S}
  {hM : IsProperMap M.proj} {u : MapToManifold I X M.total} {r : S.functions ⊤}

variable (Φ M hM u) in
theorem existsUnique_closedValue : ∃! r, Φ.IsClosedValue M hM u r := by
  let := S.functionsTopology ⊤
  have e := (Φ.isFreeOn_unit (emptyOver I X S) inferInstance).real ⊤
  rw [(Φ.obj _).restrict_refl] at e
  obtain ⟨r, hr⟩ := e.surjective ((Φ.act (closedOver M hM u)).app ⊤ (1 : S.functions ⊤)
    (Φ.unit (emptyOver I X S) inferInstance))
  exact ⟨r, hr.symm, fun r' hr' => e.injective (hr'.symm.trans hr.symm)⟩

theorem parity_unit {𝕜 : Type} [RCLike 𝕜] {T : LineTwist K Z} (Φ : LineFieldTheory T I X g 𝕜)
    (A : LineObject.Over I X S) (h : IsEmpty A.1.core.space) :
    (Φ.obj A).parity ⊤ (Φ.unit A h) = Φ.unit A h :=
  (Φ.map_flip (LineBordism.Over.flip _) rfl ⊤ _).symm.trans (Φ.map_unit _ h h)

theorem IsClosedValue.parity (h : Φ.IsClosedValue M hM u r) :
    Φ.IsClosedValue M hM u ((S.functions ⊤).parity r) := by
  let e := Φ.unit (emptyOver I X S) inferInstance
  have h₁ := (Φ.act (closedOver M hM u)).app_parity ⊤ (1 : S.functions ⊤) e
  have h₂ := (Φ.obj (emptyOver I X S)).parity_smul ⊤ r e
  rw [h, h₂, Φ.parity_unit] at h₁
  exact (congrArg (fun a : S.functions ⊤ => (Φ.act (closedOver M hM u)).app ⊤ a e)
    (map_one (S.functions ⊤).parity)).symm.trans h₁.symm

/-- Isomorphic field theories have the same values. -/
theorem IsClosedValue.iso (h : Φ.IsClosedValue M hM u r) (e : Φ.Iso Ψ) :
    Ψ.IsClosedValue M hM u r := by
  have k := e.hom_act (closedOver M hM u) ⊤ (1 : S.functions ⊤)
    (Φ.unit (emptyOver I X S) inferInstance)
  rw [h, e.hom_unit, map_smul, e.hom_unit] at k
  exact k.symm

theorem isClosedValue_pullback {h : C^∞⟮J, Y; I, X⟯} {u : MapToManifold J Y M.total} :
    (Φ.pullback h).IsClosedValue M hM u r ↔ Φ.IsClosedValue M hM (u.push h) r :=
  Iff.rfl

/-- Values are natural in the parameter space. -/
theorem IsClosedValue.map (h : Φ.IsClosedValue M hM u r) {f : Hom S' S} {M' : LineFamily S'}
    {hM' : IsProperMap M'.proj} {u' : MapToManifold I X M'.total} (φ : LineFamily.Isometry f M' M)
    (hφ : ∀ s, BijOn φ.map (M'.proj ⁻¹' {s}) (M.proj ⁻¹' {f s})) (hu : u.comp φ.map = u') :
    Φ.IsClosedValue M' hM' u' (f.onGlobal r) := by
  let χ := closedOverMap (hM' := hM') (hM := hM) φ hφ hu
  have k := Φ.map_act χ χ.source χ.target rfl rfl ⊤ (1 : S.functions ⊤) (Φ.unit _ inferInstance)
  rw [h, Φ.map_unit χ.source inferInstance inferInstance, (Φ.map χ.target).app_smul,
    Φ.map_unit χ.target inferInstance inferInstance] at k
  refine (congrArg (fun a => (Φ.act (closedOver M' hM' u')).app ⊤ a _)
    (map_one (f.pullback ⊤).toAlgHom).symm).trans (k.symm.trans ?_)
  exact congrArg (fun a : S'.functions ⊤ => a • Φ.unit (emptyOver I X S') inferInstance)
    (S'.restrict_refl ⊤ _).symm

end LineFieldTheory

end Supermanifold

end
