import Canon.Lemmas.Supergeometry.Line.ConstantTheory
import Canon.Lemmas.Supergeometry.Line.LabelTwist

/-!
# Field theories of the twist of a set of labels

An element `i` of a finite set `F` of labels gives a field theory twisted by `labelTwist F`: a
function on the labellings of the components of a bordism acts by its value at the labelling with
the constant label `i`.

## Main definitions

* `Supermanifold.labelTheory i g`: the field theory.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

open ModuleSheaf LineBordism FiniteCovering

variable {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} {F : Type} [Finite F] (i : F)

/-- The labelling with a constant label. -/
def LineBordism.constLabels (B : LineBordism Y₀ Y₁) (U : Opens S.space) : (B.labels F).Section U :=
  ⟨fun _ => ⟨fun _ => i, .const i⟩, .const i⟩

/-- The functions on the labellings of a bordism act by their value at the labelling with a constant
label. -/
def LineBordism.actLabel (B : LineBordism Y₀ Y₁) :
    Bilinear ((B.labels F).sheaf (functionsSheaf S)) (functionsSheaf S) (functionsSheaf S) where
  app U := ((mulBilinear S).app U).comp (value le_rfl (B.constLabels i U))
  continuous U := ((mulBilinear S).continuous U).comp
    (((continuous_value' _ _).comp continuous_fst).prodMk continuous_snd)
  natural {U U'} h x y := (congrArg ((mulBilinear S).app U · ((functionsSheaf S).restrict h y))
    (restrict_value le_rfl h (B.constLabels i U') x).symm).trans ((mulBilinear S).natural h _ _)
  app_smul_left U a x y := (congrArg ((mulBilinear S).app U · y) ((value_smul le_rfl _ a x).trans
    (congrArg (· • value le_rfl (B.constLabels i U) x) (S.restrict_refl U a)))).trans
      ((mulBilinear S).app_smul_left U a _ y)
  app_smul_right U a _ y := (mulBilinear S).app_smul_right U a _ y
  app_parity U _ _ := (mulBilinear S).app_parity U _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [K.Boundaryless]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

/-- The field theory of a label. -/
def labelTheory (g : C^∞⟮I, X; K, Z⟯) : LineFieldTheory (labelTwist F K Z) I X g :=
  let Φ := constantTheory g
  { obj := Φ.obj
    scalars := Φ.scalars
    map := Φ.map
    isPullback_map := Φ.isPullback_map
    map_id := Φ.map_id
    map_comp := Φ.map_comp
    map_flip := Φ.map_flip
    act := fun B => B.toLineBordism.actLabel i
    one_act := fun {S} _ U x => one_mul (M := S.functions U) _
    glue_act := fun {S} _ _ _ _ _ _ _ U x₂ x₁ e => mul_assoc (G := S.functions U) _ _ _
    map_act := fun {_ S f} _ _ _ _ _ B φ _ _ _ _ U x e => by
      have hx := φ.value_pullLabels φ.isFibrewise le_rfl (B.toLineBordism.constLabels i U) le_rfl x
        le_rfl
      rw [(functionsSheaf _).restrict_refl] at hx
      exact (map_mul (f.pullback U).toAlgHom _ _).trans
        (congrArg (mulBilinear _ |>.app _ · ((pullbackMap f).app U e)) hx.symm)
    union := Φ.union
    isTensor_union := Φ.isTensor_union
    union_comm := Φ.union_comm
    union_assoc := Φ.union_assoc
    map_union := Φ.map_union
    act_union := fun {S} _ _ _ _ _ _ _ C _ _ _ _ _ _ _ _ U _ _ _ _ p q h h' => mul_comm q p ▸
      (S.functions U).mul_mul_mul_comm_of_parity h'
        (h.value le_rfl (C.toLineBordism.constLabels i U))
    unit := Φ.unit
    isFreeOn_unit := Φ.isFreeOn_unit
    map_unit := Φ.map_unit
    unit_union := Φ.unit_union }

end Supermanifold

end
