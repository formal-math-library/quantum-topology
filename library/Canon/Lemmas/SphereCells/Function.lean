import Canon.AlgebraicTopology.Spectrum.SpaceAction

/-!
# Function spectra and pairings

For a locally compact based space `X` the function prespectrum `F(X, E)` of a spectrum `E` is a
spectrum, and the pairings of a spectrum with `X` into `E` are the maps to `F(X, E)`.

## Main results

* `CoordinateFree.isSpectrum_function`: `F(X, E)` is a spectrum.
* `CoordinateFree.SpacePairingHom.curry`: the map to `F(X, E)` of a pairing.
* `CoordinateFree.SpacePairingHom.ofHom`: the pairing of a map to `F(X, E)`.
-/

universe u w

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {X : Type} [TopologicalSpace X] {x₀ : X}

/-- The function prespectrum of a spectrum is a spectrum. -/
theorem isSpectrum_function [LocallyCompactSpace X] (E : Spectrum.{u, w} A) (x₀ : X) :
    Prespectrum.IsSpectrum (E.obj.function x₀) := by
  intro V W h
  have : FiniteDimensional ℝ W.1 := A.finiteDimensional_of_mem W.1 W.2
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_inf_left W.1 V.1ᗮ
  have : ProperSpace ↥(W.1 ⊓ V.1ᗮ) := FiniteDimensional.proper ℝ _
  let e := (E.property V W h).homeomorph
  let G := ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((E.obj.function x₀).base W)
  -- the loop of values at a point of `X`
  let val (p : G × X) : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (E.obj.base W) :=
    ⟨⟨fun a => (p.1.1 a).1 p.2,
        (continuous_eval_const p.2).comp (continuous_subtype_val.comp p.1.1.continuous)⟩,
      congrArg (fun k => k.1 p.2) p.1.2⟩
  have hval : Continuous val := by
    have h₁ : Continuous fun q : (G × X) × OnePoint ↥(W.1 ⊓ V.1ᗮ) => q.1.1.1 q.2 :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
    exact (ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_subtype_val.comp h₁).eval (continuous_snd.comp continuous_fst))).subtype_mk _
  have hbase (g : G) : val (g, x₀) = e (E.obj.base V) := Subtype.ext (ContinuousMap.ext fun a =>
    (g.1 a).2.trans (E.obj.structureMap_base V W h a).symm)
  let inv (g : G) : ContinuousMap.BasedMap x₀ (E.obj.base V) :=
    ⟨⟨fun x => e.symm (val (g, x)), e.symm.continuous.comp (hval.comp (Continuous.prodMk_right g))⟩,
      (congrArg e.symm (hbase g)).trans (e.symm_apply_apply _)⟩
  exact Homeomorph.isHomeomorph
    { toFun := (E.obj.function x₀).adjointStructureMap V W h
      invFun := inv
      left_inv := fun f => Subtype.ext (ContinuousMap.ext fun x => e.symm_apply_apply (f.1 x))
      right_inv := fun g => Subtype.ext (ContinuousMap.ext fun a => Subtype.ext
        (ContinuousMap.ext fun x => congrArg (fun k => k.1 a) (e.apply_symm_apply (val (g, x)))))
      continuous_toFun := ((E.obj.function x₀).structureMap V W h).curry.continuous.subtype_mk _
      continuous_invFun := (ContinuousMap.continuous_of_continuous_uncurry
        (fun g => (inv g).1) (e.symm.continuous.comp hval)).subtype_mk _ }

namespace SpacePairingHom

variable {E Y Z : Prespectrum.{u, w} A}

/-- A pairing followed by a map of prespectra. -/
def comp (g : SpacePairingHom E x₀ Y) (f : Y ⟶ Z) : SpacePairingHom E x₀ Z where
  map V := (f.map V).comp (g.map V)
  map_base_left V x := (congrArg (f.map V) (g.map_base_left V x)).trans (f.map_base V)
  map_base_right V e := (congrArg (f.map V) (g.map_base_right V e)).trans (f.map_base V)
  map_structureMap V W h p x :=
    (congrArg (f.map W) (g.map_structureMap V W h p x)).trans (f.map_structureMap V W h _)

/-- The map to the function prespectrum of a pairing. -/
def curry (g : SpacePairingHom E x₀ Y) : E ⟶ Y.function x₀ where
  map V := ⟨fun e => ⟨(g.map V).curry e, g.map_base_right V e⟩,
    (g.map V).curry.continuous.subtype_mk _⟩
  map_base V := Subtype.ext (ContinuousMap.ext fun x => g.map_base_left V x)
  map_structureMap V W h p := Subtype.ext (ContinuousMap.ext fun x => g.map_structureMap V W h p x)

/-- The pairing of a map to the function prespectrum. -/
def ofHom [LocallyCompactSpace X] (φ : E ⟶ Y.function x₀) : SpacePairingHom E x₀ Y where
  map V := ⟨fun p => (φ.map V p.1).1 p.2, (continuous_subtype_val.comp
    ((φ.map V).continuous.comp continuous_fst)).eval continuous_snd⟩
  map_base_left V x := congrArg (fun k => k.1 x) (φ.map_base V)
  map_base_right V e := (φ.map V e).2
  map_structureMap V W h p x := congrArg (fun k => k.1 x) (φ.map_structureMap V W h p)

end SpacePairingHom

end CoordinateFree
