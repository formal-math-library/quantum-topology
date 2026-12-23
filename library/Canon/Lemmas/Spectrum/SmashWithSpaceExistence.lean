import Canon.AlgebraicTopology.Spectrum.IndexingSetEquivalence
import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.AlgebraicTopology.Spectrum.SpaceTensor
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Topology.CompactOpen

/-!
# Smash products of spectra with based spaces exist

For every indexing set, in particular on an infinite-dimensional universe, every spectrum `E` and
every based space `X`, the smash product `E ∧ X` exists: it is the spectrification of the
prespectrum `V ↦ E V ∧ X`.

## Main results

* `CoordinateFree.Prespectrum.spaceSmash`: the prespectrum `V ↦ E V ∧ X`.
* `CoordinateFree.SmashWithSpace.ofSpectrification`: its spectrification is `E ∧ X`.
-/

universe u v w w'

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

namespace Prespectrum

variable (E : Prespectrum.{u, w} A) {X : Type v} [TopologicalSpace X] (x₀ : X)

/-- The structure map `(E V ∧ X) × S^{W - V} → E W ∧ X`, that of `E` on the first coordinate. -/
def spaceSmashPush {V W : A} (h : V.1 ≤ W.1)
    (q : SmashProduct (E.base V) x₀ × OnePoint ↥(W.1 ⊓ V.1ᗮ)) : SmashProduct (E.base W) x₀ :=
  Quot.lift (fun p => SmashProduct.mk (E.base W) x₀ (E.structureMap V W h (p.1, q.2)) p.2)
    (fun p p' hp => by
      have key : ∀ r : E.space V × X, r.1 = E.base V →
          E.structureMap V W h (r.1, q.2) = E.base W := fun r hr => by
        rw [hr, E.structureMap_base]
      exact Quot.sound ⟨hp.1.imp_left (key p), hp.2.imp_left (key p')⟩) q.1

theorem continuous_spaceSmashPush {V W : A} (h : V.1 ≤ W.1) : Continuous (E.spaceSmashPush x₀ h) :=
  isQuotientMap_quot_mk.continuous_lift_prod_left <| continuous_quot_mk.comp <|
    ((E.structureMap V W h).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)

/-- The prespectrum `V ↦ E V ∧ X`. -/
def spaceSmash : Prespectrum.{u, max v w} A where
  space V := SmashProduct (E.base V) x₀
  base V := SmashProduct.base (E.base V) x₀
  structureMap V W h := ⟨E.spaceSmashPush x₀ h, E.continuous_spaceSmashPush x₀ h⟩
  structureMap_base V W h a := Quot.sound ⟨.inr rfl, .inl rfl⟩
  structureMap_infty V W h q := by
    induction q using Quot.ind with
    | mk p => exact Quot.sound ⟨.inl (E.structureMap_infty V W h p.1), .inl rfl⟩
  structureMap_self V q := by
    induction q using Quot.ind with
    | mk p =>
      exact congrArg (fun e => SmashProduct.mk (E.base V) x₀ e p.2) (E.structureMap_self V p.1)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ q a b := by
    induction q using Quot.ind with
    | mk p =>
      exact congrArg (fun e => SmashProduct.mk (E.base V₃) x₀ e p.2)
        (E.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ p.1 a b)

/-- The quotient maps `E V × X → E V ∧ X` are a pairing. -/
def spaceSmashUnit : SpacePairingHom E x₀ (E.spaceSmash x₀) where
  map V := ⟨fun p => SmashProduct.mk (E.base V) x₀ p.1 p.2, continuous_quot_mk⟩
  map_base_left _ _ := Quot.sound ⟨.inl rfl, .inl rfl⟩
  map_base_right _ _ := Quot.sound ⟨.inr rfl, .inl rfl⟩
  map_structureMap _ _ _ _ _ := rfl

variable {E x₀}

/-- The map `E ∧ X → Y` of prespectra given by a pairing. -/
def spaceSmashDesc {Y : Prespectrum.{u, max v w} A} (g : SpacePairingHom E x₀ Y) :
    E.spaceSmash x₀ ⟶ Y where
  map V := ⟨Quot.lift (g.map V) fun p p' hp => by
      have key : ∀ r : E.space V × X, r.1 = E.base V ∨ r.2 = x₀ → g.map V r = Y.base V := by
        rintro ⟨e, x⟩ (rfl | rfl)
        · exact g.map_base_left V x
        · exact g.map_base_right V e
      rw [key p hp.1, key p' hp.2],
    continuous_quot_lift _ (g.map V).continuous⟩
  map_base V := g.map_base_left V x₀
  map_structureMap V W h q := by
    obtain ⟨q, a⟩ := q
    induction q using Quot.ind with
    | mk p => exact g.map_structureMap V W h (p.1, a) p.2

end Prespectrum

/-- A pairing followed by a map of prespectra. -/
def SpacePairingHom.postcomp {E : Prespectrum.{u, w} A} {X : Type v} [TopologicalSpace X] {x₀ : X}
    {Y Z : Prespectrum.{u, w'} A} (g : SpacePairingHom E x₀ Y) (f : Y ⟶ Z) :
    SpacePairingHom E x₀ Z where
  map V := (f.map V).comp (g.map V)
  map_base_left V x := (congrArg (f.map V) (g.map_base_left V x)).trans (f.map_base V)
  map_base_right V e := (congrArg (f.map V) (g.map_base_right V e)).trans (f.map_base V)
  map_structureMap V W h p x :=
    (congrArg (f.map W) (g.map_structureMap V W h p x)).trans (f.map_structureMap V W h _)

/-- The smash product `E ∧ X`: the spectrification of `V ↦ E V ∧ X`. -/
def SmashWithSpace.ofSpectrification (E : Spectrum.{u, u} A) {X : Type u} [TopologicalSpace X]
    (x₀ : X) : SmashWithSpace.{u, u, u} E x₀ where
  spectrum := Prespectrum.spectrification (E.obj.spaceSmash x₀)
  unit := (E.obj.spaceSmashUnit x₀).postcomp (E.obj.spaceSmash x₀).toSpectrification
  universal Y g := by
    let k := Prespectrum.spaceSmashDesc g
    refine ⟨Prespectrum.descend k, fun V => ContinuousMap.ext fun p => ?_, fun f hf => ?_⟩
    · exact congrArg (fun F : E.obj.spaceSmash x₀ ⟶ Y.obj =>
        F.map V ((E.obj.spaceSmashUnit x₀).map V p)) (Prespectrum.toSpectrification_descend k)
    · refine Prespectrum.spectrification_hom_ext ?_
      rw [Prespectrum.toSpectrification_descend]
      refine Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun q => ?_)
      induction q using Quot.ind with
      | mk p => exact DFunLike.congr_fun (hf V) p

end CoordinateFree
