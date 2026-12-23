import Canon.Lemmas.Spectrum.SmashWithSpaceExistence
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Smash products and function spectra

For a locally compact based space `X` the levelwise based mapping spaces `F(X, Y)` of a spectrum
`Y` form a spectrum, and maps `E ∧ X → Y` are maps `E → F(X, Y)`. So the smash product with `X` is
a functor that is left adjoint to `F(X, -)`, and smash products can be iterated.

## Main results

* `CoordinateFree.Spectrum.spaceFunction`: the function spectrum `F(X, Y)`.
* `CoordinateFree.SmashWithSpace.homEquiv`: maps `E ∧ X → Y` are pairings of `E` and `X` into `Y`.
* `CoordinateFree.SpacePairingHom.equivFunction`: these pairings are maps `E → F(X, Y)`.
* `CoordinateFree.SmashWithSpace.functionAdjunction`: `- ∧ X` is left adjoint to `F(X, -)`.
-/

universe u v w

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The levelwise based mapping spaces of a spectrum out of a locally compact based space form a
spectrum. -/
theorem Prespectrum.isSpectrum_function {Y : Prespectrum.{u, w} A} (hY : Y.IsSpectrum) {X : Type v}
    [TopologicalSpace X] [LocallyCompactSpace X] (x₀ : X) : (Y.function x₀).IsSpectrum := by
  intro V W h
  have hc := Prespectrum.isSpectrum_cotensor X hY V W h
  let j : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((Y.function x₀).base W) →
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((Y.cotensor X).base W) := fun F =>
    ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C((Y.function x₀).space W, C(X, Y.space W))).comp F.1,
      congrArg Subtype.val F.2⟩
  have hj : Continuous j :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
  have hf : Continuous ((Y.function x₀).adjointStructureMap V W h) :=
    ((Y.function x₀).structureMap V W h).curry.continuous.subtype_mk _
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨.of_comp hf hj ?_, fun F => ?_⟩
  · exact hc.isEmbedding.comp IsEmbedding.subtypeVal
  · obtain ⟨(f : C(X, Y.space V)), hf⟩ := hc.surjective (j F)
    have hF : ∀ a x, Y.structureMap V W h (f x, a) = (F.1 a).1 x := fun a x =>
      congrArg (fun G => (show C(X, Y.space W) from G.1 a) x) hf
    refine ⟨⟨f, (hY V W h).injective (Subtype.ext (ContinuousMap.ext fun a => ?_))⟩,
      Subtype.ext (ContinuousMap.ext fun a => Subtype.ext (ContinuousMap.ext fun x => hF a x))⟩
    exact (hF a x₀).trans ((F.1 a).2.trans (Y.structureMap_base V W h a).symm)

/-- The function spectrum `F(X, Y)` of based maps out of a locally compact based space. -/
def Spectrum.spaceFunction (Y : Spectrum.{u, w} A) {X : Type v} [TopologicalSpace X]
    [LocallyCompactSpace X] (x₀ : X) : Spectrum.{u, max v w} A :=
  ⟨Y.obj.function x₀, Prespectrum.isSpectrum_function Y.property x₀⟩

/-- Pairings of a prespectrum `E` and a locally compact based space `X` into `Y` are the maps
`E → F(X, Y)`. -/
def SpacePairingHom.equivFunction {E Y : Prespectrum.{u, w} A} {X : Type w} [TopologicalSpace X]
    [LocallyCompactSpace X] {x₀ : X} : SpacePairingHom E x₀ Y ≃ (E ⟶ Y.function x₀) where
  toFun g :=
    { map := fun V => ⟨fun e => ⟨(g.map V).curry e, g.map_base_right V e⟩,
        (g.map V).curry.continuous.subtype_mk _⟩
      map_base := fun V => Subtype.ext (ContinuousMap.ext fun x => g.map_base_left V x)
      map_structureMap := fun V W h p =>
        Subtype.ext (ContinuousMap.ext fun x => g.map_structureMap V W h p x) }
  invFun f :=
    { map := fun V => ⟨fun p => (f.map V p.1).1 p.2, continuous_eval.comp
        ((continuous_subtype_val.comp ((f.map V).continuous.comp continuous_fst)).prodMk
          continuous_snd)⟩
      map_base_left := fun V x => congrArg (fun φ => φ.1 x) (f.map_base V)
      map_base_right := fun V e => (f.map V e).2
      map_structureMap := fun V W h p x => congrArg (fun φ => φ.1 x) (f.map_structureMap V W h p) }
  left_inv _ := rfl
  right_inv _ := rfl

namespace SmashWithSpace

section Map

variable {E E' E'' : Spectrum.{u, w} A} {X X' X'' : Type v} [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace X''] {x₀ : X} {x₀' : X'} {x₀'' : X''}

theorem bijective_postcomp_unit (P : SmashWithSpace E x₀) (Y : Spectrum.{u, max w v} A) :
    Function.Bijective fun f : P.spectrum ⟶ Y => P.unit.postcomp f.hom := by
  refine ⟨fun f f' h => ?_, fun g => ?_⟩
  · exact (P.universal Y (P.unit.postcomp f.hom)).unique (fun _ => rfl)
      fun V => congrFun (congrArg SpacePairingHom.map h.symm) V
  · obtain ⟨f, hf, -⟩ := P.universal Y g
    exact ⟨f, SpacePairingHom.ext (funext hf)⟩

/-- Maps out of `E ∧ X` are the pairings of `E` and `X`. -/
def homEquiv (P : SmashWithSpace E x₀) (Y : Spectrum.{u, max w v} A) :
    (P.spectrum ⟶ Y) ≃ SpacePairingHom E.obj x₀ Y.obj :=
  Equiv.ofBijective _ (P.bijective_postcomp_unit Y)

theorem homEquiv_symm_unit (P : SmashWithSpace E x₀) {Y : Spectrum.{u, max w v} A}
    (g : SpacePairingHom E.obj x₀ Y.obj) (V : A) (e : E.obj.space V) (x : X) :
    ((P.homEquiv Y).symm g).hom.map V (P.unit.map V (e, x)) = g.map V (e, x) :=
  congrArg (fun k : SpacePairingHom E.obj x₀ Y.obj => k.map V (e, x))
    ((P.homEquiv Y).apply_symm_apply g)

/-- Maps out of `E ∧ X` that agree on the points `e ∧ x` are equal. -/
theorem hom_ext (P : SmashWithSpace E x₀) {Y : Spectrum.{u, max w v} A} {f f' : P.spectrum ⟶ Y}
    (h : ∀ V e x, f.hom.map V (P.unit.map V (e, x)) = f'.hom.map V (P.unit.map V (e, x))) :
    f = f' :=
  (P.homEquiv Y).injective
    (SpacePairingHom.ext (funext fun V => ContinuousMap.ext fun p => h V p.1 p.2))

/-- The map `f ∧ φ : E ∧ X → E' ∧ X'`. -/
def map (P : SmashWithSpace E x₀) (P' : SmashWithSpace E' x₀') (f : E ⟶ E')
    (φ : ContinuousMap.BasedMap x₀ x₀') : P.spectrum ⟶ P'.spectrum :=
  (P.homEquiv P'.spectrum).symm
    { map := fun V => (P'.unit.map V).comp ((f.hom.map V).prodMap φ.1)
      map_base_left := fun V x =>
        (congrArg (fun e => P'.unit.map V (e, φ.1 x)) (f.hom.map_base V)).trans
          (P'.unit.map_base_left V _)
      map_base_right := fun V e =>
        (congrArg (fun x => P'.unit.map V (f.hom.map V e, x)) φ.2).trans
          (P'.unit.map_base_right V _)
      map_structureMap := fun V W h p x =>
        (congrArg (fun e => P'.unit.map W (e, φ.1 x)) (f.hom.map_structureMap V W h p)).trans
          (P'.unit.map_structureMap V W h _ _) }

theorem map_unit (P : SmashWithSpace E x₀) (P' : SmashWithSpace E' x₀') (f : E ⟶ E')
    (φ : ContinuousMap.BasedMap x₀ x₀') (V : A) (e : E.obj.space V) (x : X) :
    (P.map P' f φ).hom.map V (P.unit.map V (e, x)) = P'.unit.map V (f.hom.map V e, φ.1 x) :=
  P.homEquiv_symm_unit _ V e x

theorem map_id (P : SmashWithSpace E x₀) : P.map P (𝟙 E) ⟨.id X, rfl⟩ = 𝟙 P.spectrum :=
  P.hom_ext fun V e x => P.map_unit P (𝟙 E) ⟨.id X, rfl⟩ V e x

theorem map_comp (P : SmashWithSpace E x₀) (P' : SmashWithSpace E' x₀')
    (P'' : SmashWithSpace E'' x₀'') (f : E ⟶ E') (f' : E' ⟶ E'')
    (φ : ContinuousMap.BasedMap x₀ x₀') (φ' : ContinuousMap.BasedMap x₀' x₀'') :
    P.map P'' (f ≫ f') ⟨φ'.1.comp φ.1, (congrArg φ'.1 φ.2).trans φ'.2⟩ =
      P.map P' f φ ≫ P'.map P'' f' φ' :=
  P.hom_ext fun V e x => by
    refine (P.map_unit P'' _ _ V e x).trans (Eq.symm ?_)
    exact (congrArg ((P'.map P'' f' φ').hom.map V) (P.map_unit P' f φ V e x)).trans
      (P'.map_unit P'' f' φ' V _ _)

end Map

end SmashWithSpace

/-- The functor `E ↦ E ∧ X` on spectra. -/
def SmashWithSpace.functor {X : Type u} [TopologicalSpace X] (x₀ : X) :
    Spectrum.{u, u} A ⥤ Spectrum.{u, u} A where
  obj E := (SmashWithSpace.ofSpectrification E x₀).spectrum
  map f := (SmashWithSpace.ofSpectrification _ x₀).map (.ofSpectrification _ x₀) f ⟨.id X, rfl⟩
  map_id _ := SmashWithSpace.map_id _
  map_comp f g :=
    SmashWithSpace.map_comp _ (.ofSpectrification _ x₀) _ f g ⟨.id X, rfl⟩ ⟨.id X, rfl⟩

/-- The functor `Y ↦ F(X, Y)` on spectra, for a locally compact based space `X`. -/
def SmashWithSpace.functionFunctor {X : Type w} [TopologicalSpace X] [LocallyCompactSpace X]
    (x₀ : X) : Spectrum.{u, w} A ⥤ Spectrum.{u, w} A where
  obj Y := Y.spaceFunction x₀
  map {Y Z} f := ObjectProperty.homMk
    { map := fun V => ⟨fun φ => ⟨(f.hom.map V).comp φ.1,
          (congrArg (f.hom.map V) φ.2).trans (f.hom.map_base V)⟩,
        ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _⟩
      map_base := fun V => Subtype.ext (ContinuousMap.ext fun _ => f.hom.map_base V)
      map_structureMap := fun V W h p =>
        Subtype.ext (ContinuousMap.ext fun x => f.hom.map_structureMap V W h (p.1.1 x, p.2)) }

/-- For a locally compact based space `X` the smash product `- ∧ X` is left adjoint to the function
spectrum `F(X, -)`: a map `f : E ∧ X → Y` corresponds to `e ↦ (x ↦ f (e ∧ x))`. -/
def SmashWithSpace.functionAdjunction {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    (x₀ : X) : SmashWithSpace.functor (A := A) x₀ ⊣ SmashWithSpace.functionFunctor x₀ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun E Y => ((SmashWithSpace.ofSpectrification E x₀).homEquiv Y).trans
        (SpacePairingHom.equivFunction.trans
          ((Prespectrum.IsSpectrum (A := A)).fullyFaithfulι.homEquiv (X := E)
            (Y := Y.spaceFunction x₀)).symm)
      homEquiv_naturality_left_symm := fun {E' E Y} f g => by
        refine (SmashWithSpace.ofSpectrification E' x₀).hom_ext fun V e x => ?_
        refine (SmashWithSpace.homEquiv_symm_unit _ _ V e x).trans (Eq.symm ?_)
        exact (congrArg (((SmashWithSpace.ofSpectrification E x₀).homEquiv Y).symm
            (SpacePairingHom.equivFunction.symm g.hom) |>.hom.map V)
          (SmashWithSpace.map_unit _ (.ofSpectrification E x₀) f ⟨.id X, rfl⟩ V e x)).trans
          (SmashWithSpace.homEquiv_symm_unit _ _ V (f.hom.map V e) x)
      homEquiv_naturality_right := fun f g => rfl }

end CoordinateFree
