import Canon.AlgebraicTopology.Spectrum.SpaceTensor
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Spectrification is continuous and commutes with colimits and smash products

A spectrum `Z` has a cotensor by every locally compact space `K`, so the maps out of the
spectrification of `D` that depend continuously on a point of `K` are those out of `D`.  Hence
spectrification carries continuous families of maps to continuous families, and the smash product
of `K₊` with the spectrification of `D` has the universal property of that with `D`.  As a left
adjoint it preserves colimits.

## Main results

* `CoordinateFree.existsUnique_tensorHom_spectrification`
* `CoordinateFree.continuous_map_spectrification`
* `CoordinateFree.existsUnique_of_tensor_spectrification`
* `CoordinateFree.nonempty_isColimit_spectrification`
-/

universe u

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- Pairings of a locally compact space `K` with `D` are maps from `D` into a cotensor. -/
def tensorHomEquiv (K : Type u) [TopologicalSpace K] [LocallyCompactSpace K]
    (D Y : Prespectrum.{u, u} A) : TensorHom K D Y ≃ (D ⟶ Y.cotensor K) where
  toFun g :=
    { map := fun V => ((g.map V).comp ContinuousMap.prodSwap).curry
      map_base := fun V => ContinuousMap.ext fun k => g.map_base V k
      map_structureMap := fun V W h p => ContinuousMap.ext fun k => g.map_structureMap V W h k p }
  invFun f :=
    { map := fun V => (ContinuousMap.uncurry (f.map V)).comp ContinuousMap.prodSwap
      map_base := fun V k => DFunLike.congr_fun (F := C(K, Y.space V)) (f.map_base V) k
      map_structureMap := fun V W h k p =>
        DFunLike.congr_fun (F := C(K, Y.space W)) (f.map_structureMap V W h p) k }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A pairing of a locally compact space with `D` in a spectrum factors once through the
spectrification of `D`. -/
theorem existsUnique_tensorHom_spectrification (K : Type u) [TopologicalSpace K]
    [LocallyCompactSpace K] (D : Prespectrum.{u, u} A) (Z : Spectrum.{u, u} A)
    (g : TensorHom K D Z.obj) :
    ∃! f : TensorHom K ((spectrificationFunctor A).obj D).obj Z.obj, ∀ V k x,
      f.map V (k, ((spectrificationAdjunction A).unit.app D).map V x) = g.map V (k, x) := by
  let Y : Spectrum.{u, u} A := ⟨Z.obj.cotensor K, Prespectrum.isSpectrum_cotensor K Z.property⟩
  let η := (spectrificationAdjunction A).homEquiv D Y
  let f₀ := η.symm (tensorHomEquiv K D Z.obj g)
  have hf₀ : (spectrificationAdjunction A).unit.app D ≫ f₀.hom = tensorHomEquiv K D Z.obj g :=
    η.apply_symm_apply _
  refine ⟨(tensorHomEquiv K _ Z.obj).symm f₀.hom, fun V k x => ?_, fun f hf => ?_⟩
  · exact DFunLike.congr_fun (F := C(K, Z.obj.space V))
      (congrArg (fun q : D ⟶ Z.obj.cotensor K => q.map V x) hf₀) k
  · rw [Equiv.eq_symm_apply]
    refine congrArg (fun q : (spectrificationFunctor A).obj D ⟶ Y => q.hom)
      (η.injective (a₁ := ObjectProperty.homMk (tensorHomEquiv K _ Z.obj f)) (a₂ := f₀) ?_)
    rw [Equiv.apply_symm_apply]
    exact Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => ContinuousMap.ext
      fun k => hf V k x)

/-- The spectrification of `D` has the same smash products as `D`: a tensor of `K` with it is
universal for the pairings of `K` with `D` in spectra. -/
theorem existsUnique_of_tensor_spectrification (K : Type u) [TopologicalSpace K]
    [LocallyCompactSpace K] (D : Prespectrum.{u, u} A)
    (T : Tensor.{u, u, u, u} K ((spectrificationFunctor A).obj D)) (Z : Spectrum.{u, u} A)
    (g : TensorHom K D Z.obj) :
    ∃! f : T.spectrum ⟶ Z, ∀ V k x, f.hom.map V
      (T.unit.map V (k, ((spectrificationAdjunction A).unit.app D).map V x)) = g.map V (k, x) := by
  obtain ⟨g', hg', hu⟩ := existsUnique_tensorHom_spectrification K D Z g
  obtain ⟨f, hf, hf'⟩ := T.universal Z g'
  refine ⟨f, fun V k x => ?_, fun q hq => hf' q fun V => ?_⟩
  · exact (DFunLike.congr_fun (hf V) (k, _)).trans (hg' V k x)
  · let g'' : TensorHom K ((spectrificationFunctor A).obj D).obj Z.obj :=
      { map := fun V => (q.hom.map V).comp (T.unit.map V)
        map_base := fun V k => (congrArg (q.hom.map V) (T.unit.map_base V k)).trans
          (q.hom.map_base V)
        map_structureMap := fun V W h k p =>
          (congrArg (q.hom.map W) (T.unit.map_structureMap V W h k p)).trans
            (q.hom.map_structureMap V W h _) }
    exact congrArg (fun r => TensorHom.map r V) (hu g'' hq)

/-- Spectrification is continuous: it carries a continuous family of maps between prespectra,
parametrised by a compact Hausdorff space, to a continuous family. -/
theorem continuous_map_spectrification {D D' : Prespectrum.{u, u} A}
    [∀ V, CompactlyGeneratedSpace (D.space V)] {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {f : K → (D ⟶ D')} (hf : Continuous f) :
    Continuous fun k => (spectrificationFunctor A).map (f k) := by
  have hV (V : A) : Continuous fun k => (f k).map V :=
    (continuous_apply V).comp (continuous_induced_dom.comp hf)
  let η := (spectrificationAdjunction A).unit
  let Z := (spectrificationFunctor A).obj D'
  let φ (V : A) : C(D.space V, C(K, D'.space V)) :=
    ⟨fun x => ⟨fun k => (f k).map V x, (continuous_eval_const x).comp (hV V)⟩,
      continuous_from_compactlyGeneratedSpace _ fun T _ _ _ a ha =>
        (ContinuousMap.curry ⟨fun p : T × K => (f p.2).map V (a p.1),
          continuous_eval.comp ((((ContinuousMap.continuous_precomp ⟨a, ha⟩).comp
            (hV V)).comp continuous_snd).prodMk continuous_fst)⟩).continuous⟩
  let g : TensorHom K D Z.obj :=
    { map := fun V => (((η.app D').map V).comp (φ V).uncurry).comp ContinuousMap.prodSwap
      map_base := fun V k => (congrArg ((η.app D').map V) ((f k).map_base V)).trans
        ((η.app D').map_base V)
      map_structureMap := fun V W h k p =>
        (congrArg ((η.app D').map W) ((f k).map_structureMap V W h p)).trans
          ((η.app D').map_structureMap V W h _) }
  obtain ⟨g', hg', -⟩ := existsUnique_tensorHom_spectrification K D Z g
  have key (k : K) : ((spectrificationFunctor A).map (f k)).hom =
      { map := fun V => (g'.map V).curry k
        map_base := fun V => g'.map_base V k
        map_structureMap := fun V W h p => g'.map_structureMap V W h k p } :=
    congrArg (fun q : (spectrificationFunctor A).obj D ⟶ Z => q.hom)
      (((spectrificationAdjunction A).homEquiv D Z).injective
        (a₂ := ObjectProperty.homMk _) ((η.naturality (f k)).symm.trans
          (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => (hg' V k x).symm))))
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun V => ?_))
  refine ((g'.map V).curry.continuous).congr fun k => ?_
  exact (congrArg (fun q : ((spectrificationFunctor A).obj D).obj ⟶ Z.obj => q.map V) (key k)).symm

open Limits in
/-- Colimits of spectra are the spectrifications of the colimits of the prespectra. -/
theorem nonempty_isColimit_spectrification {J : Type*} [Category J] {F : J ⥤ Spectrum.{u, u} A}
    {c : Cocone (F ⋙ (Prespectrum.IsSpectrum (A := A)).ι)} (hc : IsColimit c) :
    ∃ t : Cocone F, Nonempty (IsColimit t) ∧ t.pt = (spectrificationFunctor A).obj c.pt :=
  have := (spectrificationAdjunction A).leftAdjoint_preservesColimits
  let e : F ≅ (F ⋙ (Prespectrum.IsSpectrum (A := A)).ι) ⋙ spectrificationFunctor A :=
    Functor.isoWhiskerLeft F (asIso (spectrificationAdjunction A).counit).symm
  ⟨(Cocone.precompose e.hom).obj ((spectrificationFunctor A).mapCocone c),
    ⟨(IsColimit.precomposeHomEquiv e _).symm (isColimitOfPreserves (spectrificationFunctor A) hc)⟩,
    rfl⟩

end CoordinateFree

end
