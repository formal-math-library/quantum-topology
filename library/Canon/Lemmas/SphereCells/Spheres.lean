import Canon.Lemmas.SphereCells.Collapse
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension
import Canon.Lemmas.Spectrum.ShiftDesuspensionExistence
import Canon.Lemmas.Spectrum.SphereMaps

/-!
# Sphere spectra are free spectra

The shift desuspension of a based space at a level `V` is the free spectrum on it at `V`, and the
suspension spectrum is the free spectrum at `0`.

* `CoordinateFree.ShiftDesuspension.isFreeAt`, `CoordinateFree.IsFreeAt.shiftDesuspension`:
  shift desuspensions are the free spectra.
* `CoordinateFree.exists_isFreeAt`: free spectra exist.
* `CoordinateFree.SuspensionSpectrum.toShiftDesuspension`: suspension spectra are shift
  desuspensions at `0`.
-/

universe u v w

open CategoryTheory OnePoint Topology FoundationalLemmas.SphereLSpectrum
open CoordinateFree.sphereSpectrum (levelSphere)

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

section Shift

variable {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X] {x₀ : X}

/-- The map out of a shift desuspension given by a based map into the level `V`. -/
def ShiftDesuspensionHom.ofLevel {Y : Prespectrum.{u, w} A}
    (φ : ContinuousMap.BasedMap x₀ (Y.base V)) : ShiftDesuspensionHom V x₀ Y where
  map W h := (Y.structureMap V W h).comp ((φ.1.comp .snd).prodMk .fst)
  map_infty W h _ := Y.structureMap_infty V W h _
  map_base W h p := (congrArg (fun y => Y.structureMap V W h (y, p)) φ.2).trans
    (Y.structureMap_base V W h p)
  map_structureMap W W' h h' p a x := (Y.structureMap_trans V W W' h h' (φ.1 x) p a).symm

/-- The level `V` of a map out of a shift desuspension. -/
def ShiftDesuspensionHom.level {Y : Prespectrum.{u, w} A} (g : ShiftDesuspensionHom V x₀ Y) :
    ContinuousMap.BasedMap x₀ (Y.base V) :=
  ⟨(g.map V le_rfl).comp ((ContinuousMap.const X (OnePoint.some 0)).prodMk (.id X)),
    g.map_base V le_rfl _⟩

theorem ShiftDesuspensionHom.ofLevel_level {Y : Prespectrum.{u, w} A}
    (g : ShiftDesuspensionHom V x₀ Y) : ofLevel g.level = g := by
  ext W h ⟨p, x⟩
  induction p using OnePoint.rec with
  | infty => exact ((ofLevel g.level).map_infty W h x).trans (g.map_infty W h x).symm
  | coe p =>
    refine (g.map_structureMap V W le_rfl h 0 p x).symm.trans ?_
    exact congrArg (fun p => g.map W h (OnePoint.some p, x)) (Subtype.ext (zero_add p.1))

theorem ShiftDesuspensionHom.level_ofLevel {Y : Prespectrum.{u, w} A}
    (φ : ContinuousMap.BasedMap x₀ (Y.base V)) : (ofLevel φ).level = φ :=
  Subtype.ext (ContinuousMap.ext fun x => Y.structureMap_self V (φ.1 x))

/-- A shift desuspension is free at its level. -/
theorem ShiftDesuspension.isFreeAt (D : ShiftDesuspension.{u, v, w} V x₀) :
    IsFreeAt D.spectrum D.unit.level where
  hom_ext {Y f g} h := by
    have key (k : D.spectrum ⟶ Y) (hk : ∀ x, k.hom.map V (D.unit.level.1 x) =
        f.hom.map V (D.unit.level.1 x)) (W : A) (hW : V.1 ≤ W.1) :
        (k.hom.map W).comp (D.unit.map W hW) =
          (ShiftDesuspensionHom.ofLevel ⟨(f.hom.map V).comp D.unit.level.1,
            (congrArg (f.hom.map V) D.unit.level.2).trans (f.hom.map_base V)⟩).map W hW := by
      ext ⟨p, x⟩
      refine (congrArg (fun u => k.hom.map W (u.map W hW (p, x)))
        D.unit.ofLevel_level.symm).trans ?_
      exact (k.hom.map_structureMap V W hW (D.unit.level.1 x, p)).trans
        (congrArg (fun y => Y.obj.structureMap V W hW (y, p)) (hk x))
    obtain ⟨_, -, hu⟩ := D.universal Y _
    exact (hu f (key f fun _ => rfl)).trans (hu g (key g fun x => (h x).symm)).symm
  exists_hom {Y} φ := by
    obtain ⟨f, hf, -⟩ := D.universal Y (.ofLevel φ)
    exact ⟨f, fun x => (DFunLike.congr_fun (hf V le_rfl) (OnePoint.some 0, x)).trans
      (Y.obj.structureMap_self V (φ.1 x))⟩

/-- A free spectrum is a shift desuspension. -/
def IsFreeAt.shiftDesuspension {E : Spectrum.{u, w} A}
    {ε : ContinuousMap.BasedMap x₀ (E.obj.base V)} (hE : IsFreeAt E ε) :
    ShiftDesuspension.{u, v, w} V x₀ where
  spectrum := E
  unit := .ofLevel ε
  universal Y g := by
    obtain ⟨f, hf⟩ := hE.exists_hom g.level
    refine ⟨f, fun W h => ?_, fun f' hf' => hE.hom_ext fun x => ?_⟩
    · rw [← g.ofLevel_level]
      ext ⟨p, x⟩
      exact (f.hom.map_structureMap V W h _).trans
        (congrArg (fun y => Y.obj.structureMap V W h (y, p)) (hf x))
    · refine ((congrArg (f'.hom.map V) (E.obj.structureMap_self V (ε.1 x))).symm.trans ?_).trans
        (hf x).symm
      exact DFunLike.congr_fun (hf' V le_rfl) (OnePoint.some 0, x)

/-- A free spectrum is free on every homeomorphic space. -/
theorem IsFreeAt.comp_homeomorph {E : Spectrum.{u, w} A}
    {ε : ContinuousMap.BasedMap x₀ (E.obj.base V)} (hE : IsFreeAt E ε) {X' : Type*}
    [TopologicalSpace X'] (e : X' ≃ₜ X) {x' : X'} (he : e x' = x₀) :
    IsFreeAt E (x₀ := x') ⟨ε.1.comp e, (congrArg ε.1 he).trans ε.2⟩ where
  hom_ext h := hE.hom_ext fun x => by simpa using h (e.symm x)
  exists_hom {Y} φ := by
    obtain ⟨f, hf⟩ := hE.exists_hom (Y := Y)
      ⟨φ.1.comp e.symm, (congrArg φ.1 (e.symm_apply_eq.2 he.symm)).trans φ.2⟩
    exact ⟨f, fun x => (hf (e x)).trans (congrArg φ.1 (e.symm_apply_apply x))⟩

end Shift

/-- Free spectra exist. -/
theorem exists_isFreeAt {A : IndexingSet U} (V : A) {X : Type} [TopologicalSpace X] (x₀ : X) :
    ∃ (E : Spectrum.{u, u} A) (ε : ContinuousMap.BasedMap x₀ (E.obj.base V)), IsFreeAt E ε :=
  ⟨_, _, (ShiftDesuspension.ofSpectrification V (ULift.up.{u} x₀)).isFreeAt.comp_homeomorph
    Homeomorph.ulift.symm rfl⟩

section Suspension

variable {X : Type v} [TopologicalSpace X] {x₀ : X}

/-- A map out of a suspension spectrum as a map out of a shift desuspension at `0`. -/
def SuspensionHom.toShift {Y : Prespectrum.{u, w} (IndexingSet.univ : IndexingSet U)}
    (g : SuspensionHom x₀ Y) : ShiftDesuspensionHom (zeroLevel U) x₀ Y where
  map W _ := (g.map W).comp (ContinuousMap.prodMap (levelSphere W).symm (.id X))
  map_infty W _ x := g.map_infty W x
  map_base W _ _ := g.map_base W _
  map_structureMap W W' _ h' p a x := g.map_structureMap W W' h' ⟨p.1, p.2.1⟩ a x

/-- A map out of a shift desuspension at `0` as a map out of a suspension spectrum. -/
def ShiftDesuspensionHom.toSuspension
    {Y : Prespectrum.{u, w} (IndexingSet.univ : IndexingSet U)}
    (g : ShiftDesuspensionHom (zeroLevel U) x₀ Y) : SuspensionHom x₀ Y where
  map W := (g.map W bot_le).comp (ContinuousMap.prodMap (levelSphere W) (.id X))
  map_infty W x := g.map_infty W bot_le x
  map_base W _ := g.map_base W bot_le _
  map_structureMap W W' h v a x :=
    g.map_structureMap W W' bot_le h (levelHomeomorph W.1 v) a x

/-- A suspension spectrum is a shift desuspension at `0`. -/
def SuspensionSpectrum.toShiftDesuspension
    (S : SuspensionSpectrum.{u, v, w} (IndexingSet.univ : IndexingSet U) x₀) :
    ShiftDesuspension.{u, v, w} (zeroLevel U) x₀ where
  spectrum := S.spectrum
  unit := S.unit.toShift
  universal Y g := by
    obtain ⟨f, hf, hu⟩ := S.universal Y g.toSuspension
    refine ⟨f, fun W h => ContinuousMap.ext fun p => ?_, fun f' hf' => hu f' fun W =>
      ContinuousMap.ext fun p => ?_⟩
    · refine (DFunLike.congr_fun (hf W) ((levelSphere W).symm p.1, p.2)).trans ?_
      exact congrArg (fun q => g.map W h (q, p.2)) ((levelSphere W).apply_symm_apply p.1)
    · refine Eq.trans ?_ (DFunLike.congr_fun (hf' W bot_le) (levelSphere W p.1, p.2))
      exact congrArg (fun q => f'.hom.map W (S.unit.map W (q, p.2)))
        ((levelSphere W).symm_apply_apply p.1).symm

/-- A shift desuspension at `0` is a suspension spectrum. -/
def ShiftDesuspension.toSuspensionSpectrum (D : ShiftDesuspension.{u, v, w} (zeroLevel U) x₀) :
    SuspensionSpectrum.{u, v, w} (IndexingSet.univ : IndexingSet U) x₀ where
  spectrum := D.spectrum
  unit := D.unit.toSuspension
  universal Y g := by
    obtain ⟨f, hf, hu⟩ := D.universal Y g.toShift
    refine ⟨f, fun W => ContinuousMap.ext fun p => ?_, fun f' hf' => hu f' fun W h =>
      ContinuousMap.ext fun p => ?_⟩
    · refine (DFunLike.congr_fun (hf W bot_le) (levelSphere W p.1, p.2)).trans ?_
      exact congrArg (fun q => g.map W (q, p.2)) ((levelSphere W).symm_apply_apply p.1)
    · refine Eq.trans ?_ (DFunLike.congr_fun (hf' W) ((levelSphere W).symm p.1, p.2))
      exact congrArg (fun q => f'.hom.map W (D.unit.map W h (q, p.2)))
        ((levelSphere W).apply_symm_apply p.1).symm

end Suspension

end CoordinateFree
