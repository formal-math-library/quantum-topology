import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.OmegaSpectrum
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.Whisker
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The Ω-spectrum replacement of an orthogonal spectrum

The telescope of the maps `X → RX → R²X → ⋯`, followed by one more shifted loop spectrum, is an
Ω-spectrum `QX` with the same stable homotopy groups as `X`.

## Main definitions and results

* `OrthogonalSpectrum.omegaReplacement`: the functor `Q`.
* `OrthogonalSpectrum.whiskerToOmega`: the map `{(r, x)} → QX`, bijective on stable homotopy groups.
* `OrthogonalSpectrum.isWeakHomotopyEquiv_of_bijective_naiveMap`: a map of Ω-spectra that is
  bijective on stable homotopy groups is a weak homotopy equivalence at every level.
-/

open CategoryTheory OnePoint FurtherTheory DeltaGeneratedQuillen ComplementaryLemmas.OrthogonalPairing

noncomputable section

namespace OrthogonalSpectrum

variable {X Y : OrthogonalSpectrum.{0}}

/-- The iterates of the shifted loop functor. -/
def iterLoops : ℕ → OrthogonalSpectrum.{0} ⥤ OrthogonalSpectrum.{0}
  | 0 => 𝟭 _
  | k + 1 => iterLoops k ⋙ shiftedLoop

/-- The map `RᵏX → Rᵏ⁺¹X`. -/
def loopStep (X : OrthogonalSpectrum.{0}) (k : ℕ) :
    (iterLoops k).obj X ⟶ (iterLoops (k + 1)).obj X :=
  toLoopSpectrum ((iterLoops k).obj X)

theorem loopStep_naturality (f : X ⟶ Y) (k : ℕ) :
    loopStep X k ≫ (iterLoops (k + 1)).map f = (iterLoops k).map f ≫ loopStep Y k :=
  (toShiftedLoop.naturality ((iterLoops k).map f)).symm

/-- The sequence `X → RX → R²X → ⋯`. -/
def loopSequence : OrthogonalSpectrum.{0} ⥤ ℕ ⥤ OrthogonalSpectrum.{0} where
  obj X := Functor.ofSequence (loopStep X)
  map {X Y} f := NatTrans.ofSequence (fun k => (iterLoops k).map f) fun k => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact loopStep_naturality f k
  map_id X := by
    ext k : 2
    exact (iterLoops k).map_id X
  map_comp f g := by
    ext k : 2
    exact (iterLoops k).map_comp f g

/-- The sequence `X → RX → R²X → ⋯`, of spectra with a size. -/
def sizedSequence : OrthogonalSpectrum.{0} ⥤ ℕ ⥤ OrthogonalSpectrum.{0} :=
  loopSequence ⋙ (Functor.whiskeringRight _ _ _).obj whisker

/-- The functor `Q`. -/
def omegaReplacement : OrthogonalSpectrum.{0} ⥤ OrthogonalSpectrum.{0} :=
  sizedSequence ⋙ telescope ⋙ shiftedLoop

/-- The natural map `{(r, x)} → QX`. -/
def whiskerToOmega : whisker ⟶ omegaReplacement where
  app X := toTelescope (sizedSequence.obj X) 0 ≫
    toShiftedLoop.app (telescope.obj (sizedSequence.obj X))
  naturality X _ f := congrArg (toTelescope (sizedSequence.obj X) 0 ≫ ·)
    (toShiftedLoop.naturality (telescope.map (sizedSequence.map f)))

theorem isShift_sizedSequence (X : OrthogonalSpectrum.{0}) (k : ℕ) :
    IsShift ((sizedSequence.obj X).map (homOfLE (Nat.le_succ k))) := by
  refine (isShift_toLoopSpectrum ((iterLoops k).obj X)).of_square
    (f := ofWhisker.app _) (g := ofWhisker.app _) ?_
    (isLevelBijective_of_isWeakHomotopyEquiv (isWeakHomotopyEquiv_ofWhisker _))
    (isLevelBijective_of_isWeakHomotopyEquiv (isWeakHomotopyEquiv_ofWhisker _))
  have e : (sizedSequence.obj X).map (homOfLE (Nat.le_succ k)) = whisker.map (loopStep X k) :=
    congrArg whisker.map (Functor.ofSequence_map_homOfLE_succ (loopStep X) k)
  rw [e]
  rfl

theorem isStableColimit_telescope (X : OrthogonalSpectrum.{0}) :
    IsStableColimit (sizedSequence.obj X) (toTelescope (sizedSequence.obj X)) :=
  (whiskerSize (loopSequence.obj X)).isStableColimit

/-- The spectrum `QX` is an Ω-spectrum. -/
theorem isWeakHomotopyEquiv_omegaReplacement (X : OrthogonalSpectrum.{0}) (n m : ℕ) :
    ((omegaReplacement.obj X).adjointStructureMap n m).IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_adjointStructureMap
    ((isStableColimit_telescope X).bijective_stabMap (isShift_sizedSequence X)) n m

/-- The map `{(r, x)} → QX` is bijective on stable homotopy groups. -/
theorem bijective_naiveMap_whiskerToOmega (X : OrthogonalSpectrum.{0}) (k : ℤ) :
    Function.Bijective (naiveMap (whiskerToOmega.app X) k) := by
  have e : ⇑(naiveMap (whiskerToOmega.app X) k) =
      naiveMap (toLoopSpectrum (telescope.obj (sizedSequence.obj X))) k ∘
        naiveMap (toTelescope (sizedSequence.obj X) 0) k := funext fun x => naiveMap_comp _ _ x
  rw [e]
  exact ((isShift_toLoopSpectrum _).bijective_naiveMap k).comp
    ((isStableColimit_telescope X).bijective_naiveMap (isShift_sizedSequence X) k)

/-- The stabilisations of an Ω-spectrum are bijective. -/
theorem bijective_stabMap (hX : ∀ n, (X.adjointStructureMap n 1).IsWeakHomotopyEquiv) (d n : ℕ) :
    Function.Bijective (stabMap : LevelClass X d n → _) := by
  have h := (bijective_evalSphere 0).comp (bijective_piMap_of_isWeakHomotopyEquiv (hX n)
    (adjointTo_base X rfl) d)
  convert h using 1
  exact funext fun x => (evalSphere_adjointTo x 0).symm

theorem isLevelBijective_of_bijective_naiveMap (f : X ⟶ Y)
    (hX : ∀ d n, Function.Bijective (stabMap : LevelClass X d n → _))
    (hY : ∀ d n, Function.Bijective (stabMap : LevelClass Y d n → _))
    (hf : ∀ k, Function.Bijective (naiveMap f k)) : IsLevelBijective f := by
  obtain ⟨hs, hi⟩ := (bijective_naiveMap_iff f).1 hf
  refine fun d n => ⟨fun x x' h => ?_, fun y => ?_⟩
  · obtain ⟨i, h⟩ := hi d n x x' h
    exact (bijective_stabs hX i).1 h
  · obtain ⟨i, x, h⟩ := hs d n y
    obtain ⟨x, rfl⟩ := (bijective_stabs hX i).2 x
    exact ⟨x, (bijective_stabs hY i).1 ((levelMap_stabs f x i).symm.trans h)⟩

/-- A map of Ω-spectra that is bijective on stable homotopy groups is a weak homotopy equivalence
at every level. -/
theorem isWeakHomotopyEquiv_of_bijective_naiveMap (f : X ⟶ Y)
    (hX : ∀ n, (X.adjointStructureMap n 1).IsWeakHomotopyEquiv)
    (hY : ∀ n, (Y.adjointStructureMap n 1).IsWeakHomotopyEquiv)
    (hf : ∀ k, Function.Bijective (naiveMap f k)) (n : ℕ) :
    (levelHom f n).IsWeakHomotopyEquiv := by
  have h := isLevelBijective_of_bijective_naiveMap f (bijective_stabMap hX) (bijective_stabMap hY)
    hf
  refine isPiBijective_of_postcomp (hY n) ?_
  convert isPiBijective_comp (hX n) (isWeakHomotopyEquiv_loopsPostcomp_of_bijective
    (levelHom f (n + 1)) (f.f_base _) fun d => h d (n + 1)) using 1
  exact ContinuousMap.ext fun x => Subtype.ext (ContinuousMap.ext fun v => (f.f_σ _ _ _ _ x v).symm)

end OrthogonalSpectrum
