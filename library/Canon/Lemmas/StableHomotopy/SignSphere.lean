import Canon.Lemmas.FurtherNotions.ReflectionComparison

/-!
# The sphere of the sign representation is invertible

In the homotopy category of Borel `ℤ/2`-spectra the smash product with the sphere `S^σ` of the sign
representation is an equivalence, with inverse the maps out of `S^σ`.

## Main results

* `GSpectrum.isEquivalence_hoSmashSign`: smashing with `S^σ` is an equivalence.
-/

open CategoryTheory FurtherNotions.ReflectionComparison

noncomputable section

namespace GSpectrum

/-- The smash product with `S^σ`, as a functor. -/
def smashSignFunctor : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ where
  obj X := X.smashSign
  map j := smashSignMap j
  map_id X := hom_ext (SequentialSpectrum.hom_ext fun n _ =>
    suspensionMap_app_id X.toSequentialSpectrum n _)
  map_comp j j' := hom_ext (SequentialSpectrum.hom_ext fun n _ =>
    suspensionMap_app_comp j.hom j'.hom n _)

/-- The maps out of `S^σ`, as a functor of `ℤ/2`-spectra. -/
def signLoopEndofunctor : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ where
  obj X := X.signLoop
  map j := signLoopMap j
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The smash product with `S^σ` on the homotopy category of Borel `ℤ/2`-spectra. -/
def hoSmashSign : BorelHomotopyCategory.{0} ℤˣ ⥤ BorelHomotopyCategory.{0} ℤˣ :=
  Localization.Construction.lift (smashSignFunctor ⋙ toBorelHomotopyCategory ℤˣ)
    fun _ _ f hf => MorphismProperty.Q_inverts (borelWeakEquivalences ℤˣ) _
      (SequentialSpectrum.weakEquivalences_suspensionMap f.hom hf)

/-- The maps out of `S^σ` on the homotopy category of Borel `ℤ/2`-spectra. -/
def hoSignLoopEndofunctor : BorelHomotopyCategory.{0} ℤˣ ⥤ BorelHomotopyCategory.{0} ℤˣ :=
  Localization.Construction.lift (signLoopEndofunctor ⋙ toBorelHomotopyCategory ℤˣ)
    fun _ _ f hf => MorphismProperty.Q_inverts (borelWeakEquivalences ℤˣ) _
      ((SequentialSpectrum.weakEquivalences_loopMap_iff f.hom).2 hf)

/-- The unit `X → Ω^σ (X ∧ S^σ)` is natural, and an isomorphism in the homotopy category. -/
def signUnitIso : 𝟭 (GSpectrum.{0} ℤˣ) ⋙ toBorelHomotopyCategory ℤˣ ≅
    (smashSignFunctor ⋙ signLoopEndofunctor) ⋙ toBorelHomotopyCategory ℤˣ :=
  isoOfZigzag (M := fun X => X.smashSign.signLoop) signUnit (fun _ => 𝟙 _)
    (fun X => X.toSequentialSpectrum.weakEquivalences_loopUnit)
    (fun _ => MorphismProperty.id_mem _ _)
    fun _ _ f => ⟨signLoopMap (smashSignMap f), rfl, rfl⟩

/-- The evaluation `Ω^σ Y ∧ S^σ → Y` is natural, and an isomorphism in the homotopy category. -/
def signSphereEvalIso : 𝟭 (GSpectrum.{0} ℤˣ) ⋙ toBorelHomotopyCategory ℤˣ ≅
    (signLoopEndofunctor ⋙ smashSignFunctor) ⋙ toBorelHomotopyCategory ℤˣ :=
  isoOfZigzag (M := fun X => X) (fun _ => 𝟙 _) signSphereEval
    (fun _ => MorphismProperty.id_mem _ _)
    (fun Y => Y.toSequentialSpectrum.weakEquivalences_loopCounit)
    fun _ _ f => ⟨f, rfl, hom_ext (SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl)⟩

/-- Smashing with `S^σ` and the maps out of `S^σ` are inverse to each other. -/
def smashSignEquivalence : BorelHomotopyCategory.{0} ℤˣ ≌ BorelHomotopyCategory.{0} ℤˣ :=
  CategoryTheory.Equivalence.mk hoSmashSign hoSignLoopEndofunctor
    (liftIso (F := hoSmashSign ⋙ hoSignLoopEndofunctor) signUnitIso)
    (liftIso (F := hoSignLoopEndofunctor ⋙ hoSmashSign) signSphereEvalIso).symm

/-- **The sphere `S^σ` is invertible**: smashing with it is an equivalence of `ho Sh_{ℤ/2}`. -/
instance isEquivalence_hoSmashSign : hoSmashSign.IsEquivalence :=
  smashSignEquivalence.isEquivalence_functor

end GSpectrum
