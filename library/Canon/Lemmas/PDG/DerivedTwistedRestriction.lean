import Canon.Lemmas.Checks.PDG.DerivedIsomorphisms
import Canon.Lemmas.PDG.Derived.BarResolution
import Canon.Lemmas.PDG.TwistedBimodule
import Canon.Published5.PDGBarResolution

/-!
# The derived twisted restriction as a derived tensor product

Over a field there is a bar resolution (`PDG.exists_barResolution`): a functor `P` from the derived
category to the homotopy category whose values have property (P), with natural quasi-isomorphisms
from them to the given modules. The derived twisted restriction is `X ⊗_A P(-)` for the twisted
bimodule `X` (`PDG.isDerivedTwistedRestriction_iff`). It exists and is unique up to isomorphism
(`PDG.exists_forall_isDerivedTwistedRestriction_iff`).
-/

noncomputable section

open CategoryTheory MulOpposite

namespace PDG

open Published3.PDG (Bimodule)

/-- **Left derived functors by a resolution.** Let `P` send an object of the localisation to a left
orthogonal object that resolves it. A functor is a left derived functor of `G` exactly when it is
isomorphic to `P ⋙ G`. -/
theorem exists_isLeftDerivedFunctor_iff_nonempty_iso {C D E : Type*} [Category C] [Category D]
    [Category E] {W : MorphismProperty C} (L : C ⥤ D) [L.IsLocalization W] {P : D ⥤ C}
    (ε : L ⋙ P ⟶ 𝟭 C) (hε : ∀ X, W (ε.app X)) (hP : ∀ Y, W.LeftOrthogonal (P.obj Y)) (G : C ⥤ E)
    (F : D ⥤ E) : (∃ θ : L ⋙ F ⟶ G, F.IsLeftDerivedFunctor θ W) ↔ Nonempty (F ≅ P ⋙ G) :=
  (Checks.PDGDerivedTensor.exists_isLeftDerivedFunctor_iff L G ε hε (fun _ => hP _) F).trans
    ⟨fun ⟨e⟩ => ⟨Localization.liftNatIso L W _ _ F (P ⋙ G) (e ≪≫ Functor.associator _ _ _)⟩,
      fun ⟨e⟩ => ⟨Functor.isoWhiskerLeft L e ≪≫ (Functor.associator _ _ _).symm⟩⟩

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {δ : ℤ} {A B : Alg k p δ}

/-- A morphism of the homotopy category that becomes invertible in the derived category is a
quasi-isomorphism. -/
theorem quasiIso_of_isIso_map {X Y : HomotopyCategory A} (f : X ⟶ Y)
    (hf : IsIso ((derivedQ A).map f)) : quasiIso A f := by
  obtain ⟨f', rfl⟩ := (toHomotopy A).map_surjective (X := X.as) (Y := Y.as) f
  exact ⟨f', (Checks.PDGDerived.isIso_toDerivedMap_iff f').1 hf, rfl⟩

variable [CharP k p]

/-- **Bar resolution.** There is a functor from the derived category to the homotopy category whose
values have property (P) and are naturally quasi-isomorphic to the given modules. -/
theorem exists_barResolution (A : Alg k p δ) :
    ∃ (P : DerivedCategory A ⥤ HomotopyCategory A)
      (ε : (quasiIso A).Q ⋙ P ⟶ 𝟭 (HomotopyCategory A)),
      (∀ M, (P.obj M).as.HasPropertyP) ∧ ∀ M, quasiIso A (ε.app M) := by
  let R := Published5.PDG.barResolution A
  let adj : R ⊣ derivedQ A := Published5.PDG.barResolutionAdjunction A
  have h (M) : ∃ P : HomotopyCategory A, P.as.HasPropertyP ∧ Nonempty (R.obj M ≅ P) := by
    obtain ⟨P, π, hP, -, hπ⟩ := (R.obj M).as.exists_hasPropertyP_isQuasiIso
    let f : (toHomotopy A).obj P ⟶ R.obj M := (toHomotopy A).map π
    have : IsIso ((derivedQ A).map f) :=
      Localization.inverts (derivedQ A) (quasiIso A) _ ⟨π, hπ, rfl⟩
    have := MorphismProperty.isIso_of_leftOrthogonal (derivedQ A) hP.isCofibrant.leftOrthogonal
      (adj.leftOrthogonal_obj_of_isLocalization (quasiIso A) M) f
    exact ⟨_, hP, ⟨(asIso f).symm⟩⟩
  choose P hP e using h
  let e' (M) := (e M).some
  refine ⟨R.copyObj P e', Functor.whiskerLeft (derivedQ A) (R.isoCopyObj P e').inv ≫ adj.counit, hP,
    fun M => quasiIso_of_isIso_map ((e' _).inv ≫ adj.counit.app M) ?_⟩
  have := adj.isIso_map_counit (quasiIso A) M
  rw [Functor.map_comp]
  infer_instance

/-- **The derived twisted restriction is the derived tensor product with the twisted bimodule**: the
functor `X ⊗_A P(-)`, where `X` is a p-DG bimodule over `B` and `A` that is free over `A` on a
generator `g` of degree zero with `b g = g φ(b)` and `∂ g = g c`, and where `P` is a bar resolution,
with natural quasi-isomorphisms `ε : P(M) → M` from modules with property (P). -/
theorem isDerivedTwistedRestriction_iff (φ : AlgHom B A) {c : A.carrier} (hc : IsTwist φ c)
    (F : DerivedCategory A ⥤ DerivedCategory B) :
    IsDerivedTwistedRestriction φ hc F ↔
      ∃ (X : Bimodule B A) (g : X.carrier) (P : DerivedCategory A ⥤ HomotopyCategory A)
        (ε : (quasiIso A).Q ⋙ P ⟶ 𝟭 (HomotopyCategory A)),
        ((Function.Bijective fun a : A.carrier => op a • g) ∧ g ∈ X.grading 0 ∧
          (∀ b : B.carrier, b • g = op (φ.toNonUnitalAlgHom b) • g) ∧ X.d g = op c • g) ∧
        ((∀ M, (P.obj M).as.HasPropertyP) ∧ ∀ M, quasiIso A (ε.app M)) ∧
        Nonempty (F ≅ P ⋙ X.homotopyTensor ⋙ (quasiIso B).Q) := by
  have key {P : DerivedCategory A ⥤ HomotopyCategory A}
      (ε : (quasiIso A).Q ⋙ P ⟶ 𝟭 (HomotopyCategory A)) (hP : ∀ M, (P.obj M).as.HasPropertyP)
      (hε : ∀ M, quasiIso A (ε.app M)) := exists_isLeftDerivedFunctor_iff_nonempty_iso
    (quasiIso A).Q ε hε (fun M => (hP M).isCofibrant.leftOrthogonal)
      (twistedBimoduleTensorHomotopy φ hc ⋙ (quasiIso B).Q) F
  constructor
  · intro h
    obtain ⟨X, g, hg, h0, hφ, hd⟩ := exists_twistedBimodule φ hc
    obtain ⟨P, ε, hP, hε⟩ := exists_barResolution A
    obtain ⟨e⟩ := (key ε hP hε).1 h
    obtain ⟨i⟩ := nonempty_homotopyTensor_iso hc h0 hφ hd hg
    exact ⟨X, g, P, ε, ⟨hg, h0, hφ, hd⟩, ⟨hP, hε⟩,
      ⟨e ≪≫ Functor.isoWhiskerLeft P (Functor.isoWhiskerRight i _)⟩⟩
  · rintro ⟨X, g, P, ε, ⟨hg, h0, hφ, hd⟩, ⟨hP, hε⟩, ⟨e⟩⟩
    obtain ⟨i⟩ := nonempty_homotopyTensor_iso hc h0 hφ hd hg
    exact (key ε hP hε).2 ⟨e ≪≫ Functor.isoWhiskerLeft P (Functor.isoWhiskerRight i.symm _)⟩

/-- **There is a derived twisted restriction, and it is unique up to isomorphism.** -/
theorem exists_forall_isDerivedTwistedRestriction_iff (φ : AlgHom B A) {c : A.carrier}
    (hc : IsTwist φ c) : ∃ F : DerivedCategory A ⥤ DerivedCategory B, ∀ G,
      IsDerivedTwistedRestriction φ hc G ↔ Nonempty (G ≅ F) :=
  let ⟨P, ε, hP, hε⟩ := exists_barResolution A
  ⟨P ⋙ twistedBimoduleTensorHomotopy φ hc ⋙ (quasiIso B).Q,
    exists_isLeftDerivedFunctor_iff_nonempty_iso (quasiIso A).Q ε hε
      (fun M => (hP M).isCofibrant.leftOrthogonal) _⟩

end PDG
