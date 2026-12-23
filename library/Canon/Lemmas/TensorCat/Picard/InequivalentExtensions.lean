/-
Two braided crossed extensions of the lines of two elements that are not equivalent.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedVecG
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.TensorCat.Picard.CrossedExtension
import Mathlib.Analysis.Complex.Basic

/-!
# Inequivalent braided crossed extensions

For a short exact sequence `H → A → G` of finite abelian groups compatible with abelian cocycles,
the graded vector spaces of `A`, with trivial action, extend those of `H`. For trivial cocycles
the sequences `ℤ/2 → ℤ/4 → ℤ/2` and
`ℤ/2 → ℤ/2 × ℤ/2 → ℤ/2` give extensions of the lines of `ℤ/2` that are not equivalent.

* `TensorCat.VecG.extensionOfHom`: the extension of a short exact sequence.
* `TensorCat.VecG.exists_not_isEquivalent_crossedExtension`: the two extensions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open Functor.LaxMonoidal

namespace TensorCat

/-- With trivial action the braiding of degree `1` is the braiding. -/
theorem BraidedGCrossed.trivialBraiding_ofBraided {k : Type} [Field k] {G : Type} [Group G]
    {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (γ : Grading G C)
    (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X)
    (X : C) (hX : γ.component 1 X) (Y : C) :
    ((ofBraided k γ hγ).trivialBraiding X hX Y).hom = (β_ X Y).hom := by
  have hu : (ofBraided k γ hγ).action.unitIso.hom.app Y = 𝟙 Y := by
    refine ((ofBraided k γ hγ).action.F 1).map_injective ?_
    rw [GroupAction.map_unitIso_hom_app, NatTrans.comp_app, GroupAction.congrIso_hom_app]
    simp [ofBraided, GroupAction.trivial]
  change (β_ X Y).hom ≫ (ofBraided k γ hγ).action.unitIso.hom.app Y ▷ X = _
  rw [hu]
  change (β_ X Y).hom ≫ 𝟙 Y ▷ X = _
  simp

namespace VecG

variable {H A G : Type} [CommGroup H] [CommGroup A] [CommGroup G] [Finite A]

/-- The trivial abelian cocycle. -/
def trivialAbelian (A : Type) [CommGroup A] : mulAbelianCocycles₃ A ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun _ _ => 1) (fun _ _ _ => (one_mul 1).symm)
    (fun _ _ _ => (one_mul 1).symm)

/-- Lines with trivial braiding. -/
abbrev Lines (A : Type) [CommGroup A] : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle (trivialAbelian A))

/-- A homomorphism preserves the trivial cocycle. -/
def trivialHom (f : H →* A) : AbelianCocycleHom (trivialAbelian H) (trivialAbelian A) where
  toMonoidHom := f
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

variable {ζH : mulAbelianCocycles₃ H ℂˣ} (ζ : mulAbelianCocycles₃ A ℂˣ)

/-- `Vec_A`, graded along a homomorphism to `G`, with trivial action. -/
def totalOfHom (φ : A →* G) : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ G where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)
  crossed := crossedOfHom ζ φ

variable {ζ} (φ : A →* G) (ψ : AbelianCocycleHom ζH ζ)

/-- Relabelling along `ψ`, into the crossed category. -/
def pushOfHom : VecG ℂ (mulAbelianCocycles₃.toCocycle ζH) ⥤ (totalOfHom ζ φ).carrier :=
  pushforward ψ.toCocycleHom

instance pushOfHom_monoidal : (pushOfHom φ ψ).Monoidal :=
  inferInstanceAs (pushforward ψ.toCocycleHom).Monoidal

instance pushOfHom_additive : (pushOfHom φ ψ).Additive :=
  inferInstanceAs (pushforward ψ.toCocycleHom).Additive

instance pushOfHom_linear : (pushOfHom φ ψ).Linear ℂ :=
  inferInstanceAs ((pushforward ψ.toCocycleHom).Linear ℂ)

instance pushOfHom_faithful : (pushOfHom φ ψ).Faithful :=
  inferInstanceAs (pushforward ψ.toCocycleHom).Faithful

/-- Relabelled objects have degree `1`. -/
theorem pushOfHom_mem (hex : ∀ a, φ a = 1 ↔ a ∈ Set.range ψ.toMonoidHom)
    (X : VecG ℂ (mulAbelianCocycles₃.toCocycle ζH)) :
    (totalOfHom ζ φ).crossed.grading.component 1 ((pushOfHom φ ψ).obj X) :=
  fun i => (hex _).2 ⟨X.deg i, rfl⟩

/-- The extension of `Vec_H` of a short exact sequence compatible with abelian cocycles. -/
def extensionOfHom (hex : ∀ a, φ a = 1 ↔ a ∈ Set.range ψ.toMonoidHom)
    (hφ : Function.Surjective φ) (hψ : Function.Injective ψ.toMonoidHom) :
    BraidedGCrossedExtension ℂ G (VecG ℂ (mulAbelianCocycles₃.toCocycle ζH)) :=
  letI P := (totalOfHom ζ φ).crossed.grading.component 1
  letI F := pushOfHom φ ψ
  letI := SubcategoryLift.monoidal P F (pushOfHom_mem φ ψ hex)
  haveI := SubcategoryLift.additive P F (pushOfHom_mem φ ψ hex)
  haveI := SubcategoryLift.linear (k := ℂ) P F (pushOfHom_mem φ ψ hex)
  haveI : F.Full := pushforward_full ψ.toCocycleHom hψ
  haveI : (P.lift F (pushOfHom_mem φ ψ hex)).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := (essImage_pushforward_iff ψ.toCocycleHom Y.obj).2
      fun i => (hex _).1 (Y.property i)
    exact ⟨X, ⟨P.isoMk e⟩⟩⟩
  haveI : (P.lift F (pushOfHom_mem φ ψ hex)).IsEquivalence := { }
  { total := totalOfHom ζ φ
    isFaithful := (gradingOfHom_isFaithful_iff φ).2 hφ
    emb := P.lift F (pushOfHom_mem φ ψ hex)
    isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    isEquivalence := inferInstance
    map_braiding := fun X Y => by
      refine ObjectProperty.hom_ext _ ?_
      change μ F X Y ≫ F.map (β_ X Y).hom =
        ((crossedOfHom ζ φ).trivialBraiding (F.obj X)
          (pushOfHom_mem φ ψ hex X) (F.obj Y)).hom ≫ μ F Y X
      refine Eq.trans ?_ (congrArg (· ≫ μ F Y X)
        (BraidedGCrossed.trivialBraiding_ofBraided (gradingOfHom φ) _ _ _ _).symm)
      exact push_braided ψ X Y }

/-- An element of `ℤ/2` as an element of order two of `ℤ/4`. -/
def double : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => if x = 0 then 0 else 2
      map_zero' := rfl
      map_add' := by decide }

/-- Reduction modulo two. -/
def parity : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (x.val : ZMod 2)
      map_zero' := rfl
      map_add' := by decide }

/-- **Two inequivalent extensions.** -/
theorem exists_not_isEquivalent_crossedExtension :
    ∃ E E' : BraidedGCrossedExtension ℂ (Multiplicative (ZMod 2))
      (Lines (Multiplicative (ZMod 2))), ¬ E.IsEquivalent E' := by
  let Z := Multiplicative (ZMod 2)
  have h₁ : ∀ a, parity a = 1 ↔ a ∈ Set.range double := by decide
  have h₂ : ∀ a : Z × Z, MonoidHom.snd Z Z a = 1 ↔ a ∈ Set.range (MonoidHom.inl Z Z) := by decide
  refine ⟨extensionOfHom parity (trivialHom double) h₁ (by decide) (by decide),
    extensionOfHom (MonoidHom.snd Z Z) (trivialHom (MonoidHom.inl Z Z)) h₂ (by decide) (by decide),
    ?_⟩
  rintro ⟨F, -, θ, -⟩
  let c : Lines Z := single ℂ _ (Multiplicative.ofAdd 1)
  let x : Lines (Multiplicative (ZMod 4)) := single ℂ _ (Multiplicative.ofAdd 1)
  have p : x ⊗ x ≅ (pushOfHom parity (trivialHom double)).obj c :=
    monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1
  let F' : Lines (Multiplicative (ZMod 4)) ⥤ Lines (Z × Z) := F.functor
  let _ : F'.Monoidal := F.monoidal
  let e : F'.obj x ⊗ F'.obj x ≅
      (pushOfHom (MonoidHom.snd Z Z) (trivialHom (MonoidHom.inl Z Z))).obj c :=
    Functor.Monoidal.μIso F' x x ≪≫ F'.mapIso p ≪≫ θ.app c
  obtain ⟨⟨i, j⟩, hij⟩ := exists_deg_eq_of_iso e PUnit.unit
  obtain ⟨z, hz⟩ := exists_deg_eq_of_iso e.symm ((i, i) : _ × _)
  have key : ∀ d : Z × Z, d * d ≠ (Multiplicative.ofAdd 1, 1) := by decide
  exact key _ hz.symm

end VecG

end TensorCat

end
