import Canon.Lemmas.CategoryTheory.Localization.AdjunctionIso
import Canon.Lemmas.CategoryTheory.QuotientAdjunction
import Canon.Lemmas.PDG.Derived.Shift
import Canon.Lemmas.PDG.Morita.Unit

/-!
# The Morita equivalence of derived categories

Tensoring with a module gives a functor of derived categories (`PDG.Mod.derivedTensor`) that
extends that of modules, which commutes with the shift (`PDG.Mod.tensorShiftIso`). When the
module is a unital generator of a matrix frame of invertible rank and `B` is the ground ring it is
an equivalence
(`PDG.MatrixFrame.Generator.isEquivalence_derivedTensor`).
-/

noncomputable section

open CategoryTheory TensorProduct

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ} [Fact p.Prime] [CharP k p]

namespace Mod

variable (P : Mod A)

/-- Tensoring with a module, on the homotopy categories. -/
def homotopyTensor : HomotopyCategory B ⥤ HomotopyCategory A :=
  CategoryTheory.Quotient.lift _ (P.tensorFunctor ⋙ toHomotopy A)
    fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (P.homotopic_tensorFunctor h)

/-- Tensoring on the homotopy categories followed by localisation inverts quasi-isomorphisms. -/
theorem homotopyTensor_inverts :
    (quasiIso B).IsInvertedBy (P.homotopyTensor ⋙ derivedQ A) := by
  rintro X Y φ ⟨f, hf, rfl⟩
  exact Localization.inverts (derivedQ A) (quasiIso A)
    (P.homotopyTensor.map ((toHomotopy B).map f))
    ⟨P.tensorFunctor.map f, P.isQuasiIso_tensorFunctor hf, rfl⟩

/-- Tensoring with a module, on the derived categories. -/
def derivedTensor : DerivedCategory B ⥤ DerivedCategory A :=
  Localization.lift (P.homotopyTensor ⋙ derivedQ A) P.homotopyTensor_inverts (derivedQ B)

/-- The image of a module. -/
def derivedTensorIso (V : Mod B) :
    P.derivedTensor.obj (toDerived V) ≅ toDerived (P.tensorMod V) :=
  (Localization.fac (P.homotopyTensor ⋙ derivedQ A) P.homotopyTensor_inverts (derivedQ B)).app
    ((toHomotopy B).obj V)

/-- Tensoring commutes with the shift. -/
def tensorShiftIso (V : Mod B) (t : ℤ) : P.tensorMod (V.shift t) ≅ (P.tensorMod V).shift t :=
  have h (n : ℤ) : Submodule.tensorGrading P.grading (V.shift t).grading n =
      Submodule.tensorGrading P.grading V.grading (n - t) := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · refine Submodule.tensorGrading_induction
        (p := fun x => x ∈ Submodule.tensorGrading P.grading V.grading (n - t))
        (zero_mem _) (fun i j hij v hv w hw => ?_) (fun _ _ => add_mem)
        (fun c _ => Submodule.smul_mem _ c) hx
      rw [← hij, add_sub_assoc]
      exact Submodule.tmul_mem_tensorGrading hv hw
    · refine Submodule.tensorGrading_induction
        (p := fun x => x ∈ Submodule.tensorGrading P.grading (V.shift t).grading n)
        (zero_mem _) (fun i j hij v hv w hw => ?_) (fun _ _ => add_mem)
        (fun c _ => Submodule.smul_mem _ c) hx
      rw [show n = i + (j + t) by omega]
      refine Submodule.tmul_mem_tensorGrading hv ?_
      change w ∈ V.grading (j + t - t)
      rwa [add_sub_cancel_right]
  { hom := ⟨LinearMap.id, fun n x hx => (h n).le hx, fun _ => rfl⟩
    inv := ⟨LinearMap.id, fun n x hx => (h n).ge hx, fun _ => rfl⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }

end Mod

namespace MatrixFrame

variable (D : MatrixFrame A) (hB : Function.Bijective (algebraMap k B.carrier))

/-- The functor of equivariant maps on the homotopy categories. -/
def homotopyMaps : HomotopyCategory A ⥤ HomotopyCategory B :=
  CategoryTheory.Quotient.lift _ (D.mapsFunctor hB ⋙ toHomotopy B)
    fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (D.homotopic_mapsFunctor hB h)

variable {D} in
/-- With invertible rank it preserves quasi-isomorphisms. -/
theorem homotopyMaps_inverts (hcard : (Fintype.card D.ι : k) ≠ 0) :
    (quasiIso A).IsInvertedBy (D.homotopyMaps hB ⋙ derivedQ B) := by
  rintro X Y φ ⟨f, hf, rfl⟩
  exact Localization.inverts (derivedQ B) (quasiIso B)
    ((D.homotopyMaps hB).map ((toHomotopy A).map f))
    ⟨(D.mapsFunctor hB).map f, D.isQuasiIso_mapsFunctor hB hcard hf, rfl⟩

namespace Generator

variable {D} (G : Generator D)

include hB in
/-- The Morita equivalence: tensoring with a unital generator of a frame of invertible rank is
an equivalence of the derived categories. -/
theorem isEquivalence_derivedTensor (hcard : (Fintype.card D.ι : k) ≠ 0) (hG : G.IsUnital) :
    (G.P.derivedTensor (B := B)).IsEquivalence := by
  let F' := Localization.lift (D.homotopyMaps hB ⋙ derivedQ B) (homotopyMaps_inverts hB hcard)
    (derivedQ A)
  have : CatCommSq (G.P.homotopyTensor (B := B)) (derivedQ B) (derivedQ A) G.P.derivedTensor :=
    ⟨(Localization.fac (G.P.homotopyTensor ⋙ derivedQ A) G.P.homotopyTensor_inverts
      (derivedQ B)).symm⟩
  have : CatCommSq (D.homotopyMaps hB) (derivedQ A) (derivedQ B) F' :=
    ⟨(Localization.fac (D.homotopyMaps hB ⋙ derivedQ B) (homotopyMaps_inverts hB hcard)
      (derivedQ A)).symm⟩
  let adj : G.P.homotopyTensor ⊣ D.homotopyMaps hB :=
    (G.adjunction hB).quotient (homotopic B) (homotopic A)
      (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (G.P.homotopic_tensorFunctor h))
      (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (D.homotopic_mapsFunctor hB h))
  refine (adj.isEquivalence_localization
    (derivedQ B) (quasiIso B) (derivedQ A) (quasiIso A) G.P.derivedTensor F'
    (fun X => ⟨_, G.isQuasiIso_unit X.as hB hG, rfl⟩)
    (fun X => ⟨_, G.isQuasiIso_counit hB hG X.as, rfl⟩)).1

end Generator

end MatrixFrame

end PDG
