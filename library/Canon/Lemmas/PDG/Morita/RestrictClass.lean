import Canon.Lemmas.PDG.Morita.FreeK0
import Canon.Lemmas.PDG.Morita.Restrict
import Canon.Lemmas.PDG.Morita.TwistedRestriction

/-!
# Restriction between Morita trivial algebras

The underlying p-complex of a unital generator is its frame
(`PDG.MatrixFrame.Generator.exists_isQuasiIso_frameMod_restrict`), whose class is the sum of the
powers of `q` given by the degrees (`PDG.MatrixFrame.cyclotomicClass_frameMod`). So restriction
from one Morita trivial algebra to another is tensoring with a p-complex `W` whose class times the
class of the second frame is that of the first
(`PDG.MatrixFrame.Generator.exists_restrictDerived_iso`), and the derived twisted restriction
is tensoring with the shift that the twisted generator is
(`PDG.MatrixFrame.Generator.exists_isDerivedTwistedRestriction_shift`).
-/

noncomputable section

open CategoryTheory Module

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

namespace Ground

variable {δ : ℤ} {A A' B : Alg k p δ} (hB : Function.Bijective (algebraMap k B.carrier))

include hB in
omit [Fact p.Prime] [CharP k p] in
/-- Unital morphisms out of the ground ring are equal. -/
theorem algHom_apply_eq (ι : AlgHom B A) (ι' : AlgHom B A') (φ : AlgHom A' A)
    [hι : Fact (ι.toNonUnitalAlgHom 1 = 1)] [hι' : Fact (ι'.toNonUnitalAlgHom 1 = 1)]
    [hφ : Fact (φ.toNonUnitalAlgHom 1 = 1)] (b : B.carrier) :
    φ.toNonUnitalAlgHom (ι'.toNonUnitalAlgHom b) = ι.toNonUnitalAlgHom b := by
  obtain ⟨c, rfl⟩ := hB.2 b
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, hι'.out, hι.out, hφ.out]

/-- Restricting twice to the ground ring is restricting once. -/
def restrictRestrictIso (ι : AlgHom B A) (ι' : AlgHom B A') (φ : AlgHom A' A)
    [Fact (ι.toNonUnitalAlgHom 1 = 1)] [Fact (ι'.toNonUnitalAlgHom 1 = 1)]
    [Fact (φ.toNonUnitalAlgHom 1 = 1)] (M : Mod A) :
    (M.twistedRestrict φ 0 (IsTwist.zero φ)).twistedRestrict ι' 0 (IsTwist.zero ι') ≅
      M.twistedRestrict ι 0 (IsTwist.zero ι) where
  hom :=
    { toLinearMap :=
        { toFun := fun m => m
          map_add' := fun _ _ => rfl
          map_smul' := fun b (m : M.carrier) => by
            change φ.toNonUnitalAlgHom (ι'.toNonUnitalAlgHom b) • m = ι.toNonUnitalAlgHom b • m
            rw [algHom_apply_eq hB ι ι' φ b] }
      map_mem := fun _ _ hm => hm
      map_d := fun (m : M.carrier) => (LinearMap.congr_fun (Mod.twistD_zero
        (M.twistedRestrict φ 0 (IsTwist.zero φ))) m :) }
  inv :=
    { toLinearMap :=
        { toFun := fun m => m
          map_add' := fun _ _ => rfl
          map_smul' := fun b (m : M.carrier) => by
            change ι.toNonUnitalAlgHom b • m = φ.toNonUnitalAlgHom (ι'.toNonUnitalAlgHom b) • m
            rw [algHom_apply_eq hB ι ι' φ b] }
      map_mem := fun _ _ hm => hm
      map_d := fun (m : M.carrier) => (LinearMap.congr_fun (Mod.twistD_zero
        (M.twistedRestrict φ 0 (IsTwist.zero φ))) m).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Ground

namespace MatrixFrame

section

variable {A B : Alg k p 2} (D : MatrixFrame A) (hB : Function.Bijective (algebraMap k B.carrier))

omit [Fact p.Prime] [CharP k p] in
/-- The frame is finite-dimensional. -/
theorem finite_frameMod : FiniteDimensional k (D.frameMod hB).carrier :=
  D.basis.finiteDimensional_of_finite

omit [CharP k p] in
/-- The class of the frame. -/
theorem cyclotomicClass_frameMod :
    Ground.cyclotomicClass (D.frameMod hB) =
      ∑ l, ((SmallQuantumRing.q p ^ D.deg l : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) := by
  classical
  let 𝒟 : ℤ → Submodule k D.U := fun n => Submodule.span k (D.basis '' (D.deg ⁻¹' {n}))
  let dF : DirectSum.Decomposition 𝒟 :=
    (D.basis.isInternal_span_image_fiber D.deg).chooseDecomposition
  change Ground.cyclotomicEval p (PComplex.gradedDim 𝒟) = _
  rw [PComplex.gradedDim_eq_sum (𝒜 := 𝒟) D.basis D.deg
    (fun l => Submodule.subset_span ⟨l, rfl, rfl⟩), map_sum]
  exact Finset.sum_congr rfl fun l _ => Ground.cyclotomicEval_T p _

end

namespace Generator

variable {δ : ℤ} {A B : Alg k p δ} {D : MatrixFrame A} (G : Generator D)
  (hB : Function.Bijective (algebraMap k B.carrier))

/-- The underlying p-complex of a unital generator is quasi-isomorphic to the frame. -/
theorem exists_isQuasiIso_frameMod_restrict (hG : G.IsUnital) (ι : AlgHom B A)
    [Fact (ι.toNonUnitalAlgHom 1 = 1)] :
    ∃ f : D.frameMod hB ⟶ G.P.twistedRestrict ι 0 (IsTwist.zero ι), IsQuasiIso f := by
  obtain ⟨e⟩ := (D.frameMod hB).nonempty_tensorMod_regular_iso hB
  obtain ⟨e'⟩ := G.P.nonempty_tensorMod_regular_iso hB
  let η : Mod.regular B ⟶ (D.mapsFunctor hB).obj (G.P.tensorMod (Mod.regular B)) :=
    (G.adjunction hB).unit.app (Mod.regular B)
  have hη : IsQuasiIso η := G.isQuasiIso_unit (Mod.regular B) hB hG
  exact ⟨e.inv ≫ ((D.frameMod hB).tensorFunctor.map (η ≫ (D.mapsFunctor hB).map e'.hom) ≫
      (D.frameEval hB ι G.P).hom),
    (Mod.isQuasiIso_hom e.symm).comp (((D.frameMod hB).isQuasiIso_tensorFunctor
      (hη.comp (Mod.isQuasiIso_hom ((D.mapsFunctor hB).mapIso e')))).comp
        (Mod.isQuasiIso_hom (D.frameEval hB ι G.P)))⟩

variable {A' : Alg k p δ} (φ : AlgHom A' A) {c : A.carrier} (hc : IsTwist φ c)

include hB in
/-- If the twisted restriction of the generator is the shift of a module `M`, the derived twisted
restriction turns tensoring with the generator into tensoring with that shift. -/
theorem exists_isDerivedTwistedRestriction_shift (hG : G.IsUnital)
    (hcard : (Fintype.card D.ι : k) ≠ 0) {M : Mod A'} {t : ℤ}
    (e : G.P.twistedRestrict φ c hc ≅ M.shift t) :
    ∃ XRes : DerivedCategory A ⥤ DerivedCategory A', IsDerivedTwistedRestriction φ hc XRes ∧
      Nonempty (G.P.derivedTensor (B := B) ⋙ XRes ≅ (M.shift t).derivedTensor) := by
  obtain ⟨XRes, hX, ⟨i⟩⟩ := G.exists_isDerivedTwistedRestriction hB hG hcard φ hc
  exact ⟨XRes, hX, ⟨i ≪≫ Mod.derivedTensorMapIso (f := e.hom) (Mod.isQuasiIso_hom e)⟩⟩

end Generator

namespace Generator

variable {A A' B : Alg k p 2} {D : MatrixFrame A} (G : Generator D) {D' : MatrixFrame A'}
  (G' : Generator D') (hB : Function.Bijective (algebraMap k B.carrier))

include hB in
/-- Restriction between Morita trivial algebras is tensoring with a finite-dimensional p-complex,
whose class is the quotient of those of the frames. -/
theorem exists_restrictDerived_iso (hG : G.IsUnital) (hG' : G'.IsUnital)
    (hcard' : (Fintype.card D'.ι : k) ≠ 0) (ι : AlgHom B A) (ι' : AlgHom B A')
    (φ : AlgHom A' A) [Fact (ι.toNonUnitalAlgHom 1 = 1)] [Fact (ι'.toNonUnitalAlgHom 1 = 1)]
    [Fact (φ.toNonUnitalAlgHom 1 = 1)] :
    ∃ W : Mod B, FiniteDimensional k W.carrier ∧
      Ground.cyclotomicClass W * Ground.cyclotomicClass (D'.frameMod hB) =
        Ground.cyclotomicClass (D.frameMod hB) ∧
      Nonempty (G.P.derivedTensor (B := B) ⋙ restrictDerived φ ≅
        W.derivedTensor ⋙ G'.P.derivedTensor) := by
  have := D.finite_frameMod hB
  have := D'.finite_frameMod hB
  let M := G.P.twistedRestrict φ 0 (IsTwist.zero φ)
  obtain ⟨f, hf⟩ := G.exists_isQuasiIso_frameMod_restrict hB hG ι
  have hfi : IsIso ((derivedQ B).map ((toHomotopy B).map f)) :=
    Localization.inverts (derivedQ B) (quasiIso B) _ ⟨f, hf, rfl⟩
  let i₁ : toDerived (D.frameMod hB) ≅ toDerived (M.twistedRestrict ι' 0 (IsTwist.zero ι')) :=
    @asIso _ _ _ _ _ hfi ≪≫
      toDerivedIso (Ground.restrictRestrictIso (hB := hB) ι ι' φ G.P).symm
  obtain ⟨W, hW, g, hg⟩ := G'.exists_isQuasiIso_of_isCompact_restrict (ι := ι') (M := M) hB hG'
    hcard' ((Ground.isCompact_toDerived hB (D.frameMod hB)).of_iso
      (i₁ ≪≫ (Mod.restrictDerivedIso ι' M).symm))
  refine ⟨W, hW, ?_, ⟨G.P.derivedTensorRestrictIso φ ≪≫
    (Mod.derivedTensorMapIso (f := g) hg).symm ≪≫ G'.P.derivedTensorTensorIso W⟩⟩
  obtain ⟨f', hf'⟩ := G'.exists_isQuasiIso_frameMod_restrict hB hG' ι'
  have hgi : IsIso ((derivedQ A').map ((toHomotopy A').map g)) :=
    Localization.inverts (derivedQ A') (quasiIso A') _ ⟨g, hg, rfl⟩
  let i₂ : toDerived (M.twistedRestrict ι' 0 (IsTwist.zero ι')) ≅
      toDerived ((D'.frameMod hB).tensorMod W) :=
    (Mod.restrictDerivedIso ι' M).symm ≪≫
      (restrictDerived ι').mapIso (@asIso _ _ _ _ _ hgi).symm ≪≫
        Mod.restrictDerivedIso ι' _ ≪≫
          toDerivedIso (G'.P.twistedRestrictTensorIso ι' (IsTwist.zero ι') W) ≪≫
            (Mod.derivedTensorIso _ W).symm ≪≫
              (Mod.derivedTensorMapIso (f := f') hf').symm.app _ ≪≫ Mod.derivedTensorIso _ W
  have : FiniteDimensional k ((D'.frameMod hB).tensorMod W).carrier :=
    inferInstanceAs (FiniteDimensional k (TensorProduct k (D'.frameMod hB).carrier W.carrier))
  rw [mul_comm, ← Ground.cyclotomicClass_tensorMod]
  exact (congrArg (Ground.cyclotomicQuot p) (Ground.eulerClass_eq_of_iso hB (i₁ ≪≫ i₂))).symm

end Generator

end MatrixFrame

end PDG
