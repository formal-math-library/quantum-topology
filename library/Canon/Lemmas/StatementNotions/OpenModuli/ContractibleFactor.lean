/-
Normalised chains and trivial fibrations.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Canon.Lemmas.StableMappingClass.Classifying.Cohomology
import Canon.Lemmas.StatementNotions.OpenModuli.CoverHomology

/-!
# Chains of trivial fibrations

A trivially fibrant factor of a simplicial set does not change its homology.

## Main results

* `StatementNotions.OpenModuli.OrientedSimplicialSet.exists_homotopy`: homotopies induce homotopies
  of chains.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.isHomologyIso_of_trivialFibrations`: trivial
  fibrations are isomorphisms in homology.
-/

open CategoryTheory Simplicial ChainFactorization Opposite MonoidalCategory
open CartesianMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedSimplicialSet

variable (K : Type u) [CommRing K]

/-- The pairing of simplices with simplices of the interval under a homotopy. -/
def homotopyPairing {Z Z' : SSet.{u}} (H : Z ⊗ Δ[1] ⟶ Z') :
    OrientedPairing (ofSSet Δ[1]) (ofSSet Z) (ofSSet Z') where
  toFun n a b := H.app (op ⦋n⦌) (show (Z ⊗ Δ[1]).obj (op ⦋n⦌) from (b, a))
  map_toFun θ _ _ := (NatTrans.naturality_apply H θ.op _).symm
  reverse_left _ _ _ := rfl
  reverse_right _ _ _ := rfl
  degree_toFun _ _ _ := rfl

/-- A homotopy of maps of simplicial sets induces a homotopy of the maps of chains. -/
theorem exists_homotopy {Z Z' : SSet.{u}} (H : Z ⊗ Δ[1] ⟶ Z') :
    ∃ h : (ofSSet Z).Chains K 0 →ₗ[K] (ofSSet Z').Chains K 0, ∀ x,
      (homOfSSet (SSet.ι₁ ≫ H)).mapChains K 0 x - (homOfSSet (SSet.ι₀ ≫ H)).mapChains K 0 x =
        boundary K 0 _ (h x) + h (boundary K 0 _ x) := by
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let P := homotopyPairing H
  have h₀ : P.cross K 0 (chain K 0 (X := ofSSet Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      (homOfSSet (SSet.ι₀ ≫ H)).mapChains K 0 := chains_ext fun {n} b => by
    rw [P.cross_vertex_left _ rfl b (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), Hom.mapChains_chain]
    rfl
  have h₁ : P.cross K 0 (chain K 0 (X := ofSSet Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 1)) =
      (homOfSSet (SSet.ι₁ ≫ H)).mapChains K 0 := chains_ext fun {n} b => by
    rw [P.cross_vertex_left _ rfl b (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), Hom.mapChains_chain]
    rfl
  refine ⟨P.cross K 0 (chain K 0 (X := ofSSet Δ[1]) e), fun x => ?_⟩
  have h := P.boundary_cross (K := K) (d := 0) (chain_mem (X := ofSSet Δ[1]) e) x
  have e₀ : (Δ[1] : SSet.{u}).δ 0 e = SSet.stdSimplex.obj₀Equiv.symm 1 :=
    SSet.stdSimplex.obj₀Equiv.injective rfl
  have e₁ : (Δ[1] : SSet.{u}).δ 1 e = SSet.stdSimplex.obj₀Equiv.symm 0 :=
    SSet.stdSimplex.obj₀Equiv.injective rfl
  rw [boundary_chain, faceSum, Fin.sum_univ_two, e₀, e₁, map_add, map_smul, map_smul, h₀, h₁] at h
  rw [h]
  simp [sub_eq_add_neg]

/-- Trivial fibrations are isomorphisms in homology. -/
theorem isHomologyIso_of_trivialFibrations {Z Z' : SSet.{u}} {f : Z ⟶ Z'}
    (hf : SSet.trivialFibrations f) : IsHomologyIso (boundary K 0 (ofSSet Z))
      (boundary K 0 (ofSSet Z')) ((homOfSSet f).mapChains K 0) := by
  obtain ⟨s, H, hs, h₀, h₁⟩ := StableMappingClass.Classifying.exists_section_cylinder hf
  obtain ⟨h, hh⟩ := exists_homotopy K H
  rw [h₀, h₁] at hh
  have hid {U : SSet.{u}} (x : (ofSSet U).Chains K 0) : (homOfSSet (𝟙 U)).mapChains K 0 x = x :=
    Hom.mapChains_refl x
  refine ⟨LinearMap.ext fun x => ((homOfSSet f).boundary_mapChains x).symm, fun x hx ⟨y, hy⟩ =>
    ⟨h x + (homOfSSet s).mapChains K 0 y, ?_⟩,
    fun z hz => ⟨(homOfSSet s).mapChains K 0 z, ?_, 0, ?_⟩⟩
  · have := hh x
    rw [hid, mapChains_comp, ← hy, hx, map_zero, add_zero] at this
    rw [map_add, ← this, (homOfSSet s).boundary_mapChains, sub_add_cancel]
  · rw [(homOfSSet s).boundary_mapChains, hz, map_zero]
  · rw [map_zero, ← mapChains_comp, hs, hid, sub_self]

/-- The projection along a trivially fibrant factor is a trivial fibration. -/
theorem trivialFibrations_snd {T : SSet.{u}} (hT : SSet.trivialFibrations (toUnit T))
    (N : SSet.{u}) : SSet.trivialFibrations (snd T N) := fun A B i hi => by
  have := hT i hi
  refine ⟨fun {f g} sq => ⟨⟨?_⟩⟩⟩
  have sq' : CommSq (f ≫ fst T N) i (toUnit T) (toUnit B) := ⟨toUnit_unique _ _⟩
  refine ⟨CartesianMonoidalCategory.lift sq'.lift g, ?_, lift_snd _ _⟩
  ext1
  · rw [Category.assoc, lift_fst, sq'.fac_left]
  · rw [Category.assoc, lift_snd, sq.w]

/-- The projection along a trivially fibrant factor is an isomorphism in homology. -/
theorem isHomologyIso_snd {T : SSet.{u}} (hT : SSet.trivialFibrations (toUnit T)) (N : SSet.{u}) :
    IsHomologyIso (boundary K 0 (ofSSet (T ⊗ N))) (boundary K 0 (ofSSet N))
      ((homOfSSet (snd T N)).mapChains K 0) :=
  isHomologyIso_of_trivialFibrations K (trivialFibrations_snd hT N)

/-- The projection from a trivially fibrant factor along an acyclic one is an isomorphism in
homology. -/
theorem isHomologyIso_fst {T N : SSet.{u}} (hT : SSet.trivialFibrations (toUnit T))
    (hN : IsHomologyIso (boundary K 0 (ofSSet N)) (boundary K 0 (ofSSet (𝟙_ SSet.{u})))
      ((homOfSSet (toUnit N)).mapChains K 0)) :
    IsHomologyIso (boundary K 0 (ofSSet (T ⊗ N))) (boundary K 0 (ofSSet T))
      ((homOfSSet (fst T N)).mapChains K 0) := by
  have h := (isHomologyIso_snd K hT N).comp hN
  refine IsHomologyIso.of_comp_left (LinearMap.ext fun x =>
    ((homOfSSet (fst T N)).boundary_mapChains x).symm)
    (isHomologyIso_of_trivialFibrations K hT) ?_
  convert h using 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← mapChains_comp, ← mapChains_comp,
    toUnit_unique (fst T N ≫ toUnit T) (snd T N ≫ toUnit N)]

end StatementNotions.OpenModuli.OrientedSimplicialSet

end
