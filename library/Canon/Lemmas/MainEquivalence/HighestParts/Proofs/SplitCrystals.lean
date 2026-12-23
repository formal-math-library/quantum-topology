import Canon.Lemmas.MainEquivalence.HighestParts.PoleEquations
import Canon.Lemmas.MainEquivalence.HighestParts.SplitPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointSupport

/-!
# Crystals with small poles on chains with bundles of the Levi subgroup

A crystal on chains of bundles whose outer bundles come from a Levi subgroup, with small poles, has
the maps of its pullback to the chains of bundles of the Levi subgroup.

## Main result

* `SatakeTheory.OneLabel.bijective_crystalPullback_splitMiddle`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra RootPairing SatakeTheory
  SatakeTheory.Parabolic DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace SatakeTheory.OneLabel

/-- Two cut-out loci have a cut-out intersection. -/
theorem cutOut_and {k : Type u} [CommRing k] {Q : ClassicalPrestack k} {S S' O O' : Set Q.obj}
    (hS : ∀ {a b : Q.obj}, (a ⟶ b) → a ∈ S → b ∈ S)
    (hS' : ∀ {a b : Q.obj}, (a ⟶ b) → a ∈ S' → b ∈ S') (h : CutOut Q S O) (h' : CutOut Q S' O') :
    CutOut Q (S ∩ S') (avoiding Q (S ∩ S')) := by
  have e : S ∩ S' = {a | ∀ i : Bool, a ∈ cond i S S'} := Set.ext fun a =>
    and_comm.trans (Bool.forall_bool (p := fun i => a ∈ cond i S S')).symm
  rw [e]
  exact cutOut_forall (O := fun i => cond i O O') (Bool.rec hS' hS) (Bool.rec h' h)

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {l : X →+ ℤ}
  {V : FDComod.{u, u} k H} {χ : X} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H)
  (B : BorelTorus k H X) (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
  {π : H →ₐc[k] L} (hπ : Function.Surjective π)
  (hker : RingHom.ker π = fixedIdeal (innerAction B.torus) l) [Simple V]
  (hV : B.IsHighestWeight V χ) (hx : IsGroupLikeElem k (π (FDComod.coeffMap V ξ v))) (a b : ℤ)

include hH hl hχ hv hξv hξ hlt hπ hker hV

/-- **Crystals with small poles are seen on chains of bundles of the Levi subgroup.** -/
theorem bijective_crystalPullback_splitMiddle
    {M : Crystals (addedBundle (induceDegree hx (a + b) π (1 : Fin 2) 0))}
    (hM : ZeroOver (avoiding _
      {P | LoopChain.hasPoles V a (none : Option (Fin 2)) (some 0) ((addedChain _).obj P) ∧
        LoopChain.hasPoles V b (some 1 : Option (Fin 2)) none ((addedChain _).obj P)}) M)
    (N : Crystals (addedBundle (induceDegree hx (a + b) π (1 : Fin 2) 0))) :
    Function.Bijective ((crystalPullback (splitMiddle hx (a + b) π)).map : (M ⟶ N) → _) := by
  let T := addedBundle (induceDegree hx (a + b) π (1 : Fin 2) 0)
  let S : Set T.obj :=
    {P | LoopChain.hasPoles V a (none : Option (Fin 2)) (some 0) ((addedChain _).obj P) ∧
      LoopChain.hasPoles V b (some 1 : Option (Fin 2)) none ((addedChain _).obj P)}
  have hS {P Q : T.obj} (f : P ⟶ Q) (hP : P ∈ S) : Q ∈ S :=
    ⟨hP.1.map ((addedChain _).map f), hP.2.map ((addedChain _).map f)⟩
  have hcut : CutOut T S (avoiding T S) :=
    cutOut_and (fun f h => LoopChain.hasPoles.map ((addedChain _).map f) h)
      (fun f h => LoopChain.hasPoles.map ((addedChain _).map f) h)
      ((cutOut_hasPoles V a none (some 0)).preimage (addedChain _))
      ((cutOut_hasPoles V b (some 1) none).preimage (addedChain _))
  let i := restrictPointsι (degreeChains hx (a + b) (2 : Fin 3) 0)
    (fun P => (splitMiddle hx (a + b) π).obj P ∈ S) fun f => hS ((splitMiddle hx (a + b) π).map f)
  have hi (P Q) : Function.Bijective (i.map : (P ⟶ Q) → _) :=
    ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩
  have h₁ : IsLocusCover i ((splitMiddle hx (a + b) π).obj ⁻¹' avoiding T S) :=
    ⟨⟨_, hcut.preimage _, coversLocus_restrictPointsι _⟩, hi⟩
  have h₂ : IsLocusCover (i.comp (splitMiddle hx (a + b) π)) (avoiding T S) := by
    refine ⟨⟨S, hcut, ⟨fun P _ => P.property, fun P hP _ p => ?_⟩⟩, fun P Q =>
      (bijective_splitMiddle_map hx (a + b) hπ _ _).comp (hi P Q)⟩
    obtain ⟨Q, m, hm, hp⟩ := exists_hom_splitMiddle hH B hl hχ hv hξv hξ hlt hπ hker hV hx P hP.1
      hP.2 p
    exact ⟨⟨Q, hS m hP⟩, m, hm, hp⟩
  have h := h₂.bijective_crystalPullback_map hM N
  rw [crystalPullback_comp] at h
  exact (Function.Bijective.of_comp_iff' (h₁.bijective_crystalPullback_map
    (zeroOver_crystalPullback (fun _ h => h) hM) _) _).1 h

end SatakeTheory.OneLabel

end
