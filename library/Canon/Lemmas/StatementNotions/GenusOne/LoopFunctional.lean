/-
The dual of the simple module near a commuting pair over the quantum group of its first loop.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalMap
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily
import Canon.Lemmas.StatementNotions.GenusOne.LoopGenerators
import Canon.Lemmas.StatementNotions.GenusOne.LoopModule
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs

/-!
# The quantum group of the first loop near a commuting pair

Near a commuting pair of points the algebra of the punctured torus is the algebra of the
endomorphisms of a free module, and the entries of the first loop act on it through the quantum
group.  Together with its central torus they span the quantum group over the local ring, so that the
dual module is free of rank one over it.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_bijective_comp`
-/

open Module QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs StatementNotions.SmallHopf
open ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum (loopEntries)
open ChainFactorization.ModuliGenerators (positiveLoops)
open FurtherTheory.CharacterVariety

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}

/-- **Near a commuting pair the dual of the simple module is free of rank one** over the quantum
group that belongs to the first loop. -/
theorem HalfRMatrix.IsClassicalMap.exists_bijective_comp (hj : P.IsClassicalMap hq.1 j)
    (hP : P.IsRMatrix) {D : RibbonDatum G ℂ q} (hD : IsFactorisableBraiding D)
    {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1} (hFr : IsFrobeniusMap D 1 Fr)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    (hχ : ∀ f ∈ relationIdeal (ClassicalFunctions G) 1, χ f = 0) {S W F : Type*} [CommRing S]
    [IsLocalRing S] [Algebra ℂ S] {ε : S →+* ℂ} (hε : Function.Surjective ε) [AddCommGroup W]
    [Module S W] [Module ℂ W] [IsScalarTower ℂ S W] [Module.Free S W] [Module.Finite S W]
    [Nontrivial W] {ι : FramedRing (ClassicalFunctions G) 1 →+* S} (hι : ∀ f, ε (ι f) = χ f)
    -- the moduli algebra and the quantum group on the module
    {e : moduliAlgebra D 1 →ₐ[ℂ] End S W} (he : ∀ f, e (Fr f) = algebraMap S _ (ι f))
    (hspan : Submodule.span S (Set.range e) = ⊤)
    {l : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End S W}
    (hl : ∀ V, secondLeg _ l (P.matrix V) = secondLeg _ e (loopMatrix D 1 (.b 0) V))
    -- the quantum group over `S`
    [Ring F] [Algebra S F] [Algebra ℂ F] [IsScalarTower ℂ S F] [Module.Finite S F]
    {i : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] F}
    (hi : Submodule.span S (Set.range i) = ⊤)
    (hij : ∀ f, i (j f) =
      algebraMap S F (ι ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f)))
    (hiK : ∀ y, ∃ s, i (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) = algebraMap S F s)
    {l' : F →ₐ[S] End S W} (hl' : ∀ u, l' (i u) = l u) :
    ∃ p : Dual S W, Function.Bijective fun f => p ∘ₗ l' f := by
  have hb : SurfaceLoop.b 0 ∈ positiveLoops 1 := placeLoop_mem (.inl 0)
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isLoopFamily (D := D) hb (hP.isLoopFamily D)
  have hE := toSubmodule_loopSubalgebra (D := D) hb
  let Φ : loopEntries D 1 (placeLoop (.inl 0)) →+ F :=
    { toFun := fun x => i (φ ⟨x, hE.ge x.2⟩)
      map_zero' := (congrArg i (map_zero φ)).trans (map_zero i)
      map_add' := fun x y => (congrArg i (map_add φ ⟨x, hE.ge x.2⟩ ⟨y, hE.ge y.2⟩)).trans
        (map_add i _ _) }
  -- the action of the entries
  have h1 : l.comp φ = e.comp (loopSubalgebra D 1 (.b 0)).val := by
    refine AlgHom.adjoin_ext ?_
    rintro _ ⟨V, ξ, rfl⟩
    refine (congrArg l (hφ V ξ)).trans ?_
    rw [← entriesOf_map, hl, entriesOf_map]
    rfl
  -- the classical functions
  have h2 (f : ClassicalFunctions G) : ∃ h : Fr ((invertedPoint G 1 (.inl 0)).hom f) ∈
      loopSubalgebra D 1 (.b 0), φ ⟨_, h⟩ = j f := by
    obtain ⟨V, _, v, ψ, rfl⟩ := CentreHigher.exists_coeff_eq f
    have h' : Fr ((invertedPoint G 1 (.inl 0)).hom (ClassicalFunctions.coeff V v ψ)) =
        entriesOf (loopMatrix D 1 (.b 0) (IsFrobeniusMap.pullFree hq.1 V))
          (ψ ∘ₗ LinearMap.applyₗ v) := by
      rw [← map_invertSecond]
      exact map_invertSecond_coeff hq.1 hFr V v ψ (.inl 0)
    exact ⟨h' ▸ Algebra.subset_adjoin ⟨_, _, rfl⟩, (congrArg φ (Subtype.ext h')).trans
      ((hφ _ _).trans (hj V v ψ).symm)⟩
  have h3 : Submodule.span S (Set.range Φ) = ⊤ := by
    let A := Algebra.adjoin S (Set.range (i.comp φ))
    have hA : Submodule.span S (Set.range Φ) = Subalgebra.toSubmodule A := by
      have h : Set.range Φ = MonoidHom.mrange (i.comp φ : loopSubalgebra D 1 (.b 0) →* F) := by
        ext x
        exact ⟨fun ⟨y, hy⟩ => ⟨⟨y, hE.ge y.2⟩, hy⟩, fun ⟨y, hy⟩ => ⟨⟨y, hE.le y.2⟩, hy⟩⟩
      rw [h, Algebra.adjoin_eq_span]
      exact congrArg (fun s : Submonoid F => Submodule.span S (s : Set F))
        (Submonoid.closure_eq _).symm
    have h4 : Algebra.adjoin ℂ ({u | ∃ V ξ, entriesOf (P.matrix V) ξ = u} ∪
        Set.range fun y => Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • y)) ≤
          (A.restrictScalars ℂ).comap i := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨V, ξ, rfl⟩ | ⟨y, rfl⟩)
      · exact Algebra.subset_adjoin ⟨_, congrArg i (hφ V ξ)⟩
      · obtain ⟨s, hs⟩ := hiK y
        change i _ ∈ A
        exact hs ▸ A.algebraMap_mem s
    rw [P.adjoin_entries_eq_top hq.1] at h4
    rw [hA, eq_top_iff, ← hi, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact h4 (x := u) trivial
  refine (exists_bijective_apply_loop (i := .inl 0) hD hFr hχ hε hι (π := e.toRingHom) he hspan h3
    (fun f x y h => ?_) (l := l'.toLinearMap)
    (fun x => (hl' _).trans (DFunLike.congr_fun h1 ⟨x, hE.ge x.2⟩))).2
  obtain ⟨hf, h4⟩ := h2 f
  refine (congrArg (fun z => i (φ z)) (Subtype.ext h : (⟨y, hE.ge y.2⟩ :
    loopSubalgebra D 1 (.b 0)) = ⟨_, hf⟩ * ⟨x, hE.ge x.2⟩)).trans ?_
  rw [map_mul, map_mul, h4, hij, ← Algebra.smul_def]
  rfl

end StatementNotions.GenusOne

end
