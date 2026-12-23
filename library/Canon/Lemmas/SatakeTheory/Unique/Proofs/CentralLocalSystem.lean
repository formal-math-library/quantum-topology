import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero
import Canon.Lemmas.SatakeTheory.Unique.CentralCharacters
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback
import Canon.Lemmas.SatakeTheory.Unique.Proofs.LocalSystems

/-!
# Local systems of the centre from multiplicative line bundles

A function of the irreducible representations of a connected reductive group with values in line
bundles on the de Rham prestack of a scheme, multiplicative in tensor products, comes from a local
system of the centre: moving a bundle by this local system multiplies the sheaf of an irreducible
representation by its line bundle.

## Main results

* `SatakeTheory.exists_centralLocalSystem`: the local system.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory SSet
open scoped TensorProduct Simplicial

namespace SatakeTheory

variable {k H Hz : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hz] [HopfAlgebra k Hz]
  {i : H →ₐc[k] Hz} {hi : IsCentreInclusion i} {BG BZ : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}
  {X : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

/-- **Local systems of the centre from multiplicative line bundles.** -/
theorem exists_centralLocalSystem (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ)
    {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) (l : FDComod.{u, u} k H → SheafClasses (schemeDeRham X))
    (hl : ∀ V, Simple V → IsUnit (l V) ∧ ∃ L : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle (schemeDeRham X) L ∧ sheafClass L = l V)
    (hmul : ∀ U V W : FDComod.{u, u} k H, Simple U → Simple V → Simple W →
      ∀ f : U ⟶ V ⊗ W, f ≠ 0 → l U = l V * l W) :
    ∃ τ : schemeDeRham X ⟶ BZ, ∀ V : FDComod.{u, u} k H, Simple V →
      ∀ c : SheafClasses BG, IsRepresentationClass η (degreeZero V) c →
        ∀ {Y : Prestack k} (b : Y ⟶ BG) (x : Y ⟶ schemeDeRham X),
          pullbackClass (prod.lift b (x ≫ τ) ≫ centralActionMap m) c =
            pullbackClass x (l V) * pullbackClass b c := by
  obtain ⟨ι, _, _, n, e, χ, hχ, hΛ⟩ := exists_centralCharacters hH hi
  obtain ⟨μ, hμ⟩ := hΛ l (fun V hV => (hl V hV).1) hmul
  obtain ⟨Z₀, η₀, -, hη₀, -⟩ := exists_classifyingStack_point k
    (AddMonoidAlgebra k (∀ j, ZMod (n j))) (isEquivalence_toAnimated k)
  obtain ⟨E, hE⟩ := exists_weightClass hη₀
  have := hH.isSemisimple_comod
  let g : (∀ j, ZMod (n j)) → Hz := fun χ => e (AddMonoidAlgebra.single χ 1)
  have hg : ∀ χ, IsGroupLikeElem k (g χ) := fun χ =>
    (AddMonoidAlgebra.isGroupLikeElem_single_one χ).map e
  have hμL : ∀ j, ∃ L : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle (schemeDeRham X) L ∧ sheafClass L = μ (.ofAdd (Pi.single j 1)) := fun j => by
    obtain ⟨V, hV, hVg⟩ := exists_simple_actsByCharacter hi (hg (Pi.single j 1))
    have h : g (Pi.single j 1) = g (χ V) := hVg.eq_of_hom (hχ V hV) (id_nonzero V)
    rw [AddMonoidAlgebra.single_left_injective one_ne_zero (e.injective h), hμ V hV]
    exact (hl V hV).2
  obtain ⟨τ₀, hτ₀⟩ := exists_localSystem hη₀ hE μ hμL
  let π : Hz →ₐc[k] AddMonoidAlgebra k (∀ j, ZMod (n j)) := e.symm
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hη₀.2.2 BZ.obj BZ.property hηZ.2.1) BZ.property (classifyingPointsMap π ≫ ηZ)
  let f : Z₀ ⟶ BZ := ObjectProperty.homMk f₀
  obtain ⟨r, hr, -, -⟩ := exists_isRepresentationClass hηZ
  refine ⟨τ₀ ≫ f, fun V hV c hc Y b x => ?_⟩
  have hfr : pullbackClass f (r (characterLine (g (χ V)) (hg _) 0)) = E (.ofAdd (χ V)) := by
    refine ((hr _).pullbackClass (π := π) hf).unique hη₀ (hE (χ V) _ ⟨rfl, (1 : k), ?_, ?_, ?_, ?_⟩)
    · exact (if_pos rfl : (if (0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥) = ⊤).ge trivial
    · exact one_ne_zero (α := k)
    · exact Ideal.span_singleton_one
    · exact congrArg ((1 : k) ⊗ₜ[k] ·) (e.symm_apply_apply _)
  have : Module.Finite k (degreeZero V).toComod.carrier := inferInstanceAs (Module.Finite k V)
  have key := pullbackClass_centralActionMap (M := degreeZero V) (hg := hg (χ V)) hη hηZ hm
    (if_pos rfl : zeroGrading V.carrier 0 = ⊤) (hχ V hV) hc (hr _)
  rw [← pullbackClass_pullbackClass, key, map_mul, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
    ← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass, hfr, mul_comm]
  exact congrArg (pullbackClass x · * _) ((DFunLike.congr_fun hτ₀ _).trans (hμ V hV))

end SatakeTheory

end
