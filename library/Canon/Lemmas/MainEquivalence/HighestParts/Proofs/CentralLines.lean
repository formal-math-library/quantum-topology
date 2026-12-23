import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations
import Canon.Lemmas.SatakeTheory.Unique.CentralCharacters
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# Twists of irreducible representations by local systems of the centre

The centre of a connected reductive group acts on an irreducible representation by a character.  So
moving a bundle by a local system of the centre multiplies the sheaf of the representation by the
line bundle of the character.

## Main results

* `MainEquivalence.exists_centralLine`: the line bundle.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.Tori SSet
open scoped TensorProduct Simplicial

namespace MainEquivalence

variable {k A Hz : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] [CommRing Hz] [HopfAlgebra k Hz]
  {i : A →ₐc[k] Hz} {hi : IsCentreInclusion i} {BG BZ : Prestack k}
  {η : classifyingPoints k A ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}

/-- **A local system of the centre multiplies the sheaf of an irreducible representation** by a line
bundle. -/
theorem exists_centralLine (hA : IsReductive k A) (hη : IsClassifyingStack k A η)
    (hηZ : IsClassifyingStack k Hz ηZ)
    {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) {T : Prestack k} (τ : T ⟶ BZ) {V : FDComod.{u, u} k A}
    (hV : Simple V) {c : SheafClasses BG} (hc : IsRepresentationClass η (degreeZero V) c) :
    ∃ l l' : SheafClasses T, l * l' = 1 ∧ l ∈ bundleClasses T ∧ l' ∈ bundleClasses T ∧
      ∀ {Y : Prestack k} (b : Y ⟶ BG) (x : Y ⟶ T),
        pullbackClass (prod.lift b (x ≫ τ) ≫ centralActionMap m) c =
          pullbackClass x l * pullbackClass b c := by
  obtain ⟨ι, _, _, n, e, χ, hχ, -⟩ := exists_centralCharacters hA hi
  obtain ⟨Z₀, θ, -, hθ, -⟩ := exists_classifyingStack_point k
    (AddMonoidAlgebra k (∀ j, ZMod (n j))) (isEquivalence_toAnimated k)
  obtain ⟨F, hF⟩ := exists_inducedMap hηZ hθ (e : AddMonoidAlgebra k (∀ j, ZMod (n j)) →ₐc[k] Hz)
  obtain ⟨E, hE⟩ := exists_weightClass hθ
  have hg (ψ : ∀ j, ZMod (n j)) : IsGroupLikeElem k (e (AddMonoidAlgebra.single ψ 1)) :=
    (AddMonoidAlgebra.isGroupLikeElem_single_one ψ).map e
  have hM (ψ : ∀ j, ZMod (n j)) : IsRepresentationClass θ
      (characterLine (AddMonoidAlgebra.single ψ (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one ψ) 0) (E (.ofAdd ψ)) :=
    hE ψ _ ⟨rfl, (1 : k), (if_pos rfl : (if (0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥) = ⊤).ge
      trivial, one_ne_zero (α := k), Ideal.span_singleton_one, rfl⟩
  have hl (ψ : ∀ j, ZMod (n j)) : IsRepresentationClass ηZ
      (characterLine (e (AddMonoidAlgebra.single ψ (1 : k))) (hg ψ) 0)
      (pullbackClass F (E (.ofAdd ψ))) := (hM ψ).pullbackClass hF
  have hW (ψ : ∀ j, ZMod (n j)) : IsRepresentationClass θ (degreeZero (characterComodule _
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) ψ))) (E (.ofAdd ψ)) :=
    hE ψ _ (isWeightLine_characterComodule _)
  have hb (ψ : ∀ j, ZMod (n j)) : pullbackClass τ (pullbackClass F (E (.ofAdd ψ))) ∈
      bundleClasses T :=
    pullbackClass_mem_bundleClasses τ (pullbackClass_mem_bundleClasses F
      (mem_bundleClasses_of_isRepresentationClass hθ (hW ψ)))
  have : Module.Finite k (degreeZero V).toComod.carrier := inferInstanceAs (Module.Finite k V)
  have key := pullbackClass_centralActionMap (M := degreeZero V) (hg := hg (χ V)) hη hηZ hm
    (if_pos rfl : zeroGrading V.carrier 0 = ⊤) (hχ V hV) hc (hl _)
  refine ⟨_, _, ?_, hb (χ V), hb (-χ V), fun b x => ?_⟩
  · rw [← map_mul, ← map_mul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, map_one,
      map_one]
  · rw [← pullbackClass_pullbackClass, key, map_mul, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, Prestack.prod.lift_fst, Prestack.prod.lift_snd, mul_comm,
      ← pullbackClass_pullbackClass x τ]

end MainEquivalence

end
