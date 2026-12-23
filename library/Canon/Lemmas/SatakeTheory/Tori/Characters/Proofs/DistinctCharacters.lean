import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.TorusPerfect
import Canon.Lemmas.SatakeTheory.Tori.Characters.DistinctSpread
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterClass
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassWeights
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PowerWeights

/-!
# Sheaves over tuples of distinct points are sums of characters

Let sheaves on products with a perfect stack `B` split into weights, as for the classifying stack of
a torus.  Over the tuples of distinct points the spread prestack `B_{X^K}` is the product with the
power of `B`.  So sheaves there split into weights by the families of characters and are the sums of
their parts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.hasWeightsAlong_distinctSpreadProj`: the weights;
* `SatakeTheory.Tori.isZero_of_distinctCharacters`: families of characters detect zero sheaves;
* `SatakeTheory.Tori.isIso_sigmaDesc_distinctCharacters`: sheaves are sums of their parts.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {B : Prestack k}

/-- Finite powers of a perfect Artin stack are perfect Artin stacks. -/
theorem isPerfectArtinStack_power (hB : IsPerfectArtinStack B) (J : Type*) [Finite J] :
    ∀ {P : Prestack k} {p : J → (P ⟶ B)} (_ : IsLimit (Fan.mk P p)), IsPerfectArtinStack P := by
  refine Finite.induction_empty_option (P := fun J => ∀ {P : Prestack k} {p : J → (P ⟶ B)}
    (_ : IsLimit (Fan.mk P p)), IsPerfectArtinStack P)
    (fun e ih P p h => ih (Fan.isLimitEquivOfEquiv e _ h)) (fun {P p} h => ?_)
    (fun {J} _ ih P p h => ?_) J
  · let e : P ≅ point k := ⟨toPoint P, Fan.IsLimit.lift h fun j => j.elim,
      Fan.IsLimit.hom_ext h _ _ fun j => j.elim, toPoint_ext _ _⟩
    exact isPerfectArtinStack_of_iso e.symm (isPerfectArtinStack_pointPrestack k)
  · have := hasFiniteProducts_prestack k
    let Q := ∏ᶜ fun _ : J => B
    let c : Fan fun _ : Option J => B := Fan.mk (Prestack.prod B Q) fun j =>
      j.elim (Prestack.prod.fst B Q) fun j => Prestack.prod.snd B Q ≫ Pi.π _ j
    have hc : IsLimit c := Fan.IsLimit.mk c
      (fun s => Prestack.prod.lift (s.proj none) (Pi.lift fun j => s.proj (some j)))
      (fun s j => match j with
        | none => Prestack.prod.lift_fst _ _
        | some j => by
          change _ ≫ Prestack.prod.snd B Q ≫ _ = _
          rw [← Category.assoc, Prestack.prod.lift_snd, Pi.lift_π])
      fun s m hm => Prestack.prod.hom_ext ((hm none).trans (Prestack.prod.lift_fst _ _).symm)
        (Pi.hom_ext _ _ fun j => ((Category.assoc _ _ _).trans (hm (some j))).trans (by
          rw [Prestack.prod.lift_snd, Pi.lift_π]))
    exact isPerfectArtinStack_of_iso (hc.conePointUniqueUpToIso h)
      (isPerfectArtinStack_prod hB (ih (productIsProduct _)))

variable (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom] (hB : IsDerivedStack B.obj)
  {Λ : Type u} [AddCommGroup Λ] (χ : Multiplicative Λ →* (SheafClasses B)ˣ)
  (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B)) {K : Type u} [Fintype K]

include hB hχ in
/-- **Over the tuples of distinct points** sheaves split into weights by families of characters. -/
theorem hasWeightsAlong_distinctSpreadProj :
    HasWeightsAlong (distinctSpreadProj X B K) fun l : K → Λ =>
      pullbackClass (distinctSpreadInclusion X B K)
        (characterClass X χ K (.ofAdd l) : SheafClasses (spreadPrestack X B K)) := by
  have := hasFiniteProducts_prestack k
  have hP := productIsProduct fun _ : K => B
  refine (hχ.pi K hP _ _ (isPointwiseEquivalence_distinctSpread (X := X) hB hP)).reindex
    (Equiv.refl _) fun l => ?_
  rw [characterClass_apply, Units.coe_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (pullbackClass_pullbackClass _ _ _).trans (Eq.trans ?_
    (pullbackClass_pullbackClass _ _ _).symm)
  exact congrArg (pullbackClass · _) (hP.fac (Fan.mk _ fun i =>
    distinctSpreadInclusion X B K ≫ entryValue X B i) ⟨i⟩).symm

include hB hχ in
/-- **Families of characters detect zero sheaves** over the tuples of distinct points. -/
theorem isZero_of_distinctCharacters {G : qcohHo.obj (op (distinctSpread X B K))}
    (h : ∀ l N, Subsingleton ((distinctCharacterFunctor X χ l).obj N ⟶ G)) : IsZero G :=
  (hasWeightsAlong_distinctSpreadProj X hB χ hχ).isSplitFamily.isZero G h

include hB hχ in
/-- **Sheaves over the tuples of distinct points are the sums of their parts** for the families of
characters. -/
theorem isIso_sigmaDesc_distinctCharacters (hP : IsPerfectArtinStack B)
    {V : qcohHo.obj (op (distinctSpread X B K))}
    (E : (K → Λ) → qcohHo.obj (op (distinctTuples X K)))
    [HasCoproduct fun m => (distinctCharacterFunctor X χ m).obj (E m)]
    (a : ∀ m, (distinctCharacterFunctor X χ m).obj (E m) ⟶ V) (ha : ∀ m N, Function.Bijective
      fun f : N ⟶ E m => (distinctCharacterFunctor X χ m).map f ≫ a m) :
    IsIso (Sigma.desc a) := by
  have := hasFiniteProducts_prestack k
  have hK := productIsProduct fun _ : K => B
  have h : Nonempty (IsColimit (Cofan.mk V a)) :=
    HasWeightsAlong.nonempty_isColimit (c := fun l => Units.map
      (pullbackClass (distinctSpreadInclusion X B K)) (characterClass X χ K (.ofAdd l)))
      (hasWeightsAlong_distinctSpreadProj X hB χ hχ) (isPerfectArtinStack_power hP K hK)
      (isPointwiseEquivalence_distinctSpread hB hK) a ha
  exact (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk V a)).1 h

end SatakeTheory.Tori

end
