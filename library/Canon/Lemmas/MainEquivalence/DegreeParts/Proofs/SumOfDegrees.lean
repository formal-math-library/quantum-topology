import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DegreeZero
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.HomologyByDegrees

/-!
# The functions near finite subsets are the sum of their degrees

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights, the powers of an
invertible class, and without functions of negative weight over `V`.  At distinct points the
functions near finite subsets are the sum of the images of the arrows of all degrees `m ≥ 0`, each
taken at the families of `m` marks up to permutations of the marks.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.exists_isColimit_pullArrow`: the sum of all degrees at distinct points.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry FurtherNotions
open Limits (Cofan IsColimit)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {W' V T : Prestack k} {f : W' ⟶ prod V T} (c : (SheafClasses T)ˣ)
  (hW' : IsDerivedStack W'.obj) (hV : IsDerivedStack V.obj) (hT : IsDerivedStack T.obj)
  (hT' : IsPerfectArtinStack T)
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))
  (h₀ : ∀ n : ℤ, n < 0 → ∀ (Z : Prestack k) (N : qcohHo.obj (op (prod Z V))),
    Subsingleton ((sheafPullback (prod.map (𝟙 Z) f)).obj
      ((sheafPullback (prod.map (𝟙 Z) (prod.fst V T)) ⋙ tensorClass (pullbackClass
        (prod.snd Z (prod V T) ≫ prod.snd V T)
          ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))).obj N) ⟶ Tori.unitSheaf (prod Z W')))
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (hp : HasPerfectFibres (ranSpreadMap X f))
  (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β)

include hW' hV hT hT' hc h₀ hp hβ in
/-- **Near distinct points the functions are the sum of their parts.** -/
theorem exists_isColimit_distinct {κ : Type u} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {L : Type u} {l : L → κ → ℕ} (hl : Function.Bijective l)
    {z : L → qcohHo.obj (op (distinctSpread X (prod V T) κ))}
    {y : ∀ i, z i ⟶ (sheafPullback (distinctSpreadInclusion X (prod V T) κ ≫
      spreadRange X (prod V T) κ)).obj b}
    (hy : ∀ i, IsDegreePart (distinctSpreadMap X f κ) (distinctSpreadMap X (prod.fst V T) κ)
      (distinctPower X V c fun j => (l i j : ℤ))
        ((sheafPullback (distinctSpreadMap X f κ)).map (y i) ≫
          pullFunctions (distinctSpread_ranSpreadMap X κ f) β)) :
    Nonempty (IsColimit (Cofan.mk _ y)) := by
  have := hasFiniteProducts_prestack k
  have hP := Limits.productIsProduct fun _ : κ => T
  have hd : HasWeightsAlong (distinctSpreadMap X (prod.fst V T) κ) (distinctPower X V c) :=
    hasWeightsAlong_distinctSpreadMap X hV hT hc κ
  let ν (i : L) (j : κ) : ℤ := l i j
  refine nonempty_isColimit_of_isDegreePart (ν := ν) (e := z) (a := y) hd
    (fun n => ?_) (isPerfectArtinStack_power hT' κ hP)
    (isPointwiseEquivalence_distinctSpread_prod X hV hT hP)
    (bijective_pullFunctions hp (leftFibrations_distinctSpread_spreadRange X _ κ)
      (isPullback_distinctSpread_ranSpreadMap X κ f) (distinctSpread_ranSpreadMap X κ f) hβ)
    ?_ (fun n hn N => ?_) hy fun _ => rfl
  · obtain ⟨m, hm⟩ :=
      exists_units_spreadClass X fun i => Units.map (pullbackClass (prod.snd V T)) (c ^ n i)
    have h := unit_mem_dualisableClasses
      (Units.map (pullbackClass (distinctSpreadInclusion X (prod V T) κ)) m)
    rwa [Units.coe_map, hm] at h
  · exact fun i i' h => hl.1 (funext fun j => Nat.cast_injective (congrFun h j))
  · obtain ⟨j, hj⟩ : ∃ j, n j < 0 := by
      by_contra! hn'
      obtain ⟨i, hi⟩ := hl.2 fun j => (n j).toNat
      exact hn ⟨i, funext fun j => by simp [ν, hi, hn' j]⟩
    exact subsingleton_distinctSpread X hW' hV (fun i => c ^ n i) (h₀ _ hj) N

include hW' hV hT hT' hc h₀ hp hβ in
/-- **At distinct points the functions are the sum of their parts**, for all families of degrees. -/
theorem exists_isColimit_pullArrow
    {s : ∀ i : ℕ, SymmetricSheaf (localSystems X (prod V T)) X (ULift.{u} (Fin i))}
    {x : ∀ i, (s i).marked.obj ⟶ (sheafPullback (prod.map (𝟙 _) (markedRan.subset X _))).obj
      ((sheafPullback (ranEvaluation X (prod V T))).obj b)}
    (hx : ∀ i, IsDegreeArrow c β (s i) (x i)) (K : Type u) [Finite K] [Nonempty K] :
    ∃ (L : ℕ → Type u) (v : ∀ i, L i → ULift.{u} (Fin i) → K),
      (∀ i f, ∃ l, ∃ σ : Equiv.Perm (ULift.{u} (Fin i)), v i l ∘ σ = f) ∧
        Nonempty (IsColimit (Cofan.mk ((sheafPullback (prod.map (𝟙 _) (distinctRange X K))).obj
          ((sheafPullback (ranEvaluation X (prod V T))).obj b)) fun l : Σ i, L i =>
            pullArrow (prod.map (𝟙 _) (distinctMarked X K (v l.1 l.2)))
              (prodMap_of_comp _ (distinctMarked_subset _)) (x l.1))) := by
  classical
  have := Fintype.ofFinite K
  let L (i : ℕ) : Type u :=
    {l : K → ℕ // ∃ f : ULift.{u} (Fin i) → K, ∀ j, Finset.card {x | f x = j} = l j}
  let v (i : ℕ) (l : L i) := l.2.choose
  have hv (i : ℕ) (l : L i) (j : K) : Finset.card {x | v i l x = j} = l.1 j := l.2.choose_spec j
  refine ⟨L, v, fun i f => ⟨⟨_, f, fun _ => rfl⟩, exists_perm_comp_eq (hv i _)⟩, ?_⟩
  have hi (i : ℕ) (l : L i) : ∑ j, l.1 j = i := by
    have h := Finset.card_eq_sum_card_fiberwise (f := v i l) (s := Finset.univ) (t := Finset.univ)
      (by simp)
    simpa [hv] using h.symm
  have hl : Function.Bijective fun l : Σ i, L i => l.2.1 := by
    refine ⟨fun ⟨i, l⟩ ⟨i', l'⟩ h => ?_, fun n => ?_⟩
    · obtain rfl : i = i' := by rw [← hi i l, ← hi i' l', show l.1 = l'.1 from h]
      exact congrArg _ (Subtype.ext h)
    · exact ⟨⟨_, n, exists_card_fibre_eq n⟩, rfl⟩
  obtain ⟨e, -, he⟩ := exists_distinctEvaluation X (prod V T) K
  choose z y h h' H₁ H₂ using fun l : Σ i, L i => (hx l.1).exists_isDegreePart (v l.1 l.2) (he _)
  have hy (l : Σ i, L i) := H₂ l
  simp only [hv] at hy
  obtain ⟨hz⟩ := exists_isColimit_distinct c hW' hV hT hT' hc h₀ hp hβ hl hy
  obtain ⟨_, _, _, _, _, _, _, _, -, h₂, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
  have := h₂ e (Σ i, L i)
  refine nonempty_isColimit_of_eq (h' ⟨0, _, isEmptyElim, fun _ => rfl⟩) h
    (Limits.isColimitCofanMkObjOfIsColimit (sheafPullback e) _ _ hz) fun l => (H₁ l).symm

end MainEquivalence
