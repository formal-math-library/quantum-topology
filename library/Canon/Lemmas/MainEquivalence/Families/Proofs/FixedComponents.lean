import Canon.Lemmas.MainEquivalence.Families.Proofs.ColouredComponents
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.FixedColours
import Canon.Lemmas.MainEquivalence.Families.Proofs.FixedTuples
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentifiedPairs
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.IdentifiedColours

/-!
# Permutations that fix a point of a cover act trivially on sheaves of colours

A Hecke colour with permuted labels is read as a sheaf with an action on the pairs of bundles over a
cover with labelled points.  A permutation that fixes a pair exchanges only labels of equal points.
If the colour comes from a symmetric sheaf on which such permutations act trivially, then so does
this permutation on the fibre of the sheaf at the pair.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_component_move_colour`: components.
* `SatakeTheory.MainEquivalence.exists_map_move_colour`: sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  SSet ClassicalLanglands LanglandsStatement LanglandsSpectral InfinityCat DerivedGeometry
  LanglandsTheory LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
  LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (fiberProduct deRhamMap)
open InfinityCat.SegalFibration (mapHo)

namespace SatakeTheory.MainEquivalence

/-- The orbits of a permutation. -/
theorem exists_orbits {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ (r : ℕ) (l : Fin (n + 1) → Fin (r + 1)), Function.Surjective l ∧
      ∀ i j, l i = l j ↔ σ.SameCycle i j := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (Equiv.Perm.SameCycle.setoid σ))
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    exact (e ⟦0⟧).elim0)
  exact ⟨r, fun i => e ⟦i⟧, e.surjective.comp Quotient.mk_surjective,
    fun i j => e.injective.eq_iff.trans Quotient.eq⟩

/-- Powers of an element that fixes a point of a 2-fibre product fix it. -/
theorem comp_moveFirst_of_mem_zpowers {k : Type u} [Field k] {T V D : ClassicalPrestack k}
    {S : CommAlgCat.{u} k} {φ : T.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    {π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} {G : Type*} [Group G] [Finite G]
    {b : G → (T.toBasedCategory ⥤ᵇ T.toBasedCategory)} (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ))
    {hφ : ∀ σ, (b σ).comp φ = φ} {x : D.toBasedCategory ⥤ᵇ (fiberProduct φ π).toBasedCategory}
    {σ τ : G} (hx : x.comp (moveFirst π (hφ σ)) = x) (hτ : τ ∈ Subgroup.zpowers σ) :
    x.comp (moveFirst π (hφ τ)) = x := by
  have hpow (m : ℕ) : x.comp (moveFirst π (hφ (σ ^ (m + 1)))) = x := by
    induction m with
    | zero =>
      have e : σ ^ (0 + 1) = σ := pow_one σ
      rwa [e]
    | succ m ih =>
      refine (congrArg x.comp (moveFirst_comp (hφ _) (hφ σ) (hφ _) ((hb _ _).trans
        (congrArg b (pow_succ σ (m + 1)).symm))).symm).trans ((x.comp_assoc _ _).symm.trans ?_)
      exact (congrArg (fun y => BasedFunctor.comp y (moveFirst π (hφ σ))) ih).trans hx
  obtain ⟨j, (hj : σ ^ j = τ)⟩ := mem_powers_iff_mem_zpowers.2 hτ
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  have e : σ ^ (j + m + 1) = τ := (pow_add σ j (m + 1)).trans
    ((congrArg (σ ^ j * σ ^ ·) hm).symm.trans (by rw [pow_orderOf_eq_one, mul_one, hj]))
  exact e ▸ hpow (j + m)

variable {n : ℕ} {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S₀ R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S₀)} {v : U ⟶ X} [Mono (lift v p)]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S₀).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U'}
  {hd : d ≫ lift (q ≫ v) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  {D : ClassicalPrestack k}
  {x : D.toBasedCategory ⥤ᵇ (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory}

variable (E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz))
  (hlift : ∀ (a : HeckeChain χ hχ) {d} (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)
  (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
    S) (hα' : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {Q : ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin (n + 1))) => spreadDiagonal X BG σ)
    fun σ τ => (spreadDiagonal_comp X BG τ σ).symm}
  (hQ : ∀ {r : ℕ} (q : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (r + 1)))
    (σ : Equiv.Perm (ULift.{u} (Fin (n + 1)))), (∀ i, q (σ i) = q i) →
      ∃ h, (colourPullback (Tori.distinctSpreadInclusion X BG (ULift.{u} (Fin (r + 1))) ≫
        spreadDiagonal X BG q)).map (Q.move σ).hom = eqToHom h)
  {A : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ)) fun σ =>
    permuteBeside.{u + 1} σ⁻¹}
  {i : (mapHo (globalAutomorphicFamily.keepColours χ hχ)).obj A.obj ≅
    (mapHo S).obj (((representationReading X BG hm).colour n).obj Q.obj)}
  (hi : (indexFunctor (automorphicFamily.proj k H X)).IsHomLift (𝟙 (heckeObject.{u + 1} n).points)
    i.hom)
  (hi' : ∀ σ, (mapHo (globalAutomorphicFamily.keepColours χ hχ)).map (A.move σ).hom ≫ i.hom =
    i.hom ≫ (mapHo S).map (colourMove (representationReading X BG hm) Q
      (Equiv.ulift.symm.permCongr σ⁻¹)))
  (hs : ∀ σ τ, deRhamMap (moveFirst (pairsToBase (p := p) (v := v) L) (hφ σ)) ≫
    deRhamMap (moveFirst (pairsToBase L) (hφ τ)) =
      deRhamMap (moveFirst (pairsToBase L) (hφ (σ * τ))))

include hH hlift hS hα' hQ hi hi' in
/-- **Permutations that fix a point act trivially** on the component of the colour. -/
theorem exists_map_component_move_colour {σ : Equiv.Perm (Fin (n + 1))}
    (hx : x.comp (moveFirst (pairsToBase L) (hφ σ)) = x) :
    ∃ r, (mapHo (pullValues (deRhamMap x))).map (((coverAction hp E).component
      (j := (globalAutomorphicFamily χ hχ).ι) (x := LabelParts.colour n) rfl hα hs A).move σ).hom =
        eqToHom r := by
  obtain ⟨r, l, hl, h⟩ := exists_orbits σ
  have hl₁ : ∀ τ ∈ Subgroup.zpowers σ, ∀ i, l (τ i) = l i := by
    rintro _ ⟨m, rfl⟩ i
    exact ((h _ _).2 ⟨m, rfl⟩).symm
  have hl₂ : ∀ i j, l i = l j → ∃ τ ∈ Subgroup.zpowers σ, τ i = j := fun i j hij =>
    have ⟨m, hm⟩ := (h i j).1 hij
    ⟨σ ^ m, ⟨m, rfl⟩, hm⟩
  have hx' : ∀ τ ∈ Subgroup.zpowers σ, x.comp (moveFirst (pairsToBase L) (hφ τ)) = x :=
    fun τ => comp_moveFirst_of_mem_zpowers hb hx
  obtain ⟨c⟩ := nonempty_identifiedChains hl hl₁ χ hχ hq d hd hb hφ hz x hl₂ hx'
  obtain ⟨y, θ, hθ, hm⟩ := exists_identified_colour hS hα' hQ hl hi
  obtain ⟨_, ⟨_, hk⟩, -⟩ := existsUnique_colourPoints χ hχ (chainPoints_operation
    (isPullback_globalChains χ hχ)
      (E.acted.functor_comp hp (coverChains χ hχ hq d hd hb hφ hz).chain_comp))
  let Z := A.map (keepsLifts_automorphicColours hα hα')
  have h₁ := c.exists_map_move_eq hH E hlift hp hα' hx' hk (Z := Z) hθ
    ⟨σ, Subgroup.mem_zpowers σ⟩ (hm _ (hl₁ σ⁻¹ (inv_mem (Subgroup.mem_zpowers σ))) _ (hi' σ))
  have he : Set.range ((partPositions (Ends.arrow (colourAction.{u + 1} n id)) toFinPtd).toFun
      (LabelParts.colour n)) =
        Set.range (algebraEmbedding.toFun ((Ends.arrow (colourAction.{u + 1} n id)).obj ⟨0⟩)) :=
    congrArg Set.range (funext fun i : Fin 1 =>
      congrArg (Fin.castAdd 1) (Subsingleton.elim (0 : Fin 1) i))
  exact exists_map_component_move_eq (h := labelsAction.{u + 1} n) (chainPoints_operation _ _)
    (chainPoints_algebra _ _) (fun σ => Deck.translate_actedPoints (isPullback_globalChains χ hχ) hp
      E (s := moveFirst (pairsToBase L) (hφ σ)) rfl) map_labelsAction
    (Deck.Marks.parts (Ends.arrow (colourAction.{u + 1} n id)))
    (partPositions (Ends.arrow (colourAction n id)) toFinPtd) hk hα hα' (e := LabelParts.colour n)
    he hs A _ h₁

include hH hlift hS hα' hQ hi hi' in
/-- **Permutations that fix a point act trivially** on the fibre of the sheaf of the colour. -/
theorem exists_map_move_colour {K : ActedSheaf hs} {f : (ActedSheaf.values K).obj ⟶
      ((coverAction hp E).component (j := (globalAutomorphicFamily χ hχ).ι)
        (x := LabelParts.colour n) rfl hα hs A).obj} [IsIso f]
    (hf : (ActedSheaf.values K).IsEquivariant _ f) {σ : Equiv.Perm (Fin (n + 1))}
    (hx : x.comp (moveFirst (pairsToBase L) (hφ σ)) = x) :
    ∃ r, (colourPullback (deRhamMap x)).map (K.move σ).hom = eqToHom r :=
  ActedSheaf.exists_map_move_eq hf ((LanglandsTheory.deRhamMap_comp_eq _ _).trans
    (congrArg deRhamMap hx))
      (exists_map_component_move_colour hH E hlift hp hα hS hα' hQ hi hi' hs hx)

end SatakeTheory.MainEquivalence

end
