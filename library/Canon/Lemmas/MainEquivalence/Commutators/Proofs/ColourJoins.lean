import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.MainEquivalence.Commutators.PairsInTurn
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.AdditiveJoins
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.HeckeColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.MergedActions
import Canon.Lemmas.SatakeTheory.Existence.Proofs.AutomorphicTuples
import Canon.Lemmas.SatakeTheory.Tori.Mates.CarriedWords

/-!
# Products of Hecke colours are joins

Two Hecke colours act in turn, at given labels.  If one of them is fixed, the product is a functor
of the other one.  Its values are joins of the two colours, in the order in which they act, and its
maps are the maps of these joins.  So a commutator, the difference of the maps of two joins, is the
difference of two such functors.

## Main results

* `SatakeTheory.MainEquivalence.MemberJoin.exists_isMap_of_carries`: families that are carried along
  an operation give functors of joins.
* `SatakeTheory.MainEquivalence.exists_isColourProduct`: two colours can act in turn.
* `SatakeTheory.MainEquivalence.IsColourProduct.exists_joins_first`,
  `SatakeTheory.MainEquivalence.IsColourProduct.exists_joins_second`: the products are joins.
* `SatakeTheory.MainEquivalence.IsCommutator.exists_eq_sub`: **commutators are differences of products
  of colours.**
-/

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory
  FactorisationOperad SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory

/-- **Families with given parts** exist. -/
theorem SplitsFibre.exists_carries {O : Type w} [Category.{0} O] {M : SSet.{w}} {q : M ⟶ nerve O}
    [InnerFibration q] {X : O} {I : Type} {Y : I → O} {f : ∀ i, X ⟶ Y i} (h : SplitsFibre q f)
    {K : SSet.{w}} (b : ∀ i, K ⟶ (fibre q (nerveEquiv.symm (Y i)) : SSet.{w})) :
    ∃ a : K ⟶ (fibre q (nerveEquiv.symm X) : SSet.{w}), ∀ i, Carries q (f i) a (b i) := by
  obtain ⟨F, hF, -, -, G, -, hG⟩ := h
  refine ⟨Pi.lift b ≫ G, fun i => (carries_comp (hF i) _).of_target ?_⟩
  have e := (hG.comp_left (Pi.lift b)).comp_right (Pi.π _ i)
  simpa using e

namespace MainEquivalence

namespace MemberJoin

section Functors

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {W Y Z : FactorisationOperad.{u + 1}} {s : W ⟶ Y} {r : Y ⟶ Z} {b : Fin Y.index.card}
  {M : ∀ b', b' ≠ b → 𝒳}

/-- Joins of isomorphic members are isomorphic. -/
theorem exists_isMap_iso (hP : HasTuples P) {J J' : P.Fiber (single (Y.colour b))}
    {O O' : P.Fiber Z} (E : MemberJoin P r b M J O) (E' : MemberJoin P r b M J' O') (g : J ≅ J') :
    ∃ f : O ≅ O', E.IsMap E' g.hom f.hom := by
  obtain ⟨f, hf, -⟩ := existsUnique_isMap hP E E' g.hom
  obtain ⟨f', hf', -⟩ := existsUnique_isMap hP E' E g.inv
  exact ⟨⟨f, f', (existsUnique_isMap hP E E (𝟙 J)).unique (g.hom_inv_id ▸ hf.comp hf') E.isMap_id,
    (existsUnique_isMap hP E' E' (𝟙 J')).unique (g.inv_hom_id ▸ hf'.comp hf) E'.isMap_id⟩, hf⟩

/-- Maps of joins are known from those of joins of isomorphic members. -/
theorem IsMap.exists_eq_comp (hP : HasTuples P) {J₁ J₁' J₂ J₂' : P.Fiber (single (Y.colour b))}
    {O₁ O₁' O₂ O₂' : P.Fiber Z} {E : MemberJoin P r b M J₁ O₁} {E' : MemberJoin P r b M J₁' O₁'}
    {g : J₁ ⟶ J₁'} {f : O₁ ⟶ O₁'} (h : E.IsMap E' g f) {F : MemberJoin P r b M J₂ O₂}
    {F' : MemberJoin P r b M J₂' O₂'} {g' : J₂ ⟶ J₂'} {f' : O₂ ⟶ O₂'} (h' : F.IsMap F' g' f')
    (i : J₂ ≅ J₁) (j : J₂' ≅ J₁') (e : g' ≫ j.hom = i.hom ≫ g) :
    ∃ (p : O₁ ≅ O₂) (q : O₂' ≅ O₁'), f = p.hom ≫ f' ≫ q.hom := by
  obtain ⟨p, hp⟩ := exists_isMap_iso hP F E i
  obtain ⟨q, hq⟩ := exists_isMap_iso hP F' E' j
  exact ⟨p.symm, q, (Iso.eq_inv_comp p).2
    ((existsUnique_isMap hP F E' _).unique (hp.comp h) (e ▸ h'.comp hq))⟩

/-- The join of a tuple that is given over other colours. -/
theorem exists_of_comp (hP : HasTuples P) {J : P.Fiber (single (Y.colour b))} {O : P.Fiber Z}
    {T : 𝒳} {m : T ⟶ J.1} (hm : P.IsStronglyCocartesian (s ≫ positionMap Y b) m)
    {m' : ∀ b' h, T ⟶ M b' h}
    (hm' : ∀ b' h, P.IsStronglyCocartesian (s ≫ positionMap Y b') (m' b' h)) {a : T ⟶ O.1}
    (ha : P.IsStronglyCocartesian (s ≫ r) a) :
    ∃ (E : MemberJoin P r b M J O) (σ : T ⟶ E.tuple), P.IsStronglyCocartesian s σ ∧
      σ ≫ E.member = m ∧ (∀ b' h, σ ≫ E.others b' h = m' b' h) ∧ σ ≫ E.arrow = a := by
  have := hm.toIsHomLift
  obtain ⟨T', σ, hσ⟩ := hP.hasImages s T (IsHomLift.domain_eq P (s ≫ positionMap Y b) m)
  obtain ⟨n, hn, rfl⟩ := exists_fac hσ hm.toIsHomLift rfl
  choose n' hn' e' using fun b' h => exists_fac hσ (hm' b' h).toIsHomLift rfl
  obtain ⟨c, hc, rfl⟩ := exists_fac hσ ha.toIsHomLift rfl
  exact ⟨⟨T', n, isStronglyCocartesian_of_fac hσ hn hm rfl, n', fun b' h =>
    isStronglyCocartesian_of_fac hσ (hn' b' h) (e' b' h ▸ hm' b' h) rfl, c,
      isStronglyCocartesian_of_fac hσ hc ha rfl⟩, σ, hσ, rfl, e', rfl⟩

/-- **Functors of joins.** -/
theorem exists_isMap (hP : HasTuples P) {𝒦 : Type*} [Category* 𝒦] {T : 𝒦 ⥤ 𝒳}
    (hT : ∀ {x y} (f : x ⟶ y), P.IsHomLift (𝟙 W) (T.map f))
    {J : 𝒦 ⥤ P.Fiber (single (Y.colour b))} {O : 𝒦 ⥤ P.Fiber Z}
    (m : T ⟶ J ⋙ Functor.Fiber.fiberInclusion)
    (hm : ∀ x, P.IsStronglyCocartesian (s ≫ positionMap Y b) (m.app x))
    (m' : ∀ b' h, T ⟶ (Functor.const 𝒦).obj (M b' h))
    (hm' : ∀ b' h x, P.IsStronglyCocartesian (s ≫ positionMap Y b') ((m' b' h).app x))
    (a : T ⟶ O ⋙ Functor.Fiber.fiberInclusion)
    (ha : ∀ x, P.IsStronglyCocartesian (s ≫ r) (a.app x)) :
    ∃ E : ∀ x, MemberJoin P r b M (J.obj x) (O.obj x), ∀ {x y} (f : x ⟶ y),
      (E x).IsMap (E y) (J.map f) (O.map f) := by
  choose E σ hσ h₁ h₂ h₃ using fun x => exists_of_comp hP (hm x) (fun b' h => hm' b' h x) (ha x)
  refine ⟨E, fun {x y} f =>
    isMap_of_comp hP (hσ y).toIsHomLift (hT f) ?_ (fun b' h => ?_) (hσ x) ?_⟩
  · rw [h₁, reassoc_of% h₁]
    exact (m.naturality f).symm
  · rw [h₂, h₂]
    exact (Category.comp_id _).symm.trans ((m' b' h).naturality f).symm
  · rw [h₃, reassoc_of% h₃]
    exact (a.naturality f).symm

end Functors

variable {A : SSet.{u + 1}} {p : A ⟶ nerve FactorisationOperad.{u + 1}}
  {W Y Z : FactorisationOperad.{u + 1}} {s : W ⟶ Y} {r : Y ⟶ Z} {b : Fin Y.index.card}

/-- **Carried families give functors of joins**, when the other members are fixed. -/
theorem exists_isMap_of_carries (hp : InnerFibration p) (hP : HasTuples (indexFunctor p))
    {K : SSet.{u + 1}} {d : K ⟶ (fibre p (nerveEquiv.symm W) : SSet.{u + 1})}
    {c : K ⟶ (fibre p (nerveEquiv.symm (single (Y.colour b))) : SSet.{u + 1})}
    {V : ∀ b', b' ≠ b →
      (fibre p (nerveEquiv.symm (single (Y.colour b'))) : SSet.{u + 1}) _⦋0⦌}
    {o : K ⟶ (fibre p (nerveEquiv.symm Z) : SSet.{u + 1})}
    (hc : Carries p (s ≫ positionMap Y b) d c)
    (hV : ∀ b' h, Carries p (s ≫ positionMap Y b') d (SSet.const (V b' h)))
    (ho : Carries p (s ≫ r) d o) {J : ((truncation 2).obj K).HomotopyCategory ⥤
      (indexFunctor p).Fiber (single (Y.colour b))} (hJ : mapHo c ⋙ fibreToFiber p _ = J)
    {M : ∀ b', b' ≠ b → ((truncation 2).obj A).HomotopyCategory}
    (hM : ∀ b' h, Truncated.HomotopyCategory.mk (V b' h).1 = M b' h) :
    ∃ E : ∀ x, MemberJoin (indexFunctor p) r b M (J.obj x) ((mapHo o ⋙ fibreToFiber p _).obj x),
      ∀ {x y} (f : x ⟶ y), (E x).IsMap (E y) (J.map f) ((mapHo o ⋙ fibreToFiber p _).map f) := by
  obtain rfl : (fun b' h => Truncated.HomotopyCategory.mk (V b' h).1) = M := funext₂ hM
  subst hJ
  obtain ⟨m, hm⟩ := hc.exists_natTrans_fibreToFiber hp
  obtain ⟨a, ha⟩ := ho.exists_natTrans_fibreToFiber hp
  have h' (b' h) : ∃ m' : (mapHo d ⋙ fibreToFiber p (nerveEquiv.symm W)) ⋙
      Functor.Fiber.fiberInclusion ⟶ (Functor.const _).obj
        (Truncated.HomotopyCategory.mk (V b' h).1),
      ∀ x, (indexFunctor p).IsStronglyCocartesian (s ≫ positionMap Y b') (m'.app x) := by
    have e := (hV b' h).exists_natTrans_fibreToFiber hp
    rw [show mapHo (SSet.const (V b' h) : K ⟶ _) = _ from mapHomotopyCategory_const _] at e
    exact e
  choose m' hm' using h'
  exact exists_isMap hP (fun f => ((mapHo d ⋙ fibreToFiber p _).map f).2) m hm m' hm' a ha

end MemberJoin

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n r t : ℕ}
  {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)}

/-- **Two colours can act in turn**, at labels that reach all labels. -/
theorem exists_isColourProduct {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hH : HopfAlgebra.IsReductive k H)
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) (h : AreJointlySurjective φ ψ)
    {K : SSet.{u + 1}} (c : K ⟶ heckeColours k H X n) (c' : K ⟶ heckeColours k H X r) :
    ∃ c'' : K ⟶ heckeColours k H X t, IsColourProduct φ ψ c c' c'' := by
  have := hA.1
  have hq : Function.Surjective (ModuleFibre.elimLabels φ ψ) := fun j => (h j).elim
    (fun ⟨i, e⟩ => ⟨_, (congrFun (ModuleFibre.elimLabels_comp_leftLabel φ ψ) i).trans e⟩)
    fun ⟨i, e⟩ => ⟨_, (congrFun (ModuleFibre.elimLabels_comp_rightLabel φ ψ) i).trans e⟩
  obtain ⟨d, hd⟩ := (splitsFibre_automorphicFamily hH hA
    (HeckeActionOperad.pairObject n r).points).exists_carries (fun (i : Fin 2) => match i with
      | 0 => c
      | 1 => c')
  obtain ⟨c'', h''⟩ := exists_carries hA _ d
  exact ⟨c'', _, hq, d, ModuleFibre.elimLabels_comp_leftLabel φ ψ,
    ModuleFibre.elimLabels_comp_rightLabel φ ψ, positionMap_pairObject_zero ▸ hd (0 : Fin 2),
      positionMap_pairObject_one ▸ hd (1 : Fin 2), h''⟩

namespace IsColourProduct

variable (hp : InnerFibration (automorphicFamily.proj k H X))
  (hP : HasTuples (indexFunctor (automorphicFamily.proj k H X)))

include hp hP

/-- **A fixed colour that acts first** is joined in this order. -/
theorem exists_joins_first (h : AreJointlySurjective ψ φ) {V : (heckeColours k H X n) _⦋0⦌}
    {D : heckeColours k H X r ⟶ heckeColours k H X t}
    (hD : IsColourProduct φ ψ (SSet.const V) (𝟙 _) D) :
    ∃ E : ∀ x, MemberJoin (indexFunctor (automorphicFamily.proj k H X))
        (joinPair h (Equiv.swap 0 1)) (0 : Fin 2) (fun _ _ => Truncated.HomotopyCategory.mk V.1)
          ((fibreToFiber _ _).obj x) ((mapHo D ⋙ fibreToFiber _ _).obj x),
      ∀ {x y} (f : x ⟶ y), (E x).IsMap (E y) ((fibreToFiber _ _).map f)
        ((mapHo D ⋙ fibreToFiber _ _).map f) := by
  obtain ⟨q, hq, d, hφ, hψ, h₁, h₂, h₃⟩ := hD
  refine MemberJoin.exists_isMap_of_carries (s := actingPairSwap n r) (d := d) (c := 𝟙 _)
    (V := fun (b : Fin 2) h => match b, h with
      | 0, h => absurd rfl h
      | 1, _ => V) hp hP ?_ (fun (b : Fin 2) h => match b, h with
      | 0, h => absurd rfl h
      | 1, _ => ?_) ?_ ?_ (fun (b : Fin 2) h => match b, h with
      | 0, h => absurd rfl h
      | 1, _ => rfl)
  · exact actingPairSwap_positionMap_zero.symm ▸ h₂
  · exact actingPairSwap_positionMap_one.symm ▸ h₁
  · exact (actingPairSwap_joinPair hq hφ hψ h).symm ▸ h₃
  · exact (congrArg (· ⋙ _) (FreeSections.mapHo_id _)).trans (Functor.id_comp _)

/-- **A fixed colour that acts second** is joined in this order. -/
theorem exists_joins_second (h : AreJointlySurjective φ ψ) {V : (heckeColours k H X r) _⦋0⦌}
    {D : heckeColours k H X n ⟶ heckeColours k H X t}
    (hD : IsColourProduct φ ψ (𝟙 _) (SSet.const V) D) :
    ∃ E : ∀ x, MemberJoin (indexFunctor (automorphicFamily.proj k H X))
        (joinPair h (Equiv.refl _)) (0 : Fin 2) (fun _ _ => Truncated.HomotopyCategory.mk V.1)
          ((fibreToFiber _ _).obj x) ((mapHo D ⋙ fibreToFiber _ _).obj x),
      ∀ {x y} (f : x ⟶ y), (E x).IsMap (E y) ((fibreToFiber _ _).map f)
        ((mapHo D ⋙ fibreToFiber _ _).map f) := by
  obtain ⟨q, hq, d, hφ, hψ, h₁, h₂, h₃⟩ := hD
  refine MemberJoin.exists_isMap_of_carries (s := actingPair n r) (d := d) (c := 𝟙 _)
    (V := fun (b : Fin 2) h => match b, h with
      | 0, h => absurd rfl h
      | 1, _ => V) hp hP ?_ (fun (b : Fin 2) h => match b, h with
      | 0, h => absurd rfl h
      | 1, _ => ?_) ?_ ?_ (fun (b : Fin 2) h => match b, h with
      | 0, h => absurd rfl h
      | 1, _ => rfl)
  · exact actingPair_positionMap_zero.symm ▸ h₁
  · exact actingPair_positionMap_one.symm ▸ h₂
  · exact (actingPair_joinPair hq hφ hψ h).symm ▸ h₃
  · exact (congrArg (· ⋙ _) (FreeSections.mapHo_id _)).trans (Functor.id_comp _)

end IsColourProduct

section Commutators

variable {s : ℕ} [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {Φ : 𝒴 ⥤ ((truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})).HomotopyCategory}
  {hΦ : KeepsOperations P (indexFunctor (automorphicFamily.proj k H X)) Φ}
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {h : AreJointlySurjective φ ψ}
  [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} t))]
  {κ : (colourImage R hΦ n).obj A ⟶ (colourImage R hΦ n).obj A'}
  {d : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
    (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A'}

/-- **Commutators are differences of products of colours.** -/
theorem IsCommutator.exists_eq_sub (hp : InnerFibration (automorphicFamily.proj k H X))
    (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X))) (hd : IsCommutator hΦ V h κ d)
    {v : (heckeColours k H X r) _⦋0⦌}
    (hv : Truncated.HomotopyCategory.mk v.1 = Φ.obj ((R.colour r).obj V))
    {D D' : heckeColours k H X n ⟶ heckeColours k H X t}
    (hD : IsColourProduct ψ φ (SSet.const v) (𝟙 _) D)
    (hD' : IsColourProduct φ ψ (𝟙 _) (SSet.const v) D')
    {x y : ((truncation 2).obj (heckeColours k H X n)).HomotopyCategory} {f : x ⟶ y}
    (i : (fibreToFiber _ _).obj x ≅ (colourImage R hΦ n).obj A)
    (j : (fibreToFiber _ _).obj y ≅ (colourImage R hΦ n).obj A')
    (e : (fibreToFiber _ _).map f ≫ j.hom = i.hom ≫ κ) :
    ∃ (p : (colourImage R hΦ t).obj _ ≅ (mapHo D ⋙ fibreToFiber _ _).obj x)
      (q : (mapHo D ⋙ fibreToFiber _ _).obj y ≅ (colourImage R hΦ t).obj _)
      (p' : (colourImage R hΦ t).obj _ ≅ (mapHo D' ⋙ fibreToFiber _ _).obj x)
      (q' : (mapHo D' ⋙ fibreToFiber _ _).obj y ≅ (colourImage R hΦ t).obj _),
      (colourImage R hΦ t).map d = p.hom ≫ (mapHo D ⋙ fibreToFiber _ _).map f ≫ q.hom -
        p'.hom ≫ (mapHo D' ⋙ fibreToFiber _ _).map f ≫ q'.hom := by
  obtain ⟨E, E', f₁, f₂, h₁, h₂, hd⟩ := hd
  have h₃ := hD.exists_joins_first hp hQ h
  have h₄ := hD'.exists_joins_second hp hQ h
  rw [hv] at h₃ h₄
  obtain ⟨F, hF⟩ := h₃
  obtain ⟨F', hF'⟩ := h₄
  obtain ⟨p, q, rfl⟩ := h₁.exists_eq_comp hQ (hF f) i j e
  obtain ⟨p', q', rfl⟩ := h₂.exists_eq_comp hQ (hF' f) i j e
  exact ⟨p, q, p', q', hd⟩

end Commutators

end MainEquivalence

end SatakeTheory
