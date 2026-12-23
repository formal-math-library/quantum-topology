import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SplitCrystals
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.InvertibleValues

/-!
# Values of Hecke colours with a map that splits where labels collide

Two half-twisted sheaves over a Hecke colour have one class at a chain if there is a map between
them that splits along the operations that identify labels, the first class is invertible at the
chain, and the second one is so generically where labels collide.

## Main results

* `MainEquivalence.exists_hom_areApart`: labels of chains over a domain collide or are apart.
* `MainEquivalence.pullbackClass_pointsTo_eq_of_hasSplitImage`: equal classes at a chain.
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral AlgebraicGeometry ClassicalLanglands SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.LocalHecke SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open HopfAlgebra (IsReductive)
open LanglandsStatement.FactorisationOperation (identity)

namespace MainEquivalence

/-- The values of a finite nonempty family, without repetition. -/
theorem exists_numbering {α : Type*} {n : ℕ} (y : Fin (n + 1) → α) :
    ∃ (r : ℕ) (q : Fin (n + 1) → Fin (r + 1)) (z : Fin (r + 1) → α), Function.Surjective q ∧
      (∀ i, y i = z (q i)) ∧ Function.Injective z := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Set.range y)).ne'
  let e := (Finite.equivFin (Set.range y)).trans (finCongr hr)
  exact ⟨r, fun i => e ⟨y i, i, rfl⟩, fun j => (e.symm j).1,
    e.surjective.comp Set.rangeFactorization_surjective, fun i => by simp,
    Subtype.val_injective.comp e.symm.injective⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {n : ℕ}

/-- **Chains over a domain** have a smooth extension over which labels collide or are apart. -/
theorem exists_hom_areApart {a : (localFibre hL (identity (heckeColour.{u} n))).obj}
    (ha : IsDomain ((localFibre hL (identity (heckeColour.{u} n))).p.obj a))
    (ha' : Algebra.FiniteType k ((localFibre hL (identity (heckeColour.{u} n))).p.obj a)) :
    ∃ (b : (localFibre hL (identity (heckeColour.{u} n))).obj) (m : a ⟶ b) (r : ℕ)
      (q : Fin (n + 1) → Fin (r + 1)) (p : ULift.{u} (Fin (r + 1)) →
        (testScheme ((localFibre hL (identity (heckeColour.{u} n))).p.obj b) ⟶ X)),
      Algebra.Smooth k ((localFibre hL (identity (heckeColour.{u} n))).p.obj b) ∧
      IsDomain ((localFibre hL (identity (heckeColour.{u} n))).p.obj b) ∧
      Function.Injective ((localFibre hL (identity (heckeColour.{u} n))).p.map m).hom ∧
      Function.Surjective q ∧ AreApart p ∧
      ∀ i : Fin (n + 1), LocalHecke.labelPoint hL i b = p ⟨q i⟩ := by
  obtain ⟨b, m, hm, hb, hb', hi⟩ := (labelledPoints hL _).exists_localisation ha
  obtain ⟨c, l, hc, hc', hi'⟩ := exists_hom_smooth hb (RingHom.finiteType_algebraMap.1
    (AlgHom.comp_algebraMap ((localFibre hL (identity (heckeColour.{u} n))).p.map m).hom ▸
      hb'.comp (RingHom.finiteType_algebraMap.2 ha')))
  obtain ⟨r, q, y, hq, hy, hy'⟩ := exists_numbering fun i : Fin (n + 1) =>
    LocalHecke.labelPoint hL (ρ := identity (heckeColour.{u} n)) i a
  have hp (i : Fin (n + 1)) : LocalHecke.labelPoint hL i c =
      testHom ((localFibre hL (identity (heckeColour.{u} n))).p.map (m ≫ l)) ≫ y (q i) :=
    (LocalHecke.labelPoint_map hL i (m ≫ l)).symm.trans (congrArg (testHom _ ≫ ·) (hy i))
  refine ⟨c, m ≫ l, r, q, fun j =>
    testHom ((localFibre hL (identity (heckeColour.{u} n))).p.map (m ≫ l)) ≫ y j.down,
    hc, hc', ?_, hq, fun i j hij => ?_, hp⟩
  · rw [CategoryTheory.Functor.map_comp]
    exact hi'.comp hi
  · obtain ⟨i', hi'⟩ := hq i.down
    obtain ⟨j', hj'⟩ := hq j.down
    have h := (hm i' j' fun h => hij (ULift.ext _ _ (hi' ▸ hj' ▸ hy' ((hy i').symm.trans
      (h.trans (hy j')))))).of_hom l
    have key {u v : testScheme ((localFibre hL (identity (heckeColour.{u} n))).p.obj c) ⟶ X}
        (hu : LocalHecke.labelPoint hL (ρ := identity (heckeColour.{u} n)) i' c = u)
        (hv : LocalHecke.labelPoint hL (ρ := identity (heckeColour.{u} n)) j' c = v) :
        LiesOffGraphs (fun _ : PUnit.{1} => u.left) (𝟙 _) v.left := hu ▸ hv ▸ h
    exact key ((hp i').trans (congrArg (testHom _ ≫ y ·) hi'))
      ((hp j').trans (congrArg (testHom _ ≫ y ·) hj'))

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)] {x y : TwistedHo k H X} {φ : x ⟶ y}

include hH in
/-- **Maps of Hecke colours that split where labels collide**: at a chain of finite type the two
crystals have one class if the first is invertible there, and the second is so generically. -/
theorem pullbackClass_pointsTo_eq_of_hasSplitImage
    (hx : (twistedIndex k H X).obj x = FactorisationOperad.single (heckeColour.{u} n))
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (heckeColour.{u} n))
    (hφ : (twistedIndex k H X).IsHomLift (𝟙 (FactorisationOperad.single (heckeColour.{u} n))) φ)
    (hs : ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q),
      HasSplitImage (twistedIndex k H X) (identifyLabels q hq ≫ separateLabels r) φ)
    {a : (localFibre hL (identity (heckeColour.{u} n))).obj}
    [Algebra.FiniteType k ((localFibre hL (identity (heckeColour.{u} n))).p.obj a)]
    (h₁ : IsUnit (pullbackClass (deRhamMap (pointsTo a)) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hx (alone (heckeColour.{u} n))))))
    (h₂ : ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (_ : Function.Surjective q)
      {b : (localFibre hL (identity (heckeColour.{u} n))).obj} (_ : a ⟶ b)
      [Algebra.Smooth k ((localFibre hL (identity (heckeColour.{u} n))).p.obj b)]
      [IsDomain ((localFibre hL (identity (heckeColour.{u} n))).p.obj b)]
      {p : ULift.{u} (Fin (r + 1)) →
        (testScheme ((localFibre hL (identity (heckeColour.{u} n))).p.obj b) ⟶ X)} (_ : AreApart p)
      (_ : ∀ i : Fin (n + 1), LocalHecke.labelPoint hL i b = p ⟨q i⟩),
        ∃ (c : (localFibre hL (identity (heckeColour.{u} n))).obj) (m : b ⟶ c),
          Function.Injective ((localFibre hL (identity (heckeColour.{u} n))).p.map m).hom ∧
            IsUnit (pullbackClass (deRhamMap (pointsTo c)) (pullbackClass
              (chainsIso hL (identity (heckeColour.{u} n))).hom
                (crystalClass hL hy (alone (heckeColour.{u} n)))))) :
    pullbackClass (deRhamMap (pointsTo a)) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hx (alone (heckeColour.{u} n)))) =
    pullbackClass (deRhamMap (pointsTo a)) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hy (alone (heckeColour.{u} n)))) := by
  obtain ⟨M, N, m, hM, hN, h⟩ := exists_hom_crystals hL hH hx hy hφ
  rw [← hM] at h₁ ⊢
  rw [← hN] at h₂ ⊢
  refine pullbackClass_pointsTo_eq_of_isSplitEpi m h₁ fun {b} g hb hb' => ?_
  obtain ⟨c, l, r, q, p, _, _, hl, hq, hp, hp'⟩ := exists_hom_areApart hL hb hb'
  obtain ⟨d, l', hl', hd⟩ := h₂ hq (g ≫ l) hp hp'
  refine ⟨d, l ≫ l', ?_, h hq (hs hq) hp (f := (localFibre hL _).p.map l') fun i =>
    (LocalHecke.labelPoint_map hL i l').symm.trans (congrArg (testHom _ ≫ ·) (hp' i)), hd⟩
  rw [CategoryTheory.Functor.map_comp]
  exact hl'.comp hl

end MainEquivalence

end
