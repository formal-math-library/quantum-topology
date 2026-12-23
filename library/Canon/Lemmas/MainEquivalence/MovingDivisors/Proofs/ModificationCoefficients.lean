import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FiniteTypeRoots
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ImageCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProperModifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedLocus
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedMaps
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedPushes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SeparatedModifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniqueMaps

/-!
# Coefficients of direct images from the pairs with a push

Let `s` be a section with finitely many zeros of a line over the product of a curve with a smooth
base, and let sheaves on pairs of bundles, identified off the zeros of `s`, have direct images along
the second bundle.  The Whittaker coefficients of the direct images are computed on the
modifications of one bundle.  When the coefficients of the sheaves vanish off the pairs of
reductions to a Borel subgroup whose push along `s` is the given one, the coefficients of the direct
images are those of the sheaves on an atlas of these pairs, up to a shift.

## Main results

* `MainEquivalence.SectionOfLine.HasDegree.nonempty_coefficient_iso`: coefficients of direct images
  from a locally closed part of the modifications.
* `MainEquivalence.nonempty_coefficient_iso_of_pushes`: coefficients of direct images from the pairs
  with a push.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral LanglandsStatement HopfAlgebra
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.BunPicard (inducedFunctor)
open BunUnipotent (IsFreeExtension)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory (CoversLocus)
open SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (directImage)

namespace MainEquivalence

/-- Closed and open loci meet in trivial points. -/
theorem subsingleton_obj_of_mem {k : Type u} [CommRing k] {W : ClassicalPrestack k}
    {S O : Set W.obj} (h : CutOut W S O) {a : W.obj} (ha : IsReduced (W.p.obj a))
    (haS : a ∈ S) (haO : a ∈ O) : Subsingleton (W.p.obj a) := by
  obtain ⟨t, ht⟩ := h a ha
  have h₁ := (ht a (𝟙 a) ha).2.1 haO
  refine subsingleton_of_zero_eq_one (Eq.symm ?_)
  have h₂ : Ideal.span ((W.p.map (𝟙 a)).hom '' (t : Set (W.p.obj a))) ≤ ⊥ :=
    Ideal.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact (ht a (𝟙 a) ha).1.1 haS x hx)
  rw [h₁] at h₂
  exact Ideal.mem_bot.1 (h₂ Submodule.mem_top)

section Root

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) {j : P ⟶ hopfGroup k H} [IsMonHom j]
  {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- Free coordinates of a bundle of a type are free coordinates of the canonical root. -/
theorem TypePush.SectionMap.exists_isFreeExtension_rootMap {E : BundlesOfType X π V} {n : ℕ}
    {x : Fin n → E.right.algebra} (hx : IsFreeExtension (r.base ≫ E.hom.map) x) :
    ∃ y, IsFreeExtension (n := n) (r.rootMap i E) y :=
  ⟨_, hx.of_iso (.refl _) ((bunStack X (hopfGroup k H)).p.mapIso (i.symm.app E.right))
    ((Category.id_comp _).trans (Category.assoc _ _ _).symm)⟩

end Root

section Modifications

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ} {m : ℕ}
  (hs : s.HasDegree m) {L : StackLine (bunStack X (hopfGroup k H))}
  {E : BunPoint X (hopfGroup k H)} {g : E.algebra ⟶ S}

include hH hs

/-- **Coefficients of direct images** of sheaves that come from pairs of bundles, from a locally
closed part of the modifications of one bundle. -/
theorem SectionOfLine.HasDegree.nonempty_coefficient_iso {J : Type*} [Category* J]
    {G : J ⥤ sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    {Φ : J ⥤ sheafColours (squareRootGerbe (lineOver L S)).deRham}
    {η : G ⟶ Φ ⋙ colourPullback (deRhamMap (fiberProductSnd _ _))}
    (hη : ∀ j, (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo (η.app j))
    (hG : ∀ j, ∃ N, Nonempty (G.obj j ≅ (colourPullback (deRhamMap
      (mapFirst (squareRootGerbeProj (lineOver L S)) (restrictBundles s.partToBase _ s.partToCurve)
        (restrictRoots L s.partToBase s.partToCurve)))).obj N))
    {z₀ : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle E g))).obj}
    [Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj z₀.fst)] {n₀ : ℕ}
    {x₀ : Fin n₀ → (squareRootGerbe (lineOver L S)).p.obj z₀.fst}
    {f₀ : S ⟶ (squareRootGerbe (lineOver L S)).p.obj z₀.fst}
    (hf₀ : fromBase (fiberProductSnd _ _) z₀ = f₀) (hx₀ : IsFreeExtension f₀ x₀)
    (ψ₀ : (squareRootGerbe (lineOver L S)).p.obj z₀.fst)
    {S₁ O₁ S₂ O₂ : Set (s.modifications E g).obj} (h₁ : CutOut _ S₁ O₁) (h₂ : CutOut _ S₂ O₂)
    {Q : ClassicalPrestack k} {Ψ : Q.toBasedCategory ⥤ᵇ (s.modifications E g).toBasedCategory}
    (hΨ : CoversLocus Ψ (S₁ ∩ O₂)) (hff : ∀ a b, Function.Bijective (Ψ.map : (a ⟶ b) → _))
    {z : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle E g))).obj}
    [Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj z.fst)] {z' : Q.obj}
    (hz' : IsFreeAtlas Q.p z') (e : Ψ.obj z' ≅ (mapFirst (squareRootGerbeProj (lineOver L S))
      (restrictBundles s.partToBase _ s.partToCurve) _).obj z) {n : ℕ}
    {x : Fin n → (squareRootGerbe (lineOver L S)).p.obj z.fst}
    {f : S ⟶ (squareRootGerbe (lineOver L S)).p.obj z.fst}
    (hf : fromBase (fiberProductSnd _ _) z = f) (hx : IsFreeExtension f x)
    {d : BinaryCofan z' z'} (hd : IsColimit d) {r : ℕ} {y : Fin r → Q.p.obj d.pt}
    (hy : IsFreeExtension (Q.p.map d.inl) y) {q : ℤ} (hq : 2 * (n : ℤ) - 2 * r = q)
    (hM : ∀ a : (s.modifications E g).obj, Algebra.Smooth k a.fst.fst.algebra →
      IsDomain a.fst.fst.algebra → (∀ w, (a ⟶ Ψ.obj w) → IsReduced (Q.p.obj w) →
        ¬ Nontrivial (Q.p.obj w)) →
        ∃ (e : (fiberProduct (restrictRoots L s.partToBase s.partToCurve) (pointsTo
            (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle E g))).obj)
          (m : a ⟶ (mapFirst (squareRootGerbeProj (lineOver L S))
            (restrictBundles s.partToBase _ s.partToCurve) _).obj e) (c : FamilyProduct e z₀)
          (_ : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj e.fst))
          (_ : Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)),
            Nontrivial ((squareRootGerbe (lineOver L S)).p.obj e.fst) ∧
              Function.Injective ((s.modifications E g).p.map m).hom ∧
                ∀ j, IsZero ((colourCoefficient c.pair c.fromLeft (c.fromRight ψ₀)).obj (G.obj j)))
    (c : FamilyProduct z z₀) [Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)] :
    Nonempty (Φ ⋙ colourCoefficient z₀.fst f₀ ψ₀ ≅
      (G ⋙ colourCoefficient (S := (squareRootGerbe (lineOver L S)).p.obj z.fst)
        c.pair c.fromLeft (c.fromRight ψ₀)) ⋙ directImage f.hom ⋙ shiftFunctor _ q) := by
  rw [← zero_add (2 * (n : ℤ))] at hq
  subst hf₀ hf hq
  have : (s.modifications E g).p.Faithful := hs.faithful_modifications E g
  have : IsReduced S := Algebra.Smooth.isReduced_of_field k
  have : Algebra.Smooth k ((partialBundles s.partToBase (hopfGroup k H)).p.obj
    (s.partBundle E g)) := ‹Algebra.Smooth k S›
  exact nonempty_coefficient_iso_of_images (L := lineOver L S)
    (τ := restrictBundles s.partToBase (hopfGroup k H) s.partToCurve)
    (b := pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle E g))
    (isUniversallyLeftAdjointable_fiberProductSnd (hs.isUniversallyLeftAdjointable_pairs hH) _)
    (hs.isUniversallyLeftAdjointable_modifications hH _ g)
    (hs.cutOut_modifications _ g)
    (fun a _ => s.exists_finiteType_modifications hH _ g a)
    (fun a _ => s.exists_finiteType_rootedPairs hH (lineOver L S) a) hη hG hx₀ ψ₀ h₁ h₂ hΨ
    (fun a b _ => hff a b) hz' e hx hd hy
    (fun a ha hs' hd' => hM a hs' hd' fun w φ hw hn => by
      have hr : IsReduced ((s.modifications E g).p.obj (Ψ.obj w)) := by rwa [Ψ.w_obj]
      have ha' : IsReduced ((s.modifications E g).p.obj a) :=
        have : IsDomain a.fst.fst.algebra := hd'
        inferInstanceAs (IsReduced a.fst.fst.algebra)
      have : Subsingleton ((s.modifications E g).p.obj (Ψ.obj w)) := by
        rcases ha with ha | ha
        · exact subsingleton_obj_of_mem h₁ hr (hΨ.mem w hw).1 (h₁.mem_open_of_hom φ ha' hr ha)
        · exact subsingleton_obj_of_mem h₂ hr (h₂.mem_of_hom φ ha' hr ha) (hΨ.mem w hw).2
      rw [Ψ.w_obj] at this
      exact not_subsingleton _ this)
    (c := c) (l := 0)
    ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ).symm⟩

end Modifications

section Main

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **Coefficients of direct images from the pairs with a push**: let the coefficients of sheaves on
pairs vanish where the first bundle of the pair does not come from one with the given push.  Then
the coefficients of the direct images are the direct images of those on an atlas of the bundles with
this push, up to a shift. -/
theorem nonempty_coefficient_iso_of_pushes {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {m : ℕ} (hs : s.HasDegree m) {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    {c₀ c : Contraction P.borelGroup} {c₀' c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap ρ)) {ν : Λ →+ ℤ} (hcν : c.cocharacter = groupMap
      ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
    {V₀ V V₁ : BunPoint X P.torusGroup} {t₀ : TypePush c₀' V₀ V₁} {t : TypePush c' V V₁}
    (r₀ : t₀.SectionMap s) (r : t.SectionMap s) [IsIso r.base]
    {E₁ : BundlesOfType X (groupMap ρ) V₁} {g : E₁.right.algebra ⟶ S}
    (hg₀ : ∀ {E : BundlesOfType X (groupMap ρ) V₀} (p : t₀.Push c₀ E E₁),
      g ≫ r₀.base ≫ E.hom.map = p.base)
    (hg : ∀ {E : BundlesOfType X (groupMap ρ) V} (p : t.Push c E E₁),
      g ≫ r.base ≫ E.hom.map = p.base)
    (hg' : E₁.hom.map ≫ g ≫ r.base = t.base)
    {L : StackLine (bunStack X (hopfGroup k H))}
    {R : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {z₀ : (t₀.pushPrestack c₀ E₁).obj} {z : (t.pushPrestack c E₁).obj}
    (hz : IsFreeAtlas (t.pushPrestack c E₁).p z)
    [Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r₀.root i z₀.1))]
    [Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r.root i z.1))]
    {J : Type*} [Category* J]
    {G : J ⥤ sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    {Φ : J ⥤ sheafColours (squareRootGerbe (lineOver L S)).deRham}
    (η : G ⟶ Φ ⋙ colourPullback (deRhamMap (fiberProductSnd _ _)))
    (hη : ∀ j, (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo (η.app j))
    (hG : ∀ j, ∃ N, Nonempty (G.obj j ≅ (colourPullback (deRhamMap
      (mapFirst (squareRootGerbeProj (lineOver L S)) (restrictBundles s.partToBase _ s.partToCurve)
        (restrictRoots L s.partToBase s.partToCurve)))).obj N))
    {n₀ : ℕ} {x₀ : Fin n₀ → z₀.1.right.algebra}
    (hx₀ : IsFreeExtension (r₀.base ≫ z₀.1.hom.map) x₀) {n : ℕ} {x : Fin n → z.1.right.algebra}
    (hx : IsFreeExtension (r.base ≫ z.1.hom.map) x) {d : BinaryCofan z z} (hd : IsColimit d) {a : ℕ}
    {y : Fin a → (t.pushPrestack c E₁).p.obj d.pt}
    (hy : IsFreeExtension ((t.pushPrestack c E₁).p.map d.inl) y)
    (ψ₀ : (squareRootGerbe (lineOver L S)).p.obj (r₀.root i z₀.1))
    (hM₂ : ∀ a : (s.modifications ((inducedFunctor X P.borelInclusion).obj E₁.right) g).obj,
      Algebra.Smooth k a.fst.fst.algebra → IsDomain a.fst.fst.algebra →
      (∀ w, (a ⟶ (r.pushedPairs P.borelInclusion hg).obj w) → IsReduced w.1.right.algebra →
        ¬ Nontrivial w.1.right.algebra) →
        ∃ (e : (fiberProduct (restrictRoots L s.partToBase s.partToCurve) (pointsTo
            (Z := partialBundles s.partToBase (hopfGroup k H))
              (s.partBundle ((inducedFunctor X P.borelInclusion).obj E₁.right) g))).obj)
          (m : a ⟶ (mapFirst (squareRootGerbeProj (lineOver L S))
            (restrictBundles s.partToBase _ s.partToCurve) _).obj e)
          (c : FamilyProduct e (r₀.rootedPair hg₀ i z₀))
          (_ : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj e.fst))
          (_ : Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)),
            Nontrivial ((squareRootGerbe (lineOver L S)).p.obj e.fst) ∧
              Function.Injective (((s.modifications
                ((inducedFunctor X P.borelInclusion).obj E₁.right) g).p.map m).hom) ∧
                ∀ j, IsZero ((colourCoefficient c.pair c.fromLeft (c.fromRight ψ₀)).obj (G.obj j)))
    (p : FamilyProduct (r.rootedPair hg i z) (r₀.rootedPair hg₀ i z₀))
    [Algebra.Smooth k ((fiberProduct _ _).p.obj p.pair)] :
    Nonempty (Φ ⋙ colourCoefficient (r₀.root i z₀.1) (r₀.rootMap i z₀.1) ψ₀ ≅
      (G ⋙ colourCoefficient (S := (squareRootGerbe (lineOver L S)).p.obj (r.root i z.1)) p.pair
        p.fromLeft (p.fromRight ψ₀)) ⋙ directImage (r.rootMap i z.1).hom ⋙
          shiftFunctor _ (2 * (n : ℤ) - 2 * a)) := by
  have h := r.exists_coversLocus_pushedPairs hc' hc hg hg' hH hs hcν
  refine h.elim fun S₁ h => h.elim fun O₁ h => h.elim fun S₂ h => h.elim fun O₂ h => ?_
  refine (r.nonempty_rootedPair_iso hg i z).elim fun e => ?_
  refine (r₀.exists_isFreeExtension_rootMap i hx₀).elim fun x₀' hx₀' => ?_
  refine (r.exists_isFreeExtension_rootMap i hx).elim fun x' hx' => ?_
  have : IsClosedImmersion P.borelInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r₀.rootedPair hg₀ i z₀).fst) :=
    ‹Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r₀.root i z₀.1))›
  have : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r.rootedPair hg i z).fst) :=
    ‹Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r.root i z.1))›
  exact hs.nonempty_coefficient_iso hH hη hG (r₀.fromBase_rootedPair hg₀ i z₀) hx₀' ψ₀ h.1 h.2.1
    h.2.2 (r.bijective_map_pushedPairs hc' hc hg hs) hz e (r.fromBase_rootedPair hg i z) hx' hd hy
    rfl hM₂ p

end Main

end MainEquivalence

end
