import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CarriedImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ForgottenCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.KernelLifts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PartialCoefficient
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SmoothColours

/-!
# Coefficients of direct images of sheaves on pairs

Direct images of sheaves on pairs of points have coefficients along a family of second points.  If
the coefficients of the sheaves in the second variable are zero off a locally closed part of the
first points, these coefficients are integrals over a free atlas of the part.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_coefficient_iso_of_images`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack differentialOperators quasicategory_dgAlgebra
  isCoCartesianFamily_moduleFamilyProj)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open BunUnipotent (IsFreeExtension)
open MainEquivalence (IsFreeAtlas)
open LanglandsTheory.Kashiwara (CutOut avoiding)
open SatakeTheory.OneLabel (zeroColours)
open SatakeTheory.CoarseFunctor.Joint (directImage)

namespace SatakeTheory.MainEquivalence

/-- Functors that agree on a class of objects agree after functors to this class. -/
theorem nonempty_comp_iso_of_prop {J C D : Type*} [Category* J] [Category* C] [Category* D]
    {Z : ObjectProperty C} {F : J ⥤ C} (hF : ∀ j, Z (F.obj j)) {U V : C ⥤ D}
    (i : Z.ι ⋙ U ≅ Z.ι ⋙ V) : Nonempty (F ⋙ U ≅ F ⋙ V) :=
  ⟨Functor.isoWhiskerLeft (Z.lift F hF) i⟩

section Lift

variable {k : Type u} [Field k] [CharZero k] {Y B T₂ : ClassicalPrestack k} {L : StackLine Y}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- **Sheaves on pairs that do not see the root of the first point** come from the pairs without
this root, and so do their direct images. -/
theorem exists_lift_of_universalImages {J : Type*} [Category* J]
    {G : J ⥤ sheafColours (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).deRham}
    {Φ : J ⥤ sheafColours T₂.deRham}
    {η : G ⟶ Φ ⋙ colourPullback (deRhamMap (fiberProductSnd _ _))}
    (hη : ∀ j, (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo (η.app j))
    (hft : ∀ a : (fiberProduct τ τ₂).obj, IsReduced ((fiberProduct τ τ₂).p.obj a) →
      ∃ x : (fiberProduct τ τ₂).obj, Algebra.FiniteType k ((fiberProduct τ τ₂).p.obj x) ∧
        Nonempty (x ⟶ a))
    (hG : ∀ j, ∃ N, Nonempty (G.obj j ≅
      (colourPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂))).obj N)) :
    ∃ N : J ⥤ sheafColours (fiberProduct τ τ₂).deRham,
      Nonempty (N ⋙ colourPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂)) ≅ G) ∧
      ∀ {R}, (R ⊣ colourPullback (deRhamMap (fiberProductSnd τ τ₂))) → Nonempty (Φ ≅ N ⋙ R) := by
  have hP := bijective_map_mapFirst (L := L) hft
  let P := colourPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂))
  have : P.Full := ⟨fun f => (hP _ _).2 f⟩
  have : P.Faithful := ⟨fun {_ _} _ _ h => (hP _ _).1 h⟩
  have h (j) : P.essImage (G.obj j) := by
    obtain ⟨N, ⟨i⟩⟩ := hG j
    exact ⟨N, ⟨i.symm⟩⟩
  let i : Functor.essImage.liftFunctor G P h ⋙ P ≅ G := Functor.essImage.liftFunctorCompIso G P h
  have w := (LanglandsTheory.deRhamMap_comp_eq _ _).trans
    (congrArg deRhamMap (mapFirst_comp_fiberProductSnd (squareRootGerbeProj L) τ τ₂))
  exact ⟨_, ⟨i⟩, fun adj => nonempty_iso_comp_leftAdjoint hP (colourPullbackIso w) i hη adj⟩

end Lift

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

variable {Y B Q : ClassicalPrestack k} {L : StackLine Y}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- **Coefficients of direct images**: if the coefficients in the second variable of sheaves on
pairs are zero off a locally closed part with a free atlas, the coefficients of the direct images
are the integrals of the coefficients along the atlas. -/
theorem nonempty_coefficient_iso_of_images [(fiberProduct τ b).p.Faithful]
    (hs : IsUniversallyLeftAdjointable
      (deRhamMap (fiberProductSnd τ ((squareRootGerbeProj L).comp τ))))
    (hq : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ b)))
    (hsep : ∀ {W : ClassicalPrestack k}
      (u v : W.toBasedCategory ⥤ᵇ (fiberProduct τ b).toBasedCategory),
      CutOut W {w | ∃ f : u.obj w ⟶ v.obj w, (fiberProduct τ b).p.IsHomLift (𝟙 (W.p.obj w)) f}
        (avoiding W {w | ∃ f : u.obj w ⟶ v.obj w,
          (fiberProduct τ b).p.IsHomLift (𝟙 (W.p.obj w)) f}))
    (hft : ∀ a : (fiberProduct τ b).obj, IsReduced ((fiberProduct τ b).p.obj a) →
      ∃ x : (fiberProduct τ b).obj, Algebra.FiniteType k ((fiberProduct τ b).p.obj x) ∧
        Nonempty (x ⟶ a))
    (hft' : ∀ a : (fiberProduct τ ((squareRootGerbeProj L).comp τ)).obj,
      IsReduced ((fiberProduct τ ((squareRootGerbeProj L).comp τ)).p.obj a) →
        ∃ x : (fiberProduct τ ((squareRootGerbeProj L).comp τ)).obj,
          Algebra.FiniteType k ((fiberProduct τ ((squareRootGerbeProj L).comp τ)).p.obj x) ∧
            Nonempty (x ⟶ a))
    -- the sheaves on pairs and their direct images
    {J : Type*} [Category* J] {G : J ⥤ sheafColours (fiberProduct ((squareRootGerbeProj L).comp τ)
      ((squareRootGerbeProj L).comp τ)).deRham}
    {Φ : J ⥤ sheafColours (squareRootGerbe L).deRham}
    {η : G ⟶ Φ ⋙ colourPullback (deRhamMap (fiberProductSnd _ _))}
    (hη : ∀ j, (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo (η.app j))
    (hG : ∀ j, ∃ N, Nonempty (G.obj j ≅ (colourPullback (deRhamMap (mapFirst
      (squareRootGerbeProj L) τ ((squareRootGerbeProj L).comp τ)))).obj N))
    -- an atlas of the second type
    {z₀ : (fiberProduct ((squareRootGerbeProj L).comp τ) b).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj z₀.fst)] {n₀ : ℕ}
    {x₀ : Fin n₀ → (squareRootGerbe L).p.obj z₀.fst}
    (hx₀ : IsFreeExtension (fromBase (fiberProductSnd _ b) z₀) x₀)
    (ψ₀ : (squareRootGerbe L).p.obj z₀.fst)
    -- a part with an atlas of the first type
    {S₁ O₁ S₂ O₂ : Set (fiberProduct τ b).obj} (h₁ : CutOut _ S₁ O₁) (h₂ : CutOut _ S₂ O₂)
    {Ψ : Q.toBasedCategory ⥤ᵇ (fiberProduct τ b).toBasedCategory} (hΨ : CoversLocus Ψ (S₁ ∩ O₂))
    (hff : ∀ a b, IsReduced (Q.p.obj b) → Function.Bijective (Ψ.map : (a ⟶ b) → _))
    {z : (fiberProduct ((squareRootGerbeProj L).comp τ) b).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj z.fst)] {z' : Q.obj} (hz' : IsFreeAtlas Q.p z')
    (e : Ψ.obj z' ≅ (mapFirst (squareRootGerbeProj L) τ b).obj z) {n : ℕ}
    {x : Fin n → (squareRootGerbe L).p.obj z.fst}
    (hx : IsFreeExtension (fromBase (fiberProductSnd _ b) z) x)
    {d : BinaryCofan z' z'} (hd : IsColimit d) {r : ℕ} {y : Fin r → Q.p.obj d.pt}
    (hy : IsFreeExtension (Q.p.map d.inl) y)
    -- the sheaves have no coefficients off the part
    (hM : ∀ a : (fiberProduct τ b).obj, a ∈ O₁ ∪ S₂ → Algebra.Smooth k (Y.p.obj a.fst) →
      IsDomain (Y.p.obj a.fst) →
        ∃ (g : (fiberProduct ((squareRootGerbeProj L).comp τ) b).obj)
          (m : a ⟶ (mapFirst (squareRootGerbeProj L) τ b).obj g) (c : FamilyProduct g z₀)
          (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj g.fst))
          (_ : Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)),
            Nontrivial ((squareRootGerbe L).p.obj g.fst) ∧
              Function.Injective ((fiberProduct τ b).p.map m).hom ∧
                ∀ j, IsZero ((colourCoefficient c.pair c.fromLeft (c.fromRight ψ₀)).obj (G.obj j)))
    -- their coefficients on the part
    {c : FamilyProduct z z₀} [Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)]
    {V : J ⥤ DerivedCategory (ModuleCat.{u}
      (differentialOperators k ((squareRootGerbe L).p.obj z.fst)))} {l : ℤ}
    (hV : Nonempty (G ⋙ colourCoefficient c.pair c.fromLeft (c.fromRight ψ₀) ≅
      V ⋙ shiftFunctor _ l)) :
    Nonempty (Φ ⋙ colourCoefficient z₀.fst (fromBase (fiberProductSnd _ b) z₀) ψ₀ ≅
      V ⋙ directImage (fromBase (fiberProductSnd _ b) z).hom ⋙
        shiftFunctor _ (l + 2 * n - 2 * r)) := by
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hs
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hq
  obtain ⟨N, ⟨i⟩, hN⟩ := exists_lift_of_universalImages hη hft' hG
  obtain ⟨M, hM₁, hM₂⟩ := exists_partialCoefficient hs hq z₀ hx₀ ψ₀
  let adj := Adjunction.ofIsRightAdjoint (colourPullback (deRhamMap (fiberProductSnd τ b)))
  obtain ⟨i₁⟩ := hN (Adjunction.ofIsRightAdjoint _)
  obtain ⟨i₂⟩ := hM₁ (Adjunction.ofIsRightAdjoint _) adj
  have val {g : (fiberProduct ((squareRootGerbeProj L).comp τ) b).obj} (c : FamilyProduct g z₀)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj g.fst))
      (_ : Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)) :
      haveI : Algebra.Smooth k ((fiberProduct τ b).p.obj
          ((mapFirst (squareRootGerbeProj L) τ b).obj g)) :=
        ‹Algebra.Smooth k ((squareRootGerbe L).p.obj g.fst)›
      Nonempty ((N ⋙ M) ⋙ colourComplex ((mapFirst (squareRootGerbeProj L) τ b).obj g) ≅
        G ⋙ colourCoefficient c.pair c.fromLeft (c.fromRight ψ₀)) := by
    have : Algebra.Smooth k ((fiberProduct τ b).p.obj
        ((mapFirst (squareRootGerbeProj L) τ b).obj g)) :=
      ‹Algebra.Smooth k ((squareRootGerbe L).p.obj g.fst)›
    have : Algebra.Smooth k ((fiberProduct τ ((squareRootGerbeProj L).comp τ)).p.obj
        c.forgetRoot.pair) := ‹Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)›
    obtain ⟨j⟩ := hM₂ c.forgetRoot.point c.forgetRoot.left c.forgetRoot.right c.forgetRoot.isPushout
    obtain ⟨l⟩ := nonempty_colourCoefficient_forgetRoot_iso c ψ₀
    exact ⟨Functor.isoWhiskerLeft N (j ≪≫ l.symm) ≪≫ Functor.isoWhiskerRight i
      (colourCoefficient c.pair c.fromLeft (c.fromRight ψ₀))⟩
  have hz (j : J) : (zeroColours O₁ ⊓ zeroColours S₂) ((N ⋙ M).obj j) := by
    have key (a : (fiberProduct τ b).obj) (ha : a ∈ O₁ ∪ S₂)
        (hs : Algebra.Smooth k ((fiberProduct τ b).p.obj a))
        (hd : IsDomain ((fiberProduct τ b).p.obj a)) :
        ∃ (a' : (fiberProduct τ b).obj) (m : a ⟶ a')
          (_ : Algebra.Smooth k ((fiberProduct τ b).p.obj a')),
          Nontrivial ((fiberProduct τ b).p.obj a') ∧
            Function.Injective ((fiberProduct τ b).p.map m).hom ∧
              IsZero ((colourComplex a').obj ((N ⋙ M).obj j)) := by
      obtain ⟨g, m, c, hg, hc, hn, hi, h⟩ := hM a ha hs hd
      obtain ⟨t⟩ := val c hg hc
      exact ⟨_, m, hg, hn, hi, (h j).of_iso (t.app j)⟩
    refine ⟨?_, ?_⟩
    · have := zeroColours_of_smoothPoints hft cutOut_univ h₁ (M := (N ⋙ M).obj j)
        fun a ha => key a (.inl ha.2)
      rwa [Set.univ_inter] at this
    · have := zeroColours_of_smoothPoints hft h₂ cutOut_subsingleton (M := (N ⋙ M).obj j)
        fun a ha => key a (.inr ha.1)
      rwa [Set.inter_univ] at this
  have : Algebra.Smooth k ((fiberProduct τ b).p.obj
      ((mapFirst (squareRootGerbeProj L) τ b).obj z)) :=
    ‹Algebra.Smooth k ((squareRootGerbe L).p.obj z.fst)›
  have : Algebra.Smooth k ((fiberProduct τ b).p.obj (Ψ.obj z')) :=
    .of_equiv (CommAlgCat.algEquivOfIso ((fiberProduct τ b).p.mapIso e.symm))
  have hx' : IsFreeExtension (fromBase (fiberProductSnd τ b) (Ψ.obj z'))
      fun t => (fiberProduct τ b).p.map e.inv (x t) :=
    hx.of_iso (.refl _) ((fiberProduct τ b).p.mapIso e.symm)
      ((Category.id_comp _).trans (fromBase_comp_map (fiberProductSnd τ b) e.inv).symm)
  obtain ⟨i₃⟩ := nonempty_image_iso_of_isFreeAtlas h₁ h₂ hΨ hff hsep hq adj hz' hx' hd hy
  obtain ⟨i₄⟩ := nonempty_comp_iso_of_prop hz i₃
  obtain ⟨i₅⟩ := nonempty_colourCoefficient_iso (fiberProductSnd τ b) e
  obtain ⟨i₆⟩ := val c ‹_› ‹_›
  obtain ⟨i₇⟩ := hV
  obtain ⟨i₈⟩ := nonempty_colourCoefficient_mapFirst_iso
    (V := V) (i₆ ≪≫ i₇) (m := 2 * (n : ℤ) - 2 * r) (add_sub_assoc _ _ _).symm
  exact ⟨Functor.isoWhiskerRight i₁ _ ≪≫ Functor.associator N _ _ ≪≫ Functor.isoWhiskerLeft N i₂ ≪≫
    i₄ ≪≫ Functor.isoWhiskerLeft (N ⋙ M) (Functor.isoWhiskerRight i₅ (shiftFunctor _ _)) ≪≫ i₈⟩

end SatakeTheory.MainEquivalence

end
