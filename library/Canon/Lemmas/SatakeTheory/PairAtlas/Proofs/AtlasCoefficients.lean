import Canon.Lemmas.LanglandsStatement.Whittaker.SliceDimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.LineTwists
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.CoefficientExistence
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.VacuumPair

/-!
# Coefficients of pairs on atlases

The coefficient of a half-twisted crystal for a pair is computed on an atlas of the bundles with the
torus bundle of the pair: it vanishes in a degree if the inverse exponential of the character has no
maps to the crystal there, up to the dimension.

## Main results

* `SatakeTheory.Transforms.nonempty_atPoint_iso_functionTwist`: inverse images from the line.
* `LanglandsStatement.CharacterPair.exists_forall_not_hasCoefficient_iff`: coefficients.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial ClassicalLanglands HopfAlgebra
  DerivedGeometry SSet BunUnipotent LanglandsStatement SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.Transforms SatakeTheory.MainEquivalence
open CategoryTheory.Triangulated (NoMaps)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh underlyingPullback)
open InfinityCat.Operators (nonempty_objColour_iso_unit underlyingToColoursIso)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {W E : ClassicalPrestack k}

/-- Restrictions to a point are inverse images under a map of its affine scheme if the values at the
point and at the universal point come from one point. -/
theorem nonempty_atPoint_iso_pull (f : W.toBasedCategory ⥤ᵇ E.toBasedCategory) (w : W.obj)
    (G : (affinePoints (W.p.obj w)).toBasedCategory ⥤ᵇ E.toBasedCategory) {b : E.obj}
    (m : b ⟶ f.obj w) (n : b ⟶ G.obj (universalPoint _))
    (h : ClassicalPrestack.imageMap f m = ClassicalPrestack.imageMap G n) :
    Nonempty (atPoint f w ≅ Crystals.pull G) := by
  obtain ⟨p, hp⟩ := exists_hom_pointPrestack w (universalPoint (W.p.obj w))
  refine Crystals.nonempty_pull_iso (F := (pointPrestack w).comp f) (m ≫ f.map p) n ?_
  exact (ClassicalPrestack.imageMap_comp (pointPrestack w) f m p).trans ((congrArg
    (ClassicalPrestack.imageMap f m ≫ ·) (hp.trans (universalHom_universalPoint _))).trans
      ((Category.comp_id _).trans h))

/-- The restriction to a point of an inverse image from the line. -/
theorem nonempty_atPoint_iso_functionTwist (ψ : W.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)
    (w : W.obj) (K : Crystals (affineLine k)) :
    Nonempty ((atPoint ψ w).obj K ≅ functionTwist K (lineValue ψ w)) := by
  let b : (affineLine k).obj := affineLine.point k (W.p.obj w) (lineValue ψ w)
  let m : b ⟶ ψ.obj w := ⟨eqToHom (ψ.w_obj w).symm, by
    have h : eqToHom (ψ.w_obj w) ≫ eqToHom (ψ.w_obj w).symm = 𝟙 _ := by simp
    exact congr(($h).hom (affineLine.coord k (ψ.obj w)))⟩
  obtain ⟨n, hn⟩ := exists_hom_pointPrestack b (universalPoint ((affineLine k).p.obj b))
  obtain ⟨i⟩ := nonempty_atPoint_iso_pull ψ w ((pointPrestack b).comp (BasedFunctor.id _)) m n
    ((eqToHom_trans (ψ.w_obj w).symm (ψ.w_obj w)).trans
      (hn.trans (universalHom_universalPoint _)).symm)
  exact ⟨i.app K⟩

end SatakeTheory.Transforms

namespace LanglandsStatement.CharacterPair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) (hH : IsReductive k H)
  {U₀ U₁ : X.left.Opens} {t : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
  (ht : IsCechTrace U₀ U₁ t) {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsExponentialCrystal e) (w : CharacterPair P X)
  {ψ : (bunUnipotentStack P.toBorelTorus X w.torsor).toBasedCategory ⥤ᵇ
    (affineLine k).toBasedCategory}
  (hψ : IsCharacterOn P w.map ψ U₀ U₁ t)

include hH ht he hψ in
/-- **The coefficients of a pair on an atlas**: a crystal has no coefficient of a degree if and only
if the inverse of the exponential of the character has no maps to the crystal on the atlas, in this
degree shifted by the dimension of the bundles with the torus bundle of the pair. -/
theorem exists_forall_not_hasCoefficient_iff :
    ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V)
      (i : StackLine.Iso
        ((StackLine.constant (bunUnipotentStack P.toBorelTorus X w.torsor) V).tensor
          (StackLine.constant (bunUnipotentStack P.toBorelTorus X w.torsor) V))
        (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X w.torsor))),
      ∀ {y : BunUnipotentPoint P.toBorelTorus X w.torsor} {n N : ℕ},
        Nonempty (y.borel.algebra ≅ .of k (MvPolynomial (Fin n) k)) →
        (∀ b : BunUnipotentPoint P.toBorelTorus X w.torsor,
          ∃ (c : BunUnipotentPoint P.toBorelTorus X w.torsor) (m₁ : b ⟶ c) (m₀ : y ⟶ c)
            (x : Fin N → c.borel.algebra), IsFreeExtension m₁.borel.map x ∧
              ∀ {z : BunUnipotentPoint P.toBorelTorus X w.torsor} (f₁ : b ⟶ z) (f₀ : y ⟶ z),
                ∃! t : c ⟶ z, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) →
        ∀ {R : Crystals (schemePoints (testScheme y.borel.algebra))},
          Nonempty (R ⊗ functionTwist ((Crystals.ofStable _).obj (hoObj e)) (lineValue ψ y) ≅
            𝟙_ _) →
          ∀ (M : HoHalfTwisted L) (j : ℤ), ¬ w.HasCoefficient t e M j ↔
            ∀ f : R ⟶ ((atPoint (BasedFunctor.id _)
              ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i).obj y)).obj
                ((Crystals.ofStable _).obj ((onGerbe L).obj M)))⟦j + (n - N : ℤ)⟧, f = 0 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let Z := bunUnipotentStack P.toBorelTorus X w.torsor
  obtain ⟨c, χ, d, V, hV, i, hχ, hd, hc⟩ := w.exists_isCoefficient L hH ht he
  obtain rfl := eq_of_lineValue_eq (Y := Z) (hχ.lineValue_eq hH ht hψ)
  have hc₀ : w.IsCoefficient t e c := ⟨_, d, V, hV, i, hχ, hd, hc⟩
  refine ⟨V, hV, i, fun {y n N} ⟨σ⟩ hpairs {R} ⟨ρ⟩ M j => ?_⟩
  have hσ : Function.Bijective (MvPolynomial.aeval (R := k) (σ.inv.hom ∘ MvPolynomial.X)) := by
    rw [← MvPolynomial.aeval_unique]
    exact ConcreteCategory.bijective_of_isIso σ.inv
  obtain rfl : d = n - N :=
    (BunUnipotentPoint.eq_sub_of_isSmoothOfDimension (a₀ := y) hσ hpairs hd).trans
      (by rw [Fintype.card_fin])
  let f := rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i
  obtain ⟨x, hx, h⟩ :=
    exists_forall_eq_zero_iff hH (deRhamMap f) he (deRhamMap χ) hc (a₀ := y) σ hpairs
  have key : ¬ w.HasCoefficient t e M j ↔ NoMaps (unitObject (Prestack.point k))
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c).obj M)
        j := by
    simp only [HasCoefficient, not_forall, not_not]
    exact ⟨fun ⟨c', hc', h'⟩ => (hc'.noMaps_iff hH ht he hc₀ M j).1 h', fun h' => ⟨c, hc₀, h'⟩⟩
  refine key.trans ((h M j).trans ?_)
  rw [← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
  let p := pointPrestack (X := Z) y
  let S := Crystals.ofStable (affinePoints y.borel.algebra)
  let ν {A B : ClassicalPrestack k} (g : A.toBasedCategory ⥤ᵇ B.toBasedCategory) :
      Crystals.ofStable B ⋙ Crystals.pull g ≅ StableHomotopy.map (isStableCategory_qcoh _)
        (isStableCategory_qcoh _) (underlyingPullback (deRhamMap g)) ⋙ Crystals.ofStable A :=
    underlyingToColoursIso (LanglandsSpectral.isSymmetricMonoidalFunctor_pullback (deRhamMap g))
  -- the inverse of the exponential of the character on the atlas
  obtain ⟨a⟩ := hx.nonempty_objColour_iso hq
  obtain ⟨b⟩ := nonempty_objColour_iso_unit
    ((Prestack.isUnitVertex_structureSheaf Z.deRham).isUnitObject
      (Prestack.isSymmetricMonoidal_qcohProj hq Z.deRham))
  obtain ⟨τ⟩ :=
    nonempty_atPoint_iso_functionTwist (W := Z) χ y ((Crystals.ofStable _).obj (hoObj e))
  let κ : functionTwist ((Crystals.ofStable _).obj (hoObj e)) (lineValue χ y) ⊗
      S.obj ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (Frame.pointRestriction Z y)).obj (hoObj x)) ≅ 𝟙_ _ :=
    ((τ.symm ≪≫ eqToIso (Functor.congr_obj (Crystals.pull_comp p χ) _) ≪≫
      (Crystals.pull p).mapIso ((ν χ).app (hoObj e))) ⊗ᵢ ((ν p).app (hoObj x)).symm) ≪≫
        Functor.Monoidal.μIso (Crystals.pull p) _ _ ≪≫ (Crystals.pull p).mapIso (a ≪≫ b) ≪≫
          (Functor.Monoidal.εIso (Crystals.pull p)).symm
  -- the crystal on the atlas
  obtain ⟨m, hm⟩ := exists_hom_pointPrestack (X := squareRootGerbe L) (f.obj y)
    (universalPoint y.borel.algebra)
  obtain ⟨μ⟩ := nonempty_atPoint_iso_pull (W := Z) f y
    ((pointPrestack (X := squareRootGerbe L) (f.obj y)).comp (BasedFunctor.id _)) (𝟙 _) m
      (((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).trans
        (hm.trans (universalHom_universalPoint _)).symm)
  exact ((Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans
    (((λ_ _).symm ≪≫ whiskerRightIso ρ.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso R κ ≪≫ ρ_ R).homCongr
      ((S.commShiftIso (j + (n - N : ℤ))).app _ ≪≫ (shiftFunctor _ (j + (n - N : ℤ))).mapIso
        ((ν p).symm.app _ ≪≫ (Crystals.pull p).mapIso ((ν f).symm.app ((onGerbe L).obj M)) ≪≫
          eqToIso (Functor.congr_obj (Crystals.pull_comp p f).symm _) ≪≫
            μ.app _)))).subsingleton_congr

end LanglandsStatement.CharacterPair

end
