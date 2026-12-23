import Canon.Lemmas.DerivedGeometry.Proofs.PointPerfect
import Canon.Lemmas.LanglandsSpectral.RK1.PointDeRham
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FullyFaithfulPullback
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FunctorTimes
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsInvariance
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear

/-!
# Crystals do not see an affine line over any affine scheme

Pullback of sheaves from the point to the de Rham prestack of the affine line is bijective on maps
out of the structure sheaf, a compact generator, so it is fully faithful.  Then so is pullback
along the projection to `W` from the product of the line with any prestack `W`, and in particular
pullback of crystals along `B ⟶ B[T]` for every algebra `B`, of finite type or not.

## Main results

* `SatakeTheory.full_and_faithful_sheafPullback_of_isCompactGenerator`: the criterion.
* `SatakeTheory.isFullyFaithful_underlyingPullback_polynomial`: one free variable.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry
open CategoryTheory.Triangulated DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- The points of the spectrum of `B[T]` are the pairs of a point of the spectrum of `B` and a
point of the affine line. -/
theorem isIso_lift_schemePoints (B : CommAlgCat.{u} k) :
    IsIso (FunctorToTypes.prod.lift
      ((Scheme.schemePoints (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Polynomial B))).op))
      ((Scheme.schemePoints (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (MvPolynomial.aeval (R := k)
          fun _ : Fin 1 => (Polynomial.X : Polynomial B))).op))) := by
  let E := algSpec.fullyFaithful (R := CommRingCat.of k)
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun R => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun a b h => ?_, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := E.map_surjective a
    obtain ⟨b, rfl⟩ := E.map_surjective b
    have h₁ := E.map_injective (((algSpec (CommRingCat.of k)).map_comp a _).trans
      ((congrArg Prod.fst h).trans ((algSpec (CommRingCat.of k)).map_comp b _).symm))
    have h₂ := E.map_injective (((algSpec (CommRingCat.of k)).map_comp a _).trans
      ((congrArg Prod.snd h).trans ((algSpec (CommRingCat.of k)).map_comp b _).symm))
    refine congrArg _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Polynomial.algHom_ext' ?_ ?_)))
    · exact congrArg CommAlgCat.Hom.hom (congrArg Quiver.Hom.unop h₁)
    · simpa using DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
        (congrArg Quiver.Hom.unop h₂)) (MvPolynomial.X 0)
  · obtain ⟨a, rfl⟩ := E.map_surjective a
    obtain ⟨b, rfl⟩ := E.map_surjective b
    let c : CommAlgCat.of k (Polynomial B) ⟶ R := CommAlgCat.ofHom
      (Polynomial.eval₂AlgHom a.unop.hom (b.unop.hom (MvPolynomial.X 0)) fun _ => Commute.all _ _)
    refine ⟨(algSpec (CommRingCat.of k)).map c.op, Prod.ext ?_ ?_⟩
    · refine ((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans (congrArg _ ?_)
      refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
      simp [c]
    · refine ((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans (congrArg _ ?_)
      refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun x => ?_))
      simp [c, Subsingleton.elim x 0]

variable [CharZero k]

/-- **Pullback of sheaves that is bijective on maps out of a compact generator is fully
faithful.** -/
theorem full_and_faithful_sheafPullback_of_isCompactGenerator {W Y : Prestack k}
    [LocallySmall.{u} (qcohHo.obj (op W))] {o : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (ho : IsCompactGenerator.{u} o) (p : Y ⟶ W)
    (h : (sheafPullback p).homBijective (SSet.hoObj o)) :
    (sheafPullback p).Full ∧ (sheafPullback p).Faithful := by
  obtain ⟨hsh, hpa, hz0, hadd, hpt, hcs, hO, htri, hcop, hpres, hψ⟩ :=
    exists_triangulated_qcohHo (k := k)
  let : HasShift (hoFunctor.obj (QCoh W : SSet.{u + 1})) ℤ := hsh W
  let : Preadditive (hoFunctor.obj (QCoh W : SSet.{u + 1})) := hpa W
  have : HasZeroObject (hoFunctor.obj (QCoh W : SSet.{u + 1})) := hz0 W
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh W : SSet.{u + 1})) n).Additive := hadd W
  let : Pretriangulated (hoFunctor.obj (QCoh W : SSet.{u + 1})) := hpt W
  obtain ⟨ψ, hdψ⟩ := hψ W
  have hS := isStableCategory_qcoh W
  have := hS.quasicategory
  have := htri p
  have := hO W
  have := hcop W
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (𝟭 (qcohHo.obj (op W)) ⋙ sheafPullback p) := hpres p
  let : Preadditive ((truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory := hpa W
  have : HasZeroObject ((truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory := hz0 W
  have hc : CompactThick.factorsFiniteSums.{u} (qcohHo.obj (op W)) (SSet.hoObj o) :=
    StableGeneration.factorsFiniteSums_of_isCardinalCompact (isCocomplete_qcoh W) ho.1
  have hall := (𝟭 (qcohHo.obj (op W))).imageHomBijective_of_compact_generators (sheafPullback p)
    (fun _ : PUnit.{u + 1} => (SSet.hoObj o : qcohHo.obj (op W)))
    (fun _ n J Y f => by
      obtain ⟨s, hs⟩ := ((CompactThick.factorsFiniteSums.{u} (qcohHo.obj (op W))).le_shift n _
        hc) Y f
      exact ⟨s, hs.symm.trans ((Preadditive.comp_sum _ f _).trans
        (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm))⟩)
    (fun X hX => isZero_of_isCompactGenerator hS hdψ ho fun n g => hX PUnit.unit n g) (fun _ => h)
  exact ⟨⟨fun {M N} => (hall M N).2⟩, ⟨fun {M N} => @(hall M N).1⟩⟩

/-- Pullback of sheaves from the point to the de Rham prestack of the affine line is fully
faithful. -/
theorem full_and_faithful_sheafPullback_toPoint_line :
    (sheafPullback (toPoint (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin 1) k))))))).Full ∧
      (sheafPullback (toPoint (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin 1) k))))))).Faithful := by
  let A (n : ℕ) :=
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))
  have (n : ℕ) : LocallyOfFiniteType (A n).hom := locallyOfFiniteType_algSpec_mvPolynomial n
  have (n : ℕ) : IsSeparated (A n).hom := isSeparated_algSpec_mvPolynomial n
  let ι : Fin 0 → Fin 1 := Fin.elim0
  let f : A 1 ⟶ A 0 := (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (MvPolynomial.rename (R := k) ι)).op
  have (R : CommAlgCat.{u} k) :
      Unique (((Scheme.schemePoints (CommRingCat.of k)).obj (A 0)).obj R) := by
    have : Unique (CommAlgCat.of k (MvPolynomial (Fin 0) k) ⟶ R) :=
      ⟨⟨CommAlgCat.ofHom (MvPolynomial.aeval Fin.elim0)⟩,
        fun φ => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => i.elim0)⟩
    exact ((algSpec.fullyFaithful (R := CommRingCat.of k)).homEquiv.symm.trans
      (opEquiv _ _)).unique
  let t := toPoint (schemeDeRham (A 0))
  have : IsIso ((Over.forget _).map t.hom) :=
    LanglandsSpectral.isIso_proj_functorDeRham_of_unique _
  have : IsIso t.hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map t) := inferInstanceAs (IsIso t.hom)
  have : IsIso t := isIso_of_reflects_iso _ (ObjectProperty.ι _)
  have := (isStableCategory_qcoh (point k)).quasicategory
  have : LocallySmall.{u} (qcohHo.obj (op (point k))) :=
    locallySmall_hoFunctor (C := (QCoh (point k) : SSet.{u + 1}))
      (isPerfectArtinStack_pointPrestack k).2.1.2.2.1
  refine full_and_faithful_sheafPullback_of_isCompactGenerator
    isCompactGenerator_structureSheaf_point _ ?_
  rw [show toPoint (schemeDeRham (A 1)) = schemeDeRhamPrestackMap f ≫ t from
    LanglandsSpectral.hom_ext_point _ _, sheafPullback_comp]
  refine Functor.homBijective_comp ?_ ?_
  · have := isEquivalence_sheafPullback_of_isIso t
    exact fun N => (Functor.FullyFaithful.ofFullyFaithful (sheafPullback t)).homEquiv.bijective
  · change (hoFunctor.map (underlyingPullback (schemeDeRhamPrestackMap f))).toFunctor.homBijective
      (SSet.hoObj ((underlyingPullback t).app _ (structureSheaf (point k))))
    rw [underlyingPullback_structureSheaf]
    exact bijective_underlyingPullback_projection (ι := ι) (fun i => i.elim0) (𝟙 _) (𝟙 _)
      (isEquivalence_toAnimated k) f (by rw [Category.id_comp, Category.comp_id])

/-- Pullback along an isomorphism followed by a map with fully faithful pullback. -/
theorem full_and_faithful_sheafPullback_comp {P Q R : Prestack k} (a : P ⟶ Q) [IsIso a]
    {g : Q ⟶ R} (h : (sheafPullback g).Full ∧ (sheafPullback g).Faithful) :
    (sheafPullback (a ≫ g)).Full ∧ (sheafPullback (a ≫ g)).Faithful := by
  obtain ⟨_, _⟩ := h
  have := isEquivalence_sheafPullback_of_isIso a
  rw [sheafPullback_comp]
  exact ⟨inferInstance, inferInstance⟩

/-- **Pullback of crystals to one more variable is fully faithful**, over any algebra. -/
theorem isFullyFaithful_underlyingPullback_polynomial (B : CommAlgCat.{u} k) :
    InfinityCat.IsFullyFaithful (underlyingPullback (schemeDeRhamPrestackMap
      ((algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Polynomial B))).op))) := by
  let X := (algSpec (CommRingCat.of k)).obj (op B)
  let L := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin 1) k)))
  let p := (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Polynomial B))).op
  let S := Scheme.schemePoints (CommRingCat.of k)
  have hα := isIso_lift_schemePoints B
  set α := FunctorToTypes.prod.lift (S.map p) _
  obtain ⟨c, _, hc, -⟩ := LanglandsSpectral.exists_iso_functorDeRham_prod (S.obj X) (S.obj L)
  have e : schemeDeRhamPrestackMap p = ((functorDeRham k).map α ≫ c) ≫ prod.fst _ _ := by
    rw [Category.assoc, hc, ← Functor.map_comp]
    rfl
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_toPoint_line (k := k)
  obtain ⟨_, _⟩ : (sheafPullback (schemeDeRhamPrestackMap p)).Full ∧
      (sheafPullback (schemeDeRhamPrestackMap p)).Faithful := by
    rw [e]
    exact full_and_faithful_sheafPullback_comp ((functorDeRham k).map α ≫ c)
      (LanglandsSpectral.full_and_faithful_sheafPullback_prodFst (schemeDeRham X) (schemeDeRham L))
  exact LanglandsSpectral.isFullyFaithful_underlyingPullback_of_full_faithful _

end SatakeTheory

end
