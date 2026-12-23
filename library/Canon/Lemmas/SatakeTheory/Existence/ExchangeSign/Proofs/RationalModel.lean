import Canon.Lemmas.LanglandsTheory.LoopFamilies.CellArc
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.Attainment

/-!
# A model of full dimension of a position at a rational point

For a dominant cocharacter `l` the orbit of `l` in the affine Grassmannian at a rational point
contains an affine space of dimension `⟨2ρ, l⟩`.  So there is a point over a domain of that
dimension with finitely many rational points over each point, which at its generic point has the
shape of `l`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `SatakeTheory.exists_positionModel_at`: the model.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  InfinityCat ClassicalLanglands LanglandsStatement DerivedGeometry
  LanglandsStatement.FactorisationOperation LanglandsTheory
open LanglandsSpectral (graphsFunctionsIdeal)
open LanglandsTheory.Grassmannian (familyTuple oneStep endAround)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **Every dominant position has a model of dimension `⟨2ρ, l⟩` at every rational point.** -/
theorem exists_positionModel_at (hH : HopfAlgebra.IsReductive k H) (hl : P.IsDominant l)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (A b : (grassmannianGerbeAt (H := H) x).obj) (φ : A ⟶ b) (d : ℕ), (d : ℤ) = l P.twoRho ∧
      IsDomain ((grassmannianGerbeAt x).p.obj A) ∧
      Algebra.FiniteType k ((grassmannianGerbeAt x).p.obj A) ∧
      HasFiniteRationalFibres _ A ∧ ringKrullDim ((grassmannianGerbeAt x).p.obj A) = d ∧
      Function.Injective ((grassmannianGerbeAt x).p.map φ).hom ∧
      IsField ((grassmannianGerbeAt x).p.obj b) ∧ HasPositionShape b.obj.obj P l := by
  obtain ⟨d, a, hd, ha⟩ := LoopFamilies.exists_cellArc P hH hl
  let O : CommAlgCat.{u} k := CommAlgCat.of k k
  have : IsDomain O := inferInstanceAs (IsDomain k)
  obtain ⟨g, hg, t, ht⟩ := exists_coordinate (D := endAround.{u}.disc (familyTuple x))
    (punctured_familyTuple x) (card_points_familyTuple x) (⊥ : Ideal O)
  let R := CommAlgCat.of k (MvPolynomial (Fin d) k)
  have : IsDomain R := inferInstanceAs (IsDomain (MvPolynomial (Fin d) k))
  have : Algebra.FiniteType k R := inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin d) k))
  let j₀ : O ⟶ R := CommAlgCat.ofHom (Algebra.ofId k (MvPolynomial (Fin d) k))
  let F := familyPush j₀ x endAround
  have hgu : IsUnit (j₀.hom g) := (isUnit_iff_ne_zero.2 fun h => hg h : IsUnit (g : k)).map j₀.hom
  have hϖ := ht _ F (punctured_familyTuple _) (card_points_familyTuple _) hgu
  obtain ⟨A, q, Fq, _, _, hdim, hq, hepi, hFq, hpts, φ, ψ, s, hs, b, hϖ₂, hφ, hφc, hψ, hb, hloop⟩ :=
    exists_point_of_loop hH (testHom j₀ ≫ x) hϖ
      (ArcGroup.toLoopGroup k H R a * loopTranslation P l R)
  rw [map_mul, map_toLoopGroup, map_loopTranslation] at hloop
  have hA := Grassmannian.hasBaseChanges_point hH A
  have hat : RootedGrassmannianPoint.IsAt x (⟨A, hA⟩ : (grassmannianGerbe k H X 0).obj) := by
    intro i
    refine (hpts i).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) ?_))
    exact (PuncturedDiscData.testHom_comp _ _).symm.trans
      (congrArg LanglandsStatement.testHom (CommAlgCat.hom_ext (Subsingleton.elim _ _)))
  let AA : (grassmannianGerbeAt (H := H) x).obj := ⟨⟨A, hA⟩, hat⟩
  have hshape : HasPositionShape A P l := by
    refine hasPositionShape_of_loop (𝟙 A) hϖ₂ φ hφ hφc ψ hψ hb
      (a' := ArcGroup.map k H q.hom a) (b' := 1) ?_
    rw [map_one, mul_one, hloop, map_mul, map_toLoopGroup, map_loopTranslation, arcGroup_map_map]
    rfl
  -- the generic point
  let K := FractionRing A.point.chain.algebra
  let j : A.point.chain.algebra ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A.point.chain.algebra K)
  obtain ⟨bb, φb, hbb⟩ := (grassmannianGerbeAt x).exists_lift AA (S := CommAlgCat.of k K) j
  have hK : (grassmannianGerbeAt x).p.obj bb = CommAlgCat.of k K :=
    @IsHomLift.codomain_eq _ _ _ _ (grassmannianGerbeAt x).p _ _ _ _ j φb hbb
  have hφb : Function.Injective ((grassmannianGerbeAt x).p.map φb).hom := by
    rw [@IsHomLift.fac' _ _ _ _ (grassmannianGerbeAt x).p _ _ _ _ j φb hbb]
    exact (CommAlgCat.algEquivOfIso (eqToIso hK.symm)).injective.comp
      (IsFractionRing.injective A.point.chain.algebra K)
  have hKfield : IsField ((grassmannianGerbeAt x).p.obj bb) :=
    (CommAlgCat.algEquivOfIso (eqToIso hK)).toMulEquiv.isField (Field.toIsField K)
  refine ⟨AA, bb, φb, d, hd, ‹_›, ‹_›, ?_, ?_, hφb, hKfield,
    hasPositionShape_of_hom φb.hom.hom hshape⟩
  · rintro B ⟨e⟩
    let res : {h : (grassmannianGerbeAt x).p.obj AA ⟶ (grassmannianGerbeAt x).p.obj B //
        ∃ m : AA ⟶ B, (grassmannianGerbeAt x).p.map m = h} → Unit := fun _ => ()
    refine Finite.of_injective res fun ⟨h, m, hm⟩ ⟨h', m', hm'⟩ _ => Subtype.ext ?_
    subst hm hm'
    have hOeq : j₀ ≫ q ≫ m.hom.hom.hom.chain.map = j₀ ≫ q ≫ m'.hom.hom.hom.chain.map :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    have hϖeq := congrArg (fun G => (PuncturedDiscData.functionsFunctor.map G).hom t)
      (show F ≫ Fq ≫ ChainPoint.pushDiscHom m.hom.hom.hom.chain (L := Set.univ) (L' := Set.univ)
          (Set.subset_univ _) = F ≫ Fq ≫ ChainPoint.pushDiscHom m'.hom.hom.hom.chain
            (L := Set.univ) (L' := Set.univ) (Set.subset_univ _) from
        PuncturedDiscData.Hom.ext (show j₀ ≫ Fq.map ≫ 𝟙 _ ≫ m.hom.hom.hom.chain.map =
          j₀ ≫ Fq.map ≫ 𝟙 _ ≫ m'.hom.hom.hom.chain.map by
            rw [hFq, Category.id_comp, Category.id_comp, hOeq]))
    simp only [Functor.map_comp] at hϖeq
    have hrange := mem_range_of_two_homs m.hom.hom m'.hom.hom hϖ₂ φ hφ hφc ψ hψ hϖeq hb
    have hz := parameters_eq_of_two_homs ha m.hom.hom m'.hom.hom e q.hom hloop hrange
    change m.hom.hom.hom.chain.map = m'.hom.hom.hom.chain.map
    exact hepi.left_cancellation _ _ (CommAlgCat.hom_ext hz)
  · refine hdim.trans ?_
    change ringKrullDim (MvPolynomial (Fin d) k) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, Nat.card_fin,
      zero_add]

end SatakeTheory

end
