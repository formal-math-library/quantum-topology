import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ExtendedForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ReductionResidues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.SingledOut
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.InverseLattices
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalSources

/-!
# Bundles with a Higgs field that is not nilpotent as sources of modifications

A bundle with a covector whose residue at some point of the curve is not nilpotent is the source of
modifications of versal bundles that are singled out by the residue form.

## Main results

* `SatakeTheory.HeckeSlices.exists_isDominant_neg`: each orbit of cocharacters contains the opposite
  of a dominant one.
* `SatakeTheory.HeckeSlices.exists_singled_source`: these modifications.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open LanglandsTheory (loopTranslation)
open FurtherNotions.SchubertVariety (loopTranslation_eq_map)
open scoped LaurentSeries PowerSeries TensorProduct

namespace SatakeTheory.HeckeSlices

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)

omit [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] in
/-- The orbit of a cocharacter contains the opposite of a dominant one. -/
theorem exists_isDominant_neg (hH : IsReductive k H) (l : Λ →+ ℤ) :
    ∃ m, T.IsDominant m ∧ T.grassmannianPoint (-m) ∈ T.arcOrbit l := by
  obtain ⟨m, ⟨hm, h⟩, -⟩ := T.existsUnique_mem_arcOrbit hH (T.grassmannianPoint (-l))
  refine ⟨m, hm, ?_⟩
  obtain ⟨τ, hτ⟩ := T.exists_translationHom
  have h₁ := (LanglandsSatake.mem_arcOrbit_neg_iff T (m := -l) (g := T.loopPoint m)).2 (by
    rw [LanglandsSatake.arcOrbit_eq_of_mem T h]
    exact ⟨1, by simp⟩)
  rw [neg_neg, ← hτ, ← map_inv, ← ofAdd_neg, hτ] at h₁
  exact h₁

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

omit [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [IsAlgClosed k] [CharZero k]
  [ConnectedSpace (PrimeSpectrum H)] in
open scoped MonObj in
/-- Products of arcs as maps of the disc. -/
theorem arcMap_mul {R : CommAlgCat.{u} k} (a b : ArcGroup k H R) :
    arcMap (a * b) = arcMap a * arcMap b :=
  algHomEquivSpec_mul a.val b.val

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The residue form in a frame that is moved by two arcs. -/
theorem pointForm_lift_lift {R : CommAlgCat.{u} k} {x x' : specOver R ⟶ X} (h : x = x')
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V)
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} {σ τ : discOver k R ⟶ E.tot}
    (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι) (a b : ArcGroup k H R)
    (hτ : τ ≫ E.proj = (pointCover hx' hV hs).discι)
    (e : τ = lift (lift σ (arcMap a) ≫ E.act) (arcMap b) ≫ E.act)
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R E)) :
    pointForm hV hs hx' hτ η = (pointForm hV hs hx hσ η).comp
      (tangentAdjoint (ArcGroup.toLoopGroup k H R (a * b))).toAddMonoidHom := by
  subst h
  have h₁ : τ = lift σ (groupPoint (A := CommAlgCat.of k (R : Type u)⟦X⟧) (a * b)) ≫ E.act := by
    rw [e, ← GrpObj.RightAction.act_mul]
    exact congrArg (lift σ · ≫ E.act) (arcMap_mul a b).symm
  refine AddMonoidHom.ext fun v ↦ ?_
  exact pointForm_translate hV hs hx hσ η (a * b) hτ h₁ v

variable {K : CommAlgCat.{u} k} {x : specOver K ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver K)}

/-- **A bundle with a Higgs field that is not nilpotent is the source of a modification** of a
versal bundle by a loop that is singled out by the Higgs field. -/
theorem exists_singled_source (hH : IsReductive k H) (L : StackLine (bunStack X (hopfGroup k H)))
    (hK : IsField K) (hK' : letI := hK.toField; IsAlgClosed K) (σ : DiscFrame hV hs hx E)
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint K E))
    (h : letI := hK.toField; ¬ ∃ r : K ⊗[k] Module.Dual k (PointDerivation k H),
      IsNilpotentCoadjoint r ∧ ∀ d, coadjointValue r d =
        pointForm hV hs hx σ.hom_proj η (pole k H K d)) :
    ∃ l m, T.IsDominant l ∧ T.IsDominant m ∧ T.grassmannianPoint (-m) ∈ T.arcOrbit l ∧
      ∀ {ρ : MatrixRealisation k H} {N : ℕ} (a : ArcGroup k H k),
        HasLevel ρ N (ArcGroup.toLoopGroup k H k a * T.loopPoint (-m)) →
        ∃ c : FramedPoint hV hs (squareRootGerbeProj L), c.IsVersal (2 * N) ∧
          Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj c.point)) ∧
          ∃ (φ : BunPoint.algebra ((squareRootGerbeProj L).obj c.point) →ₐ[k] K)
            (off : MapOver (graphsComplementι (paramTuple (oneTuple c.position) φ))
              ((BunPoint.torsor ((squareRootGerbeProj L).obj c.point)).pullback
                (offToBase (oneTuple c.position) φ)) E) (τ : discOver k K ⟶ E.tot)
            (hτ : IsLoopFrame c.frame ⟨φ, E, off⟩ (pointsMap k H (LaurentSeries.mapCoeffAlgHom
              (Algebra.ofId k K)) (ArcGroup.toLoopGroup k H k a * T.loopPoint (-m))) τ),
            T.SinglesOut l (pointForm hV hs (le_preimage_paramTuple c.le_preimage φ)
              hτ.comp_proj η) (pointsMap k H (LaurentSeries.mapCoeffAlgHom
                (Algebra.ofId k K)) (ArcGroup.toLoopGroup k H k a * T.loopPoint (-m))) := by
  obtain @⟨F, i, _⟩ := K
  obtain ⟨i, rfl⟩ : ∃ i' : Field F, i'.toCommRing = i := ⟨hK.toField, rfl⟩
  have : IsAlgClosed F := @IsAlgClosed.of_ringEquiv F hK.toField F i (RingEquiv.refl F) hK'
  have hθ := isHiggsForm_pointForm hV hs hx σ.hom_proj η
  obtain ⟨r, hr⟩ := hH.exists_coadjointValue_eq_pole hθ
  obtain ⟨l, c₀, hl, hsing⟩ := T.exists_singlesOut hH hθ hr fun hn ↦ h ⟨r, hn, hr⟩
  obtain ⟨m, hm, hlm⟩ := exists_isDominant_neg T hH l
  obtain ⟨a₁, b₁, h₁⟩ := exists_loopTranslation_eq T F hlm
  refine ⟨l, m, hl, hm, hlm, fun {ρ N} a hg ↦ ?_⟩
  have hg₁ : LoopGroup.map k H (Algebra.ofId k F)
      (ArcGroup.toLoopGroup k H k a * T.loopPoint (-m)) =
        ArcGroup.toLoopGroup k H F (ArcGroup.map k H (Algebra.ofId k F) a * a₁) *
          loopTranslation T l F * ArcGroup.toLoopGroup k H F b₁ := by
    have h₂ : LoopGroup.map k H (Algebra.ofId k F) (ArcGroup.toLoopGroup k H k a) =
        ArcGroup.toLoopGroup k H F (ArcGroup.map k H (Algebra.ofId k F) a) :=
      loopGroupFunctor_map_toLoopGroup k H (CommAlgCat.ofHom (Algebra.ofId k F)) a
    rw [map_mul, ← loopTranslation_eq_map, h₁, h₂, map_mul]
    group
  obtain ⟨c, hc, hsm, φ, off, u, b, hpos, hb, hτ⟩ := exists_versal_source hH L
    (⟨lift σ.hom (arcMap (c₀ * b₁)) ≫ E.act, (act_lift_proj _ _ _).trans σ.hom_proj⟩ :
      DiscFrame hV hs hx E) (hg.map (Algebra.ofId k F))
  refine ⟨c, hc, hsm, φ, off, _, hτ, ?_⟩
  have h₂ := pointForm_lift_lift (R := .of k F) hpos.symm hx
    (le_preimage_paramTuple (A := .of k F) c.le_preimage φ) σ.hom_proj (c₀ * b₁) b hτ.comp_proj rfl
    η
  rw [h₂]
  exact hsing _ b₁ u b _ hg₁ hb

end SatakeTheory.HeckeSlices

end
