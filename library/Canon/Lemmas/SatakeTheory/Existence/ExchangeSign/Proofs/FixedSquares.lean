import Canon.Lemmas.LanglandsTheory.PuncturedDiscSeries
import Canon.Lemmas.SatakeTheory.Braiding.SimpleExchange
import Canon.Lemmas.SatakeTheory.Existence.Duals.FullFunctor
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Commutative
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.Proofs.ChainTests
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.AdditiveValues
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.ExchangedParts
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.PowerClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.SingleClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.TopClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.VanishingClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata

/-!
# The exchange of a simple comodule with itself

A monoidal functor to the half-twisted sheaves over one label compares both orders of convolution.
On the tensor square of a simple comodule this comparison is the exchange of the factors up to a
sign.  The sign is positive: the comparison fixes the powers of a class of the least degree, and no
element of a large tensor power is changed by the sign of every permutation.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 5.3.6.

## Main results

* `SatakeTheory.OneLabelFunctor.IsExchangedBy.exists_apply_tmul_self`: the comparison fixes the square
  of a vector.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits Simplicial Opposite ClassicalLanglands
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement
  LanglandsStatement.FactorisationOperad LanglandsTheory LanglandsSpectral FDComod
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)
open scoped TensorProduct

namespace SatakeTheory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ}

variable {F : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  [PreservesFiniteCoproducts F.toFiber] (hH : HopfAlgebra.IsReductive k H)
  (hF𝒬 : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
  (hbound : ∀ V hV, HasPositionBound T (F.toFunctor.obj V).as.as hV) {V : FDComod.{u, u} k A}
  (hperverse : ∀ hM, IsShiftedPerverse (n := 0) (F.toFunctor.obj V).as.as hM)
  (hsimple : ∀ hM x, IsSimplePerverse _ (fibreRestriction (F.toFunctor.obj V).as.as hM x))
  {c : V ⊗ V ⟶ V ⊗ V} (hc : F.IsExchangedBy c)

include hH hF𝒬 hbound hperverse hsimple hc

/-- **The comparison of both orders of convolution** is not the exchange with the negative sign. -/
theorem OneLabelFunctor.IsExchangedBy.not_forall_apply_tmul_eq_neg :
    ¬ ∀ v w : V, Hom.toLinearMap (M := V ⊗ V) (N := V ⊗ V) c (v ⊗ₜ[k] w) = -(w ⊗ₜ[k] v) := by
  intro hc'
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  have : Quasicategory (correspondenceFamily (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  let Q := indexFunctor (correspondenceFamily.proj (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k))
  have hM (V) : (F.toFunctor.obj V).as.as.1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)) :=
    nerveEquiv.injective (F.obj_toFunctor V)
  have hpair (U W) : IsHalfTwisted (F.pair U W).as.as :=
    F.pair_mem (isTupleClass_halfTwisted hH) hF𝒬 U W
  -- a cocharacter with classes of the least degree
  obtain ⟨x₀⟩ := nonempty_rationalPoint X
  obtain ⟨y₀, n₀, hy₀⟩ := exists_value_of_isSimplePerverse (hsimple (hM V) x₀)
  obtain ⟨P, m, G, hG, hα, hP, hm⟩ := exists_chainTests (leftFibrations_chains (X := X) hH).1
  obtain ⟨l, hl, htop⟩ := exists_topClass (T := T) m hG hα hP hm hH (hM V) (hperverse _)
    (fun x => (hsimple _ x).1.2) hy₀
  -- its translation chains over the parts of operators at a general point of the curve
  obtain ⟨L, _, _, _, p, hp⟩ := exists_transcendental_value X
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨D, hD⟩ := exists_derivation_eq_one hp
  obtain ⟨s, hs, S, hS⟩ := SpacedSteps.exists_signGenerators hH T l hD
  obtain ⟨g, hg, ⟨K⟩⟩ := S.exists_parts (hD := hD) hs hS
  obtain ⟨v, hv, -, hstep⟩ := StepsPart.exists_coordinate p T l
  obtain ⟨v', hv', hpair', -⟩ := SpacedSteps.exists_coordinate p T l (𝟙 (CommAlgCat.of k L))
  replace hp := ne_of_transcendental p.top_le hp
  have e : testHom (𝟙 (CommAlgCat.of k L)) ≫ p.point = p.point :=
    (congrArg (· ≫ p.point) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)
  obtain ⟨x, hx, hx'⟩ := htop L _ (fun x₀ h => hp x₀ (e.symm.trans h)) v hv
    ((StepsPart.rooted hH hg).obj (StepsPart.step (0 : Fin 1))) (StepsPart.obj_eq K.isMapOver _)
    hstep
  -- a large power of the class
  have hT := (hasTuples_localHeckeSheaves (X := X) hH).hasStepTuples
  obtain ⟨Z, a, -, ha⟩ := hT.exists_tuple
    (fun _ : Fin (Module.finrank k V + 1) => F.toFunctor.obj V) fun _ => F.obj_toFunctor V
  have ha' (i) := (ha i).toIsHomLift
  obtain ⟨ξ, hξ, hn, hξx⟩ := exists_singleValues K.isMapOver hH hα ha hx fun q => (hx' q).1
  obtain ⟨φ, hφ⟩ := Powers.exists_isPower (F := F) ha' hT le_rfl
  obtain ⟨f, hf⟩ := hφ.exists_isHomLift ha'
  have : Q.IsHomLift f φ := hf
  obtain ⟨y, hy⟩ := exists_partValue K.isMapOver hα (f := f) (φ := φ) 0 hξ
  obtain ⟨M, _, _, ψ, z, hz, hψ⟩ := F.exists_additiveValue hG hH hα hy.isClassAt
    (hφ.isNonzero T m hG hα hP hm F hH hpair hbound hp hl hg K.isMapOver ha' hξ hn
      (fun q => (hx' q).2) hξx hy)
  refine hz (Powers.eq_zero_of_isPower ha' (isPairCongruence_hasValuesOf K.isMapOver F hH hα hn hξ)
    (fun {f i j w} hij hw h₁ h₂ => ?_) hc' hT le_rfl hφ ψ fun f' hf' => hψ f' ?_)
  · refine hc.hasValuesOf m hG K hH hα hP hm (hpair V V) hw hij hξ hn (by simp) (h₁ ▸ hξx i)
      (h₂ ▸ hξx j) fun {η η'} hη hη' hη₁ hη₂ => SignDiagram.eq_of_hasPositionBound m hG hα hP hm hH
        (hbound (V ⊗ V) (hM _)) _ hv' (l := fun _ => l) (fun α hα => ?_) ?_ ?_ hη hη' hη₁ hη₂
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, AddMonoidHom.smul_apply]
      exact nsmul_nonneg (hl α hα) 2
    · exact (hpair' 1 (fun _ _ => 1) (SpacedSteps.convolvedAt (c := p.value) (𝟙 _)).reaches).trans
        (by simp only [one_smul])
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, AddMonoidHom.smul_apply,
        nsmul_eq_mul]
      omega
  · have : Q.IsHomLift (𝟙 (steps 1)) (F.toFunctor.map f') := F.isHomLift_map f'
    let g := partMark K.isMapOver ⟨_, 1, f, 0⟩ ≫ toOutput (π := toFinPtd.{u + 1}) f (0 : Fin 1)
    obtain ⟨y', hy'⟩ := exists_arrowValue (f := 𝟙 (steps 1)) (φ := F.toFunctor.map f')
      (b := (0 : Fin 1)) (g := g) (ξ := fun _ => y) hα fun (a : Fin 1) _ => by
        obtain rfl := Subsingleton.elim 0 a
        exact (congrArg (IsClassAt hG _ · y) (Category.comp_id g)).mpr hy.isClassAt
    obtain rfl := (hf' (SpanValue.comp_right hα hy hy' fun a _ => hn a)).unique K.isMapOver hα hy
    exact hy'

/-- **The comparison of both orders of convolution fixes the square of a vector** of a simple
comodule. -/
theorem OneLabelFunctor.IsExchangedBy.exists_apply_tmul_self [IsDomain A]
    (hA : ∀ M : FDComod k A, IsActSemisimple M) (hF : F.IsFullyFaithful) (hR : F.IsRigid)
    [Simple V] :
    ∃ v : V, v ≠ 0 ∧ Hom.toLinearMap (M := V ⊗ V) (N := V ⊗ V) c (v ⊗ₜ[k] v) = v ⊗ₜ[k] v := by
  have hP := hasTuples_localHeckeSheaves (X := X) hH
  choose e he using fun V W => exists_isExchangedBy (F := F) hP hF hR V W
  have hex : IsExchange e := ⟨fun f g => (he _ _).natural hP hF hR (he _ _) f g,
    fun M N Q => IsExchangedBy.hexagon hP hF hR (he M N) (he M Q) (he M (N ⊗ Q)),
    fun M N => (he M N).comp_eq_id hP hF hR (he N M)⟩
  obtain rfl : e V V = c := by simpa using hc.natural hP hF hR (he V V) (𝟙 V) (𝟙 V)
  have : Nontrivial V := Module.finrank_pos_iff.1 (finrank_ne_zero_of_simple V).bot_lt
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact ⟨v, hv, (hex.lin_eq_or_neg hA V).elim (fun h => h v v) fun h =>
    (hc.not_forall_apply_tmul_eq_neg hH hF𝒬 hbound hperverse hsimple h).elim⟩

end SatakeTheory
