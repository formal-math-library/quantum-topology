import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.CutChains
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.PartCongruence
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.PartTranslations
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.ProductClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.SingleValues

/-!
# Powers of non-zero classes

Let a monoidal functor to the objects over one label have half-twisted pairs and values bounded by
positions.  If arrows to the steps of an object take its classes to one non-zero class of a value,
of the least degree at a dominant cocharacter, then the powers of the arrows take them to non-zero
classes.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 5.3.6.

## Main results

* `SatakeTheory.Powers.IsPower.isNonzero`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits Simplicial Opposite ClassicalLanglands
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement
  LanglandsStatement.FactorisationOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.StepsPart (step chain chainMap rooted)
open SSet (Quasicategory)

namespace SatakeTheory

section Composites

variable {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)} [Category.{u} C]
  {q : C ⥤ FactorisationOperation.{u + 1} × CommAlgCat.{u} k} {R : CommAlgCat.{u} k}
  {𝒦 : StepsPart.{u + 1} ⥤ C}
  (h𝒦 : ∀ {x y : StepsPart.{u + 1}} (e : x ⟶ y),
    q.IsHomLift (Prod.mkHom e.operation (𝟙 R)) (𝒦.map e))
  {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation q)) ⟶ W}
  {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)} {A B E : SheafHo ω β}
  [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation q) (𝟭 _)) ≫ ReducedTest.algebras q)
  {l m n : ℕ} {f : steps.{u + 1} l ⟶ steps m} {g : steps.{u + 1} m ⟶ steps n} {φ : A ⟶ B}
  {ψ : B ⟶ E} {c : Fin n} {ξ : Fin l → ClassTuple k} {y : Fin m → ClassTuple k}
  {z t : ClassTuple k}

include hα in
/-- The values of a composite are not zero where those of the second arrow at the values of the
first one are not zero. -/
theorem PartValue.isNonzero_iff
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift g ψ]
    {N : ℤ} (hN : ∀ a q, ((ξ a).cls q).1 = N) (hy : ∀ b : Fin m, PartValue h𝒦 hG f φ b ξ (y b))
    (ht : NextValue h𝒦 hG (rfl : f ≫ g = _) ψ c y t)
    (hz : PartValue h𝒦 hG (f ≫ g) (φ ≫ ψ) c ξ z) : z.IsNonzero ↔ t.IsNonzero := by
  rw [hz.unique h𝒦 hα (PartValue.comp h𝒦 hα rfl hN (fun b _ => hy b) ht fun a =>
    Finset.mem_filter_univ a)]
  exact ClassTuple.isNonzero_smul

include hα in
/-- An arrow to one step has no zero values there if its value as a class of this step is not
zero. -/
theorem SingleValue.isNonzero {i : Fin l} {φ : A ⟶ B} {x : ClassTuple k}
    (h : SingleValue h𝒦 hG i φ ξ x) (hx : x.IsNonzero)
    (hz : PartValue h𝒦 hG (singleStep i) φ (0 : Fin 1) ξ z) : z.IsNonzero := by
  obtain ⟨ζ, η, hη, hζ, w, h⟩ := h
  rw [hz.unique h𝒦 hα ⟨ζ, η, hη, hζ, _, h.source.movesTo_id (Functor.map_id_comp _ _)⟩]
  exact h.isNonzero_source hx

end Composites

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ)
  {P : OperationTest (chainOperation k H X) ⥤ RootedChainPoint.{u, u + 1} k H X}
  (m : Comma.fst (chainOperation k H X) (𝟭 _) ⋙ Comma.fst _ _ ⟶ P)
  {G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _))
  (hα : G ≫ LocalHecke.localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
  (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
    ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)
  {A : Type v} [Semiring A] [Bialgebra k A]
  (F : OneLabelFunctor (FDComod k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))))
  (hH : HopfAlgebra.IsReductive k H) (hA : ∀ U W, IsHalfTwisted (F.pair U W).as.as)
  (hbound : ∀ V hV, HasPositionBound T (F.toFunctor.obj V).as.as hV)
  {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L] {p : ChartedPoint (CommAlgCat.of k L) X}
  (hp : ∀ x₀ : testScheme (CommAlgCat.of k k) ⟶ X,
    p.point ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k L))) ≫ x₀)
  {l : Λ →+ ℤ} (hl : T.IsDominant l)
  {g : ∀ x : StepsPart.{u + 1}, RunGenerators (chain p T l x)}
  (hg : ∀ {x y} (e : x ⟶ y), RunGenerators.IsKept (g x) (g y) (chainMap p T l e))
  {R : CommAlgCat.{u} k} (h𝒦 : ∀ {x y : StepsPart.{u + 1}} (e : x ⟶ y),
    (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom e.operation (𝟙 R))
      ((rooted hH hg).map e))

include hα hP hm hA hbound hp hl in
/-- **Powers of non-zero classes are not zero.** -/
theorem Powers.IsPower.isNonzero {V : FDComod k A} {N n : ℕ}
    {Z : SheafHo (localOperations k H X) (LocalHecke.localAlgebras k H X)}
    {a : Fin (N + 1) → (Z ⟶ F.toFunctor.obj V)}
    (ha : ∀ i, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (singleStep i) (a i))
    {ξ : Fin (N + 1) → ClassTuple k}
    (hξ : ∀ i : Fin (N + 1), IsClassAt hG Z (R := steps (N + 1)) (partMark h𝒦 (step i)) (ξ i))
    (hN : ∀ i q, ((ξ i).cls q).1 = -(l T.twoRho))
    {x : ClassTuple k} (h₀ : x.IsNonzero) (hx : ∀ i, SingleValue h𝒦 hG i (a i) ξ x)
    {φ : Z ⟶ F.toFunctor.obj (power V n)} (hφ : Powers.IsPower a n φ)
    {f : steps (N + 1) ⟶ steps 1} {y : ClassTuple k}
    (hy : PartValue h𝒦 hG f φ (0 : Fin 1) ξ y) : y.IsNonzero := by
  have : Quasicategory (correspondenceFamily (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  let Q := indexFunctor (correspondenceFamily.proj (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k))
  induction hφ generalizing f y with
  | zero =>
    obtain ⟨_, rfl⟩ := exists_eq_of_isHomLift (ha 0) hy.isHomLift
    exact (hx 0).isNonzero h𝒦 hα h₀ ((Category.comp_id (singleStep (0 : Fin (N + 1)))) ▸ hy)
  | @succ n h φ w hw hφ h₁ h₂ ih =>
    have hmul := (F.isStronglyCocartesian_mul (power V n) V).toIsHomLift
    obtain ⟨_, rfl⟩ := exists_eq_of_isHomLift (isHomLift_comp hw hmul rfl) hy.isHomLift
    have : Q.IsHomLift (Powers.cutSteps h) w := hw
    have : Q.IsHomLift (convolveSteps 1) (F.mul (power V n) V) := hmul
    choose z hz using fun b => exists_partValue h𝒦 hα (f := Powers.cutSteps h) (φ := w) b hξ
    have key (i : Fin 2) {B} (ψ : F.pair (power V n) V ⟶ B) (hψ : Q.IsHomLift (singleStep i) ψ)
        (hi : ∀ y, PartValue h𝒦 hG (Powers.cutSteps h ≫ singleStep i) (w ≫ ψ) (0 : Fin 1) ξ y →
          y.IsNonzero) : (z i).IsNonzero := by
      obtain ⟨t, ht⟩ := exists_nextValue h𝒦 hα (ψ := ψ) (rfl : Powers.cutSteps h ≫ singleStep i = _)
        (0 : Fin 1) hz
      have : Q.IsHomLift (Powers.cutSteps h ≫ singleStep i) (w ≫ ψ) := isHomLift_comp hw hψ rfl
      obtain ⟨y, hy⟩ := exists_partValue h𝒦 hα (f := Powers.cutSteps h ≫ singleStep i)
        (φ := w ≫ ψ) (0 : Fin 1) hξ
      exact ht.isNonzero_input hα ((hy.isNonzero_iff h𝒦 hα hN hz ht).1 (hi y hy))
        (output_selectSteps.{u + 1}.2 rfl) (ReducedTest.keepsAlgebra_map (h𝒦 _))
    have hz₀ (i : Fin 2) : (z i).IsNonzero := match i with
      | 0 => key 0 (F.fst _ _) (firstSteps_one ▸ (F.isStronglyCocartesian_fst _ _).toIsHomLift)
        fun y hy => ih (h₁ ▸ hy)
      | 1 => key 1 (F.snd _ _) (lastSteps_one ▸ (F.isStronglyCocartesian_snd _ _).toIsHomLift)
        fun y hy => (hx _).isNonzero h𝒦 hα h₀ ((lastSteps_one ▸ Powers.cutSteps_last h) ▸ h₂ ▸ hy)
    have hdeg (i : Fin 2) (q) :
        ((z i).cls q).1 = -(((![n + 1, 1] : Fin 2 → ℤ) i • l) T.twoRho) := by
      have e : ∑ a : Fin (N + 1) with (Powers.cutSteps.{u + 1} h).index a = some i, -(l T.twoRho) =
          -(((![n + 1, 1] : Fin 2 → ℤ) i • l) T.twoRho) := by
        rw [AddMonoidHom.smul_apply, ← StepsPart.finsum_cutSteps.{u} h i, ← Finset.coe_filter_univ,
          finsum_mem_coe_finset]
        simp
      exact ((hz i).degree (fun a _ => hN a) (fun a => Finset.mem_filter_univ a) q).trans e
    obtain ⟨t, ht⟩ := exists_nextValue h𝒦 hα (ψ := F.mul (power V n) V)
      (rfl : Powers.cutSteps h ≫ convolveSteps 1 = _) (0 : Fin 1) hz
    refine (PartValue.isNonzero_iff h𝒦 hα hN hz ht ((Category.comp_id
      (Powers.cutSteps h ≫ convolveSteps 1)) ▸ hy)).2 ?_
    obtain ⟨ζ, η, hη, hζ, w', hy'⟩ := ht
    refine hy'.isNonzero hα (keepsAlgebra_id _ _) ?_
    obtain ⟨v, hv, hvc, -⟩ := StepsPart.exists_coordinate p T l
    obtain ⟨f₀, hf₀, hf₀'⟩ := StepsPart.exists_cutChain (hvc 1) h
    let C := (rooted hH hg).obj ⟨N + 1, 1, Powers.cutSteps h ≫ convolveSteps 1, 0⟩
    let f₁ : C.chain ⟶ (Translations.translationChain T v
      fun a => (![n + 1, 1] : Fin 2 → ℤ) a • l).1 := f₀
    have : IsIso (ChainPoint.Hom.map f₁) := hf₀
    refine F.isNonzero_mul T m hG hα hP hm hH (hA _ _) hbound ?_ hv ?_ f₁ ?_ ?_ ?_ hη
    · exact fun x₀ h => hp x₀ (((Category.id_comp _).symm.trans (congrArg (· ≫ p.point)
        (CategoryTheory.Functor.map_id _ _).symm)).trans h)
    · intro α hα
      rw [Fin.sum_univ_two]
      exact add_nonneg (mul_nonneg (show (0 : ℤ) ≤ n + 1 by positivity) (hl α hα))
        (mul_nonneg zero_le_one (hl α hα))
    · exact hf₀'.trans (Category.id_comp _).symm
    · intro i
      obtain ⟨_, hi⟩ := hζ i rfl
      exact hi.degree_iff.1 (hdeg i)
    · intro i
      obtain ⟨_, hi⟩ := hζ i rfl
      exact hi.isNonzero_source (hz₀ i)

end SatakeTheory
