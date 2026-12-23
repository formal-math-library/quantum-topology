import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.TerminalExtension

/-!
# Maps to the automorphic spaces over scalar outputs

Over an operation with a scalar output there is one chain for every algebra, and a map to it is one
of operations and algebras.  So maps to the spaces of chains extend over such operations.

## Main results

* `SatakeTheory.exists_scalarExtension`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- Maps to a scalar output are those of operations and algebras. -/
theorem bijective_toBase_map_scalar (s : ScalarPoint k) (y : HeckeChain χ hχ) :
    Function.Bijective ((HeckeChain.toBase χ hχ).map :
      (y ⟶ Collage.right (P := partMaps χ hχ) (Sum.inr s)) → _) := by
  obtain A | B | t := y
  · exact ⟨fun _ _ h => h, fun f => ⟨f, rfl⟩⟩
  · exact ⟨fun f => (hom_inl_inr_false _ _ (X := B) (Y := s) f).elim,
      fun f => ((isEmpty_colour_to_scalar B.operation s.1).false f.1).elim⟩
  · exact ⟨fun f g h => ULift.ext f g h, fun f => ⟨ULift.up f, rfl⟩⟩

variable {M : SSet.{u + 1}} (N : Set (M _⦋0⦌))

/-- **Maps to the global spaces extend over operations with a scalar output.** -/
theorem exists_scalarExtension (hN : ∀ {c c' : M _⦋0⦌}, SSet.Edge c c' → c' ∈ N → c ∈ N)
    (a : M ⟶ nerve HeckeOperation.{u}) (b : M ⟶ DGAlgebra k)
    (hs : ∀ c, c ∉ N → ∃ s : ScalarOperation.{u + 1},
      (KeptOperation.toWhole scalarEmbedding).obj s = nerveEquiv (a.app _ c))
    (α₀ : (InfinityCat.fullSubcomplex M N : SSet.{u + 1}) ⟶
      dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ))
    (h₀ : α₀ ≫ lift (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) =
        Subcomplex.ι _ ≫ lift a b) :
    ∃ α : M ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ),
      Subcomplex.ι _ ≫ α = α₀ ∧ α ≫ lift (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) = lift a b := by
  let i : (InfinityCat.fullSubcomplex M N : SSet.{u + 1}) ⟶ M := Subcomplex.ι _
  have ha : α₀ ≫ globalOperations χ hχ = i ≫ a := by simpa using h₀ =≫ fst _ _
  have hb : α₀ ≫ pullback.snd _ _ = i ≫ b := by simpa using h₀ =≫ snd _ _
  have hc : IsPullback (globalAutomorphicPoints χ hχ).hom (globalAutomorphicPoints.toChains χ hχ)
    (reducedHeckeChains (k := k)) (nerveMap (HeckeChain.toBase χ hχ)) :=
      IsPullback.of_hasPullback _ _
  let K : M ⟶ nerve HeckeOperation.{u} ⊗ animatedAlgebras k := lift a (b ≫ toAnimated k)
  have hK : (α₀ ≫ pullback.fst _ _) ≫ (globalAutomorphicPoints χ hχ).hom = i ≫ K := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst]
      exact ha
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, ← Category.assoc i, ← hb,
        Category.assoc]
      exact congrArg (α₀ ≫ ·) pullback.condition
  obtain ⟨G, hG, hG₀⟩ := exists_extension_of_terminal (HeckeChain.toBase χ hχ)
    (K ≫ reducedHeckeChains) N hN ((α₀ ≫ pullback.fst _ _) ≫ globalAutomorphicPoints.toChains χ hχ)
    (by rw [Category.assoc, ← hc.w, ← Category.assoc, hK, Category.assoc]) fun c h => by
      obtain ⟨s, hs⟩ := hs c h
      let R : CommAlgCat.{u} k :=
        nerveEquiv ((b ≫ toAnimated k ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c)
      exact ⟨Collage.right (Sum.inr (s, R)), congrArg (·, R) hs, bijective_toBase_map_scalar χ hχ _⟩
  let m : M ⟶ (globalAutomorphicPoints χ hχ).left := hc.lift K G hG.symm
  have hm : m ≫ globalAutomorphicPoints.toAlgebras χ hχ = b ≫ toAnimated k := by
    rw [hc.lift_fst_assoc, lift_snd]
  refine ⟨pullback.lift m b hm, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    refine hc.hom_ext ?_ ?_
    · rw [Category.assoc, hc.lift_fst, hK]
    · rw [Category.assoc, hc.lift_snd, hG₀]
  · rw [Category.assoc, pullback.lift_snd, hb]
  · rw [comp_lift, pullback.lift_fst_assoc, pullback.lift_snd, hc.lift_fst_assoc, lift_fst]

end SatakeTheory

end
