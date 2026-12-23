import Canon.Lemmas.LanglandsTheory.Hecke.CurveRootTarget
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.DiscSquares
import Canon.Lemmas.SatakeTheory.HeckeTransport.RatioCharts

/-!
# The ratio of a determinant line as an isomorphism on the Hecke stack

The value of a determinant line at the modified bundle of a point of the Hecke stack is the product
of that at the first bundle with the relative determinant on the disc.

## Main definitions

* `SatakeTheory.HeckeTransport.IsDiscRatio`: the relative determinant of a map of values.

## Main results

* `SatakeTheory.HeckeTransport.exists_isRatioIso_heckeMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label labelMap)
open LanglandsStatement.HeckeActionOperad
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

set_option backward.isDefEq.lazyProjDelta false

section Ratio

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}

/-- The relative determinant on the disc of a modification on the curve. -/
abbrev discDet {n : ℕ} (w : (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).obj) :
    ModuleCat.{u} ((heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p.obj w) :=
  (heckeRestriction.obj w).relativeDet

section Points

variable {ρ : ModuleOperation.{u + 1}} {n : ℕ} {l : ULift.{u} (Fin (n + 1)) → Fin ρ.tgt.size}
  (h : IsStep l) (a : (curveFibre X (hopfGroup k H) ρ).obj)

/-- The algebra of the modification of a chain. -/
abbrev stepAlgebra : CommAlgCat.{u} k :=
  (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p.obj ((stepFunctor X H h).obj a)

variable (L) in
/-- The maps between the values of a line at the two bundles of a chain. -/
abbrev StepMaps : Type u :=
  (L.pullback (heckeSource X (hopfGroup k H) _)).module ((stepFunctor X H h).obj a) →ₗ[
    stepAlgebra h a]
      (L.pullback (heckeModified X (hopfGroup k H) _)).module ((stepFunctor X H h).obj a)

variable {B : ColourChain.{u, u + 1} X (hopfGroup k H)} {f : CrossChain a.1 B}
  {D : RootSet B.chain.operation}
  {j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)}
  {hj : Set.range (fun i => B.label (j i)) = D.labels}

/-- A map of the values of a line has a relative determinant. -/
structure IsDiscRatio (χ : RatioFamily.{u, u + 1} L) (hu : IsUnder f.operation D j
      (cutAt a (GlobalCut.start ρ)) (cutAt a (finish ρ)) (nodeAt a (HeckeKernel.offNode l))
      fun i => labelAt a (l i)) (v : StepMaps L h a) (t : discDet ((stepFunctor X H h).obj a)) :
    Prop where
  isStepRatio : IsStepRatio (cutAt_le_nodeAt a (start_le_offNode l))
    (cutAt_le_nodeAt a h.finish_le_offNode) (nodeAt_punctured_subset a subset_rfl) hH χ f hj
    (Subtype.ext hu.before) (Subtype.ext hu.after) v t

/-- Maps of the values have unique relative determinants. -/
theorem exists_discRatio (χ : RatioFamily.{u, u + 1} L) [IsIso f.map]
    (hj : Set.range (fun i => B.label (j i)) = D.labels) (hu : IsUnder f.operation D j
      (cutAt a (GlobalCut.start ρ)) (cutAt a (finish ρ)) (nodeAt a (HeckeKernel.offNode l))
      fun i => labelAt a (l i)) :
    ∃ θ : StepMaps L h a →ₗ[stepAlgebra h a] discDet ((stepFunctor X H h).obj a),
      Submodule.span (stepAlgebra h a) (Set.range θ) = ⊤ ∧
        ∀ v t, IsDiscRatio hH h a (hj := hj) χ hu v t ↔ t = θ v := by
  obtain ⟨θ, h₁, h₂⟩ := exists_stepRatio (hd := cutAt_le_nodeAt a (start_le_offNode l))
    (hc := cutAt_le_nodeAt a h.finish_le_offNode) (hl := nodeAt_punctured_subset a subset_rfl) hH
    (χ := χ) (hj := hj) hu
  exact ⟨θ, h₁, fun v t => ⟨fun h => (h₂ v t).1 h.1, fun h => ⟨(h₂ v t).2 h⟩⟩⟩

variable {a} {a' : (curveFibre X (hopfGroup k H) ρ).obj}
  {B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {f' : CrossChain a'.1 B'}
  {D' : RootSet B'.chain.operation}
  {j' : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B'.operation)}
  {hj' : Set.range (fun i => B'.label (j' i)) = D'.labels}

/-- These are natural in the chain. -/
theorem IsDiscRatio.map_eq (hχ : IsDetRatio χ) [IsIso f'.map] {hu : IsUnder f.operation D j
      (cutAt a (GlobalCut.start ρ)) (cutAt a (finish ρ)) (nodeAt a (HeckeKernel.offNode l))
      fun i => labelAt a (l i)} {hu' : IsUnder f'.operation D' j'
      (cutAt a' (GlobalCut.start ρ)) (cutAt a' (finish ρ)) (nodeAt a' (HeckeKernel.offNode l))
      fun i => labelAt a' (l i)} {v : StepMaps L h a} {t : discDet ((stepFunctor X H h).obj a)}
    {v' : StepMaps L h a'} {t' : discDet ((stepFunctor X H h).obj a')}
    (ht : IsDiscRatio hH h a (hj := hj) χ hu v t)
    (ht' : IsDiscRatio hH h a' (hj := hj') χ hu' v' t') (φ : a ⟶ a') {g : B ⟶ B'}
    (e : f.postcomp g = f'.precomp φ.1)
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) D D')
    (ej : ∀ i, B.label (j i) =
      labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) (B'.label (j' i)))
    (hv : ∀ x, v' ((L.pullback (heckeSource X (hopfGroup k H) _)).map
      ((stepFunctor X H h).map φ) x) = (L.pullback (heckeModified X (hopfGroup k H) _)).map
        ((stepFunctor X H h).map φ) (v x)) :
    LocalHeckePoint.detMap hH (heckeRestriction.map ((stepFunctor X H h).map φ)) t = t' :=
  IsStepRatio.detMap_eq hH hχ ht.1 ht'.1 e hD ej (congrArg Subtype.val (cutAt_lift φ _)).le
    (congrArg Subtype.val (cutAt_lift φ _)).le (nodeAt_lift φ _).le (fun i => labelAt_eq φ (l i)) hv

end Points

/-- They do not depend on the disc. -/
theorem IsDiscRatio.eq {ρ : ModuleOperation.{u + 1}} {n : ℕ}
    {l : ULift.{u} (Fin (n + 1)) → Fin ρ.tgt.size} {h : IsStep l}
    {a : (curveFibre X (hopfGroup k H) ρ).obj} (hχ : IsDetRatio χ)
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} {f : CrossChain a.1 B} [IsIso f.map]
    {D : RootSet B.chain.operation}
    {j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)}
    {hj : Set.range (fun i => B.label (j i)) = D.labels}
    {hu : IsUnder f.operation D j (cutAt a (GlobalCut.start ρ)) (cutAt a (finish ρ))
      (nodeAt a (HeckeKernel.offNode l)) fun i => labelAt a (l i)}
    {B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {f' : CrossChain a.1 B'} [IsIso f'.map]
    {D' : RootSet B'.chain.operation}
    {j' : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B'.operation)}
    {hj' : Set.range (fun i => B'.label (j' i)) = D'.labels}
    {hu' : IsUnder f'.operation D' j' (cutAt a (GlobalCut.start ρ)) (cutAt a (finish ρ))
      (nodeAt a (HeckeKernel.offNode l)) fun i => labelAt a (l i)} {v : StepMaps L h a}
    {t t' : discDet ((stepFunctor X H h).obj a)} (ht : IsDiscRatio hH h a (hj := hj) χ hu v t)
    (ht' : IsDiscRatio hH h a (hj := hj') χ hu' v t') {s : ℕ}
    {o : CrossMap ρ (labelsColour.{u} n s)} (hB : B.operation = labelsColour.{u} n s)
    (hB' : B'.operation = labelsColour.{u} n s) (hf : HEq f.operation o) (hf' : HEq f'.operation o)
    (hjj : HEq j j') : t = t' := by
  obtain ⟨g, e, hD, ej⟩ := exists_square hB hB' f hf f' hf' (𝟙 a) hjj D D'
  have hm : (stepFunctor X H h).map (𝟙 a) = 𝟙 _ := (stepFunctor X H h).map_id a
  have h₁ := IsDiscRatio.map_eq hH h hχ ht ht' (𝟙 a) e hD ej fun x => by
    rw [hm, StackLine.map_id, StackLine.map_id]
  have h₂ : heckeRestriction.map ((stepFunctor X H h).map (𝟙 a)) = LocalHeckePoint.Hom.id _ := by
    rw [hm]
    exact heckeRestriction.map_id _
  exact (LocalHeckePoint.detMap_id hH t).symm.trans
    ((congrArg (fun m => LocalHeckePoint.detMap hH m t) h₂.symm).trans h₁)

/-- An isomorphism of lines on the Hecke stack from ratios at enough modifications. -/
theorem exists_heckeLineIso {n : ℕ} {C : Type*}
    (F : C → (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).obj)
    (hF : ∀ a, ∃ (c : C) (g : a ⟶ F c), IsIso g)
    (θ : ∀ c, ((L.pullback (heckeSource X (hopfGroup k H) _)).module (F c) →ₗ[
      (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p.obj (F c)]
        (L.pullback (heckeModified X (hopfGroup k H) _)).module (F c)) →ₗ[
      (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p.obj (F c)]
      discDet (F c))
    (hθ : ∀ c, Submodule.span ((heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p.obj (F c))
      (Set.range (θ c)) = ⊤)
    (hn : ∀ {c d : C} (f : F c ⟶ F d) u v,
      (∀ x, v ((L.pullback (heckeSource X (hopfGroup k H) _)).map f x) =
        (L.pullback (heckeModified X (hopfGroup k H) _)).map f (u x)) →
        LocalHeckePoint.detMap hH (heckeRestriction.map f) (θ c u) = θ d v) :
    ∃ φ : HeckeLineIso hH L n, ∀ c x u, φ.app (F c) (x ⊗ₜ θ c u) = u x :=
  exists_tensorIso_of_charts (L := L.pullback (heckeSource X (hopfGroup k H) _))
    (L' := L.pullback (heckeModified X (hopfGroup k H) _))
    (N := (localHeckeLine hH X (Fin (n + 1))).pullback heckeRestriction) F hF θ hθ hn

/-- **The value of a determinant line at a modified bundle** is the product of that at the first
bundle with the relative determinant on the disc. -/
theorem exists_isRatioIso_heckeMap (hχ : IsDetRatio χ) (n : ℕ) :
    ∃ φ : HeckeLineIso hH L n,
      IsRatioIso hH χ φ (CoarseFunctor.isStep_heckeMap n) (toHeckeColour.{u} n) id := by
  have h := CoarseFunctor.isStep_heckeMap.{u} n
  choose B f D j hB hi hf hj using fun a : (curveFibre X (hopfGroup k H)
    (mapOperation.{u + 1} (heckeMap n))).obj => exists_disc (toHeckeColour.{u} n) a
  have hu a := isColourRun_toHeckeColour.isUnder (hB a) h a (hf a) (D a) (hj a)
  choose θ hθ hθ' using fun a => exists_discRatio hH h a χ (hu a).1 (hu a).2
  have hF (w : (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).obj) :
      ∃ a, ∃ g : w ⟶ (stepFunctor X H h).obj a, IsIso g := by
    obtain ⟨R, p, S, Q, β⟩ := w
    obtain ⟨a, e, g, hg, -⟩ := exists_hom_stepFunctor h (fun i => p ⟨i⟩) β
    refine ⟨a, g, isIso_of_isIso_map (Z := heckeStack X (hopfGroup k H) _) g ?_⟩
    exact isIso_of_eqToHom_map (e := e) hg
  have hn {a b} (m : (stepFunctor X H h).obj a ⟶ (stepFunctor X H h).obj b) (v : StepMaps L h a)
      (w : StepMaps L h b) (hvw : ∀ x, w ((L.pullback (heckeSource X (hopfGroup k H) _)).map m x) =
        (L.pullback (heckeModified X (hopfGroup k H) _)).map m (v x)) :
      LocalHeckePoint.detMap hH (heckeRestriction.map m) (θ a v) = θ b w := by
    have hp (i : ULift.{u} (Fin (n + 1))) : b.1.points (labelAt b i.down) =
        testHom (HeckePoint.Hom.map m) ≫ a.1.points (labelAt a i.down) :=
      HeckePoint.Hom.points_eq m i
    let τ : (tupleFunctor X (hopfGroup k H) _).obj a ⟶ (tupleFunctor X (hopfGroup k H) _).obj b :=
      ⟨HeckePoint.Hom.map m, funext fun i => (hp i).symm⟩
    obtain ⟨φ, rfl⟩ := exists_map_stepFunctor h m τ rfl
    obtain ⟨g, e, hD, ej⟩ := exists_square (hB a) (hB b) (f a) (hf a) (f b) (hf b) φ
      ((hj a).trans (hj b).symm) (D a) (D b)
    exact IsDiscRatio.map_eq hH h hχ ((hθ' a _ _).2 rfl) ((hθ' b _ _).2 rfl) φ e hD ej hvw
  have hφ := exists_heckeLineIso hH (stepFunctor X H h).obj hF θ hθ hn
  obtain ⟨φ, hφ⟩ := hφ
  refine ⟨φ, fun a B' hB' f' hi' hf' D' j' hj₀ hj' hu' v t ht x => ?_⟩
  have h₁ : θ a v = t := IsDiscRatio.eq hH hχ ((hθ' a v _).2 rfl)
    (⟨ht⟩ : IsDiscRatio hH h a (hj := hj') χ hu' v t) (hB a) hB' (hf a) hf' ((hj a).trans hj₀.symm)
  exact h₁ ▸ hφ a x v

end Ratio

end SatakeTheory.HeckeTransport

end
