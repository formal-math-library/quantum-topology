import Canon.Lemmas.MainEquivalence.RootRatio.RunFrames
import Canon.Lemmas.MainEquivalence.RootRatio.ScalarChange
import Canon.Lemmas.MainEquivalence.RootRatio.ScalarTower

/-!
# Scalars of maps of determinant lines in other frames along a step

The coordinates of a frame along a step in another one, modulo the lattice, are those of its classes
on the disc square of the run, so the scalar of a map of the values of a determinant line changes by
their determinant.  Frames modulo a smaller lattice, completed by the same sections, give the same
scalar.

## Main results

* `MainEquivalence.RootRatio.isFrameChange_of_deepRange`: coordinates modulo the lattice.
* `MainEquivalence.RootRatio.IsFrameScalar.eq_of_append`: smaller lattices.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory
open LanglandsStatement.FactorisationOperation (colour Label)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

section Square

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)}
  {E F G : c.Side} {V : FDComod.{u, u} k H} {M M₁ M₂ p q : ℕ}

/-- Sections that are equal modulo the lattice have the same classes. -/
theorem frameClass_eq {s t : SideSections F V}
    (h : s - t ∈ E.image F V M (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩))
    (W : (testScheme R).left.affineOpens) : frameClass E M W s = frameClass E M W t := by
  rw [frameClass, frameClass, ← sub_eq_zero, ← map_sub, classMk_eq_zero, ← res_sub]
  exact res_mem_discImage (discBase_mono (c := c) le_top) h

/-- Coordinates modulo the lattice are those of the classes. -/
theorem isFrameChange_of_sub_mem {v v' : Fin p → SideSections F V} {A : Matrix (Fin p) (Fin p) R}
    (h : ∀ i, v' i - ∑ j, discParam c (A i j) • v j ∈
      E.image F V M (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩)) :
    IsFrameChange E M v v' A := fun W i => by
  have e : frameClass E M W (∑ j, discParam c (A i j) • v j) =
      ∑ j, frameClass E M W (discParam c (A i j) • v j) :=
    map_sum (AddMonoidHom.mk' (frameClass E M W) fun s t => by
      rw [frameClass, res_add, map_add]; rfl) _ _
  rw [frameClass_eq (h i), e]
  exact Finset.sum_congr rfl fun j _ => frameClass_smul W (A i j) (v j)

variable [IsSeparated X.hom] {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)}
  {T : DiscTwist c g} {hcov : U₀.1 ⊔ U₁.1 = ⊤} {hF : E.IsLattice F V M M₁}
  {hG : E.IsLattice G V M M₂} {L : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V g L}
  {v v' : Fin p → SideSections F V} {u u' : Fin q → SideSections G V}
  {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)} {t : R}

/-- Scalars are those of the classes of the frames. -/
theorem IsFrameScalar.congr (hs : IsFrameScalar T hcov hF hG ev v u a t)
    (hv : ∀ W i, frameClass E M W (v' i) = frameClass E M W (v i))
    (hu : ∀ W i, frameClass E M W (u' i) = frameClass E M W (u i)) :
    IsFrameScalar T hcov hF hG ev v' u' a t := fun W β β' hβ hβ' =>
  hs W β β' (fun i => (hβ i).trans (hv W i)) fun i => (hβ' i).trans (hu W i)

end Square

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B) {L : Set (Label B.chain.operation)}
  {n n₀ n₁ n₂ : ChainNode B.chain.operation} {hL : L.Nonempty} {V : FDComod.{u, u} k H}
  (h : ChainNode.AgreesOff n n₀ L) (hB : (colour B.chain.operation).isHecke = true)
  (hLu : L = Set.univ) (h₁ : ChainNode.AgreesOff n₁ n₀ L) (h₂ : ChainNode.AgreesOff n₂ n₀ L)
  {e p q : ℕ}

/-- Combinations of sections at a node. -/
theorem runSection_sub_sum (t : NodeBundle B.chain V (n₁.around L))
    (w : Fin p → NodeBundle B.chain V (n₁.around L)) (a : Fin p → B.chain.algebra) :
    runSection f hL h₁ (t - ∑ i, a i • w i) = runSection f hL h₁ t -
      ∑ i, discParam (runDiscSquare f L n₀) (a i) • runSection f hL h₁ (w i) := by
  let φ : NodeBundle B.chain V (n₁.around L) →+ SideSections (runSide f hL h₁) V :=
    { toFun := runSection f hL h₁
      map_zero' := rfl
      map_add' := nodeGlobal_add f h₁ }
  refine (map_sub φ t _).trans (congrArg (φ t - ·) ((map_sum φ _ _).trans ?_))
  exact Finset.sum_congr rfl fun i _ => runSection_smul f h₁ (a i) (w i)

/-- **Coordinates modulo the lattice** make a change of frames. -/
theorem isFrameChange_of_deepRange {w w' : Fin p → NodeBundle B.chain V (n₁.around L)}
    {a : Matrix (Fin p) (Fin p) B.chain.algebra}
    (ha : ∀ l, bundleRestrict (around_le_topNode hB hLu n₁) (w' l) -
      ∑ j, a l j • bundleRestrict (around_le_topNode hB hLu n₁) (w j) ∈ deepRange V hB n e) :
    IsFrameChange (runSide f hL h) e (fun i => runSection f hL h₁ (w i))
      (fun i => runSection f hL h₁ (w' i)) a := by
  refine isFrameChange_of_sub_mem fun i => ?_
  rw [← runSection_sub_sum]
  refine (nodeGlobal_mem_image_iff f h hB hLu h₁ e _).2 ?_
  rw [map_sub, map_sum]
  simp only [map_smul]
  exact ha i

/-- Sections that agree off the points modulo the lattice have the same classes. -/
theorem frameClass_runSection_eq {s t : NodeBundle B.chain V (n₁.around L)}
    (hst : bundleRestrict (around_le_topNode hB hLu n₁) s =
      bundleRestrict (around_le_topNode hB hLu n₁) t)
    (W : (testScheme B.chain.algebra).left.affineOpens) :
    frameClass (runSide f hL h) e W (runSection f hL h₁ s) =
      frameClass (runSide f hL h) e W (runSection f hL h₁ t) := by
  have key := isFrameChange_of_deepRange f h hB hLu h₁ (hL := hL) (e := e) (w := fun _ : Fin 1 => t)
    (w' := fun _ : Fin 1 => s) (a := 1) (fun l => by
      obtain rfl := Subsingleton.elim l 0
      simp [hst]) W 0
  simpa using key

variable [Algebra.FiniteType k H] {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)}
  {T : DiscTwist (runDiscSquare f L n₀) g} {hcov : U₀.1 ⊔ U₁.1 = ⊤} {e' m M₁ M₁' M₂ M₂' : ℕ}
  {hF : (runSide f hL h).IsLattice (runSide f hL h₁) V e M₁}
  {hG : (runSide f hL h).IsLattice (runSide f hL h₂) V e M₂}
  {hF' : (runSide f hL h).IsLattice (runSide f hL h₁) V e' M₁'}
  {hG' : (runSide f hL h).IsLattice (runSide f hL h₂) V e' M₂'}
  {N : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V g N}
  {v : Fin p → NodeBundle B.chain V (n₁.around L)} {u : Fin q → NodeBundle B.chain V (n₂.around L)}
  {v' : Fin (m + p) → NodeBundle B.chain V (n₁.around L)}
  {u' : Fin (m + q) → NodeBundle B.chain V (n₂.around L)}
  {a : N.module (sideObj (runSide f hL h₁)) →ₗ[B.chain.algebra]
    N.module (sideObj (runSide f hL h₂))} {t t' : B.chain.algebra}

/-- **Frames modulo a smaller lattice**, completed by the same sections of the larger one, give the
same scalar. -/
theorem IsFrameScalar.eq_of_append (he : e ≤ e') {w : Fin m → OuterBundle B.chain V hB}
    (hw : ∀ l, w l ∈ deepRange V hB n e)
    (hv' : (fun i => bundleRestrict (around_le_topNode hB hLu n₁) (v' i)) =
      Fin.append w fun i => bundleRestrict (around_le_topNode hB hLu n₁) (v i))
    (hu' : (fun i => bundleRestrict (around_le_topNode hB hLu n₂) (u' i)) =
      Fin.append w fun i => bundleRestrict (around_le_topNode hB hLu n₂) (u i))
    (hv : IsFrame (runSide f hL h) e fun i => runSection f hL h₁ (v i))
    (hu : IsFrame (runSide f hL h) e fun i => runSection f hL h₂ (u i))
    (hV : IsFrame (runSide f hL h) e' fun i => runSection f hL h₁ (v' i))
    (hU : IsFrame (runSide f hL h) e' fun i => runSection f hL h₂ (u' i))
    (hs : IsFrameScalar T hcov hF hG ev (fun i => runSection f hL h₁ (v i))
      (fun i => runSection f hL h₂ (u i)) a t)
    (hs' : IsFrameScalar T hcov hF' hG' ev (fun i => runSection f hL h₁ (v' i))
      (fun i => runSection f hL h₂ (u' i)) a t') : t' = t := by
  have hw' : ∀ l, ∃ s : NodeBundle B.chain V (n.around L),
      bundleRestrict (around_le_topNode hB hLu n) s = w l := fun l => by
    subst hLu
    obtain ⟨s, -, hs⟩ := hw l
    exact ⟨s, hs⟩
  choose s hsw using hw'
  have hv₁ (i : Fin m) : bundleRestrict (around_le_topNode hB hLu n₁) (v' (Fin.castAdd p i)) =
      w i := (congrFun hv' _).trans (Fin.append_left _ _ i)
  have hu₁ (i : Fin m) : bundleRestrict (around_le_topNode hB hLu n₂) (u' (Fin.castAdd q i)) =
      w i := (congrFun hu' _).trans (Fin.append_left _ _ i)
  have key := hs.shrink (hF₂ := hF') (hG₂ := hG') he
    (e := fun i => runSection f hL h (s i))
    (w := fun i => runSection f hL h₁ (v' (Fin.castAdd p i)))
    (z := fun i => runSection f hL h₂ (u' (Fin.castAdd q i)))
    (fun i => (nodeGlobal_mem_image_iff f h hB hLu h e _).2 ((hsw i).symm ▸ hw i))
    (fun i => (nodeGlobal_mem_partners f h hB hLu h₁ _ _).2 ((hsw i).trans (hv₁ i).symm))
    (fun i => (nodeGlobal_mem_partners f h hB hLu h₂ _ _).2 ((hsw i).trans (hu₁ i).symm)) hv hu
  refine (existsUnique_isFrameScalar T hcov hF' hG' ev a hV hU).unique hs'
    (key.congr (fun W i => ?_) fun W i => ?_)
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]
    | right i =>
      rw [Fin.append_right]
      exact frameClass_runSection_eq f h hB hLu h₁ ((congrFun hv' _).trans (Fin.append_right _ _ i))
        W
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]
    | right i =>
      rw [Fin.append_right]
      exact frameClass_runSection_eq f h hB hLu h₂ ((congrFun hu' _).trans (Fin.append_right _ _ i))
        W

end MainEquivalence.RootRatio
