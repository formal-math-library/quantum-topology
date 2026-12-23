import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ColourBounds
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.StepLabelSums
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChainDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LiftedTuples
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReachedLabels
import Canon.Lemmas.MainEquivalence.Lines.CharacterDegrees
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalSources

/-!
# Chains that lose the degree of their weights

A modification that has poles of order at most `a` in a character and at most `-a` in its inverse
changes the degree of the character by `a`.  So the bundles of a chain over the action of a colour
with such poles differ by the sum of the weights of the colour.  These are all chains at which the
colour does not vanish, if the character acts on it by these weights.

## Main results

* `MainEquivalence.HasPolesLE.degree_eq`: modifications.
* `MainEquivalence.losesDegree_of_hasPolesLE`: chains.
* `MainEquivalence.losesDegree_of_not_vanishesAt`: chains at which a colour does not vanish.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands DerivedGeometry InfinityCat LanglandsTheory LanglandsStatement
open LanglandsSpectral PositiveGradedBialgebra SSet
open DerivedGeometry.Prestack (sheafClass)
open LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open LanglandsTheory.BunPicard LanglandsTheory.Hecke
open SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.Tori
open scoped TensorProduct

namespace MainEquivalence

/-- A character as the matrix of a representation. -/
theorem isComatrix_groupLike {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (g : GroupLike k H) : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ (g : H) :=
  ⟨fun _ _ ↦ g.2.comul_eq_tmul_self.trans (Fin.sum_univ_one fun _ ↦ (g : H) ⊗ₜ[k] (g : H)).symm,
    fun i i' ↦ g.2.counit_eq_one.trans (if_pos (Subsingleton.elim i i')).symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Modifications

variable {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {g : GroupLike k H} {q q' : ℤ}

/-- The degree of the line of the inverse of a character. -/
theorem hasFibreDegree_groupLikeHom_inv
    (h : HasFibreDegree (characterTorsor (groupLikeHom g) P).characterLine q) :
    HasFibreDegree (characterTorsor (groupLikeHom g⁻¹) P).characterLine (-q) := by
  obtain ⟨q', h'⟩ := exists_hasFibreDegree_of_isDomain
    (characterTorsor (groupLikeHom g⁻¹) P).isInvertible_characterLine
  have h₁ := hasFibreDegree_groupLikeHom_mul P h h'
  rw [mul_inv_cancel] at h₁
  have h₂ := HasFibreDegree.eq (SchemeTorsor.isInvertible_characterLine _)
    (⊥ : PrimeSpectrum R) h₁ (hasFibreDegree_groupLikeHom_one P)
  rwa [neg_eq_of_add_eq_zero_right h₂]

variable {I : Type u} [Fintype I] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A}
  {N : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}

/-- **Modifications with bounded poles in a character and its inverse** change the degree of the
character by the bound. -/
theorem HasPolesLE.degree_eq {a : I → ℤ} (h : HasPolesLE a (fun _ _ : Fin 1 ↦ (g : H)) off)
    (h' : HasPolesLE (-a) (fun _ _ : Fin 1 ↦ ((g⁻¹ : GroupLike k H) : H)) off)
    (hP : HasFibreDegree (characterTorsor (groupLikeHom g) P).characterLine q)
    (hN : HasFibreDegree (characterTorsor (groupLikeHom g) N).characterLine q') :
    q' = q + ∑ i, a i := by
  have h₁ := (h.degree_le (isComatrix_groupLike g) (Submodule.subset_span ⟨(0, 0), rfl⟩) hP hN).1
  have h₂ := (h'.degree_le (isComatrix_groupLike g⁻¹) (Submodule.subset_span ⟨(0, 0), rfl⟩)
    (hasFibreDegree_groupLikeHom_inv hP) (hasFibreDegree_groupLikeHom_inv hN)).1
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h₂
  lia

end Modifications

variable {L : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {ν : Fin (n + 1) → ℤ} {p : Fin s → ℤ} (hp : ∀ j, p j = ∑ i with e i = j, ν i)
  {W : FDComod.{u, u} k H} (hW₁ : Module.finrank k W = 1) {g : GroupLike k H}
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] (g : H)) {Y : (labelsActionFibre L e).obj}

include hp hW₁ hW in
/-- **Chains with bounded poles in a character and its inverse** lose the degree of the bound. -/
theorem losesDegree_of_hasPolesLE (hY : IsField ((labelsActionFibre L e).p.obj Y))
    {v : (curveFibre X (hopfGroup k H) (lastPart (mapOperation (colourAction.{u + 1} n e)))).obj}
    (hv : IsDomain v.1.algebra) {y : (sliceTotal (curveTransport X (hopfGroup k H)
      (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj}
    (hy : y.1 = (forgetCurveRoots L _).obj Y)
    (h : HasPolesLE (fun t ↦ p (stepLabel (reachedNode _) v t)) (fun _ _ : Fin 1 ↦ (g : H))
      (stepModification rfl (isLeastOverStart_reachedNode _).start_le y).off)
    (h' : HasPolesLE (-fun t ↦ p (stepLabel (reachedNode _) v t))
      (fun _ _ : Fin 1 ↦ ((g⁻¹ : GroupLike k H) : H))
      (stepModification rfl (isLeastOverStart_reachedNode _).start_le y).off) :
    losesDegree L e W (∑ i, ν i) Y := by
  obtain ⟨x₀, γ⟩ := y
  dsimp only at hy
  subst hy
  let y : (sliceTotal (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj := ⟨_, γ⟩
  let M := stepModification rfl (isLeastOverStart_reachedNode _).start_le y
  have : IsDomain (stepChain y).1.algebra := IsField.isDomain hY
  obtain ⟨d, hd⟩ := exists_hasFibreDegree_of_isDomain
    (characterTorsor (groupLikeHom g) (stepBundle v).torsor).isInvertible_characterLine
  obtain ⟨d', hd'⟩ := exists_hasFibreDegree_of_isDomain
    (characterTorsor (groupLikeHom g) M.source).isInvertible_characterLine
  have hdd : d' = d + ∑ i, ν i := (h.degree_eq h' hd hd').trans
    (congrArg (d + ·) ((sum_stepLabel _ v p).trans (finsum_reachedNode_colourAction hp)))
  obtain ⟨i⟩ := nonempty_characterLine_iso_of_coact (stepBundle v).torsor hW₁ hW
  obtain ⟨j⟩ := nonempty_characterLine_iso_of_coact M.source hW₁ hW
  obtain ⟨q, -, -⟩ := exists_stepBundle_hom y
  rw [start_lift_toLastPart] at q
  intro z f hz l hl
  have : Nontrivial ((labelsLast L e).obj z).fst.point.algebra := hz.nontrivial
  let a : ((labelsLast L e).obj Y).fst.point ⟶ ((labelsLast L e).obj z).fst.point :=
    ((labelsLast L e).map f).fst.point
  let b : ((labelsFirst L e).obj Y).fst.point ⟶ ((labelsFirst L e).obj z).fst.point :=
    ((labelsFirst L e).map f).fst.point
  rw [eq_of_hasFibreDegree_of_hom (q ≫ a) hW₁ (hd.of_iso i) hl, ← hdd]
  exact hasFibreDegree_of_mapOver b.torsor (hd'.of_iso j)

variable [CharZero k] [Algebra.FiniteType k H]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀}

include hW₁ hW in
/-- **The chains at which a colour does not vanish lose the degree of its weights**, for a character
that acts on it by these weights. -/
theorem losesDegree_of_not_vanishesAt
    (hS : ∀ {K : Type u} [Field K] [IsAlgClosed K] {a : (labelsDisc hL n).obj}
      (_ : (labelsDisc hL n).p.obj a ≃+* K), ¬ VanishesAt (sheafClass (labelsDiscSheaf hL hv₀)) a →
        HasMovesLE hL ν (g : H) a ∧ HasMovesLE hL (-ν) ((g⁻¹ : GroupLike k H) : H) a)
    (hY : IsField ((labelsActionFibre L e).p.obj Y))
    (h : ¬ VanishesAt (sheafClass (labelsChainSheaf hG e hv₀)) Y) :
    losesDegree L e W (∑ i, ν i) Y := by
  let F := curveTransport X (hopfGroup k H) (toLastPart (mapOperation (colourAction.{u + 1} n e)))
  let v := F.obj ((forgetCurveRoots L _).obj Y)
  let y : (sliceTotal F v).obj := ⟨_, 𝟙 v⟩
  have hv : IsField ((curveFibre X (hopfGroup k H) _).p.obj v) := (F.w_obj _).symm ▸ hY
  exact losesDegree_of_hasPolesLE (p := fun j ↦ ∑ i with e i = j, ν i) (fun _ ↦ rfl) hW₁ hW hY
    hv.isDomain (y := y) rfl (hasPolesLE_of_not_vanishesAt hL hG (fun _ ↦ rfl)
      (isComatrix_groupLike g) (fun f ha _ _ ↦ (hS f ha).1) hY h rfl)
    (hasPolesLE_of_not_vanishesAt hL hG (ν := -ν) (p := fun j ↦ -∑ i with e i = j, ν i)
      (fun _ ↦ (Finset.sum_neg_distrib _).symm) (isComatrix_groupLike g⁻¹)
      (fun f ha _ _ ↦ (hS f ha).2) hY h rfl)

end MainEquivalence

end
