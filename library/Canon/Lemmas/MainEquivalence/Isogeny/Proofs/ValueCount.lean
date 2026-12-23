import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.HalfTwistedEquivalences
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenyTensor
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointTensor
import Canon.Lemmas.MainEquivalence.Isogeny.ShiftedMaps
import Canon.Lemmas.MainEquivalence.Isogeny.TranslateCount
import Canon.Lemmas.MainEquivalence.Isogeny.TwistEquivalences

/-!
# Counting values at inverse images along an isogeny

Let `D₁`, `D₂` be Langlands functors of two isogenous groups such that the pullback of half-twisted
crystals goes with a map `q` of the stacks of dual local systems.  Let the kernel of the isogeny
have `n` torsors on the curve.  The values of the second functor at the inverse image of the sheaf
of a point have a total dimension of at most `n`, if the first is an equivalence on compact objects:
the inverse image of a direct image of half-twisted crystals is a sum of `n` translates.

## Main results

* `SatakeTheory.MainEquivalence.sum_finrank_value_le_of_isUniversalArrowTo`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement Limits
  DerivedGeometry.Prestack HopfAlgebra _root_.MainEquivalence LanglandsTheory.BunPicard
  SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

section Linear

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {L : StackLine B} {K : StackLine A}

/-- Pullback of half-twisted crystals is linear. -/
instance linear_pullHalfTwisted (e : K.Iso (L.pullback F)) : (pullHalfTwisted F e).Linear k := by
  have : (pullHalfTwisted F e ⋙ ofHalfTwisted K).Linear k :=
    (pullHalfTwisted_comp_ofHalfTwisted F e).symm ▸
      inferInstanceAs ((ofHalfTwisted L ⋙ hoPull _).Linear k)
  exact ⟨fun f r => (ofHalfTwisted K).map_injective
    (((pullHalfTwisted F e ⋙ ofHalfTwisted K).map_smul r f).trans
      ((ofHalfTwisted K).map_smul r _).symm)⟩

end Linear

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {D₁ : LanglandsDatum X P₁ Pd₁}
  {D₂ : LanglandsDatum X P₂ Pd₂}
  (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hd₁ : IsReductive k Hd₁)
  (hd₂ : IsReductive k Hd₂) {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f)
  {q : D₂.LS ⟶ D₁.LS} {e : StackLine.Iso D₁.L (D₂.L.pullback (bunStackMap X (isogenyHom φ)))}
  {v : D₁.e ⟶ hoPull q ⋙ D₂.e ⋙ pullHalfTwisted (bunStackMap X (isogenyHom φ)) e}
  (hv : ∀ N, (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).IsUniversalArrowTo (v.app N))
  {g₁ : Over.mk (nerveMap (localSystemAlgebras X Hd₁) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D₁.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd₁)).asOver (Spec (.of k)))}
  (hA : IsClosedPoint A) {N : D₁.Sheaves} (hN : IsPointSheaf D₁.LS (localSystemPoint g₁ A).pt N)
  {n : ℕ} {ξ : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X}
  (hξ : ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X,
    ∃! i, Nonempty (E.Hom (ξ i)))

include h₁ h₂ hd₁ hd₂ h hv hA hN hξ in
/-- **Values at inverse images along an isogeny** have a total dimension of at most the number of
the torsors of its kernel. -/
theorem sum_finrank_value_le_of_isUniversalArrowTo [IsIso D₁.adj.unit]
    (hFF : ∀ y : D₁.Crystals, factorsFiniteSums.{u} _ y → ∀ M : D₁.Crystals,
      Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted D₁.L)
        (isStableCategory_qcoh D₁.LS) D₁.c).map : (M ⟶ y) → _))
    (hP : ∃ P : D₁.Sheaves, factorsFiniteSums.{u} _ P ∧ (∀ i : ℤ, Module.Finite k (N ⟶ P⟦i⟧)) ∧
      Finite {i : ℤ // Nontrivial (N ⟶ P⟦i⟧)} ∧ ∃ i : ℤ, Nontrivial (N ⟶ P⟦i⟧))
    (hfin : ∀ i, Module.Finite k (D₂.Value ((hoPull q).obj N) i))
    (hb : ∃ b, ∀ i, b < i → ∀ c : D₂.Value ((hoPull q).obj N) i, c = 0) (s : Finset ℤ) :
    ∑ i ∈ s, Module.finrank k (D₂.Value ((hoPull q).obj N) i) ≤ n := by
  obtain ⟨a, ha⟩ := exists_productWith_iso h₂ hd₁ hd₂ v hv
  obtain ⟨⟨r⟩, hr⟩ := ha N
  obtain ⟨J, ν, i, ⟨hi⟩, hJ⟩ :=
    exists_isColimit_tensorClass_pointSheaf hd₁ D₁.isClassifyingStack hA hN a
  have t (p : ℤ) : Nonempty (D₂.Value ((hoPull q).obj N) p ≃ₗ[k] ({j // ν j = -p} →₀ k)) :=
    ⟨(hr p).some ≪≫ₗ (hJ p).some⟩
  have hj := isCentralPoint_kernelInclusion h₁ h
  have := isMonHom_centralMul hj
  obtain ⟨hL, e', μ, -, hμ⟩ := exists_bijective_sum_translation h₁ h₂ h hj ξ hξ e
  have hT (l : Fin n) : (translation hj (ξ l) (e' l)).IsEquivalence :=
    isEquivalence_pullHalfTwisted (isPointEquivalence_bunTwist hj (ξ l)) (e' l)
  -- the identity is a sum of maps through the translates
  obtain ⟨g, hg⟩ := (hμ (v.app N) (hv N) _).2 (𝟙 _)
  have hν := finite_le_of_linearEquiv t hfin hb
  let c := StableHomotopy.map (isStableCategory_halfTwisted D₁.L) (isStableCategory_qcoh D₁.LS) D₁.c
  have : c.Linear k := linear_of_hasLanglandsLaws h₁ hd₁ D₁.isClassifyingStack D₁.isDetLine
    D₁.isSatakeMap D₁.hasLanglandsLaws
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted D₁.L) (isCocomplete_halfTwisted D₁.L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh D₁.LS) (isCocomplete_qcoh _)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D₁.L) (hD := isStableCategory_qcoh D₁.LS)
    D₁.preservesSmallColimits
  have := FurtherTheory.StableHomotopy.preservesCoproducts
    (hC := isStableCategory_halfTwisted D₁.L) (hD := isStableCategory_qcoh D₁.LS)
    (isCocomplete_halfTwisted D₁.L) D₁.preservesSmallColimits
  let := D₁.adj.leftAdjointCommShift ℤ
  have : D₁.e.Additive := D₁.adj.left_adjoint_additive
  have : D₁.e.Linear k := D₁.adj.linear_leftAdjoint
  obtain ⟨P, hPc, hf, hf', h₀⟩ := hP
  have hE := D₁.adj.fullyFaithfulLOfIsIsoUnit
  let b (i : ℤ) : (N ⟶ P⟦i⟧) ≃ₗ[k] (D₁.e.obj N ⟶ (D₁.e.obj P)⟦i⟧) :=
    .ofBijective (D₁.e.mapLinearMap k) (hE.map_bijective _ _) ≪≫ₗ
      Linear.homCongr k (Iso.refl _) ((D₁.e.commShiftIso i).app P)
  suffices hJ' : Finite J ∧ Nat.card J ≤ n from
    have := hJ'.1
    (sum_finrank_le_natCard t s).trans hJ'.2
  refine natCard_le_of_sum_translates (K := k) (x := D₁.e.obj P) (v := v.app N)
    (T := fun l => translation hj (ξ l) (e' l)) (g := fun l => (g l).1)
    (τ := fun l => (μ l).app (D₂.e.obj ((hoPull q).obj N))) hg (P := factorsFiniteSums.{u} _)
    (Triangulated.factorsFiniteSums_obj D₁.adj hPc) (fun l y hy => ?_) hν (fun y hy m => ?_)
    (fun i => .equiv (b i)) ?_ ?_
  · have := hT l
    let T := translation hj (ξ l) (e' l)
    let a : T.inv ⊣ T := T.asEquivalence.symm.toAdjunction
    exact (factorsFiniteSums.{u} _).prop_of_iso (T.asEquivalence.unitIso.app y).symm
      (Triangulated.factorsFiniteSums_obj a hy)
  · exact nonempty_linearEquiv_pi_of_isColimit (K := k) D₁.adj (i := fun j => i j ≫ r.inv)
      (hi.ofIsoColimit (Cofan.ext r.symm fun _ => rfl))
      (hFF _ ((factorsFiniteSums.{u} _).le_shift m _ hy) _)
  · exact hf'.of_equiv _ (Equiv.subtypeEquivRight fun i => (b i).toEquiv.nontrivial_congr)
  · obtain ⟨i, hi⟩ := h₀
    exact ⟨i, (b i).symm.toEquiv.nontrivial⟩

end SatakeTheory.MainEquivalence
