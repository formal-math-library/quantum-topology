import Canon.Lemmas.MainEquivalence.Centre.Proofs.FiniteCentre
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.Contraction.GerbeParts
import Canon.Lemmas.MainEquivalence.CurveClasses.LineDegree
import Canon.Lemmas.MainEquivalence.Deformations.WeightDerivations
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedValues
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedWords
import Canon.Lemmas.MainEquivalence.HighestParts.LeviCharacters
import Canon.Lemmas.MainEquivalence.Lines.LineDegree
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.BundleBound
import Canon.Lemmas.MainEquivalence.Reducible.CharacterDegree
import Canon.Lemmas.MainEquivalence.Transversality.Characters
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OverOpenParts

/-!
# Colours of central weight other than zero

A central one-parameter group of the dual group is a character `χ` of the group.  Under a Langlands
functor a colour of the weight `d` moves the degree of `χ` by `d`, and half-twisted crystals carried
by bundles on which `χ` has different degrees have no maps.  So the vacuum object has no maps to the
value at a colour of a central weight other than zero.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_isCarriedOver`: crystals carried by different degrees.
* `SatakeTheory.MainEquivalence.IsCentralCocharacter.exists_character`: characters of the group.
* `SatakeTheory.MainEquivalence.LanglandsDatum.eq_zero_of_isCentralCocharacter`: the statement.

## See more

* D. Gaitsgory, S. Raskin, *Proof of the geometric Langlands conjecture I*, 1.6
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated DerivedGeometry.Prestack
  LanglandsStatement MonoidalCategory ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor
  WithConv _root_.MainEquivalence
open LanglandsTheory.RanTuples (Labels)

/-- The weights of a torus on a representation with one weight under a one-parameter group. -/
theorem MainEquivalence.HasWeight.apply_eq {k A Y : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [AddCommGroup Y] {φ : A →ₐc[k] AddMonoidAlgebra k Y} {l : Y →+ ℤ} {w : ℤ}
    {V : FDComod.{u, u} k A}
    (h : HasWeight ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) w V) {ν : Y}
    (hν : FDComod.weightSpace φ V ν ≠ ⊥) : l ν = w := by
  by_contra hne
  exact hν ((Submodule.eq_bot_iff _).2 fun v hv => Submodule.disjoint_def.1
    ((FDComod.iSupIndep_weightSpace _ V).pairwiseDisjoint hne) v (mem_weightSpace_comp hv)
      (FDComod.mem_weightSpace.2 (h v)))

namespace SatakeTheory.MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Half-twisted crystals carried by bundles of different degrees** have no maps. -/
theorem eq_zero_of_isCarriedOver (hG : HopfAlgebra.IsReductive k H) {P : BorelTorus k H Λ} {χ : Λ}
    {g : GroupLike k H} (hg : P.torus g = AddMonoidAlgebra.single χ 1)
    {L : StackLine (bunStack X (hopfGroup k H))} {a b : ℤ} (hab : a ≠ b)
    {A B : StableHomotopy (isStableCategory_halfTwisted L)}
    (hA : IsCarriedOver (ofBorelDegree P {d | d χ = a}) A)
    (hB : IsCarriedOver (ofBorelDegree P {d | d χ = b}) B) (i : ℤ) (f : A ⟶ B⟦i⟧) : f = 0 := by
  let W := FDComod.characterObj (g : H) g.2
  have hW : Module.finrank k W = 1 := Module.finrank_self k
  let U (c : ℤ) : ObjectProperty (bunStack X (hopfGroup k H)).obj := fun Q =>
    HasFibreDegree ((BunPoint.torsor Q).associatedBundle W) c
  have hU (c) : (bunStack X (hopfGroup k H)).IsOpenPart (U c) :=
    isOpenPart_hasFibreDegree W hW c
  have hdeg (c) : ofBorelDegree P {d | d χ = c} ≤ U c := by
    rintro Q ⟨E, d, rfl, -, hE, ⟨m⟩⟩
    exact (hU _).of_hom m (hE.hasFibreDegree hG hW (fun _ => rfl) hg)
  have hne {Q : BunPoint X (hopfGroup k H)} (h : Nontrivial Q.algebra) (ha : U a Q) :
      ¬ U b Q := by
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum Q.algebra) := inferInstance
    exact fun hb => hab (HasFibreDegree.eq (StatementNotions.isInvertible_of_rank_one
      (hW ▸ Q.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W)) p ha hb)
  obtain ⟨N, C, t, q, δ, hT, h₁, h₂⟩ := exists_partTriangle
    (((hU a).squareRootGerbe L).cutOut fun a _ => exists_finiteType_squareRootGerbe hG L a)
      ((ofHalfTwisted L).obj B)
  obtain rfl : q = 0 := eq_zero_of_halfTwisted L hB (fun y hy => h₂ y fun c m h hc => hne h hc
    ((hU b).of_hom (SquareRootPoint.Hom.point m) (hdeg b _ hy))) q
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 _) comp_zero
  have hB' : vanishingHalfTwisted L (U a) B := h₁.of_retract ⟨r, t, hr.symm⟩
  have := isStableUnderShift_vanishingHalfTwisted L (hU a).of_hom
  exact hA _ (fun y hy => (vanishingHalfTwisted L (U a)).le_shift i _ hB' y (hdeg a _ hy)) f

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]

/-- **A central one-parameter group of the dual group** is a character of the group. -/
theorem IsCentralCocharacter.exists_character (hG : IsReductive k H) {P : Pinning k H Λ}
    (hGd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {ζ : Hd →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ) :
    ∃ (χ : Λ) (g : GroupLike k H), P.torus g = AddMonoidAlgebra.single χ 1 ∧
      (AddMonoidAlgebra.mapDomainBialgHom k (Module.Dual.eval ℤ Λ χ).toAddMonoidHom).comp Pd.torus =
        ζ := by
  have hz : IsCentralPoint (toConv (ζ : Hd →ₐ[k] AddMonoidAlgebra k ℤ)) := fun S _ _ φ h =>
    congrArg Units.val (hζ (.of k S) (Points.ofAlgHom k _ φ) (Points.ofAlgHom k _ h.ofConv)).eq
  obtain ⟨t, ht⟩ := exists_bialgHom_comp_eq Pd.torus_surjective ζ fun _ ha =>
    apply_eq_zero_of_isCentralPoint hGd Pd.toBorelTorus hz ha
  let l := AddMonoidAlgebra.mapDomainOfBialgHom t
  let χ := (Module.evalEquiv ℤ Λ).symm l.toIntLinearMap
  have hχ : (Module.Dual.eval ℤ Λ χ).toAddMonoidHom = l :=
    AddMonoidHom.ext fun d => Module.apply_evalEquiv_symm_apply ℤ Λ d l.toIntLinearMap
  have hl : (AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus = ζ := BialgHom.ext fun a => by
    rw [← ht, AddMonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom]
    rfl
  -- the roots of the dual group vanish on its central one-parameter groups
  have hα {α} (hα : α ∈ Pd.simpleRoots) : l α = 0 := by
    obtain ⟨ξ, hξ⟩ := (range_torusLieHom ζ).le ⟨Int.castAddHom k, rfl⟩
    have h := Pd.toBorelTorus.mem_weightSpace_iff_forall_lie.1 (Pd.rootVector_mem α)
      ((Int.castAddHom k).comp l)
    have h₁ : torusLie Pd.torus ((Int.castAddHom k).comp l) = PointDerivation.map ζ ξ := by
      rw [← torusLie_cocharacter, hl]
      exact hξ.symm
    rw [h₁, lie_map_eq_zero hz] at h
    exact Int.cast_eq_zero.1
      ((smul_eq_zero.1 h.symm).resolve_right ((Pd.rootVector_ne_zero_iff α).2 hα))
  obtain ⟨ι, _, D, b, F, hD, -, -, hred, -, -, -, -, hb, -⟩ := P.toBorelTorus.exists_cellDatum hG
  have hχ₀ (i) (hi : i ∈ b.support) : D.P.coroot' i χ = 0 := by
    obtain ⟨_, _, R, b', hev, hR, hRd⟩ := hdual
    obtain ⟨j, hj, e⟩ := hR.image_support.ge (hb.image_support.le (Set.mem_image_of_mem _ hi))
    have h := DFunLike.congr_fun ((hb.isCoroot i).unique _ (e ▸ hR.isCoroot j)) χ
    exact h.trans ((hev χ _).trans ((DFunLike.congr_fun hχ (R.coroot j)).trans
      (hα (hRd.image_support.le (Set.mem_image_of_mem _ hj)))))
  obtain ⟨κ, hκ, hκχ⟩ := CellDatum.exists_weightCharacter (hD ▸ F) hχ₀
  exact ⟨χ, ⟨κ, ⟨by simpa using hκ.2 0 0, by simpa using hκ.1 0 0⟩⟩, hD ▸ hκχ, hχ ▸ hl⟩

/-- **No values at colours of central weight other than zero.** -/
theorem LanglandsDatum.eq_zero_of_isCentralCocharacter (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (D : LanglandsDatum X P Pd) {ζ : Hd →ₐc[k] AddMonoidAlgebra k ℤ}
    (hζ : IsCentralCocharacter ζ) {d : ℤ} (hd : d ≠ 0) {N : D.Sheaves}
    (hN : IsWeightColour X D.η ζ d N) (i : ℤ) (f : D.vacuum ⟶ (D.e.obj N)⟦i⟧) : f = 0 := by
  obtain ⟨χ, g, hg, rfl⟩ := hζ.exists_character hG hGd hdual
  obtain ⟨m, V, w, v, N₀, hV, rfl, hE⟩ := hN
  obtain ⟨t, ht⟩ := exists_hasLineDegree X.hom D.isLocallyFreeOfRank
  -- the vacuum object, as the value of the trivial representation
  have hA : IsCarriedOver (ofBorelDegree P.toBorelTorus {startDegree P t}) D.vacuum := by
    obtain ⟨x⟩ := Tori.nonempty_tuplePoint X (Labels.{u} 0)
    have h₁ : Simple (𝟙_ (FDComod.{u, u} k Hd)) :=
      FDComod.simple_of_finrank_eq_one _ FDComod.finrank_tensorUnit
    obtain ⟨-, ⟨μ, hμ, -⟩, -⟩ :=
      (representationsOfReductiveGroups_proved k Hd _ hGd Pd.toBorelTorus).2.1 _ h₁
    obtain rfl := eq_zero_of_isHighestWeight_unit hμ
    have h := isCarriedOver_value D.nonempty_iso hG hGd hdual D.isClassifyingStack D.isSatakeMap
      D.isVacuumCoefficient D.hasLanglandsLaws D.adj (x ≫ Tori.entryPoint X ⟨0⟩) ht hμ
        (isRepresentationClass_tensorPow D.isClassifyingStack (hV ⟨0⟩).2.2 0)
    obtain ⟨j⟩ := Tori.nonempty_tensorClass_one_iso (Y := localSystems X D.BG)
    rw [pow_zero, map_one, sub_zero] at h
    exact h.of_iso (D.e.mapIso (j.app _))
  have hB : IsCarriedOver (ofBorelDegree P.toBorelTorus
      {d | d χ = startDegree P t χ - ∑ i, w i}) (D.e.obj N) := by
    obtain ⟨j⟩ : Nonempty ((hoTensor (sheafClass N.as.as)).obj D.unit ≅ N) :=
      sheafClass_eq_iff.1 ((sheafClass_hoTensor _ D.unit).trans
        ((congrArg (· * _) (sheafClass_structureSheaf _)).trans (one_mul _)))
    refine (isCarriedOver_colours hG hGd hdual D.isClassifyingStack D.isSatakeMap D.isDetLine
      D.preservesSmallColimits D.hasLanglandsLaws D.adj (fun i => (hV i).2.2) hE ?_
        hA).of_iso (D.e.mapIso j)
    rintro _ rfl d hd
    have h₁ := hd (Module.Dual.eval ℤ Λ χ).toAddMonoidHom w fun i => hasWeightsLE_comp_iff.2
      fun ν hν => by_contra fun h => hν.ne' ((hV i).2.1.apply_eq h)
    have h₂ := hd (-(Module.Dual.eval ℤ Λ χ).toAddMonoidHom) (-w) fun i => hasWeightsLE_comp_iff.2
      fun ν hν => by_contra fun h => (neg_lt_neg_iff.1 hν).ne ((hV i).2.1.apply_eq h)
    change startDegree P t χ ≤ d χ + _ at h₁
    change -startDegree P t χ ≤ -d χ + ∑ i, -w i at h₂
    rw [Finset.sum_neg_distrib] at h₂
    exact (by omega : d χ = startDegree P t χ - ∑ i, w i)
  exact eq_zero_of_isCarriedOver (P := P.toBorelTorus) hG hg (a := startDegree P t χ) (by omega)
    (hA.mono (ofBorelDegree_mono (by simp))) hB i f

end SatakeTheory.MainEquivalence

end
