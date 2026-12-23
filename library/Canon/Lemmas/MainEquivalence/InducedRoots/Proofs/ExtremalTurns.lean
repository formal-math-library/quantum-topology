import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KernelLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.TwistedFibres
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ExtremalLaterParts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PartLifts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PartwiseLifts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TransportedLifts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FirstSteps
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairNodes
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedClasses

/-!
# Chains of two colours that lose the largest degree

Let `M` be a Levi subgroup of a reductive group `G` and let two colours act in turn on bundles of
`G`, with bounded poles in the representation whose highest line is a character of `M`. A chain
whose first and last bundle come from `M`, with degrees that differ by the sum of the bounds, comes
from `M` if the kernels of both colours do not vanish at it.

## Main results

* `MainEquivalence.not_mem_pointsOff_of_laterPart`: chains whose later part reduces.
* `MainEquivalence.vanishesAt_pair_of_mem_pointsOff`: the kernels vanish at chains without a lift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke ModuleOperation SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre
  SatakeTheory.Tori SatakeTheory.Parabolic PositiveGradedBialgebra LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductSnd)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open scoped TensorProduct

namespace MainEquivalence

section Parts

/-- A map of operations before which no colour acts keeps the start. -/
theorem inputs_start_lift {α β ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ} (h : α = ρ) (h' : β = σ)
    {f : α ⟶ β} (hf : f = eqToHom h ≫ o ≫ eqToHom h'.symm)
    (ho : GlobalCut.start ρ = (GlobalCut.start σ).lift o) :
    ((GlobalCut.start β).lift f).1.inputs = ∅ := by
  subst h h'
  obtain rfl : f = o := by simpa using hf
  exact congrArg (·.1.inputs) ho.symm

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.Smooth k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))} {ρ σ σ' : ModuleOperation.{u + 1}}
  {o : ρ ⟶ σ'} {o' : ρ ⟶ σ} {N : GlobalNode σ} {b : (curveLifts i o).obj}
  {b' : (curveLifts i (toLastPart σ)).obj} {e : b.fst.1.chain ⟶ b'.fst.1.chain}
  {g : b.snd.1.chain ⟶ b'.snd.1.chain}

/-- **A chain whose later part reduces** to the group of the lift of its first and its last bundle
comes from a chain of this group. -/
theorem not_mem_pointsOff_of_laterPart (hφ : IsIntegralHom (isogenyHom φ).left)
    (ho : GlobalCut.start ρ = (GlobalCut.start σ').lift o) (ho' : IsNodeExtension o')
    (hN : IsLeastOverStart o' N) (hσ : (actingInputs σ).Subsingleton)
    (hb : IsField b.fst.1.chain.algebra)
    (h : ReducesAlong (lastAlong b') (liftedModification b')) (he : IsIso (GlobalChain.Hom.map e))
    (he' : GlobalChain.Hom.operation e = eqToHom b.fst.2 ≫ o' ≫ eqToHom b'.fst.2.symm)
    (hg : IsIso (GlobalChain.Hom.map g))
    (hg' : Function.Surjective (labelMap (GlobalChain.Hom.operation g)))
    (h₀ : e ≫ RootedGlobalChain.Hom.chain (curveOuterMap b') =
      RootedGlobalChain.Hom.chain (curveOuterMap b) ≫ (globalChainFunctor φ X).map g) :
    b ∉ pointsOff (toCurveLifts i o) := by
  obtain ⟨R, f, χ, hχ, hχ', hf⟩ := exists_curveChain_of_reducesAlong hσ b' h
  have hf' : IsIso (GlobalChain.Hom.map f) :=
    have h : IsIso (GlobalChain.Hom.map χ ≫
        GlobalChain.Hom.map ((globalChainFunctor φ X).map f)) :=
      (congrArg (IsIso <| GlobalChain.Hom.map ·) hf).mpr (isIso_map_curveOuterMap i b')
    IsIso.of_isIso_comp_left (GlobalChain.Hom.map χ)
      (GlobalChain.Hom.map ((globalChainFunctor φ X).map f))
  have hfl : Function.Surjective (labelMap (GlobalChain.Hom.operation f)) := by
    have h := (congrArg (· ≫ GlobalChain.Hom.operation f) hχ.symm).trans
      ((congrArg GlobalChain.Hom.operation hf).trans (operation_curveOuterMap i b'))
    exact surjective_labelMap_of_lastPart (operation_eq R) b'.snd.2.symm
      (((eqToHom_comp_iff _ _ _).1 h).trans (eqToHom_trans_assoc _ _ _))
  have ht : IsIso (GlobalChain.Hom.map (e ≫ χ)) :=
    @IsIso.comp_isIso _ _ _ _ _ (GlobalChain.Hom.map e) (GlobalChain.Hom.map χ) he hχ'
  have ht' : GlobalChain.Hom.operation (e ≫ χ) =
      eqToHom b.fst.2 ≫ o' ≫ eqToHom (operation_eq R).symm :=
    (congrArg₂ (· ≫ ·) he' hχ).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))))
  obtain ⟨P, hP, c, ψ, hψ, hψ', hc⟩ := exists_curveChain_of_parts (A := b.fst.1.chain)
    (Q := b.snd.1.chain) hφ ho' hN b.fst.2 hb R (e ≫ χ) ht ht'
    (RootedGlobalChain.Hom.chain (curveOuterMap b))
    (isIso_map_curveOuterMap i b)
    (inputs_start_lift b.fst.2 b.snd.2 (operation_curveOuterMap i b) ho) f hf' hfl g hg hg'
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) hf).trans h₀))
  have := hb.nontrivial
  exact not_mem_pointsOff_of_curveChain i (CommAlgCat.algEquivOfIso
    (asIso (GlobalChain.Hom.map ψ))).symm.toEquiv.nontrivial hP c ψ hψ hψ' hc

end Parts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod.{u, u} k H}
  {χ : Λ} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (D : BorelTorus k H Λ)
  (hl : D.IsDominant l)
  (hχ : ∀ α ∈ D.positiveRoots, ∀ c, D.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace D.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace D.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace D.torus V ν ≠ ⊥ → l ν < l χ)
  -- the Levi subgroup, up to isomorphism
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.Smooth k H'] {π : H →ₐc[k] H'}
  (hπ : Function.Surjective π) (hker : RingHom.ker π = fixedIdeal (innerAction D.torus) l)
  {W : FDComod.{u, u} k H'} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] π (FDComod.coeffMap V ξ v))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H'))} {L₂ : StackLine (bunStack X (hopfGroup k H))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X π)))
  -- two colours that act in turn
  {n r t s : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q}
  {e : Fin (t + 1) → Fin s} {ν₁ : Fin (n + 1) → ℤ} {ν₂ : Fin (r + 1) → ℤ} {p₁ p₂ : Fin s → ℤ}
  (hp₁ : ∀ j, p₁ j = ∑ i with (e ∘ q ∘ leftLabel n r) i = j, ν₁ i)
  (hp₂ : ∀ j, p₂ j = ∑ i with (e ∘ q ∘ rightLabel n r) i = j, ν₂ i)
  {m : ℕ} (B : Module.Basis (Fin m) k V)
  {f₁ : SheafClasses (labelsActionFibre L₂ (e ∘ q ∘ leftLabel n r)).deRham}
  {f₂ : SheafClasses (labelsActionFibre L₂ (e ∘ q ∘ rightLabel n r)).deRham}
  (h₁ : HasKernelPoles p₁ (FDComod.coeff V B) f₁) (h₂ : HasKernelPoles p₂ (FDComod.coeff V B) f₂)

include hH hl hχ hv hξv hξ hlt hπ hker hW₁ hW hp₁ hp₂ h₁ h₂

/-- **A chain that loses the largest degree** lifts, over an algebraically closed field, if the
kernels of both colours do not vanish. -/
theorem not_mem_pointsOff_of_kernelPoles
    {b : (curveLifts i (toJoinAction (pairJoin.{u} q hq) e)).obj} {F : Type u} [Field F]
    [IsAlgClosed F] (ε : b.fst.1.chain.algebra ≃+* F)
    (hf₁ : ¬ VanishesAt f₁ ((firstOfPair L₂ q hq e).obj b.fst))
    (hf₂ : ¬ VanishesAt f₂ ((laterOfPair L₂ q hq e).obj b.fst)) {d d' : ℤ}
    (hd : HasFibreDegree (((cutFunctor (finish _)).obj
      ((forgetCurveRoots L₁ _).obj b.snd)).torsor.associatedBundle W) d)
    (hd' : HasFibreDegree (((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L₁ _).obj b.snd)).torsor.associatedBundle W) d')
    (h : d' = d + ∑ i, ν₁ i + ∑ i, ν₂ i) :
    b ∉ pointsOff (toCurveLifts i (toJoinAction (pairJoin q hq) e)) := by
  have hK : IsField b.fst.1.chain.algebra := ε.toMulEquiv.isField (Field.toIsField F)
  let σ := mapOperation (colourAction.{u + 1} r (e ∘ q ∘ rightLabel n r))
  let o := secondOfPair.{u} q hq e
  let l' := toLastPart (mapOperation (colourAction.{u + 1} t e))
  -- the later part of the chain
  obtain ⟨ι, hι, h₀⟩ := exists_curveLift_iso i ((comp_toLastPart
    (o := toJoinAction (pairJoin q hq) e) rfl).trans (comp_toLastPart (o := o) rfl).symm) b
  let b' : (curveLifts i (toLastPart σ)).obj :=
    ⟨(rootedCurveTransport L₂ o).obj b.fst, (rootedCurveTransport L₁ l').obj b.snd, ι, hι⟩
  let a := (forgetCurveRoots L₂ _).obj b.fst
  let e' : a.1 ⟶ b'.fst.1.chain := RootedGlobalChain.Hom.chain (toTransport L₂ o b.fst)
  let g : b.snd.1.chain ⟶ b'.snd.1.chain :=
    RootedGlobalChain.Hom.chain (toTransport L₁ l' b.snd)
  have h₀' : e' ≫ RootedGlobalChain.Hom.chain (curveOuterMap b') =
      RootedGlobalChain.Hom.chain (curveOuterMap b) ≫ (globalChainFunctor π X).map g :=
    congrArg RootedGlobalChain.Hom.chain h₀
  have he : IsIso (GlobalChain.Hom.map e') :=
    isIso_of_eqToHom_map (map_algebra_transportHom L₂ o b.fst)
  have he' : GlobalChain.Hom.operation e' = eqToHom b.fst.2 ≫ o ≫ eqToHom b'.fst.2.symm :=
    congrArg Prod.fst (map_transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) o _)
  have hg : Function.Surjective (labelMap (GlobalChain.Hom.operation g)) :=
    surjective_labelMap_of_lastPart b.snd.2 b'.snd.2.symm (congrArg Prod.fst
      (map_transportHom (rootedCurveBase L₁) (rootedCurveBase_exists_lift L₁) l' b.snd))
  -- the poles of the two steps
  have hb' : IsField ((labelsActionFibre L₂ _).p.obj ((laterOfPair L₂ q hq e).obj b.fst)) :=
    ((laterOfPair L₂ q hq e).w_obj b.fst).symm ▸ hK
  obtain ⟨I, _, j, hj, hj', k₁, k₂, hN, hP₁⟩ :=
    h₁.exists_firstStep (FDComod.isComatrix_coeff V B) (z := b.fst) hK hf₁
  have hP₂ : HasPolesLE (fun t ↦ p₂ (stepLabel (reachedNode σ) _ t)) (FDComod.coeff V B)
    (liftedModification b').off := h₂ hb' hf₂ (y := outerSlice b') rfl
  have hs₁ : ∑ i, p₁ (j i) = ∑ i, ν₁ i := by
    classical
    have h₁ : Finset.univ.map ⟨j, hj⟩ = Finset.univ.image (e ∘ q ∘ leftLabel n r) :=
      Finset.coe_injective (by simpa [Function.comp_def] using hj')
    rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem
      (e ∘ q ∘ leftLabel n r) (Finset.mem_univ i)) ν₁, ← h₁, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => hp₁ _
  have hs₂ : ∑ t, p₂ (stepLabel (reachedNode σ) ((forgetCurveRoots L₂ _).obj
      ((curveFibreMap i _).obj b'.snd)) t) = ∑ i, ν₂ i :=
    (sum_stepLabel _ _ p₂).trans (finsum_reachedNode_colourAction hp₂)
  -- the cuts of the chain
  have hs : GlobalCut.start (jointAction (pairJoin q hq) e) =
      (GlobalCut.start _).lift (toJoinAction (pairJoin.{u} q hq) e) := start_eq_lift _ fun _ => rfl
  have hc₀ : (cutAt a (GlobalCut.start _)).1 ≤ (cutAt ((forgetCurveRoots L₁ _).obj b.snd)
      (GlobalCut.start _)).1.lift (outerHom b).operation :=
    wholeStart_le_lift (a := a) (b := (forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj b.snd))
      (outerHom b) (operation_curveOuterMap i b) (congrArg Subtype.val hs).le
  have hc₁ : (cutAt a ((GlobalCut.start _).lift o)).1 ≤ (cutAt ((forgetCurveRoots L₂ _).obj b'.fst)
      (GlobalCut.start σ)).1.lift (GlobalChain.Hom.operation e') :=
    (congrArg Subtype.val (cutAt_toTransport L₂ rfl b.fst)).le
  have hc₂ : (cutAt ((forgetCurveRoots L₁ _).obj b.snd) (finish _)).1 ≤
      (cutAt ((forgetCurveRoots L₁ _).obj b'.snd) (GlobalCut.start _)).1.lift
        (GlobalChain.Hom.operation g) :=
    (congrArg Subtype.val (cutAt_toTransport L₁ (start_lift_toLastPart _).symm b.snd)).le
  have hσ : (actingInputs σ).Subsingleton := by
    obtain ⟨a, ha, -⟩ := (isStep_colourAction.{u} (e ∘ q ∘ rightLabel n r)).exists_actingInputs
    exact ha ▸ Set.subsingleton_singleton
  refine not_mem_pointsOff_of_laterPart
    (IsIntegralHom.SpecMap_iff.2 (RingHom.isIntegral_of_surjective _ hπ)) hs
    (isNodeExtension_secondOfPair q hq e) (isLeastOverStart_secondOfPair q hq e) hσ hK ?_ he he'
    (isIso_of_eqToHom_map (map_algebra_transportHom L₁ l' b.snd)) hg h₀'
  exact reducesAlong_liftedModification hH D hl hχ hv hξv hξ hlt hπ hker hW₁ hW (b := b) (b' := b')
    (e := e') (g := g) hg (surjective_labelMap_eqToHom_comp _ _ he' Function.surjective_id) h₀' ε
    hc₀ hc₁ (N := nodeAt a (offNode j)) (f := fun i => labelAt a (j i))
    (k₂.trans (GlobalNode.lift_id _).le) (k₁.trans (GlobalNode.lift_id _).le)
    (nodeAt_punctured_subset a subset_rfl) B hP₂ hP₁
    (hasFibreDegree_of_mapOver (GlobalChain.cutMap g hc₂).torsor hd) hd'
    (by rw [hs₁, hs₂, h, add_right_comm])

/-- **The kernels of two colours vanish** at the chains over fields that lose the largest degree and
do not lift. -/
theorem vanishesAt_pair_of_mem_pointsOff {L R : StackLine (bunStack X (hopfGroup k H'))}
    {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X π))}
    {b : (curveLifts i (toJoinAction (pairJoin.{u} q hq) e)).obj}
    (hb : b ∈ pointsOff (toCurveLifts i (toJoinAction (pairJoin q hq) e)))
    (hb' : IsField ((curveLifts i (toJoinAction (pairJoin q hq) e)).p.obj b))
    {z : (labelsActionFibre L e).obj} (hz : losesDegree L e W (∑ i, ν₁ i + ∑ i, ν₂ i) z)
    (m : b.snd ≅ (twistedFibre (StackLine.Iso.refl _) _).obj z) :
    VanishesAt (pullbackClass (deRhamMap (firstOfPair L₂ q hq e)) f₁ *
      pullbackClass (deRhamMap (laterOfPair L₂ q hq e)) f₂) b.fst := by
  by_contra hne
  obtain ⟨F, _, _, _, b₁, ⟨φ⟩, ⟨ε⟩⟩ := exists_extension_isAlgClosed hb'
  have hz' : IsField ((labelsActionFibre L e).p.obj z) :=
    (CommAlgCat.algEquivOfIso ((rootedCurveFibre (L.tensor (R.tensor R)) _).p.mapIso
      m)).symm.toMulEquiv.isField
        ((fiberProductSnd (rootedCurveTransport L₂ _) (curveFibreMap i _)).w_obj b ▸ hb')
  have key {E : BunPoint X (hopfGroup k H')} (hE : IsField E.algebra) :
      ∃ q, HasFibreDegree (E.torsor.associatedBundle W) q := by
    have := hE.isDomain
    exact exists_hasFibreDegree_of_isDomain (R := E.algebra)
      (StatementNotions.isInvertible_of_rank_one
        (hW₁ ▸ E.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W))
  obtain ⟨d, hd⟩ := key (E := ((labelsLast L e).obj z).fst.point) hz'
  obtain ⟨d', hd'⟩ := key (E := ((labelsFirst L e).obj z).fst.point) hz'
  let ψ : (forgetCurveRoots L _).obj z ⟶ (forgetCurveRoots (L.tensor (R.tensor R)) _).obj b₁.snd :=
    (forgetCurveRoots (L.tensor (R.tensor R)) _).map (m.inv ≫ φ.snd)
  refine not_mem_pointsOff_of_kernelPoles hH D hl hχ hv hξv hξ hlt hπ hker hW₁ hW i hp₁ hp₂ B h₁ h₂
    (CommAlgCat.algEquivOfIso ε).toRingEquiv (fun h => hne ?_) (fun h => hne ?_)
    (hasFibreDegree_of_mapOver ((cutFunctor (finish _)).map ψ).torsor hd)
    (hasFibreDegree_of_mapOver ((cutFunctor (GlobalCut.start _)).map ψ).torsor hd')
    (((losesDegree_iff hW₁ hz' hd hd').1 hz).trans (add_assoc _ _ _).symm)
    (mem_pointsOff_of_hom φ hb)
  · exact (VanishesAt.mul ((vanishesAt_pullbackClass_iff _).2 h) _).of_hom φ.fst
  · rw [mul_comm]
    exact (VanishesAt.mul ((vanishesAt_pullbackClass_iff _).2 h) _).of_hom φ.fst

end MainEquivalence
