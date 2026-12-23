import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedSquares
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingFirst
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ExtremalTurns
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedTurns
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingSteps
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RelabelledLifts

/-!
# Kernels of two colours off the chains that lose given degrees

Let `M` be a Levi subgroup of a reductive group `G`, and let two colours act in turn.  If the
kernels for `M` vanish at the chains that do not lose given degrees, their product vanishes off the
chains for which each colour loses its degree.  If the kernels for `G` have poles of at most these
orders, their product vanishes at all other chains for `G` whose ends come from a chain for `M` that
loses the sum.

## Main results

* `MainEquivalence.vanishesAt_turn_of_not_losesTurn`: the kernels for `M`.
* `MainEquivalence.vanishesAt_turn_of_mem_pointsOff`: the kernels for `G`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor
  LanglandsStatement.HeckeActionOperad SatakeTheory.Parabolic
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open scoped TensorProduct

namespace MainEquivalence

section Operations

variable {C : FactorisationOperad.{u + 1}} {n : ℕ} (s : C ⟶ (heckeObject n).points)

/-- Joined colours act at all labels of the module with the same nodes. -/
theorem isNodeBijective_toJointAction : IsNodeBijective (toJointAction s) :=
  isNodeBijective_of_kept (toJointAction s) rfl (fun _ => rfl) fun x _ =>
    isKeptColour_relabelModule (P := C) Fin.elim0 x

variable (n) in
/-- A colour acts at all labels of the module with the same nodes. -/
theorem isNodeBijective_toWholeAction : IsNodeBijective (toWholeAction.{u} n) :=
  isNodeBijective_of_kept (toWholeAction n) rfl (fun _ => rfl) fun x _ =>
    isKeptColour_relabelModule (P := (heckeObject n).points) Fin.elim0 x

/-- Colours are joined before or after they act at all labels. -/
theorem toOneStep_comp_toWholeAction :
    toOneStep s ≫ toWholeAction n = toJointAction s ≫ toJoinAction s id :=
  InfinityCat.Operation.Hom.ext (relabelModule_comp_ofPoints s Fin.elim0).symm rfl

end Operations

section Losses

variable {k H H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {n r t : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q}
  {W : FDComod.{u, u} k H} {v w : ℤ}

/-- **The kernels of two colours vanish** unless each of them loses its degree, if those of the
colours do. -/
theorem vanishesAt_turn_of_not_losesTurn [CharZero k]
    {g₁ : SheafClasses (labelsActionFibre L (q ∘ leftLabel n r)).deRham}
    {g₂ : SheafClasses (labelsActionFibre L (q ∘ rightLabel n r)).deRham}
    (h₁ : ∀ x, ¬ losesDegree L _ W v x → IsField ((labelsActionFibre L _).p.obj x) →
      VanishesAt g₁ x)
    (h₂ : ∀ x, ¬ losesDegree L _ W w x → IsField ((labelsActionFibre L _).p.obj x) →
      VanishesAt g₂ x)
    (c : (rootedCurveFibre L (joinedAction (pairJoin.{u} q hq))).obj)
    (hc : ¬ losesTurn L q hq W v w c)
    (hc' : IsField ((rootedCurveFibre L (joinedAction (pairJoin.{u} q hq))).p.obj c)) :
    VanishesAt (pullbackClass (deRhamMap (turnTransport L q hq))
      (pullbackClass (deRhamMap (firstOfPair L q hq id)) g₁ *
        pullbackClass (deRhamMap (laterOfPair L q hq id)) g₂)) c := by
  have hz : IsField ((pairFibre L q hq id).p.obj ((turnTransport L q hq).obj c)) :=
    ((turnTransport L q hq).w_obj c).symm ▸ hc'
  refine (vanishesAt_pullbackClass_iff _).2 ?_
  obtain h | h := not_and_or.1 hc
  · exact VanishesAt.mul ((vanishesAt_pullbackClass_iff (firstOfPair L q hq id)).2
      (h₁ _ h (((firstOfPair L q hq id).w_obj _).symm ▸ hz))) _
  · rw [mul_comm]
    exact VanishesAt.mul ((vanishesAt_pullbackClass_iff (laterOfPair L q hq id)).2
      (h₂ _ h (((laterOfPair L q hq id).w_obj _).symm ▸ hz))) _

omit [IsAlgClosed k] in
/-- The join of a chain that is over a chain that loses a degree loses it. -/
theorem losesDegree_joinOfPair {c : (curveLifts i (toOneStep (pairJoin.{u} q hq))).obj}
    {b : (rootedCurveFibre L (mapOperation (heckeMap.{u + 1} t))).obj} (hb : losesStep L t W w b)
    (m : (twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R))) _).obj b ⟶ c.snd)
    {z : (rootedCurveFibre L (joinedAction (pairJoin.{u} q hq))).obj}
    (m' : c ⟶ (toCurveLifts i (toOneStep (pairJoin.{u} q hq))).obj
      ((twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R))) _).obj z)) :
    losesDegree L id W w ((joinOfPair L q hq id).obj ((turnTransport L q hq).obj z)) := by
  let o := toOneStep (pairJoin.{u} q hq)
  obtain ⟨f, -⟩ := ((isPointEquivalence_twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R)))
    (mapOperation (heckeMap.{u + 1} t))).1 b ((rootedCurveTransport L o).obj z)).2
      (m ≫ m'.snd ≫ (twistedPart i o).toNatTrans.app z)
  exact losesDegree.of_hom L id W w ((transportSquare (hlift := rootedCurveBase_exists_lift L)
    (hfac := rootedCurveBase_existsUnique_factor L) (toOneStep_comp_toWholeAction
      (pairJoin.{u} q hq))).toNatTrans.app z) (losesStep.of_hom f hb)

end Losses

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
  {L R : StackLine (bunStack X (hopfGroup k H'))} {L₂ : StackLine (bunStack X (hopfGroup k H))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X π)))
  -- two colours that act in turn
  {n r t : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q}
  {ν₁ : Fin (n + 1) → ℤ} {ν₂ : Fin (r + 1) → ℤ} {m : ℕ} (B : Module.Basis (Fin m) k V)
  {f₁ : SheafClasses (labelsActionFibre L₂ (q ∘ leftLabel n r)).deRham}
  {f₂ : SheafClasses (labelsActionFibre L₂ (q ∘ rightLabel n r)).deRham}
  (h₁ : HasKernelPoles (fun j ↦ ∑ i with (q ∘ leftLabel n r) i = j, ν₁ i) (FDComod.coeff V B) f₁)
  (h₂ : HasKernelPoles (fun j ↦ ∑ i with (q ∘ rightLabel n r) i = j, ν₂ i) (FDComod.coeff V B) f₂)

include hH hl hχ hv hξv hξ hlt hπ hker hW₁ hW h₁ h₂

/-- **The kernels of two colours vanish** at the chains over fields that lose the largest degree,
unless they come from chains for the Levi subgroup of which each loses its degree. -/
theorem vanishesAt_turn_of_mem_pointsOff
    {c : (curveLifts i (toOneStep (pairJoin.{u} q hq))).obj}
    (hc : c ∈ pointsOff ((restrictPointsι _ (losesTurn L q hq W (∑ i, ν₁ i) (∑ i, ν₂ i))
      losesTurn.of_hom).comp ((twistedFibre (StackLine.Iso.refl _) _).comp
        (toCurveLifts i (toOneStep (pairJoin q hq))))))
    (hc' : IsField ((curveLifts i (toOneStep (pairJoin q hq))).p.obj c))
    (hb : ∃ b, losesStep L t W (∑ i, ν₁ i + ∑ i, ν₂ i) b ∧
      Nonempty ((twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R))) _).obj b ⟶ c.snd)) :
    VanishesAt (pullbackClass (deRhamMap (turnTransport L₂ q hq))
      (pullbackClass (deRhamMap (firstOfPair L₂ q hq id)) f₁ *
        pullbackClass (deRhamMap (laterOfPair L₂ q hq id)) f₂)) c.fst := by
  obtain ⟨b, hb, ⟨μ⟩⟩ := hb
  refine (vanishesAt_pullbackClass_iff _).2 ?_
  by_cases hz : ∃ z, IsField ((rootedCurveFibre L (joinedAction (pairJoin.{u} q hq))).p.obj z) ∧
    Nonempty (c ⟶ (toCurveLifts i (toOneStep (pairJoin.{u} q hq))).obj
      ((twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R))) _).obj z))
  · obtain ⟨z, hz, ⟨g⟩⟩ := hz
    let z' := (turnTransport L q hq).obj z
    have hz' : IsField ((pairFibre L q hq id).p.obj z') :=
      ((turnTransport L q hq).w_obj z).symm ▸ hz
    obtain ⟨a, b', ha, hb', h⟩ := exists_losesDegree_pair L q hq id hW₁ hz'
    have hab := h _ (losesDegree_joinOfPair i hb μ g)
    have hne : ∑ i, ν₁ i < a ∨ ∑ i, ν₂ i < b' := by
      by_contra hn
      have e₁ : a = ∑ i, ν₁ i := by omega
      have e₂ : b' = ∑ i, ν₂ i := by omega
      exact (hc ⟨z, e₁ ▸ ha, e₂ ▸ hb'⟩ hz).false g
    have hv' : VanishesAt (pullbackClass (deRhamMap (firstOfPair L₂ q hq id)) f₁ *
        pullbackClass (deRhamMap (laterOfPair L₂ q hq id)) f₂) ((inducedFibre i _).obj z') := by
      obtain ⟨w, hw, -⟩ := finrank_eq_one_iff'.1 hW₁
      have hy := Submodule.mem_map_of_mem (f := (π : H →ₗ[k] H'))
        (FDComod.coeffSpan_eq_span_of_basis V B _ (FDComod.coact_basis V B) ▸
          FDComod.coeffMap_mem_coeffSpan V ξ v)
      rw [Submodule.map_span, ← Set.range_comp] at hy
      have hF {n : ℕ} {d : Fin (n + 1) → Fin (t + 1)} {ν : Fin (n + 1) → ℤ}
          {f : SheafClasses (labelsActionFibre L₂ d).deRham}
          (hf : HasKernelPoles (fun j ↦ ∑ i with d i = j, ν i) (FDComod.coeff V B) f)
          {x : (labelsActionFibre L d).obj} (hx : IsField ((labelsActionFibre L d).p.obj x)) {a : ℤ}
          (ha : losesDegree L d W a x) (hlt : ∑ i, ν i < a) :
          VanishesAt f ((inducedFibre i _).obj x) :=
        HasKernelPoles.vanishesAt_inducedFibre (ν := ν) (fun _ ↦ rfl) hW₁
          (g := ⟨_, isGroupLikeElem_of_coact_eq hw (hW w)⟩) hW hx ha i
            (FDComod.isComatrix_coeff V B) hy hf hlt
      obtain h | h := hne
      · obtain ⟨α⟩ := nonempty_firstOfPair_inducedFibre i q hq id
        have hx := hF h₁ (((firstOfPair L q hq id).w_obj z').symm ▸ hz') ha h
        exact VanishesAt.mul ((vanishesAt_pullbackClass_iff (firstOfPair L₂ q hq id)).2
          (hx.of_hom (α.toNatTrans.app z'))) _
      · have hx := hF h₂ (((laterOfPair L q hq id).w_obj z').symm ▸ hz') hb' h
        rw [mul_comm]
        exact VanishesAt.mul ((vanishesAt_pullbackClass_iff (laterOfPair L₂ q hq id)).2
          (hx.of_hom ((inducedTransport i (secondOfPair q hq id)).inv.toNatTrans.app z'))) _
    let κ : (turnTransport L₂ q hq).obj c.fst ⟶ (inducedFibre i _).obj z' :=
      (turnTransport L₂ q hq).map g.fst ≫
        (inducedTransport i (toJointAction (pairJoin.{u} q hq))).inv.toNatTrans.app z
    exact hv'.of_hom κ
  · obtain ⟨c', hc₁, e₁, e₂⟩ := exists_mem_pointsOff_toCurveLifts i
      (toOneStep_comp_toWholeAction (pairJoin.{u} q hq)) (isNodeBijective_toJointAction _)
      (isNodeBijective_toWholeAction _)
      (mem_pointsOff_toCurveLifts fun z hz' => ⟨fun g => hz ⟨z, hz', ⟨g⟩⟩⟩)
    have hf : IsField ((curveLifts i (toJoinAction (pairJoin.{u} q hq) id)).p.obj c') := by
      have h : (rootedCurveFibre L₂ _).p.obj c'.fst = (rootedCurveFibre L₂ _).p.obj c.fst :=
        (congrArg (rootedCurveFibre L₂ _).p.obj e₁).trans ((turnTransport L₂ q hq).w_obj c.fst)
      exact h ▸ hc'
    have hτ := isPointEquivalence_twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R)))
      (mapOperation (colourAction.{u + 1} t id))
    obtain ⟨z, ζ, hζ⟩ := hτ.2 c'.snd
    have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ ζ
      (R := (rootedCurveFibre (L.tensor (R.tensor R)) _).p.obj c'.snd)
    let τ := (PointArrows.transportAlong (rootedCurveBase_exists_lift L)
      (rootedCurveBase_existsUnique_factor L) (rootedCurveBase_exists_lift _)
      (rootedCurveBase_existsUnique_factor _) 
        (twistedChains (StackLine.Iso.refl (L.tensor (R.tensor R)))) rfl
          (toWholeAction.{u} t)).hom.toNatTrans.app b
    obtain ⟨g, -⟩ := (hτ.1 _ z).2
      (τ ≫ (rootedCurveTransport _ _).map μ ≫ eqToHom e₂.symm ≫ inv ζ)
    have key := vanishesAt_pair_of_mem_pointsOff hH D hl hχ hv hξv hξ hlt hπ hker hW₁ hW (e := id)
      (fun _ => rfl) (fun _ => rfl) B h₁ h₂ hc₁ hf (losesDegree.of_hom L id W _ g hb) (asIso ζ).symm
    exact e₁ ▸ key

end MainEquivalence

end
