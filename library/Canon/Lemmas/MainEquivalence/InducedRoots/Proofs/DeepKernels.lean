import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.BoundedColours
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviParts
import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.DeepActions
import Canon.Lemmas.MainEquivalence.DeepBundles.StackMaps
import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepTypes
import Canon.Lemmas.MainEquivalence.HighestParts.DualBorels
import Canon.Lemmas.MainEquivalence.HighestParts.SatakeBorels
import Canon.Lemmas.MainEquivalence.InducedRoots.ClosedSubgroups
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ProportionalLosses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelSections

/-!
# Kernels at chains that end at deep bundles of a Levi subgroup

Let `M` be a maximal Levi subgroup of a group, and let representations of the dual group have
weights for which there is room between the deep types `N` and `N + d`.  Their colour acts on a
sheaf that vanishes at the bundles below the type `N + d`.  At the chains that end at a bundle of
`M` of type `N`, only those chains for `M` count that lose the degree between the types.

## Main result

* `MainEquivalence.eventually_vanishesAt_of_mem_pointsOff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet Filter
open ClassicalLanglands CurveField DerivedGeometry HopfAlgebra LanglandsStatement SatakeTheory
open SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.Parabolic SatakeTheory.Tori
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.Prestack
open LanglandsTheory hiding pointDisc
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {F : Type u} [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {n : b.support → ℕ} {V : ∀ i : b.support, D.FundamentalRep b i (n i)}
  (R : RootDecomposition P.torus D.P) {τ : H →ₐc[k] AddMonoidAlgebra k Λ} (hτ : D.torus = τ)
  (hD : D.torus = P.torus) {μ : Module.Dual ℤ Λ} {q : Λ →+ ℤ}
  {j₀ : b.support} (hj₀ : μ (D.P.root j₀) < 0)
  (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (D.P.root j) = 0)
  (β : CellDatum.DeepTypes V q μ.toAddMonoidHom j₀)
  -- the Levi subgroup
  {L' Q : StackLine (bunStack X (hopfGroup k (H ⧸ fixedIdeal (innerAction τ) μ.toAddMonoidHom)))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  (i : StackLine.Iso (L'.tensor (Q.tensor Q)) (L.pullback (bunHopfMap X
    (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction τ) μ.toAddMonoidHom)))))
  {W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction τ) μ.toAddMonoidHom)}
  (hW : Module.finrank k W = 1)
  {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction τ) μ.toAddMonoidHom) Λ}
  (hP' : P'.torus.comp (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction τ) μ.toAddMonoidHom)) = τ) {ω : Λ}
  (hW' : FDComod.weightSpace P'.torus W ω = ⊤)
  (hω : ∃ a b : ℕ, a ≠ 0 ∧ a • ω = b • (V j₀).weight 0)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hl : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hG hGd hdual hη hS hψ hδ R hD hj₀ hj₀' hW hP' hW' hω

/-- **Colours at deep bundles of a Levi subgroup** act by the chains for this subgroup that lose the
degree between the types, if there is room for their weights. -/
theorem eventually_vanishesAt_of_mem_pointsOff :
    ∀ᶠ N in atTop, ∀ {d n s : ℕ} {e : Fin (n + 1) → Fin s} {U : Labels.{u} n → FDComod.{u, u} k Hd}
      {v : Labels.{u} n → SheafClasses BG}
      (_ : ∀ a, IsRepresentationClass η (degreeZero (U a)) (v a))
      {f : SheafClasses (labelsActionFibre L e).deRham}
      (_ : IsActionKernelClass S hl e (∏ a, pullbackClass (Tori.entryValue X BG a) (v a)) f)
      {p : b.support → Labels.{u} n → ℤ}
      (_ : ∀ i a, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
        (Module.Dual.eval ℤ Λ ((V i).weight 0)).toAddMonoidHom).comp Pd.torus) (p i a)
          (U a).toComod)
      (_ : ∀ i, β.type N i + ∑ a, p i a ≤ β.type (N + d) i)
      {t : SheafClasses (rootedTuples L s).deRham}
      (_ : ∀ E : (rootedTuples L s).obj, IsField ((rootedTuples L s).p.obj E) →
        β.below C δ (genus k F) (N + d) E.fst.point → VanishesAt t E),
      ∀ z ∈ pointsOff ((losesDegreeι L' e W (-(d * μ ω))).comp (twistedLifts i _)),
        IsField ((curveLifts i (toLastPart _)).p.obj z) →
        β.leviPart C δ (genus k F) N hτ (lastLift z) →
          VanishesAt f z.fst ∨ VanishesAt t ((labelsFirst L e).obj z.fst) := by
  classical
  subst hτ
  have hL := (leftFibrations_chains (X := X) hG).1
  obtain ⟨Qd, hQt, hQ⟩ := exists_isDual_toPinning hG hGd hdual R b
  have hS' := isSatakeMap_of_isDual hG hGd hdual hQ rfl hQt hS
  have hb := (show RootDecomposition (R.toBorelTorus P.isMaximalTorus b).torus D.P from
    R).positiveRoots_eq (b := b) rfl
  have hJ (j : b.support) (hj : j ≠ j₀) : μ (D.P.root j) = 0 :=
    hj₀' j j.2 fun h ↦ hj (Subtype.ext h)
  have hc := CellDatum.HasLeviType.isComatrix_mk (V := V) (J := {j₀}) (l := μ.toAddMonoidHom)
    (by rintro _ rfl; exact hj₀) (fun j hj ↦ hJ j hj) (Set.mem_singleton j₀)
  -- the characters of the Levi subgroup
  let g₀ : GroupLike k (H ⧸ fixedIdeal (innerAction D.torus) μ.toAddMonoidHom) :=
    ⟨Ideal.Quotient.mk _ ((V j₀).c 0 0), (hc.2 0 0).trans (if_pos rfl),
      (hc.1 0 0).trans (Fin.sum_univ_one _)⟩
  obtain ⟨x, hx, hxW⟩ := exists_coact_eq_of_finrank_eq_one hW
  let g : GroupLike k (H ⧸ fixedIdeal (innerAction D.torus) μ.toAddMonoidHom) := ⟨x, hx⟩
  obtain ⟨a, a₀, ha, haω⟩ := hω
  have hM : IsReductive k (H ⧸ fixedIdeal (innerAction D.torus) μ.toAddMonoidHom) :=
    hD ▸ isReductive_fixed R μ.toAddMonoidHom
  have hg : g ^ a = g₀ ^ a₀ := by
    have h₁ : P'.torus (g : H ⧸ _) = .single ω 1 := torus_eq_single hW hW' hxW
    have h₂ : P'.torus (g₀ : H ⧸ _) = .single ((V j₀).weight 0) 1 :=
      (DFunLike.congr_fun hP' ((V j₀).c 0 0)).trans (((V j₀).torus_c 0 0).trans (if_pos rfl))
    refine GroupLike.ext (P'.eq_of_isGroupLikeElem hM (g ^ a).2 (g₀ ^ a₀).2 ?_)
    rw [GroupLike.val_pow, GroupLike.val_pow, map_pow, map_pow, h₁, h₂,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, haω, one_pow, one_pow]
  let W₀ := FDComod.characterObj _ g₀.2
  obtain ⟨N, hN⟩ := CellDatum.exists_forall_vanishesAt_of_mem_pointsOff (C := C) V hψ hδ
    (κ := Fin.elim0) (χ := Fin.elim0) (fun a ↦ a.elim0) (fun a ↦ a.elim0) hG
    (P := R.toBorelTorus P.isMaximalTorus b) hD hb (l := μ.toAddMonoidHom) hj₀ hJ i (W := W₀)
    (Module.finrank_self k) (fun _ ↦ rfl) hL hl
  refine (β.eventually_le_sum N).mono fun m hm d n s e U v hv f hf₀ p hp hpθ t ht z hz hf hdeep ↦ ?_
  obtain ⟨O, v₀, hv₀, hO, h₀, rfl⟩ := hf₀.exists_section
  -- the room at one label
  let c : ℤ := β.type (m + d) j₀ - (β.type m j₀ + ∑ a, p j₀ a)
  have hc₀ : 0 ≤ c := sub_nonneg.2 (hpθ j₀)
  let ν (i : b.support) (a : Labels.{u} n) : ℤ := p i a + if i = j₀ ∧ a = ⟨0⟩ then c else 0
  have hpν (i a) : p i a ≤ ν i a := by
    simp only [ν]
    split_ifs <;> omega
  have hν (i a) : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ ((V i).weight 0)).toAddMonoidHom).comp Qd.torus) (ν i a)
        (U a).toComod := by
    rw [hQt]
    exact hasWeightsLE_comp_iff.2 fun κ hκ ↦
      hasWeightsLE_comp_iff.1 (hp i a) κ ((hpν i a).trans_lt hκ)
  have hνj (i) (hi : i ≠ j₀) : ∑ a, ν i a = ∑ a, p i a := by simp [ν, hi]
  have hν₀ : β.type m j₀ + ∑ a, ν j₀ a = β.type (m + d) j₀ := by
    simp only [ν, true_and, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega
  have hsum (i) : ∑ a : Fin (n + 1), ν i ⟨a⟩ = ∑ a, ν i a :=
    (Equiv.ulift.sum_comp fun a : Fin (n + 1) ↦ ν i ⟨a⟩).symm
  refine hN (β.type m) (fun a : Fin 0 ↦ q (a.elim0 : Λ) - m * μ.toAddMonoidHom a.elim0) hm
    (ν := fun i a ↦ ν i ⟨a⟩) (fun j K _ _ a f ha p q ↦ ?_) (β.bound (m + d)) ?_ (fun j hj ↦ ?_) ht z
      ?_ hf ?_
  · refine hasMovesLE_of_mem_closure ?_ ((V j).mem_closure_coeffMap hG
      (T := R.toBorelTorus P.isMaximalTorus b) hD hb p q)
    rintro _ ⟨W, κ, hW, hκ, hle, ξ, x, rfl⟩
    exact hasMovesLE_of_not_vanishesAt hG hGd hQ hη hS' hle hκ hv hO (hν j) h₀ f ha ξ x
  · rw [hsum, hν₀]
    simp [CellDatum.DeepTypes.bound]
  · rw [hsum, hνj j hj]
    simpa [CellDatum.DeepTypes.bound, hj] using hpθ j
  · intro y hy
    refine ⟨fun φ ↦ (hz ⟨y.obj, ?_⟩ hy).false φ⟩
    refine losesDegree_of_pow_eq hW hxW (Module.finrank_self k) (W' := W₀) (g := g) (g' := g₀)
      (fun _ ↦ rfl) hy ha hg ?_ y.property
    have h₁ : (a : ℤ) * μ ω = a₀ * μ ((V j₀).weight 0) := by
      simpa using congrArg μ haω
    have h₂ : ∑ a, ν j₀ a = -(d * μ ((V j₀).weight 0)) := by
      have h := hν₀
      simp only [CellDatum.DeepTypes.type, β.room_self, Nat.cast_add] at h
      have h' : μ.toAddMonoidHom ((V j₀).weight 0) = μ ((V j₀).weight 0) := rfl
      rw [h'] at h
      linarith
    rw [hsum, h₂]
    linear_combination (-d : ℤ) * h₁
  · rintro _ rfl
    have h : β.levi C δ (genus k F) m Fin.elim0 Fin.elim0 (lastLift z) := hdeep
    obtain ⟨α⟩ := nonempty_bunStackMap_comp_iso X (leviToParabolic_parabolicInclusion
      (innerAction D.torus) μ.toAddMonoidHom)
    let v : (BunPicard.inducedFunctor X (leviInclusion (innerAction D.torus)
      μ.toAddMonoidHom)).obj (lastLift z) ⟶ leviBundle (lastLift z) := α.inv.toNatTrans.app _
    exact ⟨h.1, h.2.of_hom (fun a ↦ a.elim0) ((restriction C _).hom (restriction C _) v)⟩

end MainEquivalence

end
