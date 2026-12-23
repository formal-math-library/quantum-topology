/-
The deformed component of a crossing over the correspondence of its cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapLiftDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingLiftDiagram
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CapCupComponent

/-!
# The deformed component of a crossing over the correspondence of its cap

Two deformed chains in the direction `capInsert j a c` lie on the deformed component when their
members agree away from `j + 1` and `z - a e` maps the member `j + 2` into the member `j`.  This is
a flat deformation of the component: near a pair on it the shorter chain through both lifts to a
deformed chain in the direction `c`, and the two deformed caps over that lift make a pair on the
deformed component.

## Main definitions and results

* `KernelCalculus.CautisKamnitzer.deformedTurnRelation`: the relation.
* `KernelCalculus.CautisKamnitzer.isEquivariantRelation_deformedTurn`
* `KernelCalculus.CautisKamnitzer.deformedTurnFamily_flat`: it is flat and deforms the component.
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram Submodule Algebra.TensorProduct

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

variable {N n j : ℕ}

/-- **The deformed component over the correspondence of the cap**: a deformed crossing whose
member `j + 2` is mapped by `z - a e` into the member `j`. -/
def deformedTurnRelation (N n j : ℕ) (a : ℂ) : DeformedRelation (Fin 2 × Fin N) :=
  fun B _ _ e M L => deformedCrossingRelation N (n + 2) j B e M L ∧
    (M (j + 2)).map (capShift (algebraMap ℂ B a * e)) ≤ M j

variable (N n j) in
/-- The deformed component is equivariant. -/
theorem isEquivariantRelation_deformedTurn (a : ℂ) (hj : j ≤ n) :
    IsEquivariantRelation (N := N) (n + 2) (n + 2) (deformedTurnRelation N n j a) where
  map A B _ _ _ _ f e M L h := by
    refine ⟨(isEquivariantRelation_deformedCrossing N (n + 2) j).map A B f e M L h.1, ?_⟩
    rw [show algebraMap ℂ B a * f e = f.toRingHom (algebraMap ℂ A a * e) by simp,
      ← coordMap_map_capShift]
    exact coordMap_mono h.2
  scale A _ _ u x hu e M L h := by
    refine ⟨(isEquivariantRelation_deformedCrossing N (n + 2) j).scale A u x hu e M L h.1, ?_⟩
    rw [mul_left_comm]
    exact map_capShift_le_scale h.2 hu
  congr A _ _ e M M' L L' hM hL h :=
    ⟨(isEquivariantRelation_deformedCrossing N (n + 2) j).congr A e M M' L L' hM hL h.1, by
      rw [← hM (j + 2) (by omega), ← hM j (by omega)]; exact h.2⟩

section Middle

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]

/-- **Over a local ring a chain lifts to a deformed one** in every direction. -/
theorem exists_deformedChain_isFlatLift (hn : n < N) (c : Fin n → ℂ) (K : Chain A N n) :
    ∃ M : ℕ → Submodule A[ε] (Fin 2 × Fin N → A[ε]),
      IsDeformedChain n (deformationParam c ε) M ∧ ∀ k ≤ n, IsFlatLift (M k) (K.member k) := by
  obtain ⟨u, hu⟩ := exists_word_of_isLocalRing hn.le K
  have hK : IsStackFramed u hn.le K.member :=
    (isDeformedFramed_member (S := {stackFrame u hn.le}) fun s hs => by
      obtain rfl := Finset.mem_singleton.1 hs
      exact hu).isStackFramed (Finset.mem_singleton_self _)
  obtain ⟨t, ht⟩ := exists_hasStepCoords hK
  obtain ⟨M, hd, hf, hc⟩ :=
    exists_isDeformedChain (A := A[ε]) u hn c eps_mul_eps fun i => inl (t i)
  let π := fstHom ℂ A A
  have h0 : IsDeformedChain n (fun _ => (0 : A)) fun k => coordMap π.toRingHom (M k) := by
    have := hd.map_algHom π
    rwa [show π ε = 0 from fst_eps, show deformationParam c (0 : A) = fun _ => 0
      from funext fun k => deformationParam_zero c k] at this
  have hc' := hc.map π.toRingHom
  rw [show (π.toRingHom ∘ fun i => (inl (t i) : A[ε])) = t from funext fun _ => rfl] at hc'
  refine ⟨M, hd, fun k hk => ?_⟩
  obtain ⟨P, hP⟩ := hf k hk
  have he := h0.eq_of_hasStepCoords K.isDeformedChain_member (fun l hl => by
    obtain ⟨Q, hQ⟩ := hf l hl
    exact ⟨_, hQ.coordMap π.toRingHom⟩) hK hc' ht hk
  exact (show coordMap π.toRingHom (M k) = K.member k from he) ▸ IsFlatLift.of_isFrameMatrix hP

end Middle

variable {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
  {S S' : Finset (Frame N (n + 2))} {c : Fin n → ℂ} {a : ℂ} {W : Chain R N (n + 2)}
  {W' : Chain R' N (n + 2)} {L : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])}
  {L' : ℕ → Submodule R'[ε] (Fin 2 × Fin N → R'[ε])}

/-- The points of the special fibre are the pairs on the component. -/
theorem isRelatedAt_comp_reduceBoth_iff_capCrossRel {A : Type} [CommRing A] [Algebra ℂ A]
    (hj : j ≤ n) (h₁ : ∀ k ≤ n + 2, coordMap (fstHom ℂ R R).toRingHom (L k) = W.member k)
    (h₂ : ∀ k ≤ n + 2, coordMap (fstHom ℂ R' R').toRingHom (L' k) = W'.member k)
    (χ : R ⊗[ℂ] R' →ₐ[ℂ] A) :
    IsRelatedAt (deformedTurnRelation N n j a) L L' (χ.comp (reduceBoth R R')) ↔
      capCrossRel N (n + 2) j A (W.map (χ.comp includeLeft).toRingHom)
        (W'.map (χ.comp includeRight).toRingHom) := by
  refine Iff.trans and_assoc.symm (and_congr
    (isRelatedAt_comp_reduceBoth_iff_crossRel (a := j) h₁ h₂ χ) ?_)
  show (coordMap _ (L (j + 2))).map (capShift (algebraMap ℂ A a * χ (reduceBoth R R' _))) ≤
    coordMap _ (L j) ↔ _
  rw [(reduceBoth_eps χ).1, mul_zero, (coordMap_comp_reduceBoth h₁ h₂ χ (by omega)).1,
    (coordMap_comp_reduceBoth h₁ h₂ χ (show j ≤ n + 2 by omega)).1, capShift, zero_smul, sub_zero]

/-- **The deformed component is closed.** -/
theorem isClosedDeformedRelation_deformedTurn (hj : j ≤ n) (hL : IsDeformedFramed S L)
    (hS : S.Nonempty) (hL' : IsDeformedFramed S' L') (hS' : S'.Nonempty) :
    IsClosedDeformedRelation (deformedTurnRelation N n j a) L L' := by
  obtain ⟨⟨E₁, hE₁⟩, -⟩ :=
    exists_deformedCrossing_specialFibre (n := n + 2) (a := j) hL hS hL' hS'
  obtain ⟨s, hs⟩ := hS
  let D := R[ε] ⊗[ℂ] R'[ε]
  let i₁ : R[ε] →+* D := (includeLeft : R[ε] →ₐ[ℂ] D).toRingHom
  let q : D := algebraMap ℂ D a * epsLeft R R'
  have hj₂ : j < n + 2 + 1 := by omega
  have hframe := (IsDeformedFramed.map (B := D) hL i₁) s hs ⟨j, hj₂⟩
  obtain ⟨E₂, hE₂⟩ := exists_ideal_of_le
    (fun _ : Unit => (coordMap (B := D) i₁ (L (j + 2))).map (capShift q))
    (fun _ : Unit => coordMap (B := D) i₁ (L j)) fun _ => Exists.intro _ ⟨_, hframe⟩
  refine ⟨E₁ ⊔ E₂, fun B _ _ φ => ?_⟩
  have hsup : (∀ x ∈ E₁ ⊔ E₂, φ x = 0) ↔ (∀ x ∈ E₁, φ x = 0) ∧ ∀ x ∈ E₂, φ x = 0 :=
    sup_le_iff (c := RingHom.ker φ)
  rw [hsup, hE₁ B φ]
  refine Iff.trans (and_congr_right fun _ => (hE₂ B φ.toRingHom).trans ?_) and_assoc
  rw [Unique.forall_iff, coordMap_map_capShift,
    show φ.toRingHom q = algebraMap ℂ B a * φ (epsLeft R R') from
      (map_mul φ _ _).trans (congrArg (· * φ (epsLeft R R')) (φ.commutes a)),
    coordMap_algHom_comp, coordMap_algHom_comp]

/-- **A pair on the component over a local ring lifts** to the deformed component. -/
theorem exists_deformedTurnPoint {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (hN : n + 2 < N) (hj : j ≤ n) (hL : IsUniversalDeformed S (capInsert j a c) L)
    (h₁ : ∀ k ≤ n + 2, coordMap (fstHom ℂ R R).toRingHom (L k) = W.member k)
    (hW : ∀ t ∈ S, W.IsFramedBy t) (hL' : IsUniversalDeformed S' (capInsert j a c) L')
    (h₂ : ∀ k ≤ n + 2, coordMap (fstHom ℂ R' R').toRingHom (L' k) = W'.member k)
    (hW' : ∀ t ∈ S', W'.IsFramedBy t) {w w' : ℕ → Fin 2} (hw : stackFrame w hN.le ∈ S)
    (hw' : stackFrame w' hN.le ∈ S') (χ : R ⊗[ℂ] R' →ₐ[ℂ] A)
    (h : capCrossRel N (n + 2) j A (W.map (χ.comp includeLeft).toRingHom)
      (W'.map (χ.comp includeRight).toRingHom)) :
    ∃ ψ : R[ε] ⊗[ℂ] R'[ε] →ₐ[ℂ] A[ε], ψ (epsLeft R R') = ε ∧
      (fstHom ℂ A A).comp ψ = χ.comp (reduceBoth R R') ∧
      IsRelatedAt (B := A[ε]) (deformedTurnRelation N n j a) L L' ψ := by
  obtain ⟨K, hK, hK'⟩ :=
    (capCrossRel_iff_exists_capRel hN.le (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1))).1 h
  obtain ⟨M, hM, hMK⟩ := exists_deformedChain_isFlatLift (show n < N by omega) c K
  obtain ⟨cf, e, hb⟩ :=
    exists_isStepBasis ((hW _ hw).map (χ.comp includeLeft).toRingHom) (show j < n + 2 by omega)
  obtain ⟨cf', e', hb'⟩ :=
    exists_isStepBasis ((hW' _ hw').map (χ.comp includeRight).toRingHom) (show j < n + 2 by omega)
  have hlow : ∀ k < j, deformationParam (capInsert j a c) (ε : A[ε]) k = deformationParam c ε k :=
    fun k hk => deformationParam_capInsert_of_lt a c ε hj hk
  have hmid : ∀ k, j ≤ k → k < j + 2 →
      deformationParam (capInsert j a c) (ε : A[ε]) k = algebraMap ℂ A[ε] a * ε :=
    fun k hk hk' => deformationParam_capInsert_of_eq a c ε (by omega) hk hk'
  have hhigh : ∀ k, j ≤ k → k < n →
      deformationParam (capInsert j a c) (ε : A[ε]) (k + 2) = deformationParam c ε k :=
    fun k hk hk' => deformationParam_capInsert_add_two a c ε hk hk'
  obtain ⟨T, hT, hrel, hTW, hTc⟩ := exists_inDeformedCap hN.le hj hM (deformationParam_eq c ε)
    (q := algebraMap ℂ A[ε] a * ε) (by simp) hlow (hmid j le_rfl (by omega))
    (hmid (j + 1) (by omega) (by omega)) hhigh hMK hK hb
  obtain ⟨T', hT', hrel', hTW', hTc'⟩ := exists_inDeformedCap hN.le hj hM (deformationParam_eq c ε)
    (q := algebraMap ℂ A[ε] a * ε) (by simp) hlow (hmid j le_rfl (by omega))
    (hmid (j + 1) (by omega) (by omega)) hhigh hMK hK' hb'
  obtain ⟨f, hfε, hf, hfT⟩ := exists_deformedPoint_of_isFlatLift hL h₁ hW _ hT hTW
  obtain ⟨g, hgε, hg, hgT⟩ := exists_deformedPoint_of_isFlatLift hL' h₂ hW' _ hT' hTW'
  obtain ⟨ψ, hψε, hψ, hψε', hψl, hψr⟩ := exists_productLift χ hfε hgε hf hg
  refine ⟨ψ, hψε, hψ, hψε.trans hψε'.symm, fun k hk hne => ?_, ?_⟩
  · show coordMap _ (L k) = coordMap _ (L' k)
    rw [hψl, hψr, hfT k hk, hgT k hk]
    rcases le_or_gt k j with hkj | hkj
    · exact (le_antisymm (hrel.1 k hkj).1 (hrel.1 k hkj).2).trans
        (le_antisymm (hrel'.1 k hkj).2 (hrel'.1 k hkj).1)
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
      rw [hTc l (by omega), hTc' l (by omega)]
  · show (coordMap _ (L (j + 2))).map (capShift (algebraMap ℂ A[ε] a * ψ (epsLeft R R'))) ≤
      coordMap _ (L j)
    rw [hψl, hψε, hfT (j + 2) (by omega), hfT j (by omega)]
    exact (hrel.2 j le_rfl hj).trans (hrel.1 j le_rfl).2

/-- **The deformed component is a flat deformation of the component.** -/
theorem deformedTurn_flat (hN : n + 2 < N) (hj : j ≤ n)
    (hL : IsUniversalDeformed S (capInsert j a c) L)
    (h₁ : ∀ k ≤ n + 2, coordMap (fstHom ℂ R R).toRingHom (L k) = W.member k)
    (hW : ∀ t ∈ S, W.IsFramedBy t) (hL' : IsUniversalDeformed S' (capInsert j a c) L')
    (h₂ : ∀ k ≤ n + 2, coordMap (fstHom ℂ R' R').toRingHom (L' k) = W'.member k)
    (hW' : ∀ t ∈ S', W'.IsFramedBy t) {w w' : ℕ → Fin 2} (hw : stackFrame w hN.le ∈ S)
    (hw' : stackFrame w' hN.le ∈ S') {I : Ideal (R ⊗[ℂ] R')}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (χ : R ⊗[ℂ] R' →ₐ[ℂ] A),
      (∀ x ∈ I, χ x = 0) ↔ capCrossRel N (n + 2) j A (W.map (χ.comp includeLeft).toRingHom)
        (W'.map (χ.comp includeRight).toRingHom)) :
    (deformedLocusIdeal (deformedTurnRelation N n j a) L L').map (reduceBoth R R') = I ∧
      ∀ g, epsLeft R R' * g ∈ deformedLocusIdeal (deformedTurnRelation N n j a) L L' →
        g ∈ deformedLocusIdeal (deformedTurnRelation N n j a) L L' ⊔
          Ideal.span {epsLeft R R'} := by
  have hfib : HasSpecialFibre (deformedTurnRelation N n j a) L L' I := fun A _ _ χ =>
    (hI A χ).trans (isRelatedAt_comp_reduceBoth_iff_capCrossRel hj h₁ h₂ χ).symm
  have hclosed : IsClosedDeformedRelation (deformedTurnRelation N n j a) L L' :=
    isClosedDeformedRelation_deformedTurn hj hL.2.1 ⟨_, hw⟩ hL'.2.1 ⟨_, hw'⟩
  refine ⟨map_deformedLocusIdeal hfib hclosed, fun g hg => ?_⟩
  refine mem_sup_of_reduceBoth_mem hfib hclosed (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  have key : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsLocalRing A]
      (χ : R ⊗[ℂ] R' →ₐ[ℂ] A), (∀ x ∈ I, χ x = 0) → χ (reduceBoth R R' g) = 0 := by
    intro A _ _ _ χ hχ
    obtain ⟨ψ, hψε, hψ, hrel⟩ :=
      exists_deformedTurnPoint hN hj hL h₁ hW hL' h₂ hW' hw hw' χ ((hI A χ).1 hχ)
    have h := hg A[ε] ψ hrel
    rw [map_mul, hψε] at h
    exact (DFunLike.congr_fun hψ g).symm.trans (by simpa using congrArg TrivSqZeroExt.snd h)
  refine eq_zero_of_localization _ fun m _ => ?_
  exact key (Localization.AtPrime m)
    ((IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ I)) fun x hx =>
      (congrArg (algebraMap _ (Localization.AtPrime m))
        (Ideal.Quotient.eq_zero_iff_mem.2 hx)).trans (map_zero _)

variable (hn₂ : n + 2 < N) (hj : j ≤ n) (a : ℂ) (c : Fin n → ℂ)

include hj in
/-- **On every product of opens the deformed component is flat, and deforms the component.** -/
theorem deformedTurnFamily_flat (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    let J := deformedFamilyIdeal hn₂ hn₂ (capInsert j a c) (capInsert j a c)
      (deformedTurnRelation N n j a) U
    J.map (reduceBoth (chartOverlap hn₂.le U.1) (chartOverlap hn₂.le U.2)) =
        locusIdeal hn₂.le hn₂.le (capCrossRel N (n + 2) j) U ∧
      ∀ g, epsLeft _ _ * g ∈ J → g ∈ J ⊔ Ideal.span {epsLeft _ _} :=
  deformedTurn_flat hn₂ hj (isUniversalDeformed_chartDeformedChain hn₂ (capInsert j a c) U.1)
    (fun _ hk => coordMap_fst_chartDeformedChain hn₂ (capInsert j a c) U.1 hk)
    (isUniversalFor_chartChain hn₂.le U.1).1
    (isUniversalDeformed_chartDeformedChain hn₂ (capInsert j a c) U.2)
    (fun _ hk => coordMap_fst_chartDeformedChain hn₂ (capInsert j a c) U.2 hk)
    (isUniversalFor_chartChain hn₂.le U.2).1 (stackFrame_chartWord_mem hn₂ U.1)
    (stackFrame_chartWord_mem hn₂ U.2)
    fun _ _ _ χ => forall_mem_locusIdeal_iff (exists_ideal_capCross j) U χ

end KernelCalculus.CautisKamnitzer

end
