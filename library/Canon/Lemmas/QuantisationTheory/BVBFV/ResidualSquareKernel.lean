/-
The kernel of the square of the boundary operator of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualProbeValues
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualSquareOnTests
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.BoundarySquareZero

/-!
# `Ω ∘ Ω = 0` for any space of residual fields

The states with test coordinates of a space of residual fields are killed by `Ω ∘ Ω`, and their
orders zero on one composite field are those found for a gauge fixing, which separate the words.
So the kernel of the square vanishes, and `Ω` squares to zero on the functionals of composite
fields symmetric in the letters.

## Main definitions

* `QuantisationTheory.BVBFV.testsState`: the state with test coordinates fixed.
* `QuantisationTheory.BVBFV.KillsTestsStates`: a combination that kills these states.

## Main results

* `QuantisationTheory.BVBFV.coeff_squareValue_residualSpace_eq_zero`
* `QuantisationTheory.BVBFV.boundaryOperator_boundaryOperator_residualSpace_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A functional symmetric in the letters does not see a word of odd fields with a letter twice. -/
theorem apply_wordPoint_eq_zero_of_not_nodup {g : List (G.variables ι).Point → StateRing}
    (hg : IsWordSymmetric G g) {inA : Bool} {R : {I : List ι // I ≠ []}} {q : ℕ}
    (hodd : Odd (if inA then (n : ℤ) - 1 else 1)) (hR : ¬R.1.Nodup)
    (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q) :
    g [wordPoint inA R q α] = 0 := by
  obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.2 hR
  obtain ⟨t, ht⟩ : ∃ t, R.1.Perm (x :: x :: t) := by
    obtain ⟨t, ht⟩ := (List.duplicate_iff_sublist.1 hx).exists_perm_append
    exact ⟨t, ht⟩
  obtain ⟨u, hu⟩ := exists_sign_wordPoint (G := G) (R := ⟨x :: x :: t, by simp⟩) ht inA
  rw [hu q α g hg]
  refine mul_eq_zero_of_right _ ?_
  have h := hg [] [] inA [] t x x q α
  simp only [List.nil_append] at h
  rw [show koszulSign StateRing (if inA then (n : ℤ) - 1 else 1)
    (if inA then (n : ℤ) - 1 else 1) = -1 by
      rw [koszulSign, Int.negOnePow_odd _ (hodd.mul hodd)]; simp, neg_one_mul] at h
  have h2 := add_eq_zero_iff_eq_neg.2 h
  rw [← two_smul ℝ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end General

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}

/-- The data of the composite boundary fields of a space of residual fields. -/
abbrev boundaryFieldData : GaugeData n P.M P.N :=
  W.gaugeData.boundaryData W.propagator

section Tests

variable {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}

variable (V) in
/-- The state with test coordinates `L` as a functional of the composite boundary fields. -/
def testsState (L : List ((withTests W inA hp β).variables ι).Point) :
    List ((boundaryFieldData W).variables ι).Point → StateRing := fun m =>
  feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation
    (m.map (boundaryInclusion (withTests W inA hp β) (withTests W inA hp β).eta) ++ L)

variable (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))

omit [Fintype ι] [DecidableEq ι] in
include hβ in
/-- The state with test coordinates is formal in the composite fields. -/
theorem testsState_mem (L : List ((withTests W inA hp β).variables ι).Point) :
    testsState W V L ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing ∧
      IsWordSymmetric (boundaryFieldData W) (testsState W V L) := by
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  exact ⟨mem_formalFunctionals_inclusion_append _
      (feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)) L,
    isWordSymmetric_inclusion_append _
      (isWordSymmetric_feynmanState V _ hG.deg_le P.orientation P.boundaryOrientation) L⟩

variable (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)

include hn hcme hV hhidden hβ in
/-- If the kernel vanishes on the proper sublists it kills the states with test coordinates. -/
theorem coeff_squareValue_testsState {K : ℕ}
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
    {U : List ((boundaryFieldData W).variables ι).Point}
    (ih : ∀ U' : List ((boundaryFieldData W).variables ι).Point, U'.Sublist U → U' ≠ U →
      ∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
        IsWordSymmetric (boundaryFieldData W) g → ∀ i ≤ K, PowerSeries.coeff i
          (squareValue (boundaryFieldData W) P.isClopen_aPart V P.boundaryOrientation K U' g) = 0)
    {L : List ((withTests W inA hp β).variables ι).Point}
    (hL : ∀ x ∈ L, CompositeIndex.block? x.1 = none) {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i (squareValue (boundaryFieldData W) P.isClopen_aPart V
      P.boundaryOrientation K U (testsState W V L)) = 0 := by
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  have hψ : feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation ∈
      formalFunctionals ((withTests W inA hp β).variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  let incl := boundaryInclusion (ι := ι) (withTests W inA hp β) (withTests W inA hp β).eta
  let Φ : List ((withTests W inA hp β).variables ι).Point → List ((withTests W inA hp β).variables ι).Point → StateRing := fun S T =>
    squareValue (withTests W inA hp β) P.isClopen_aPart V P.boundaryOrientation K S fun m =>
      feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation (m ++ T)
  have hpow : ∀ {f : StateRing}, (∀ i ≤ K, PowerSeries.coeff i f = 0) →
      (PowerSeries.X : StateRing) ^ (K + 1) ∣ f := fun h =>
    PowerSeries.X_pow_dvd_iff.2 fun i hi => h i (Nat.le_of_lt_succ hi)
  have hdvd := dvd_splitSum_append_sub (a := (PowerSeries.X : StateRing) ^ (K + 1))
    (A := U.map incl) (B := L) (Φ := Φ)
    (p := fun x : ((withTests W inA hp β).variables ι).Point => CompositeIndex.block? x.1 = none) hL
    (fun S T hS => by
      simp only [Φ, dvd_zero,
        squareValue_eq_zero_of_mem V (withTests W inA hp β) P.isClopen_aPart _ K hS])
    (fun S T hS hne => ?_)
  · have htop : (PowerSeries.X : StateRing) ^ (K + 1) ∣ splitSum Φ (U.map incl ++ L) :=
      hpow fun j hj => by
        rw [← coeff_boundaryOperator_boundaryOperator (withTests W inA hp β) P.isClopen_aPart V hn
          P.boundaryOrientation hψ hj]
        exact coeff_boundaryOperator_boundaryOperator_withTests W hcme hV hhidden hβ hβ0 hn j _
    have h := PowerSeries.X_pow_dvd_iff.1 ((dvd_sub_right htop).1 hdvd) i (Nat.lt_succ_of_le hi)
    have e := squareValue_inclusion V (withTests W inA hp β) P.isClopen_aPart P.boundaryOrientation K U
      fun m => feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation (m ++ L)
    simp only [Φ] at h
    rw [e] at h
    exact h
  · obtain ⟨U', hU', rfl⟩ := List.sublist_map_iff.1 hS
    refine hpow fun j hj => ?_
    simp only [Φ]
    rw [squareValue_inclusion V (withTests W inA hp β) P.isClopen_aPart _ K U']
    exact ih U' hU' (fun e => hne (e ▸ rfl)) _
      (mem_formalFunctionals_inclusion_append (withTests W inA hp β) hψ T)
      (isWordSymmetric_inclusion_append (withTests W inA hp β)
        (isWordSymmetric_feynmanState V (withTests W inA hp β) hG.deg_le P.orientation P.boundaryOrientation) T) j hj

end Tests

variable (V) in
/-- The combination kills the states with test coordinates up to the order `K`. -/
def KillsTestsStates (K : ℕ)
    (p : List (StateRing × List ((boundaryFieldData W).variables ι).Point)) : Prop :=
  ∀ (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool) (hd : ∀ t, d t ≤ n)
    (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
    (∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) →
    (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0) →
    ∀ L : List ((withTests W inA hd β).variables ι).Point,
      (∀ x ∈ L, CompositeIndex.block? x.1 = none) →
      ∀ j ≤ K, PowerSeries.coeff j (listKernelValue p (testsState W V L)) = 0

omit [Fintype ι] [DecidableEq ι] in
/-- The constants have a probe among the test states. -/
theorem exists_constantProbe_residualSpace {K : ℕ}
    {p : List (StateRing × List ((boundaryFieldData W).variables ι).Point)}
    (hkill : KillsTestsStates W V K p) :
    ∃ ψ ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
      IsWordSymmetric (boundaryFieldData W) ψ ∧ PowerSeries.coeff 0 (ψ []) ≠ 0 ∧
      (∀ inA J q α,
        PowerSeries.coeff 0 (ψ [wordPoint (G := boundaryFieldData W) inA J q α]) = 0) ∧
      ∀ j ≤ K, PowerSeries.coeff j (listKernelValue p ψ) = 0 := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨c⟩ := nonempty_residualBases gf
  have hβ : ∀ t : Fin 0, Manifold.IsSmoothForm (𝓡∂ (n + 1))
      ((fun t => t.elim0 : ∀ t : Fin 0, (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (Fin.elim0 t)]→L[ℝ] ℝ) t) := fun t => t.elim0
  refine ⟨testsState W V (inA := fun _ => true) (hp := fun t => t.elim0)
    (β := fun t : Fin 0 => t.elim0) [], (testsState_mem W hβ []).1, (testsState_mem W hβ []).2,
    ?_, fun inA J q α => ?_, fun j hj => ?_⟩
  · exact (coeff_zero_feynmanState_empty P.orientation P.boundaryOrientation).trans_ne one_ne_zero
  · refine (coeff_zero_wordPoint_testPoints W true (fun t => t.elim0) (fun t => t.elim0)
      (Fin.elim0 : Fin 0 → ι) c α V).trans ?_
    exact coeff_zero_eq_zero_of_not_perm c true (fun t => t.elim0) (fun t => t.elim0)
      (Fin.elim0 : Fin 0 → ι) α fun h => J.2 h.2.eq_nil
  · exact hkill (Fin 0) _ _ _ _ hβ (fun t => t.elim0) [] (fun x hx => absurd hx List.not_mem_nil)
      j hj

omit [Fintype ι] in
/-- The words have probes among the test states that separate their forms. -/
theorem eq_zero_of_wordProbes_residualSpace {K : ℕ}
    {p : List (StateRing × List ((boundaryFieldData W).variables ι).Point)}
    (hkill : KillsTestsStates W V K p)
    (inA : Bool) (R : {I : List ι // I ≠ []}) (q : ℕ) :
    (∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
      IsWordSymmetric (boundaryFieldData W) g → ∀ α,
        g [wordPoint (G := boundaryFieldData W) inA R q α] = 0) ∨
      ∀ v : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q,
        (∀ L ψ, IsProbe (boundaryFieldData W) inA R q L ψ →
          (∀ j ≤ K, PowerSeries.coeff j (listKernelValue p ψ) = 0) → L v = 0) → v = 0 := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨c⟩ := nonempty_residualBases gf
  by_cases hR : Even (if inA then (n : ℤ) - 1 else 1) ∨ R.1.Nodup
  swap
  · rw [not_or, Int.not_even_iff_odd] at hR
    exact .inl fun g _ hg α => apply_wordPoint_eq_zero_of_not_nodup hg hR.1 hR.2 α
  refine .inr fun v hv => ?_
  by_cases hq : q ≤ n
  swap
  · refine Subtype.ext (funext fun y => ?_)
    exact ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n))
      (by rw [finrank_euclideanSpace_fin]; omega) _
  obtain ⟨r, R', hR'⟩ : ∃ r, ∃ R' : Fin (r + 1) → ι, R.1 = List.ofFn R' := by
    obtain ⟨_ | ⟨a, l⟩, hl⟩ := R
    · exact absurd rfl hl
    · exact ⟨l.length, (a :: l).get, (List.ofFn_get _).symm⟩
  have hinj : Even (if inA then (n : ℤ) - 1 else 1) ∨ Function.Injective R' :=
    hR.imp_right fun h => List.nodup_ofFn.1 (hR' ▸ h)
  have hs : IsClopen (bif inA then P.aPart else P.aPartᶜ) := by
    cases inA
    · exact P.isClopen_aPart.compl
    · exact P.isClopen_aPart
  have hqd : q + (n - q) = n := by omega
  refine Subtype.ext (P.eq_zero_of_forall_partProbe_prod hs hqd r v.2 fun f hf β hβ hβ0 => ?_)
  have hd : n - q ≤ n := Nat.sub_le n q
  have hsm := isSmoothForm_wordTestForm (fun i => (hf i).1) hβ
  set Λ := testPoints W inA (wordTestDegree_le (n - q) r hd) (wordTestForm f β) R'
  have hΛ := block_testPoints W inA (wordTestDegree_le (n - q) r hd) (wordTestForm f β) R'
  obtain ⟨hψ, hψw⟩ := testsState_mem W (V := V) hsm Λ
  obtain ⟨w, hw0, hval⟩ := exists_coeff_zero_wordList c inA hd f β R' hR' (V := V)
    (fun i => (hf i).1) hβ hqd hinj
  let J := fun α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q =>
    Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms (J := 𝓡 n) α.1
      fun y => (∏ i, f i (P.incl y)) • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β y)
  have hJ : ∀ α, PowerSeries.coeff 0
      (testsState W V Λ [wordPoint (G := boundaryFieldData W) inA R q α]) = J α • w := fun α =>
    (coeff_zero_wordPoint_testPoints W inA _ _ R' c α V).trans (hval α)
  let L : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q →ₗ[ℝ] ℝ :=
    { toFun := J
      map_add' := fun α α' => by
        refine smul_left_injective ℝ hw0 ((hJ (α + α')).symm.trans ?_)
        exact ((congrArg _ (hψ.1 [] [] (Sum.inr (inA, R, q)) α α')).trans (map_add _ _ _)).trans
          ((congrArg₂ (· + ·) (hJ α) (hJ α')).trans (add_smul _ _ _).symm)
      map_smul' := fun a α => by
        refine smul_left_injective ℝ hw0 ((hJ (a • α)).symm.trans ?_)
        exact ((congrArg _ (hψ.2.1 [] [] (Sum.inr (inA, R, q)) a α)).trans
          (LinearMap.map_smul_of_tower _ a _)).trans
            ((congrArg (a • ·) (hJ α)).trans (smul_assoc _ _ _).symm) }
  refine hv L (testsState W V Λ) ⟨hψ, hψw, ?_, ⟨w, hw0, hJ⟩, fun inA' S q' α hne => ?_⟩
    fun j hj => ?_
  · refine coeff_zero_eq_zero_of_residual _ _ ?_ hΛ
    simp [Λ, testPoints]
  · refine (coeff_zero_wordPoint_testPoints W inA _ _ R' c α V).trans ?_
    by_cases hperm : inA' = inA ∧ S.1.Perm R.1
    · refine coeff_zero_eq_zero_of_degree c inA _ _ R' α ?_
      rw [sum_wordTestDegree]
      have : q' ≠ q := fun e => hne ⟨hperm.1, hperm.2, e⟩
      omega
    · exact coeff_zero_eq_zero_of_not_perm c inA _ _ R' α (hR' ▸ hperm)
  · refine hkill _ _ _ _ _ hsm (fun t y hy => ?_) Λ hΛ j hj
    have hy' : y ∉ (bif inA then P.aPart else P.aPartᶜ) := hy
    exact pullback_wordTestForm (fun i => (hf i).2 y hy') (hβ0 y hy') t

variable (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)

include hn hcme hV hhidden

/-- **The kernel of the square vanishes** for any space of residual fields. -/
theorem coeff_squareValue_residualSpace_eq_zero {K : ℕ}
    (U : List ((boundaryFieldData W).variables ι).Point)
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing)
    (hw : IsWordSymmetric (boundaryFieldData W) g) {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i
      (squareValue (boundaryFieldData W) P.isClopen_aPart V P.boundaryOrientation K U g) = 0 := by
  induction hlen : U.length using Nat.strong_induction_on generalizing U g i with
  | _ k ihk =>
  subst hlen
  have ih : ∀ U' : List ((boundaryFieldData W).variables ι).Point, U'.Sublist U → U' ≠ U →
      ∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
        IsWordSymmetric (boundaryFieldData W) g → ∀ i ≤ K, PowerSeries.coeff i
          (squareValue (boundaryFieldData W) P.isClopen_aPart V P.boundaryOrientation K U' g) =
            0 :=
    fun U' hU' hne g hg hw i hi =>
      ihk _ (hU'.length_le.lt_of_ne fun e => hne (hU'.eq_of_length e)) U' hg hw hi rfl
  obtain ⟨p, hp, hpv⟩ :=
    exists_combination_squareValue V (boundaryFieldData W) P.isClopen_aPart P.boundaryOrientation
      K U
  have hkill : KillsTestsStates W V K p := fun T _ _ _ _ _ hβ hβ0 L hL j hj => by
    rw [← hpv]
    exact coeff_squareValue_testsState W hβ hn hcme hV hhidden hβ0 ih hL hj
  rw [hpv]
  exact coeff_listKernelValue_eq_zero_of_probes p hp (exists_constantProbe_residualSpace W hkill)
    (eq_zero_of_wordProbes_residualSpace W hkill) g hg hw hi

/-- **The boundary operator of any space of residual fields squares to zero** on the formal
functionals of composite boundary fields symmetric in their letters. -/
theorem boundaryOperator_boundaryOperator_residualSpace_eq_zero
    {F : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing)
    (hFw : IsWordSymmetric (boundaryFieldData W) F) :
    boundaryOperator V (boundaryFieldData W) P.boundaryOrientation
      (boundaryOperator V (boundaryFieldData W) P.boundaryOrientation F) = 0 :=
  funext fun l => PowerSeries.ext fun j =>
    (coeff_boundaryOperator_boundaryOperator_eq_zero V (boundaryFieldData W) P.isClopen_aPart
      P.boundaryOrientation j hn
      (fun U _ hg hw _ hi =>
        coeff_squareValue_residualSpace_eq_zero W hn hcme hV hhidden U hg hw hi)
      hF hFw le_rfl l).trans (map_zero _).symm

end QuantisationTheory.BVBFV
