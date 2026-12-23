/-
Loops with a power in the class of the fibre.
-/
import Canon.Lemmas.CobordismLow.HomotopyLifting
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.NormalSurfaces.SeifertBase.Charts
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibreLoop

/-!
# Loops with a power in the class of the fibre

A class has a power other than zero in the subgroup of an orbit class of a Seifert fibred space
exactly when a closed curve that it represents has, so this is kept by free homotopies.  It holds
for the curves over a disc chart.  A homotopy in the space of fibres of the projection of a closed
curve that stays off the exceptional points where it moves lifts to a homotopy of the curve, so it
holds for the curves whose projections shrink in this way into a disc chart.

## Main definitions

* `NormalSurfaces.SeifertBase.IsFibrePower`: a power other than zero is a power of an orbit class.

## Main results

* `NormalSurfaces.SeifertBase.exists_homotopic_lift`: lifting.
* `NormalSurfaces.SeifertBase.isFibrePower_of_shrinks`: curves shrinking into a disc chart.
-/

open Set Topology Bundle Manifold3 NormalSurfaces.TorusFamily
open scoped unitInterval
open FundamentalGroup (RepresentsLoop circleClass fundamentalGroupMulEquivOfPath fromPath)

noncomputable section

namespace NormalSurfaces.SeifertBase

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- A power other than zero of the class lies in the subgroup of an orbit class. -/
def IsFibrePower (S : SeifertFibration M) {x : M} (g : FundamentalGroup M x) : Prop :=
  ∃ d, IsOrbitClass S d ∧ ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers d

/-- Any orbit class at the point may be taken. -/
theorem IsFibrePower.exists_zpow_mem [LocallyPathConnectedSpace M] {x : M} {g h : FundamentalGroup M x}
    (hg : IsFibrePower S g) (hh : IsOrbitClass S h) :
    ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers h := by
  obtain ⟨d, ⟨K, hK, hd⟩, n, hn, hgn⟩ := hg
  have := S.t2Space
  refine ⟨n, hn, ?_⟩
  rcases hh.eq_or_inv K hK with e | e <;> rcases hd with e' | e' <;> rw [e'] at hgn <;> rw [e] <;>
    simpa only [Subgroup.zpowers_inv] using hgn

/-- Paths carry such classes to such classes. -/
theorem IsFibrePower.mulEquivOfPath [LocallyPathConnectedSpace M] {x y : M}
    {g : FundamentalGroup M x} (hg : IsFibrePower S g) (q : Path x y) :
    IsFibrePower S (fundamentalGroupMulEquivOfPath q g) := by
  have := S.t2Space
  obtain ⟨d, hd, n, hn, k, hk⟩ := hg
  refine ⟨_, hd.mulEquivOfPath q, n, hn, k, ?_⟩
  show _ ^ k = _
  rw [← map_zpow, ← map_zpow]
  exact congrArg _ hk

/-- The property only depends on the closed curve that the class represents. -/
theorem isFibrePower_iff_circleClass [LocallyPathConnectedSpace M] {x : M}
    {g : FundamentalGroup M x} {γ : C(Circle, M)} (h : RepresentsLoop g γ) :
    IsFibrePower S g ↔ IsFibrePower S (circleClass γ) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨fun hg => by simpa [circleClass, ← hq] using hg.mulEquivOfPath q, fun hg => ?_⟩
  have := hg.mulEquivOfPath q.symm
  rwa [show circleClass γ = fundamentalGroupMulEquivOfPath q g from hq.symm,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply] at this

/-- Free homotopies keep the property. -/
theorem isFibrePower_of_homotopic [LocallyPathConnectedSpace M] {γ γ' : C(Circle, M)}
    (h : γ.Homotopic γ') (h' : IsFibrePower S (circleClass γ')) :
    IsFibrePower S (circleClass γ) :=
  (isFibrePower_iff_circleClass
    ((FundamentalGroup.representsLoop_circleClass γ).of_homotopic h)).2 h'

/-- A closed curve over the inside of a disc chart has the property. -/
theorem isFibrePower_of_mem_discChart (D : DiscChart S) {γ : C(Circle, M)}
    (h : ∀ s, S.fibreMk (γ s) ∈ interior (range D.disc)) : IsFibrePower S (circleClass γ) := by
  let e : range D.torus ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
    D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.symm
  have hsat : ∀ a ∈ range D.torus, ∀ b, S.fibres.r a b → b ∈ range D.torus := fun a ha b hb => by
    rw [← D.preimage_range, mem_preimage] at ha ⊢
    rwa [← S.fibreMk_eq_iff.2 hb]
  have hrel : ∀ a b : range D.torus, S.fibres.r a b ↔
      ∃ θ, e b = solidTorusAct D.p (D.q : ℤ) θ (e a) := by
    intro a b
    have ha : D.torus (e a) = a :=
      congrArg Subtype.val (D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.apply_symm_apply a)
    have hb : D.torus (e b) = b :=
      congrArg Subtype.val (D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.apply_symm_apply b)
    rw [← S.fibreMk_eq_iff, ← ha, ← hb, D.fibreMk_torus, D.fibreMk_torus,
      D.isClosedEmbedding_disc.injective.eq_iff, Subtype.ext_iff]
    simp only [toDisc]
    rw [tubeProj_eq_iff D.isCoprime D.q_ne_zero]
    refine exists_congr fun θ => ?_
    simp only [tubeAct, Prod.ext_iff, Subtype.ext_iff, solidTorusAct_fst, solidTorusAct_snd,
      zpow_natCast]
  let K : FibreModel S :=
    ⟨range D.torus, D.p, D.q, e, D.isCoprime, by exact_mod_cast D.q_ne_zero, hsat, hrel⟩
  have hint : ∀ s, γ s ∈ interior K.carrier := fun s =>
    interior_maximal ((preimage_mono interior_subset).trans D.preimage_range.subset)
      (isOpen_interior.preimage S.continuous_fibreMk) (h s)
  let y : K.carrier := ⟨γ 1, interior_subset (hint 1)⟩
  let γ' : C(Circle, K.carrier) :=
    ⟨fun s => ⟨γ s, interior_subset (hint s)⟩, γ.continuous.subtype_mk _⟩
  let ι : C(K.carrier, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let o : C(Circle, K.carrier) := ⟨fun θ => e.symm (solidTorusAct D.p (D.q : ℤ) θ (e y)),
    e.symm.continuous.comp ((continuous_solidTorusAct D.p (D.q : ℤ)).comp
      (continuous_id.prodMk continuous_const))⟩
  have ho : o 1 = γ' 1 := by
    show e.symm (solidTorusAct D.p (D.q : ℤ) 1 (e y)) = _
    rw [solidTorusAct_one, e.symm_apply_apply]
    rfl
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let c : FundamentalGroup K.carrier (γ' 1) :=
    FundamentalGroup.mapOfEq o ho (Circle.positiveGenerator 1)
  let turns : FundamentalGroup K.carrier (γ' 1) ≃* Multiplicative ℤ :=
    FundamentalGroup.homeoCircleProdEquiv (e.trans (Homeomorph.prodComm _ _)) _
  have key : ∀ z (hz : o 1 = z), FundamentalGroup.homeoCircleProdEquiv
      (e.trans (Homeomorph.prodComm _ _)) z (FundamentalGroup.mapOfEq o hz
        (Circle.positiveGenerator 1)) = Multiplicative.ofAdd (D.q : ℤ) := by
    rintro z rfl
    rw [SeifertClass.mapOfEq_rfl,
      ← Circle.eq_positiveGenerator Circle.fundamentalGroupEquiv_circleClass_id]
    refine (FundamentalGroup.RepresentsLoop.homeoCircleProdEquiv_eq _ (γ := o)
      ((FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle)).map o)).trans
        (congrArg Multiplicative.ofAdd ?_)
    refine (congrArg Circle.degree (a₂ := ⟨fun θ : Circle =>
      (ContinuousMap.id Circle) θ ^ (D.q : ℤ) * (ContinuousMap.const Circle (e y).2) θ ^ (1 : ℤ),
        (continuous_zpow _).mul ((continuous_zpow (1 : ℤ)).comp continuous_const)⟩) ?_).trans ?_
    · ext θ
      simp [o, solidTorusAct_snd]
    · rw [Circle.degree_zpow_mul_zpow, Circle.degree_id, Circle.degree_const]
      ring
  have hc : turns c = Multiplicative.ofAdd (D.q : ℤ) := key _ ho
  refine ⟨K.loopClass y rfl, ⟨K, hint 1, .inl rfl⟩, D.q, by exact_mod_cast D.q_ne_zero,
    Multiplicative.toAdd (turns (circleClass γ')), ?_⟩
  have hmap : circleClass γ = FundamentalGroup.map ι (γ' 1) (circleClass γ') := rfl
  have hcl : K.loopClass y rfl = FundamentalGroup.map ι (γ' 1) c := by
    rw [← SeifertClass.mapOfEq_rfl ι]
    exact (SeifertClass.mapOfEq_congr rfl _ _ _).trans
      (SeifertClass.mapOfEq_mapOfEq ι o ho rfl _).symm
  show _ ^ Multiplicative.toAdd (turns (circleClass γ')) = _
  rw [hmap, hcl]
  refine ((map_zpow _ _ _).symm.trans (congrArg _ (turns.injective ?_))).trans (map_zpow _ _ _)
  rw [map_zpow, map_zpow, hc, ← ofAdd_zsmul, ← ofAdd_toAdd (turns (circleClass γ')),
    ← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The restriction of the projection over the trivialised part is covered by trivialisations. -/
theorem exists_restricted_trivializations (b : ↥(exceptional S)ᶜ) :
    ∃ e : Trivialization Circle ((exceptional S)ᶜ.restrictPreimage S.fibreMk),
      b ∈ e.baseSet := by
  obtain ⟨e, he⟩ := exists_trivializations S b
  exact ⟨e.restrictPreimage ⟨_, b.2, he⟩, he⟩

/-- **Lifting.** A homotopy of the projection of a closed curve that stays off the exceptional
points where it may move lifts to a homotopy of the curve, at rest where the first cannot move. -/
theorem exists_homotopic_lift (γ : C(Circle, M)) (H : C(Circle × I, Quotient S.fibres))
    (h0 : ∀ s, H (s, 0) = S.fibreMk (γ s)) (χ : C(Circle, I))
    (hχ : ∀ s, χ s ≠ 1 → ∀ t, H (s, t) = H (s, 0))
    (hU : ∀ s, χ s ≠ 0 → ∀ t, H (s, t) ∉ exceptional S) :
    ∃ γ' : C(Circle, M), γ.HomotopicRel γ' {s | χ s = 0} ∧
      ∀ s, S.fibreMk (γ' s) = H (s, 1) := by
  classical
  set Z : Set Circle := {s | (1 / 2 : ℝ) ≤ χ s}
  have hZc : IsClosed Z := isClosed_le continuous_const (continuous_subtype_val.comp χ.continuous)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZc.isCompact
  have hZ : ∀ s : Z, χ s ≠ 0 := fun s e => by
    have := s.2
    simp only [Z, mem_ofPred_eq, e] at this
    norm_num at this
  have hγZ : ∀ s : Z, γ s ∈ S.fibreMk ⁻¹' (exceptional S)ᶜ := fun s => by
    rw [mem_preimage, ← h0]
    exact hU s (hZ s) 0
  choose c hc using exists_restricted_trivializations (S := S)
  let g : C(Z, S.fibreMk ⁻¹' (exceptional S)ᶜ) :=
    ⟨fun s => ⟨γ s, hγZ s⟩, (γ.continuous.comp continuous_subtype_val).subtype_mk hγZ⟩
  obtain ⟨L, hL, hL0⟩ := CobordismLow.exists_homotopyLift c (fun b => ⟨b, hc b⟩)
    ⟨fun q : Z × I => (⟨H (q.1, q.2), hU _ (hZ q.1) _⟩ : ↥(exceptional S)ᶜ),
      (H.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _⟩ g fun s => Subtype.ext (h0 s).symm
  let ρ : Circle → ℝ := fun s => max 0 (2 * (χ s : ℝ) - 1)
  have hρI : ∀ s, ρ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [(χ s).2.2])⟩
  let τ : Circle × I → I := fun q => ⟨ρ q.1 * q.2, mul_nonneg (hρI q.1).1 q.2.2.1,
    mul_le_one₀ (hρI q.1).2 q.2.2.1 q.2.2.2⟩
  have hτ : Continuous τ :=
    (((continuous_const.max ((continuous_const.mul
      (continuous_subtype_val.comp χ.continuous)).sub continuous_const)).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let F : Circle × I → M := fun q =>
    if h : q.1 ∈ Z then (L (⟨q.1, h⟩, τ q) : M) else γ q.1
  have hedge : ∀ q : Circle × I, (χ q.1 : ℝ) ≤ 1 / 2 → F q = γ q.1 := fun q hq => by
    by_cases h : q.1 ∈ Z
    · have hτ0 : τ q = 0 := Subtype.ext (by
        simp only [τ, ρ, max_eq_left (show 2 * (χ q.1 : ℝ) - 1 ≤ 0 by linarith), zero_mul]
        rfl)
      simp only [F, dif_pos h, hτ0, hL0]
      rfl
    · exact dif_neg h
  have hF : Continuous F := by
    have h1 : ContinuousOn F (Prod.fst ⁻¹' Z) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (L.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk fun q => q.2).prodMk
          (hτ.comp continuous_subtype_val)))).congr fun (q : ↥(Prod.fst ⁻¹' Z : Set (Circle × I))) => by
          show _ = F q.1
          simp only [F]
          rw [dif_pos (show q.1.1 ∈ Z from q.2)]
          rfl
    have h2 : ContinuousOn F {q | (χ q.1 : ℝ) ≤ 1 / 2} :=
      (γ.continuous.comp continuous_fst).continuousOn.congr hedge
    rw [← continuousOn_univ, show (univ : Set (Circle × I)) =
      Prod.fst ⁻¹' Z ∪ {q | (χ q.1 : ℝ) ≤ 1 / 2} from
        (eq_univ_of_forall fun q : Circle × I => (le_total (1 / 2 : ℝ) (χ q.1)).imp id id).symm]
    exact h1.union_of_isClosed h2 (hZc.preimage continuous_fst)
      (isClosed_le (continuous_subtype_val.comp (χ.continuous.comp continuous_fst))
        continuous_const)
  have hproj : ∀ q, S.fibreMk (F q) = H q := fun q => by
    have hstat : ρ q.1 ≠ 1 → ∀ t, H (q.1, t) = H (q.1, 0) := fun h => hχ q.1 fun e => h (by
      simp only [ρ, e]
      norm_num)
    by_cases h : q.1 ∈ Z
    · refine (congrArg (fun z => S.fibreMk z) (dif_pos h)).trans ?_
      refine (congrArg Subtype.val (hL (⟨q.1, h⟩, τ q))).trans ?_
      by_cases h1 : ρ q.1 = 1
      · exact congrArg H (Prod.ext rfl (Subtype.ext (by simp [τ, h1])))
      · exact (hstat h1 _).trans (hstat h1 q.2).symm
    · rw [show F q = γ q.1 from dif_neg h, ← h0]
      refine (hχ q.1 (fun e => h ?_) q.2).symm
      simp only [Z, mem_ofPred_eq, e]
      norm_num
  refine ⟨⟨fun s => F (s, 1), hF.comp (Continuous.prodMk_left 1)⟩,
    ⟨{ toFun := fun q => F (q.2, q.1)
       continuous_toFun := hF.comp (continuous_snd.prodMk continuous_fst)
       map_zero_left := fun s => ?_
       map_one_left := fun s => rfl
       prop' := fun t s hs => hedge (s, t) (by
         simp only [mem_ofPred_eq] at hs
         simp only [hs, Icc.coe_zero]
         norm_num) }⟩, fun s => hproj (s, 1)⟩
  by_cases h : s ∈ Z
  · have hτ0 : τ (s, 0) = 0 := Subtype.ext (by simp [τ])
    simp only [F, dif_pos h, hτ0, hL0]
    rfl
  · exact dif_neg h

/-- **Curves that shrink into a disc chart** off the exceptional points where they move have the
property. -/
theorem isFibrePower_of_shrinks [LocallyPathConnectedSpace M] (D : DiscChart S)
    (γ : C(Circle, M)) (H : C(Circle × I, Quotient S.fibres))
    (h0 : ∀ s, H (s, 0) = S.fibreMk (γ s)) (χ : C(Circle, I))
    (hχ : ∀ s, χ s ≠ 1 → ∀ t, H (s, t) = H (s, 0))
    (hU : ∀ s, χ s ≠ 0 → ∀ t, H (s, t) ∉ exceptional S)
    (h1 : ∀ s, H (s, 1) ∈ interior (range D.disc)) : IsFibrePower S (circleClass γ) := by
  obtain ⟨γ', hγ, hp⟩ := exists_homotopic_lift γ H h0 χ hχ hU
  exact isFibrePower_of_homotopic ⟨hγ.some.toHomotopy⟩
    (isFibrePower_of_mem_discChart D fun s => (hp s).symm ▸ h1 s)

end NormalSurfaces.SeifertBase
