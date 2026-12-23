/-
Connected coverings of a punctured disc bundle over a contractible space.
-/
import Canon.Lemmas.Covering.ProdMap
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Homotopy.Lifting

/-!
# The root model of a covering of a punctured disc bundle

Let `A` be contractible and locally path connected.  A connected covering with `n` sheets of the
product of `A` with a punctured disc is the root model `(a, ξ) ↦ (a, ξ ^ n)`: the exponential
unwinds the punctured disc to a half-plane, whose lift to the covering is periodic exactly by the
`n`-th multiples of the period.

## Main definitions

* `FarTopology.CG.rootPunctured r n`: the points with `n`-th power in the punctured disc.

## Main results

* `FarTopology.CG.exists_homeomorph_rootModel`: the root model.
-/

open Set Metric Topology Function

noncomputable section

namespace FarTopology.CG

/-- The complex numbers with `n`-th power in the punctured disc of radius `r`. -/
def rootPunctured (r : ℝ) (n : ℕ) : Set ℂ :=
  (fun w : ℂ => w ^ n) ⁻¹' (ball 0 r \ {0})

/-- The exponential carries exactly a half-plane to the punctured disc. -/
theorem preimage_exp_punctured {r : ℝ} (hr : 0 < r) :
    Complex.exp ⁻¹' (ball 0 r \ {0}) = {z : ℂ | z.re < Real.log r} := by
  ext z
  simp [Complex.norm_exp, Real.lt_log_iff_exp_lt hr]

/-- The translation by a multiple of the period keeps the exponential. -/
theorem exp_add_zsmul_period (z : ℂ) (k : ℤ) :
    Complex.exp (z + k * (2 * Real.pi * Complex.I)) = Complex.exp z :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩

/-- **The root model.**  A connected covering with `n` sheets of the product of a contractible
locally path connected space with a punctured disc is `(a, ξ) ↦ (a, ξ ^ n)`. -/
theorem exists_homeomorph_rootModel {A E : Type} [TopologicalSpace A] [ContractibleSpace A]
    [LocallyPathConnectedSpace A] [TopologicalSpace E] [PathConnectedSpace E] {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) {p : E → A × ↥(ball (0 : ℂ) r \ {0})} (hp : IsCoveringMap p)
    (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) :
    ∃ φ : A × ↥(rootPunctured r n) ≃ₜ E,
      ∀ a, p (φ a) = (a.1, ⟨(a.2 : ℂ) ^ n, a.2.2⟩) := by
  classical
  set Ω : Set ℂ := Complex.exp ⁻¹' (ball 0 r \ {0}) with hΩ
  set τ : ℂ := 2 * Real.pi * Complex.I with hτ
  have hΩc : Convex ℝ Ω := by
    rw [hΩ, preimage_exp_punctured hr]
    exact convex_halfSpace_lt Complex.reLm.isLinear _
  have hΩo : IsOpen Ω := (isOpen_ball.sdiff isClosed_singleton).preimage Complex.continuous_exp
  obtain ⟨z₀, hz₀⟩ : Ω.Nonempty := by
    refine ⟨((Real.log r - 1 : ℝ) : ℂ), ?_⟩
    rw [hΩ, preimage_exp_punctured hr]
    simp
  have : ContractibleSpace ↥Ω := hΩc.contractibleSpace ⟨z₀, hz₀⟩
  have : LocallyPathConnectedSpace ↥Ω := hΩo.locallyPathConnectedSpace
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  let x₀ : A × ↥Ω := (a₀, ⟨z₀, hz₀⟩)
  -- the exponential over the punctured disc and its lift
  let L : C(A × ↥Ω, A × ↥(ball (0 : ℂ) r \ {0})) :=
    ⟨Prod.map id ((ball (0 : ℂ) r \ {0}).restrictPreimage Complex.exp),
      continuous_id.prodMap Complex.continuous_exp.restrictPreimage⟩
  have hL : IsCoveringMap L :=
    IsCoveringMap.id.prodMap
      (Complex.isCoveringMapOn_exp.mono fun v hv => hv.2).isCoveringMap_restrictPreimage
  obtain ⟨e₀, he₀⟩ : ∃ e, p e = L x₀ := by
    obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.1 (hcard (L x₀) ▸ hn)).1
    exact ⟨e, he⟩
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts L x₀ e₀ he₀
  have hFp : ∀ x, p (F x) = L x := fun x => congrFun hF x
  -- translations by the periods
  have hmem : ∀ (z : ↥Ω) (k : ℤ), (z : ℂ) + k * τ ∈ Ω := fun z k => by
    show Complex.exp _ ∈ ball (0 : ℂ) r \ {0}
    rw [exp_add_zsmul_period]
    exact z.2
  let T : ℤ → C(A × ↥Ω, A × ↥Ω) := fun k =>
    ⟨fun x => (x.1, ⟨x.2 + k * τ, hmem x.2 k⟩), by fun_prop⟩
  have hLT : ∀ k x, L (T k x) = L x := fun k x =>
    Prod.ext rfl (Subtype.ext (exp_add_zsmul_period _ _))
  have hTT : ∀ i j x, T i (T j x) = T (i + j) x := fun i j x => by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (x.2 : ℂ) + j * τ + i * τ = x.2 + ((i + j : ℤ) : ℂ) * τ
    push_cast
    ring
  have hT0 : ∀ x, T 0 x = x := fun x => Prod.ext rfl (Subtype.ext (by simp [T]))
  have key : ∀ i j, F (T i x₀) = F (T j x₀) → ∀ x, F (T i x) = F (T j x) := fun i j h x =>
    congrFun (hp.eq_of_comp_eq (F.continuous.comp (T i).continuous)
      (F.continuous.comp (T j).continuous)
      (funext fun y => by simp only [comp_apply, hFp, hLT]) x₀ h) x
  let H : AddSubgroup ℤ :=
    { carrier := {k | F (T k x₀) = F x₀}
      zero_mem' := by simp [hT0]
      add_mem' := fun {i j} hi hj => by
        have h := key i 0 (by rw [hT0]; exact hi) (T j x₀)
        rw [hTT, hTT, zero_add] at h
        exact h.trans hj
      neg_mem' := fun {i} hi => by
        have h := key i 0 (by rw [hT0]; exact hi) (T (-i) x₀)
        rw [hTT, hTT, add_neg_cancel, zero_add, hT0] at h
        exact h.symm }
  have hH : ∀ i j, F (T i x₀) = F (T j x₀) ↔ -i + j ∈ H := by
    intro i j
    constructor
    · intro h
      have h1 := key i j h (T (-i) x₀)
      rw [hTT, hTT, add_neg_cancel, hT0, add_comm] at h1
      exact h1.symm
    · intro h
      have h1 := key (-i + j) 0 (by rw [hT0]; exact h) (T i x₀)
      rw [hTT, hTT, zero_add, show -i + j + i = j by ring] at h1
      exact h1.symm
  -- the lift is onto
  have hFs : Surjective F := by
    intro e
    let γ : Path (F x₀) e := PathConnectedSpace.somePath _ _
    let δ : C(unitInterval, A × ↥(ball (0 : ℂ) r \ {0})) := ⟨p ∘ γ, hp.continuous.comp γ.continuous⟩
    have hδ : δ 0 = L x₀ := by simp [δ, hFp]
    let δ' := hL.liftPath δ x₀ hδ
    have h := hp.eq_of_comp_eq (F.continuous.comp δ'.continuous) γ.continuous (funext fun t => by
      simp only [comp_apply, hFp]
      exact congrFun (hL.liftPath_lifts δ x₀ hδ) t) 0 (by
      simp only [comp_apply, γ.source]
      exact congrArg F (hL.liftPath_zero δ x₀ hδ))
    exact ⟨δ' 1, (congrFun h 1).trans γ.target⟩
  -- points with equal image
  have hLeq : ∀ x y, L x = L y → ∃ k, y = T k x := fun x y h => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (congrArg Subtype.val (congrArg Prod.snd h)).symm
    exact ⟨k, Prod.ext (congrArg Prod.fst h).symm (Subtype.ext hk)⟩
  have hHn : H = AddSubgroup.zmultiples (n : ℤ) := by
    let f : ℤ ⧸ H → ↥(p ⁻¹' {L x₀}) := Quotient.lift
      (fun k => ⟨F (T k x₀), by simp [hFp, hLT]⟩) fun i j h =>
        Subtype.ext ((hH i j).2 (QuotientAddGroup.leftRel_apply.1 h))
    have hf : Bijective f := by
      refine ⟨fun q q' h => ?_, fun ⟨e, he⟩ => ?_⟩
      · induction q using QuotientAddGroup.induction_on with | H i => ?_
        induction q' using QuotientAddGroup.induction_on with | H j => ?_
        exact QuotientAddGroup.eq.2 ((hH i j).1 (congrArg Subtype.val h))
      · obtain ⟨y, rfl⟩ := hFs e
        obtain ⟨k, rfl⟩ := hLeq x₀ y (((hFp y).symm.trans he).symm)
        exact ⟨(k : ℤ ⧸ H), rfl⟩
    have hi : H.index = n := (Nat.card_eq_of_bijective f hf).trans (hcard _)
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
    rw [← AddSubgroup.zmultiples_eq_closure] at hd
    rw [hd, Int.index_zmultiples] at hi
    rw [hd, ← hi, Int.zmultiples_natAbs]
  have hFeq : ∀ x y, F x = F y ↔ ∃ k : ℤ, y = T (n * k) x := by
    intro x y
    constructor
    · intro h
      obtain ⟨j, rfl⟩ := hLeq x y (by rw [← hFp, ← hFp, h])
      have h1 : F (T j x₀) = F (T 0 x₀) := by
        refine congrFun (hp.eq_of_comp_eq (F.continuous.comp (T j).continuous)
          (F.continuous.comp (T 0).continuous)
          (funext fun y => by simp only [comp_apply, hFp, hLT]) x ?_) x₀
        simp only [comp_apply, hT0]
        exact h.symm
      rw [hT0] at h1
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hHn ▸ (show j ∈ H from h1))
      exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      have hk : F (T (n * k) x₀) = F x₀ := show (n * k : ℤ) ∈ H from
        hHn ▸ AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [smul_eq_mul, mul_comm]⟩
      have h := key (n * k) 0 (by rwa [hT0]) x
      rw [hT0] at h
      exact h.symm
  -- the root
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hpow : ∀ z : ℂ, Complex.exp (z / n) ^ n = Complex.exp z := fun z => by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0]
  let N : C(A × ↥Ω, A × ↥(rootPunctured r n)) :=
    ⟨fun x => (x.1, ⟨Complex.exp (x.2 / n), show Complex.exp (x.2 / n) ^ n ∈ ball (0 : ℂ) r \ {0} by
      rw [hpow]; exact x.2.2⟩), by fun_prop⟩
  let R : A × ↥(rootPunctured r n) → A × ↥(ball (0 : ℂ) r \ {0}) :=
    Prod.map id ((ball (0 : ℂ) r \ {0}).restrictPreimage fun w => w ^ n)
  have hR : IsCoveringMap R := IsCoveringMap.id.prodMap
    ((isCoveringMapOn_npow n hn0).mono fun v hv => hv.2).isCoveringMap_restrictPreimage
  have hRN : R ∘ N = L := funext fun x => Prod.ext rfl (Subtype.ext (hpow _))
  have hNl : IsLocalHomeomorph N :=
    IsLocalHomeomorph.of_comp (g := R) (hRN ▸ hL.isLocalHomeomorph) hR.isLocalHomeomorph
      N.continuous
  have hNs : Surjective N := by
    rintro ⟨a, w⟩
    have hw : (w : ℂ) ≠ 0 := fun h => w.2.2 (by simp [h, zero_pow hn.ne'])
    have h1 : Complex.exp ((n * Complex.log w : ℂ) / n) = w := by
      rw [mul_div_cancel_left₀ _ hn0, Complex.exp_log hw]
    refine ⟨(a, ⟨n * Complex.log w, ?_⟩), Prod.ext rfl (Subtype.ext h1)⟩
    show Complex.exp _ ∈ ball (0 : ℂ) r \ {0}
    rw [← hpow, h1]
    exact w.2
  have hNeq : ∀ x y, N x = N y ↔ ∃ k : ℤ, y = T (n * k) x := fun x y => by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (congrArg Subtype.val (congrArg Prod.snd h)).symm
      refine ⟨k, Prod.ext (congrArg Prod.fst h).symm (Subtype.ext ?_)⟩
      show (y.2 : ℂ) = x.2 + ((n * k : ℤ) : ℂ) * τ
      push_cast
      field_simp at hk
      linear_combination hk
    · rintro ⟨k, rfl⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      show Complex.exp (x.2 / n) = Complex.exp ((x.2 + ((n * k : ℤ) : ℂ) * τ) / n)
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
      push_cast
      field_simp
      ring
  let Φ : A × ↥(rootPunctured r n) → E := fun b => F (surjInv hNs b)
  have hΦN : ∀ x, Φ (N x) = F x := fun x =>
    (hFeq _ _).2 ((hNeq _ _).1 (surjInv_eq hNs (N x)))
  have hΦb : Bijective Φ := by
    refine ⟨fun b b' h => ?_, fun e => ?_⟩
    · obtain ⟨x, rfl⟩ := hNs b
      obtain ⟨y, rfl⟩ := hNs b'
      rw [hΦN, hΦN] at h
      exact (hNeq _ _).2 ((hFeq _ _).1 h)
    · obtain ⟨x, rfl⟩ := hFs e
      exact ⟨N x, hΦN x⟩
  have hΦc : Continuous Φ := by
    rw [(⟨hNs, N.continuous, hNl.isOpenMap⟩ : IsOpenQuotientMap N).isQuotientMap.continuous_iff]
    exact (funext hΦN : Φ ∘ N = F) ▸ F.continuous
  have hΦo : IsOpenMap Φ := by
    intro O hO
    have h : Φ '' O = F '' (N ⁻¹' O) := by
      rw [← (funext hΦN : Φ ∘ N = F), image_comp, image_preimage_eq O hNs]
    rw [h]
    exact (IsLocalHomeomorph.of_comp (g := p) (hF ▸ hL.isLocalHomeomorph) hp.isLocalHomeomorph
      F.continuous).isOpenMap _ (hO.preimage N.continuous)
  refine ⟨(Equiv.ofBijective Φ hΦb).toHomeomorphOfContinuousOpen hΦc hΦo, fun b => ?_⟩
  obtain ⟨x, rfl⟩ := hNs b
  show p (Φ (N x)) = _
  rw [hΦN, hFp]
  exact (congrFun hRN x).symm

end FarTopology.CG
