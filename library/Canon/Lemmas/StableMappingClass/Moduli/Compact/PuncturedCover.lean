/-
Finite coverings of round annuli in the plane.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Finite coverings of round annuli

A map that is a covering with finite fibres over `a < |z| < b` is, over it, a disjoint union of
power maps: finitely many injective open maps `u ↦ Φ u` of `{u | a < |u|^k < b}` with
`p (Φ u) = u ^ k` fill the preimage.  The proof lifts the exponential to the covering and reads
the exponents as the periods of the translation by `2πi` on the fibre.

## Main results

* `StableMappingClass.Moduli.exists_power_parametrisation`: the decomposition.
-/

open Set Function Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- The round annulus `a < |z| < b`. -/
def ring (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

/-- An annulus is open. -/
theorem isOpen_ring (a b : ℝ) : IsOpen (ring a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- An annulus with non-negative inner radius misses zero. -/
theorem ne_zero_of_mem_ring {a b : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ ring a b) : z ≠ 0 :=
  fun h => by
    have := hz.1
    simp [h] at this
    linarith

/-- The logarithms of an annulus form a convex set. -/
theorem convex_exp_preimage_ring (a b : ℝ) : Convex ℝ (Complex.exp ⁻¹' ring a b) := by
  have h : Complex.exp ⁻¹' ring a b =
      Complex.reLm ⁻¹' (Real.exp ⁻¹' Ioo a b) := by
    ext w
    simp [ring, Complex.norm_exp]
  rw [h]
  exact (ordConnected_Ioo.preimage_mono Real.exp_monotone).convex.linear_preimage _

variable {E : Type*} [TopologicalSpace E]

/-- **Finite coverings of an annulus are power maps.**  If `p` is a covering over `a < |z| < b`
with one finite fibre, finitely many injective open maps `Φ i` of `{u | a < |u|^k < b}` with
`p (Φ i u) = u ^ k` have disjoint images covering the preimage. -/
theorem exists_power_parametrisation {p : E → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hp : IsCoveringMapOn p (ring a b)) (hfin : ∀ z ∈ ring a b, (p ⁻¹' {z}).Finite)
    [Nonempty E] :
    ∃ (m : ℕ) (k : Fin m → ℕ) (Φ : Fin m → ℂ → E),
      (∀ i, 0 < k i) ∧
      (∀ i u, u ^ k i ∈ ring a b → p (Φ i u) = u ^ k i) ∧
      (∀ i, ContinuousOn (Φ i) {u | u ^ k i ∈ ring a b}) ∧
      (∀ i, InjOn (Φ i) {u | u ^ k i ∈ ring a b}) ∧
      (∀ i (V : Set ℂ), IsOpen V → V ⊆ {u | u ^ k i ∈ ring a b} → IsOpen (Φ i '' V)) ∧
      Pairwise (Disjoint on fun i => Φ i '' {u | u ^ k i ∈ ring a b}) ∧
      ⋃ i, Φ i '' {u | u ^ k i ∈ ring a b} = p ⁻¹' ring a b := by
  classical
  set A := ring a b with hA
  set H := Complex.exp ⁻¹' A with hH
  have hHo : IsOpen H := (isOpen_ring a b).preimage Complex.continuous_exp
  obtain ⟨x₀, hx₀a, hx₀b⟩ := exists_between hab
  have hx₀ : 0 < x₀ := ha.trans_lt hx₀a
  have hw₀ : (Real.log x₀ : ℂ) ∈ H := by
    simp [hH, hA, ring, Complex.norm_exp, Real.exp_log hx₀, hx₀a, hx₀b]
  have : Nonempty H := ⟨⟨_, hw₀⟩⟩
  have : ContractibleSpace H := (convex_exp_preimage_ring a b).contractibleSpace ⟨_, hw₀⟩
  have : LocallyPathConnectedSpace H := hHo.locallyPathConnectedSpace
  let w₀ : H := ⟨_, hw₀⟩
  let ex : C(H, ℂ) := ⟨fun w => Complex.exp w, Complex.continuous_exp.comp continuous_subtype_val⟩
  have hlift : ∀ (w : H) (e : E), p e = Complex.exp w →
      ∃! G : C(H, E), G w = e ∧ p ∘ G = ex := fun w e he =>
    hp.existsUnique_continuousMap_lifts ex (a₀ := w) he fun v => v.2
  have huniq : ∀ {G G' : C(H, E)} (w : H), p ∘ G = ex → p ∘ G' = ex → G w = G' w → G = G' :=
    fun {G G'} w hG hG' h =>
      (hlift w (G w) (congrFun hG w)).unique ⟨rfl, hG⟩ ⟨h.symm, hG'⟩
  set F := p ⁻¹' {Complex.exp (Real.log x₀ : ℂ)} with hF
  have : Finite F := (hfin _ hw₀).to_subtype
  choose L hL _ using fun e : F => hlift w₀ e e.2
  -- translation by `2πi`
  set τc : ℂ := 2 * Real.pi * Complex.I with hτc
  have hshift : ∀ (w : ℂ) (j : ℤ), w ∈ H → w + j * τc ∈ H := fun w j hw => by
    simpa [hH, hτc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I] using hw
  have hshift1 : ∀ w : H, (w : ℂ) + τc ∈ H := fun w => by simpa using hshift w 1 w.2
  let sh : C(H, H) := ⟨fun w => ⟨(w : ℂ) + τc, hshift1 w⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩
  have hex : ∀ w : H, ex (sh w) = ex w := fun w => by
    simp [ex, sh, hτc, Complex.exp_add]
  have hpτ : ∀ e : F, L e (sh w₀) ∈ F := fun e => by
    have := congrFun (hL e).2 (sh w₀)
    simp only [comp_apply, hex] at this
    exact this
  set τ : F → F := fun e => ⟨L e (sh w₀), hpτ e⟩ with hτ
  have hLsh : ∀ e, (L e).comp sh = L (τ e) := fun e =>
    huniq w₀ (funext fun w => (congrFun (hL e).2 (sh w)).trans (hex w)) (hL _).2
      (hL (τ e)).1.symm
  have hLm : ∀ (j : ℕ) (e : F) (w : H) (v : H), (v : ℂ) = w + (j : ℂ) * τc →
      L e v = L (τ^[j] e) w := by
    intro j
    induction j with
    | zero =>
      intro e w v hv
      rw [Subtype.ext (a1 := v) (a2 := w) (by simpa using hv)]
      rfl
    | succ j ih =>
      intro e w v hv
      rw [Function.iterate_succ_apply, ← ih (τ e) w ⟨w + (j : ℂ) * τc, by
        simpa using hshift w j w.2⟩ rfl, ← hLsh e]
      refine congrArg (L e) (Subtype.ext ?_)
      simp only [sh, ContinuousMap.coe_mk, hv]
      push_cast
      ring
  have hτinj : Injective τ := fun e e' h => by
    have := huniq (sh w₀) (hL e).2 (hL e').2 (congrArg Subtype.val h)
    exact Subtype.ext (((hL e).1.symm.trans (congrFun (congrArg DFunLike.coe this) w₀)).trans
      (hL e').1)
  have hper : ∀ e, 0 < minimalPeriod τ e := fun e =>
    minimalPeriod_pos_of_mem_periodicPts (hτinj.mem_periodicPts e)
  -- one point of each orbit
  obtain ⟨c, ⟨eF⟩⟩ := Finite.exists_equiv_fin F
  let idx : F ↪ ℕ := eF.toEmbedding.trans Fin.valEmbedding
  set R := {e : F // ∀ j, idx e ≤ idx (τ^[j] e)} with hR
  have : Finite R := Subtype.finite
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin R
  set k : Fin m → ℕ := fun i => minimalPeriod τ (ε.symm i).1 with hk
  have hk0 : ∀ i, 0 < k i := fun i => hper _
  have hlog : ∀ (i : Fin m) (u : ℂ), u ^ k i ∈ A → (k i : ℂ) * Complex.log u ∈ H := fun i u hu => by
    have hu0 : u ≠ 0 := fun h => by
      simp only [h, zero_pow (hk0 i).ne'] at hu
      exact ne_zero_of_mem_ring ha hu rfl
    simpa [hH, Complex.exp_nat_mul, Complex.exp_log hu0] using hu
  let Φ : Fin m → ℂ → E := fun i u =>
    if h : u ^ k i ∈ A then L (ε.symm i).1 ⟨_, hlog i u h⟩ else Classical.arbitrary E
  -- any logarithm of `u ^ k` over `u` gives the same point
  have hΦ : ∀ (i : Fin m) (u : ℂ) (w : H), Complex.exp ((w : ℂ) / k i) = u →
      Φ i u = L (ε.symm i).1 w := by
    intro i u w hw
    have hkC : (k i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hk0 i).ne'
    have hu : u ^ k i ∈ A := by
      rw [← hw, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hkC]
      exact w.2
    have hu0 : u ≠ 0 := hw ▸ Complex.exp_ne_zero _
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (hw.trans (Complex.exp_log hu0).symm)
    have hwj : (w : ℂ) = k i * Complex.log u + (k i * j : ℤ) * τc := by
      rw [← mul_div_cancel₀ (w : ℂ) hkC, hj, hτc]
      push_cast
      ring
    simp only [Φ, dif_pos hu]
    rcases Int.eq_nat_or_neg j with ⟨j', rfl | rfl⟩
    · rw [hLm (k i * j') _ ⟨_, hlog i u hu⟩ w (by rw [hwj]; push_cast; ring),
        Function.IsFixedPt.eq ((isPeriodicPt_minimalPeriod τ _).mul_const j')]
    · rw [hLm (k i * j') _ w ⟨_, hlog i u hu⟩ (by
        change (k i : ℂ) * Complex.log u = (w : ℂ) + _
        rw [hwj]; push_cast; ring),
        Function.IsFixedPt.eq ((isPeriodicPt_minimalPeriod τ _).mul_const j')]
  have hpΦ : ∀ i u, u ^ k i ∈ A → p (Φ i u) = u ^ k i := fun i u hu => by
    have hu0 : u ≠ 0 := fun h => by
      simp only [h, zero_pow (hk0 i).ne'] at hu
      exact ne_zero_of_mem_ring ha hu rfl
    simp only [Φ, dif_pos hu]
    refine (congrFun (hL _).2 _).trans ?_
    simp [ex, Complex.exp_nat_mul, Complex.exp_log hu0]
  have horbit : ∀ (i i' : Fin m) (j : ℕ), τ^[j] (ε.symm i).1 = (ε.symm i').1 → i = i' := by
    intro i i' j h
    apply ε.symm.injective
    refine Subtype.ext (idx.injective (le_antisymm (h ▸ (ε.symm i).2 j) ?_))
    set e := (ε.symm i).1 with he
    have h2 := (ε.symm i').2 (minimalPeriod τ e * (j + 1) - j)
    rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_trans (Nat.le_succ j)
        (Nat.le_mul_of_pos_left _ (hper e))),
      Function.IsFixedPt.eq ((isPeriodicPt_minimalPeriod τ e).mul_const (j + 1)), h] at h2
    exact h2
  refine ⟨m, k, Φ, hk0, hpΦ, fun i u hu => ?_, fun i => ?_, fun i V hV hVA => ?_,
    fun i i' hne => ?_, ?_⟩
  · -- continuity
    have hu0 : u ≠ 0 := fun h => by
      simp only [h, Set.mem_ofPred_eq, zero_pow (hk0 i).ne'] at hu
      exact ne_zero_of_mem_ring ha hu rfl
    refine ContinuousAt.continuousWithinAt ?_
    let g : ℂ → ℂ := fun v => k i * (Complex.log (v / u) + Complex.log u)
    have hg : ContinuousAt g u := continuousAt_const.mul ((ContinuousAt.clog
      (continuousAt_id.div_const u) (by simp [hu0])).add continuousAt_const)
    have hgu : g u ∈ H := by simpa [g, hu0] using hlog i u hu
    have hnhds : ∀ᶠ v in 𝓝 u, g v ∈ H ∧ v ≠ 0 :=
      Filter.Eventually.and (hg.preimage_mem_nhds (hHo.mem_nhds hgu)) (isOpen_ne.mem_nhds hu0)
    have hLc : ContinuousAt (fun v => L (ε.symm i).1
        (if h : g v ∈ H then ⟨g v, h⟩ else w₀)) u := by
      refine (L _).continuous.continuousAt.comp (tendsto_subtype_rng.2 ?_)
      simp only [dif_pos hgu]
      exact hg.congr' (hnhds.mono fun v hv => by simp [dif_pos hv.1])
    refine hLc.congr (hnhds.mono fun v hv => ?_)
    change L (ε.symm i).1 (if h : g v ∈ H then ⟨g v, h⟩ else w₀) = Φ i v
    rw [dif_pos hv.1]
    refine (hΦ i v ⟨g v, hv.1⟩ ?_).symm
    simp only [g]
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (hk0 i).ne'), Complex.exp_add,
      Complex.exp_log (div_ne_zero hv.2 hu0), Complex.exp_log hu0, div_mul_cancel₀ _ hu0]
  · -- injectivity
    suffices key : ∀ (u u' : ℂ) (w w' : H) (j : ℕ), Complex.exp ((w : ℂ) / k i) = u →
        Complex.exp ((w' : ℂ) / k i) = u' → (w' : ℂ) = w + (j : ℂ) * τc →
        Φ i u = Φ i u' → u = u' by
      intro u hu u' hu' h
      have hu0 : u ≠ 0 := fun h => by
        simp only [h, Set.mem_ofPred_eq, zero_pow (hk0 i).ne'] at hu
        exact ne_zero_of_mem_ring ha hu rfl
      have hu0' : u' ≠ 0 := fun h => by
        simp only [h, Set.mem_ofPred_eq, zero_pow (hk0 i).ne'] at hu'
        exact ne_zero_of_mem_ring ha hu' rfl
      have hpow : Complex.exp (k i * Complex.log u') = Complex.exp (k i * Complex.log u) := by
        rw [Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_log hu0', Complex.exp_log hu0,
          ← hpΦ i u hu, ← hpΦ i u' hu', h]
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hpow
      have hk' : (k i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hk0 i).ne'
      have he : ∀ v : ℂ, v ≠ 0 → Complex.exp ((k i : ℂ) * Complex.log v / k i) = v := fun v hv => by
        rw [mul_div_cancel_left₀ _ hk', Complex.exp_log hv]
      rcases Int.eq_nat_or_neg j with ⟨j', rfl | rfl⟩
      · exact key u u' ⟨_, hlog i u hu⟩ ⟨_, hlog i u' hu'⟩ j' (he u hu0) (he u' hu0')
          (by simpa [hτc, mul_assoc] using hj) h
      · refine (key u' u ⟨_, hlog i u' hu'⟩ ⟨_, hlog i u hu⟩ j' (he u' hu0') (he u hu0) ?_
          h.symm).symm
        simp only [hj, hτc]
        push_cast
        ring
    intro u u' w w' j hw hw' hj h
    rw [hΦ i u w hw, hΦ i u' w' hw', hLm j _ w w' hj] at h
    have he := huniq w (hL _).2 (hL _).2 h
    have hfix : τ^[j] (ε.symm i).1 = (ε.symm i).1 := Subtype.ext <| by
      rw [← (hL (τ^[j] (ε.symm i).1)).1, ← he, (hL _).1]
    obtain ⟨c, hc⟩ : k i ∣ j := IsPeriodicPt.minimalPeriod_dvd hfix
    rw [← hw, ← hw', hj, hc, add_div, Complex.exp_add]
    have : Complex.exp (((k i * c : ℕ) : ℂ) * τc / k i) = 1 := by
      rw [Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (hk0 i).ne')]
      exact Complex.exp_nat_mul_two_pi_mul_I c
    rw [this, mul_one]
  · -- open images
    let W : Set H := {w | Complex.exp ((w : ℂ) / k i) ∈ V}
    have hW : IsOpen W := hV.preimage (by fun_prop)
    have himg : Φ i '' V = L (ε.symm i).1 '' W := by
      apply Set.Subset.antisymm
      · rintro _ ⟨u, hu, rfl⟩
        have huA := hVA hu
        have hu0 : u ≠ 0 := fun h => by
          simp only [h, Set.mem_ofPred_eq, zero_pow (hk0 i).ne'] at huA
          exact ne_zero_of_mem_ring ha huA rfl
        refine ⟨⟨_, hlog i u huA⟩, ?_, (hΦ i u _ ?_).symm⟩
        · simpa [W, hk0 i |>.ne', Complex.exp_log hu0] using hu
        · simp [hk0 i |>.ne', Complex.exp_log hu0]
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨_, hw, hΦ i _ w rfl⟩
    rw [himg]
    have hcov := hp.isCoveringMap_restrictPreimage
    let G : H → p ⁻¹' A := fun w => ⟨L (ε.symm i).1 w, by
      have := congrFun (hL (ε.symm i).1).2 w
      rw [mem_preimage, show p (L (ε.symm i).1 w) = ex w from this]
      exact w.2⟩
    have hG : IsLocalHomeomorph G := by
      refine IsLocalHomeomorph.of_comp (g := A.restrictPreimage p) ?_ hcov.isLocalHomeomorph
        ((L (ε.symm i).1).continuous.subtype_mk _)
      have he : A.restrictPreimage p ∘ G = fun w => ⟨Complex.exp w, w.2⟩ :=
        funext fun w => Subtype.ext (congrFun (hL (ε.symm i).1).2 w)
      rw [he]
      refine IsLocalHomeomorph.of_comp (g := (Subtype.val : A → ℂ)) ?_
        (isOpen_ring a b).isOpenEmbedding_subtypeVal.isLocalHomeomorph
        ((Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _)
      have hexp : IsLocalHomeomorph Complex.exp := by
        rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
        convert Complex.isCoveringMapOn_exp.isLocalHomeomorphOn using 1
        ext z
        simp [Complex.exp_ne_zero]
      exact hexp.comp hHo.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hopen : IsOpen (p ⁻¹' A) := isOpen_iff_mem_nhds.2 fun x hx =>
      (hp.continuousAt hx).preimage_mem_nhds ((isOpen_ring a b).mem_nhds hx)
    have : L (ε.symm i).1 '' W = Subtype.val '' (G '' W) := by rw [image_image]
    rw [this]
    exact hopen.isOpenEmbedding_subtypeVal.isOpenMap _ (hG.isOpenMap _ hW)
  · -- disjointness
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
    apply hne
    have hu0 : u ≠ 0 := fun h => by
      simp only [h, Set.mem_ofPred_eq, zero_pow (hk0 i).ne'] at hu
      exact ne_zero_of_mem_ring ha hu rfl
    have hu0' : u' ≠ 0 := fun h => by
      simp only [h, Set.mem_ofPred_eq, zero_pow (hk0 i').ne'] at hu'
      exact ne_zero_of_mem_ring ha hu' rfl
    have hpow : Complex.exp (k i' * Complex.log u') = Complex.exp (k i * Complex.log u) := by
      rw [Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_log hu0', Complex.exp_log hu0,
        ← hpΦ i u hu, ← hpΦ i' u' hu', h]
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hpow
    simp only [Φ, dif_pos (mem_ofPred.1 hu), dif_pos (mem_ofPred.1 hu')] at h
    rcases Int.eq_nat_or_neg j with ⟨j', rfl | rfl⟩
    · rw [hLm j' _ ⟨_, hlog i u hu⟩ ⟨_, hlog i' u' hu'⟩
        (by simpa [hτc, mul_assoc] using hj)] at h
      refine (horbit i' i j' (Subtype.ext ?_)).symm
      rw [← (hL (τ^[j'] (ε.symm i').1)).1, huniq _ (hL _).2 (hL _).2 h, (hL _).1]
    · have hj' : (k i : ℂ) * Complex.log u = k i' * Complex.log u' + (j' : ℂ) * τc := by
        rw [hj, hτc]
        push_cast
        ring
      rw [hLm j' (ε.symm i).1 ⟨_, hlog i' u' hu'⟩ ⟨_, hlog i u hu⟩ hj'] at h
      refine horbit i i' j' (Subtype.ext ?_)
      rw [← (hL (τ^[j'] (ε.symm i).1)).1, ← huniq _ (hL _).2 (hL _).2 h, (hL _).1]
  · -- the images cover the preimage
    refine Subset.antisymm (iUnion_subset fun i => ?_) fun x hx => ?_
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_preimage, hpΦ i u hu]
      exact hu
    have hx0 : p x ≠ 0 := ne_zero_of_mem_ring ha hx
    let w : H := ⟨Complex.log (p x), by simpa [hH, Complex.exp_log hx0] using hx⟩
    obtain ⟨G, ⟨hGw, hG⟩, -⟩ := hlift w x (by simp [w, Complex.exp_log hx0])
    let e₁ : F := ⟨G w₀, congrFun hG w₀⟩
    have hGe : G = L e₁ := huniq w₀ hG (hL _).2 (hL e₁).1.symm
    have : Nonempty (Fin (minimalPeriod τ e₁)) := ⟨⟨0, hper e₁⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_min fun j : Fin (minimalPeriod τ e₁) => idx (τ^[j] e₁)
    have hrep : ∀ j', idx (τ^[(j : ℕ)] e₁) ≤ idx (τ^[j'] (τ^[(j : ℕ)] e₁)) := fun j' => by
      rw [← Function.iterate_add_apply, ← Function.iterate_mod_minimalPeriod_eq (n := j' + j)]
      exact hj ⟨_, Nat.mod_lt _ (hper e₁)⟩
    set i := ε ⟨τ^[(j : ℕ)] e₁, hrep⟩ with hi
    set j' := minimalPeriod τ e₁ - j with hj'
    have hback : τ^[j'] (τ^[(j : ℕ)] e₁) = e₁ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel j.2.le, iterate_minimalPeriod]
    refine mem_iUnion.2 ⟨i, Complex.exp (((w : ℂ) + (j' : ℂ) * τc) / k i), ?_, ?_⟩
    · rw [mem_ofPred, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hk0 i).ne')]
      exact (by simpa using hshift w j' w.2 : (w : ℂ) + (j' : ℂ) * τc ∈ H)
    · rw [hΦ i _ ⟨_, by simpa using hshift w j' w.2⟩ rfl, hLm j' _ w _ rfl,
        show (ε.symm i).1 = τ^[(j : ℕ)] e₁ by simp [hi], hback, ← hGe, hGw]

end StableMappingClass.Moduli
