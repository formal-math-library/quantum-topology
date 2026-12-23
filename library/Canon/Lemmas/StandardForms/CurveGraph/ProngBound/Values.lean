/-
The values of the side functions of a frame on both sides of the transversal.
-/
import Canon.Lemmas.StandardForms.CurveGraph.ProngBound.Staircase
import Canon.Lemmas.Surface.FlatCover.NonCrossing

/-!
# Values beside the transversal

Beside the transversal a staircase consists of the last stretches of its prongs.  So its side
function changes sign, along either side, exactly at the heights of these prongs, is the same at
both ends of every return, and changes at most by a sign under a deck transformation.

* `StandardForms.CurveGraph.Frame.probe`.
* `StandardForms.CurveGraph.Frame.IsApart`, `IsApart.eq_of_piece_eq`.
* `StandardForms.CurveGraph.Frame.IsApart.probe_eq`, `probe_flip`, `probe_return`.
* `StandardForms.CurveGraph.Frame.IsClear.exists_sign`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {κ : Type*}

namespace Frame

variable (Φ : Frame D κ)

/-- The test point at the height `y` on the side `σ`, a quarter of the length away. -/
noncomputable def probe (σ : ℤˣ) (y : ℝ) : X :=
  Φ.F (((σ : ℤ) : ℂ) * (Φ.ε / 4 : ℝ) + y * I)

variable (τ : Turns D Φ.p)

/-- The turns are clear and stay in stars of a radius `s` which the neighbourhood of the
transversal avoids. -/
structure IsApart (δ s : ℝ) : Prop extends Φ.IsClear δ where
  lt_apart : 2 * δ < s
  outside : ∀ x y : ℝ, |x| ≤ Φ.ε → y ∈ Icc 0 Φ.ε → D.OutsideStars s (Φ.F (x + y * I))

variable {Φ τ} {δ s : ℝ} {w : κ → ZMod 2}

/-- A point outside the stars of radius `s` is on no turn. -/
theorem IsApart.turn_ne (hδ : Φ.IsApart δ s) {a : κ} {i : Fin 3} {u : ℝ}
    (hu : u ∈ Icc 0 (if i = 1 then 2 * δ else δ)) (γ : G) {x : X} (hx : D.OutsideStars s x) :
    γ • D.halfMap (τ.star a) (τ.edge a) (step δ i u) ≠ x := by
  obtain ⟨hm, hn⟩ := hδ.toIsClear.step_mem i hu
  obtain ⟨k, z, hz, hzn, hP⟩ := exists_halfMap_eq_quarter (τ.star a) (τ.edge a) hm
  have hP1 := hP 1 one_pos le_rfl
  simp only [ofReal_one, one_mul] at hP1
  obtain ⟨q', k', -, -, hq'⟩ := D.smul_quarter γ (τ.star a)
  rw [hP1, hq' k z hz]
  exact hx.2 q' (k + k') z ⟨hz.1, hz.2.1, hz.2.2.1, (hzn.trans_le hn).trans_lt hδ.lt_apart⟩

variable [T2Space X]

/-- **The pieces beside the transversal.** Near the transversal, off it, a piece is the last
stretch of its prong. -/
theorem IsApart.eq_of_piece_eq (hδ : Φ.IsApart δ s) (hns : D.NoSaddle) {γ : G} {i : Label κ}
    (hi : Φ.Selected τ w i) {t : ℝ} (ht : t ∈ Icc 0 (Φ.pieceLen τ δ i)) {σ : ℤˣ} {u y : ℝ}
    (hu : u ∈ Ioc 0 (Φ.ε / 2)) (hy : y ∈ Icc 0 Φ.ε)
    (e : γ • Φ.piece τ δ i t = Φ.F (((σ : ℤ) : ℂ) * u + y * I)) :
    γ = 1 ∧ ∃ a, i = .inl (a, 0) ∧ Φ.side a = σ ∧ Φ.height a = y ∧
      t + Φ.cut τ δ a 1 = Φ.len a - u := by
  have hF := Φ.isTransversal
  have hε := hF.pos
  have hux : |((σ : ℤ) : ℝ) * u| ≤ Φ.ε := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp [abs_of_pos hu.1] <;> linarith [hu.2]
  rcases i with ⟨a, k⟩ | a | ⟨a, i⟩
  · obtain ⟨h1, h2, h3⟩ := hδ.toIsClear.cut_lt a k hi.2
    change t ∈ Icc 0 (Φ.cut τ δ a k - Φ.cut τ δ a (k + 1)) at ht
    change γ • Φ.p a (t + Φ.cut τ δ a (k + 1)) = _ at e
    have hv : 0 < t + Φ.cut τ δ a (k + 1) := by linarith [ht.1]
    obtain ⟨hγ, hyh, hx⟩ := Φ.meet_square hns (x := ((σ : ℤ) : ℝ) * u) hux hy hv
      (by linarith [ht.2]) (by rw [e]; push_cast; rfl)
    have hlen := (Φ.arrive_eq hns a).1
    obtain ⟨hσ, hvu⟩ : Φ.side a = σ ∧ t + Φ.cut τ δ a (k + 1) = Φ.len a - u := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or (Φ.side a) with h | h <;> rw [h] at hx ⊢ <;>
        simp at hx ⊢ <;> linarith [hu.1, ht.2]
    obtain rfl : k = 0 := by
      by_contra hk
      have hcusp : D.point (τ.star a) = none := by
        by_contra hc
        exact hk (hi.2 hc)
      have : Φ.cut τ δ a k ≤ Φ.len a / 2 := by
        rw [cut, if_pos (Or.inr hcusp)]
        exact div_le_div_of_nonneg_left (Φ.len_pos a).le two_pos
          (le_self_pow₀ one_le_two hk)
      linarith [ht.2, hu.2]
    exact ⟨hγ, a, rfl, hσ, hyh.symm, hvu⟩
  · exfalso
    change t ∈ Icc 0 (Φ.height a) at ht
    obtain ⟨-, e'⟩ := hF.free γ _ _
      (hF.mul_I_mem_square ⟨ht.1, ht.2.trans (Φ.height_mem a).2.le⟩)
      (hF.sign_mem_square σ (by rw [abs_of_pos hu.1]; linarith [hu.2]) hy) e
    have := congrArg Complex.re e'
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at this <;> linarith [hu.1]
  · exact absurd e (hδ.turn_ne (a := a) ht γ (by simpa using hδ.outside _ y hux hy))

variable {f : X → ℤˣ}

/-- A test point is off the staircase unless a prong used arrives at it. -/
theorem IsApart.probe_notMem (hδ : Φ.IsApart δ s) (hns : D.NoSaddle) {σ : ℤˣ} {y : ℝ}
    (hy : y ∈ Icc 0 Φ.ε)
    (h : ∀ a, Φ.bdry τ w a = 1 → Φ.side a = σ → Φ.height a ≠ y) :
    Φ.probe σ y ∉ Φ.staircase τ δ w := by
  intro hm
  obtain ⟨⟨γ, i, hi⟩, t, ht, e⟩ := mem_iUnion.1 hm
  obtain ⟨-, a, rfl, hσ, hyh, -⟩ := hδ.eq_of_piece_eq hns hi ht
    (u := Φ.ε / 4) ⟨by linarith [Φ.isTransversal.pos], by linarith [Φ.isTransversal.pos]⟩ hy e
  exact h a hi.1 hσ hyh

omit [T2Space X] in
/-- The test points along the transversal form a vertical segment. -/
theorem isVSeg_probe (σ : ℤˣ) : D.IsVSeg (Φ.probe σ) (Icc 0 Φ.ε) := by
  have hε := Φ.isTransversal.pos
  have h := isVSeg_comp Φ.isTransversal.natural 1 (((σ : ℤ) : ℂ) * (Φ.ε / 4 : ℝ)) (s := Icc 0 Φ.ε)
    fun y hy => by
      have := Φ.isTransversal.sign_mem_square σ (u := Φ.ε / 4)
        (by rw [abs_of_pos (by linarith)]; linarith) hy
      simpa [add_comm] using this
  refine h.congr fun y _ => ?_
  simp [probe, add_comm]

/-- **No change between the heights of the prongs used.** -/
theorem IsApart.probe_eq (hδ : Φ.IsApart δ s) (hns : D.NoSaddle)
    (hf : D.IsSideOn (Φ.pieces τ δ w) (Φ.lengths τ δ w) f univ) {σ : ℤˣ} {y y' : ℝ}
    (hy : y ∈ Icc 0 Φ.ε) (hy' : y' ∈ Icc 0 Φ.ε)
    (h : ∀ c ∈ uIcc y y', ∀ a, Φ.bdry τ w a = 1 → Φ.side a = σ → Φ.height a ≠ c) :
    f (Φ.probe σ y) = f (Φ.probe σ y') := by
  have hsub : uIcc y y' ⊆ Icc 0 Φ.ε := uIcc_subset_Icc hy hy'
  exact hf.apply_eq_of_isPreconnected isPreconnected_uIcc
    ((isVSeg_probe σ).mono hsub).continuousOn
    (fun c hc => hδ.probe_notMem hns (hsub hc) (h c hc)) left_mem_uIcc right_mem_uIcc

variable [Finite κ]

/-- **A change at the height of a prong used.** -/
theorem IsApart.probe_flip (hδ : Φ.IsApart δ s) (hns : D.NoSaddle)
    (hf : D.IsSideOn (Φ.pieces τ δ w) (Φ.lengths τ δ w) f univ) {a : κ} {y y' : ℝ}
    (hy : y ∈ Icc 0 Φ.ε) (hy' : y' ∈ Icc 0 Φ.ε) (hlt : y < Φ.height a) (hlt' : Φ.height a < y')
    (ha : Φ.bdry τ w a = 1)
    (h : ∀ c ∈ Icc y y', ∀ b, Φ.side b = Φ.side a → Φ.height b = c → b = a) :
    f (Φ.probe (Φ.side a) y') = -f (Φ.probe (Φ.side a) y) := by
  have hP := hδ.toIsClear.isPieces (τ := τ) w
  have hε := Φ.isTransversal.pos
  have hsub : Icc y y' ⊆ Icc 0 Φ.ε := Icc_subset_Icc hy.1 hy'.2
  set σ := Φ.side a
  have hu : Φ.ε / 4 ∈ Ioc 0 (Φ.ε / 2) := ⟨by linarith, by linarith⟩
  -- the one passage
  have hsel : Φ.Selected τ w (.inl (a, 0)) := ⟨ha, fun _ => rfl⟩
  set q : (G × {i // Φ.Selected τ w i}) × ℝ :=
    ((1, ⟨.inl (a, 0), hsel⟩), Φ.len a - Φ.ε / 4 - Φ.cut τ δ a 1)
  have hlen := (Φ.arrive_eq hns a).1
  have hc1 : Φ.cut τ δ a 1 ≤ Φ.len a / 2 := by
    by_cases hc : D.point (τ.star a) = none
    · simp [cut, hc]
    · simp [cut, hc]
      linarith [hδ.lt_len a]
  have hq2 : q.2 ∈ Ioo 0 (Φ.pieceLen τ δ (.inl (a, 0))) := by
    show _ < _ ∧ _ < Φ.cut τ δ a 0 - Φ.cut τ δ a 1
    rw [show Φ.cut τ δ a 0 = Φ.len a by simp [cut]]
    exact ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩
  have hqval : Φ.pieces τ δ w q.1 q.2 = Φ.probe σ (Φ.height a) := by
    show (1 : G) • Φ.p a (q.2 + Φ.cut τ δ a 1) = _
    rw [one_smul, show q.2 + Φ.cut τ δ a 1 = Φ.len a - Φ.ε / 4 by simp [q],
      (Φ.arrive_eq hns a).2 _ (by rw [abs_of_pos hu.1]; linarith)]
    rfl
  have honly : ∀ c ∈ Icc y y', ∀ p ∈ passages (Φ.pieces τ δ w) (Φ.lengths τ δ w) (Φ.probe σ c),
      c = Φ.height a ∧ p = q := by
    rintro c hc ⟨⟨γ, i, hi⟩, t⟩ ⟨ht, e⟩
    obtain ⟨rfl, b, rfl, hσ, hcb, hval⟩ := hδ.eq_of_piece_eq hns hi ht hu (hsub hc) e
    obtain rfl := h c hc b hσ hcb
    refine ⟨hcb.symm, Prod.ext rfl ?_⟩
    simp only [q]
    linarith
  have hmem : Φ.height a ∈ Icc y y' := ⟨hlt.le, hlt'.le⟩
  have hqpass : q ∈ passages (Φ.pieces τ δ w) (Φ.lengths τ δ w) (Φ.probe σ (Φ.height a)) :=
    ⟨Ioo_subset_Icc_self hq2, hqval⟩
  obtain ⟨hmul, hends⟩ := multiplicity_eq_one hqpass hq2 fun p hp => (honly _ hmem p hp).2
  have hset : {r ∈ Icc y y' | Φ.probe σ r ∈ pieceSet (Φ.pieces τ δ w) (Φ.lengths τ δ w)} =
      {Φ.height a} := by
    refine Subset.antisymm (fun r ⟨hr, hm⟩ => ?_) (singleton_subset_iff.2 ⟨hmem,
      mem_iUnion.2 ⟨q.1, q.2, Ioo_subset_Icc_self hq2, hqval⟩⟩)
    obtain ⟨p, t, ht, e⟩ := mem_iUnion.1 hm
    exact (honly r hr (p, t) ⟨ht, e⟩).1
  have hoff : ∀ c ∈ Icc y y', c ≠ Φ.height a →
      Φ.probe σ c ∉ pieceSet (Φ.pieces τ δ w) (Φ.lengths τ δ w) := fun c hc hne hm =>
    hne (mem_singleton_iff.1 (hset ▸ (⟨hc, hm⟩ : c ∈ {r ∈ Icc y y' | _})))
  have hle : y ≤ y' := (hlt.trans hlt').le
  have := hf.apply_eq_mul hP hle (Or.inr ((isVSeg_probe σ).mono hsub)) (fun _ _ => mem_univ _)
    (hset ▸ finite_singleton _) (hoff y ⟨le_rfl, hle⟩ hlt.ne) (hoff y' ⟨hle, le_rfl⟩ hlt'.ne')
    fun r hr hm => by
      obtain rfl : r = Φ.height a :=
        mem_singleton_iff.1 (hset ▸ (⟨hr, hm⟩ : r ∈ {r ∈ Icc y y' | _}))
      exact hends
  rw [this, Finset.sum_eq_single (Φ.height a)]
  · rw [hmul, pow_one, neg_one_mul]
  · intro b hb hne
    rw [Finite.mem_toFinset, hset] at hb
    exact absurd hb hne
  · intro hn
    rw [Finite.mem_toFinset, hset] at hn
    exact absurd rfl hn

omit [Finite κ] in
/-- **Returns carry the values.** -/
theorem IsApart.probe_return (hδ : Φ.IsApart δ s)
    (hf : D.IsSideOn (Φ.pieces τ δ w) (Φ.lengths τ δ w) f univ)
    {σ σ' : ℤˣ} {t v T : ℝ} {h : ℝ → X} {γ : G}
    (R : IsReturn D Φ.F Φ.ε σ t h T γ σ' v) (hout : ∀ u ∈ Icc 0 T, D.OutsideStars s (h u)) :
    (∀ u ∈ Ioo 0 T, h u ∉ Φ.staircase τ δ w) ∧
      f (Φ.probe σ t) = f (γ • Φ.probe σ' v) := by
  have hF := Φ.isTransversal
  have hε := hF.pos
  have hoff : ∀ u ∈ Ioo 0 T, h u ∉ Φ.staircase τ δ w := by
    intro u hu hm
    obtain ⟨⟨γ', i, hi⟩, c, hc, e⟩ := mem_iUnion.1 hm
    change γ' • Φ.piece τ δ i c = h u at e
    rcases i with ⟨a, k⟩ | a | ⟨a, i⟩
    · obtain ⟨h1, h2, h3⟩ := hδ.toIsClear.cut_lt a k hi.2
      change c ∈ Icc 0 (Φ.cut τ δ a k - Φ.cut τ δ a (k + 1)) at hc
      exact Φ.return_ne_prong R hu (show 0 < c + Φ.cut τ δ a (k + 1) by linarith [hc.1])
        (by linarith [hc.2]) e.symm
    · exact R.free u hu (e ▸ smul_apply_mem_transversal ⟨hc.1, hc.2.trans (Φ.height_mem a).2.le⟩)
    · exact hδ.turn_ne (a := a) hc γ' (hout u (Ioo_subset_Icc_self hu)) e
  refine ⟨hoff, ?_⟩
  have hT := R.le_length hF
  have hu : Φ.ε / 4 ∈ Icc 0 (min Φ.ε T) := ⟨by linarith, le_min (by linarith) (by linarith)⟩
  have h1 := R.eqOn_start hF hu
  have h2 := R.eqOn_finish hF hu
  simp only at h1 h2
  have := hf.apply_eq_of_isPreconnected (φ := h) isPreconnected_Ioo
    (R.seg.continuousOn.mono Ioo_subset_Icc_self) hoff
    (z := Φ.ε / 4) (w := T - Φ.ε / 4) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [h1, h2] at this
  exact this

/-- **Translates change a side by a sign.** -/
theorem IsClear.exists_sign (hδ : Φ.IsClear δ) [ContinuousConstSMul G X] [PreconnectedSpace X]
    (hf : D.IsSideOn (Φ.pieces τ δ w) (Φ.lengths τ δ w) f univ) (γ : G) :
    ∃ c : ℤˣ, ∀ x ∉ Φ.staircase τ δ w, f (γ • x) = c * f x := by
  have hP := hδ.isPieces (τ := τ) w
  have hf' : D.IsSideOn (Φ.pieces τ δ w) (Φ.lengths τ δ w) (fun y => f (γ • y)) univ :=
    IsSideOn.comp_smul (b := fun i : {i // Φ.Selected τ w i} => Φ.piece τ δ i.1)
      (a := fun i => Φ.pieceLen τ δ i.1) hf γ
  obtain ⟨c, hc⟩ := Parity.exists_forall_eq_mul isPreconnected_univ hP.dense_compl
    fun x _ => hf.sameSide hP hf' (x := x) Filter.univ_mem Filter.univ_mem
  exact ⟨c, fun x hx => hc x (mem_univ x) hx⟩

end Frame

end StandardForms.CurveGraph
