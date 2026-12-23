import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.AmbientMotion
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Thin
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Transfer

/-!
# A wide box of given data on the straight tangle

Data of a box move have a box on the straight tangle that meets only its own slots in the width
of one more slot. The slots run on vertical lines, and heights on them come in the order of the
data.

## Main results

* `Canon.exists_stretch_tuple`: increasing points of two intervals matched;
* `Canon.SlabTangle.isPositiveEmbedding_comp_coordMap`
* `Canon.SlabTangle.exists_straight_chart`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

/-- Increasing points of one interval go to those of another by an increasing smooth map of the
line that takes the ends to the ends, and by its inverse back. -/
theorem exists_stretch_tuple {M : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {t w : Fin M → ℝ}
    (ht : StrictMono t) (hw : StrictMono w) (htm : ∀ i, t i ∈ Ioo 0 A)
    (hwm : ∀ i, w i ∈ Ioo 0 B) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv f x) ∧ StrictMono g ∧
      (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧ f 0 = 0 ∧ f A = B ∧ ∀ i, f (t i) = w i := by
  have hk : 0 < B / A := div_pos hB hA
  obtain ⟨ψ, hψ, hψd, hψout, hψt⟩ := exists_move_tuple (p := (0 : ℝ)) (q := B)
    (t := fun i => B / A * t i) (w := w) (fun a b hab => mul_lt_mul_of_pos_left (ht hab) hk) hw
    (fun i => ⟨mul_pos hk (htm i).1, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hA]
      exact mul_lt_mul_of_pos_left (htm i).2 hB⟩) hwm
  set f : ℝ → ℝ := fun x => ψ (B / A * x)
  have hf : ContDiff ℝ ∞ f := hψ.comp (contDiff_const.mul contDiff_id)
  have hfd : ∀ x, 0 < deriv f x := fun x => by
    rw [show deriv f x = deriv ψ (B / A * x) * (B / A) from
      ((hψ.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul (B / A))).deriv.trans (by simp)]
    exact mul_pos (hψd _) hk
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  have hid : ∀ x, x ≤ 0 ∨ A ≤ x → f x = B / A * x := fun x hx => hψout _ fun hm => by
    rcases hx with hx | hx
    · linarith [hm.1, mul_nonpos_of_nonneg_of_nonpos hk.le hx]
    · have := hm.2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hA] at this
      nlinarith
  have hfs : Surjective f := hf.continuous.surjective
    ((Tendsto.const_mul_atTop hk tendsto_id).congr'
      ((eventually_ge_atTop A).mono fun x hx => (hid x (Or.inr hx)).symm))
    ((Tendsto.const_mul_atBot hk tendsto_id).congr'
      ((eventually_le_atBot 0).mono fun x hx => (hid x (Or.inl hx)).symm))
  set e := (hfm.orderIsoOfSurjective f hfs).toHomeomorph
  refine ⟨f, e.symm, hf, e.contDiff_symm_deriv (f' := deriv f) (fun x => (hfd x).ne')
    (fun x => (hf.differentiable (by simp) x).hasDerivAt) hf, hfd,
    fun x y hxy => hfm.lt_iff_lt.1 ?_, e.symm_apply_apply, e.apply_symm_apply, ?_, ?_, fun i => ?_⟩
  · have h1 := e.apply_symm_apply x
    have h2 := e.apply_symm_apply y
    exact lt_of_eq_of_lt h1 (lt_of_lt_of_eq hxy h2.symm)
  · simpa using hid 0 (Or.inl le_rfl)
  · rw [hid A (Or.inr le_rfl), div_mul_cancel₀ _ hA.ne']
  · show ψ (B / A * t i) = w i
    exact hψt i

namespace SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Increasing changes of the parameter along the bar and of the height keep an embedding
positive. -/
theorem isPositiveEmbedding_comp_coordMap {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ha' : ∀ x, 0 < deriv a x)
    (hb' : ∀ x, 0 < deriv b x) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ BraidWord.coordMap a b) :=
  Skein.isPositiveEmbedding_of_isOrientationPreserving
    (he.2.1.comp (BraidWord.contDiff_coordMap ha hb).contMDiff)
    (he.1.injective.comp (BraidWord.coordMap_injective (strictMono_of_deriv_pos ha').injective
      (strictMono_of_deriv_pos hb').injective))
    (he.isOrientationPreserving.comp
      (BraidWord.isOrientationPreserving_coordMap ha hb fun _ => mul_pos (ha' _) (hb' _))
      (he.2.1.mdifferentiable (by simp))
      ((BraidWord.contDiff_coordMap ha hb).contMDiff.mdifferentiable (by simp)))

variable {n h N : ℕ}

/-- A continuous real function that maps a connected set into a finite one is constant on it. -/
private theorem eq_of_finite_range {u : ℝ → ℝ} {I : Set ℝ} (hI : IsPreconnected I)
    (hu : ContinuousOn u I) {T : Set ℝ} (hT : T.Finite) (hm : MapsTo u I T) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) : u x = u y := by
  by_contra hne
  rcases Ne.lt_or_gt hne with hlt | hlt
  · exact (Ioo_infinite hlt).mono ((Ioo_subset_Icc_self.trans
      (hI.intermediate_value hx hy hu)).trans hm.image_subset) hT
  · exact (Ioo_infinite hlt).mono ((Ioo_subset_Icc_self.trans
      (hI.intermediate_value hy hx hu)).trans hm.image_subset) hT

/-- A continuous real function without a zero on a connected set keeps its sign there. -/
private theorem neg_of_neg {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {u : X → ℝ} (hu : ContinuousOn u S) (h0 : ∀ x ∈ S, u x ≠ 0) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) (hlt : u x < 0) : u y < 0 :=
  ((h0 y hy).lt_or_gt).resolve_right fun hgt =>
    let ⟨z, hz, e⟩ := hS.intermediate_value hx hy hu ⟨hlt.le, hgt.le⟩
    h0 z hz e

/-- If some tangle has a move with given data, the straight tangle has a box for them with the
width of one more slot; the slots run on vertical lines, with heights in the order of the data. -/
theorem exists_straight_chart {d : MoveData n h N} {γ γ' : SlabTangle n h}
    (hd : IsDataMove d γ γ') {σ : SlabTangle n h} (hσ : σ.IsStraight) :
    ∃ e : V → V, Skein.IsPositiveEmbedding (standardOrientation 3) e ∧
      (∀ x ∈ slotMargin (N + 3), e x 2 ∈ Ioo (0 : ℝ) 1 ∧
        (e x ∈ fixedLines n h ↔ ∃ p ∈ d.obstacles, x 0 = (p : ℕ) + 1 ∧ x 1 = 0) ∧
        (e x ∈ σ.image ↔ ∃ p ∉ d.obstacles, x 0 = (p : ℕ) + 1 ∧ x 1 = 0)) ∧
      (∀ p, ∀ z ∈ Icc (-1 : ℝ) 2,
        σ.component (d.colour p) (e (slotLine p z) 2) = e (slotLine p z)) ∧
      ∀ c₀ c₁, c₀ ∈ Icc (-1 : ℝ) 2 → c₁ ∈ Icc (-1 : ℝ) 2 → c₀ < c₁ →
        ∀ a b, d.le a b = true ↔ d.colour a.1 = d.colour b.1 ∧
          e (slotLine a.1 (if a.2 then c₁ else c₀)) 2 ≤
            e (slotLine b.1 (if b.2 then c₁ else c₀)) 2 := by
  obtain ⟨σ', X, e₀, s, -, hins, hs, hle⟩ := hd.transfer σ
  have hc := hins.crosses
  -- the straight tangle and the lines in one formula
  let κ : Fin n ⊕ Fin h → ℝ := Sum.elim (fun i => (i : ℕ) + 1) fun j => ((n + j : ℕ) : ℝ) + 1
  have hκ : Injective κ := by
    rintro (i | j) (i' | j') e <;> simp [κ] at e
    · exact congrArg _ (Fin.ext e)
    · exact absurd i.isLt (by norm_cast at e; omega)
    · exact absurd i'.isLt (by norm_cast at e; omega)
    · exact congrArg _ (Fin.ext e)
  have hcomp : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, σ.component k t = !₂[κ k, 0, t] := by
    rintro (i | j) t ht
    · simpa [component, κ] using hσ i t ht
    · rfl
  -- each slot lies on one vertical line
  have hline : ∀ p, ∀ z ∈ Icc (-1 : ℝ) 2,
      e₀ (slotLine p z) = !₂[κ (d.colour p), 0, e₀ (slotLine p z) 2] := by
    intro p
    have hall : ∀ z ∈ Icc (-1 : ℝ) 2, ∃ k, e₀ (slotLine p z) 0 = κ k ∧
        e₀ (slotLine p z) 1 = 0 := fun z hz => by
      by_cases hp : p ∈ d.obstacles
      · obtain ⟨j, hj0, hj1⟩ :=
          (hc.fixed.superset ⟨_, mem_iUnion₂.2 ⟨p, hp, mem_image_of_mem _ hz⟩, rfl⟩).1
        exact ⟨Sum.inr j, hj0, hj1⟩
      · obtain ⟨hm, -⟩ :=
          hc.straight.superset ⟨_, mem_iUnion₂.2 ⟨p, hp, mem_image_of_mem _ hz⟩, rfl⟩
        obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hm
        rw [← e, hσ i t ht]
        exact ⟨Sum.inl i, by simp [κ], by simp⟩
    have hconst : ∀ z ∈ Icc (-1 : ℝ) 2, e₀ (slotLine p z) 0 = e₀ (slotLine p (-1)) 0 :=
      fun z hz => eq_of_finite_range (T := range κ) (u := fun z => e₀ (slotLine p z) 0)
        isPreconnected_Icc
        ((PiLp.continuous_apply 2 _ 0).comp (hc.contDiff.continuous.comp
          (BraidWord.contDiff_strand _ p).continuous)).continuousOn (finite_range κ)
        (fun z hz => let ⟨k, hk, _⟩ := hall z hz; ⟨k, hk.symm⟩) hz (by norm_num)
    intro z hz
    have h0 : e₀ (slotLine p (-1)) 0 = κ (d.colour p) := by
      have h' := (hs (p, false)).2
      rw [hcomp _ _ (hs (p, false)).1] at h'
      simp only [Bool.false_eq_true, if_false] at h'
      rw [show e₀ (slotLine p (-1)) = _ from h'.symm]
      simp
    obtain ⟨k, -, hk1⟩ := hall z hz
    ext i
    fin_cases i
    · simpa using (hconst z hz).trans h0
    · simpa using hk1
    · simp
  set τ : Fin (N + 2) → ℝ → ℝ := fun p z => e₀ (slotLine p z) 2 with hτ
  have hτc : ∀ p, Continuous (τ p) := fun p => (PiLp.continuous_apply 2 _ 2).comp
    (hc.contDiff.continuous.comp (BraidWord.contDiff_strand _ p).continuous)
  have hτinj : ∀ p q, d.colour p = d.colour q → ∀ z ∈ Icc (-1 : ℝ) 2, ∀ z' ∈ Icc (-1 : ℝ) 2,
      τ p z = τ q z' → p = q ∧ z = z' := fun p q hpq z hz z' hz' e =>
    BraidWord.strand_injective _ (hc.injective (by
      show e₀ (slotLine p z) = e₀ (slotLine q z')
      rw [hline p z hz, hline q z' hz', hpq]
      exact congrArg (fun u : ℝ => (!₂[κ (d.colour q), 0, u] : V)) e))
  -- heights compare as at the ends
  have hend : ∀ a : Fin (N + 2) × Bool, s a = τ a.1 (if a.2 then 2 else -1) := fun a => by
    have h' := congrArg (fun y : V => y 2) (hs a).2
    rw [hcomp _ _ (hs a).1] at h'
    simpa [hτ] using h'
  have hord : ∀ c₀ c₁, c₀ ∈ Icc (-1 : ℝ) 2 → c₁ ∈ Icc (-1 : ℝ) 2 → c₀ < c₁ →
      ∀ a b : Fin (N + 2) × Bool, d.colour a.1 = d.colour b.1 →
        (τ a.1 (if a.2 then c₁ else c₀) ≤ τ b.1 (if b.2 then c₁ else c₀) ↔ s a ≤ s b) := by
    intro c₀ c₁ hc₀ hc₁ hlt a b hab
    have hmem : ∀ (u v : ℝ) (β : Bool), u ∈ Icc (-1 : ℝ) 2 → v ∈ Icc (-1 : ℝ) 2 →
        (if β then v else u) ∈ Icc (-1 : ℝ) 2 := fun u v β hu hv => by cases β <;> simpa
    rw [hend a, hend b]
    rcases eq_or_ne a.1 b.1 with hpq | hpq
    · rw [← hpq]
      obtain ⟨p, β⟩ := a
      obtain ⟨q, β'⟩ := b
      rcases (hτc p).continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num : (-1 : ℝ) ≤ 2)
          (fun z hz z' hz' e => (hτinj p p rfl z hz z' hz' e).2) with hm | hm
      · rw [hm.le_iff_le (hmem _ _ _ hc₀ hc₁) (hmem _ _ _ hc₀ hc₁),
          hm.le_iff_le (hmem _ _ _ (by norm_num) (by norm_num))
            (hmem _ _ _ (by norm_num) (by norm_num))]
        cases β <;> cases β' <;> simp [hlt.le, hlt.not_ge] <;> norm_num
      · rw [hm.le_iff_ge (hmem _ _ _ hc₀ hc₁) (hmem _ _ _ hc₀ hc₁),
          hm.le_iff_ge (hmem _ _ _ (by norm_num) (by norm_num))
            (hmem _ _ _ (by norm_num) (by norm_num))]
        cases β <;> cases β' <;> simp [hlt.le, hlt.not_ge] <;> norm_num
    · have key : ∀ x y, x ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2 →
          y ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2 → τ a.1 x.1 ≤ τ b.1 x.2 →
          τ a.1 y.1 ≤ τ b.1 y.2 := fun x y hx hy hxy => by
        have h0 : ∀ w ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2, τ a.1 w.1 - τ b.1 w.2 ≠ 0 :=
          fun w hw e => hpq (hτinj _ _ hab _ hw.1 _ hw.2 (sub_eq_zero.1 e)).1
        have := neg_of_neg (isPreconnected_Icc.prod isPreconnected_Icc)
          (((hτc a.1).comp continuous_fst).sub ((hτc b.1).comp continuous_snd)).continuousOn
          h0 hx hy (lt_of_le_of_ne (sub_nonpos.2 hxy) (h0 x hx))
        simp only [Pi.sub_apply, comp_apply] at this
        linarith
      exact ⟨key (_, _) (_, _) ⟨hmem _ _ _ hc₀ hc₁, hmem _ _ _ hc₀ hc₁⟩
          ⟨hmem _ _ _ (by norm_num) (by norm_num), hmem _ _ _ (by norm_num) (by norm_num)⟩,
        key (_, _) (_, _) ⟨hmem _ _ _ (by norm_num) (by norm_num),
          hmem _ _ _ (by norm_num) (by norm_num)⟩ ⟨hmem _ _ _ hc₀ hc₁, hmem _ _ _ hc₀ hc₁⟩⟩
  -- the box with room, squeezed along the bar
  obtain ⟨f, -, hf, -, hfd, -, -, -, hf0, hfA, hfp⟩ := exists_stretch_tuple
    (A := (N : ℝ) + 4) (B := (N : ℝ) + 3) (M := N + 2) (t := fun p => ((p : ℕ) : ℝ) + 1)
    (w := fun p => ((p : ℕ) : ℝ) + 1) (by positivity) (by positivity)
    (fun a b hab => by simpa using hab) (fun a b hab => by simpa using hab)
    (fun p => ⟨by positivity, by
      have : ((p : ℕ) : ℝ) ≤ N + 2 := by exact_mod_cast p.isLt.le
      linarith⟩)
    (fun p => ⟨by positivity, by
      have : ((p : ℕ) : ℝ) + 1 ≤ N + 2 := by exact_mod_cast p.isLt
      linarith⟩)
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  have hS := hc.crossesStraight_barShrink (δ := 1 / 4) (by norm_num)
  set j : V → V := BraidWord.coordMap f id
  have hj : MapsTo j (slotMargin (N + 3)) (slotMargin (N + 2)) := fun x hx => by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := hx
    push_cast at b
    refine ⟨⟨?_, ?_⟩, by simpa [j, BraidWord.coordMap] using h1,
      by simpa [j, BraidWord.coordMap] using h2⟩
    · simpa [j, BraidWord.coordMap, hf0] using hfm.monotone a
    · have := hfm.monotone (show x 0 ≤ (N : ℝ) + 4 by linarith)
      simp [j, BraidWord.coordMap, hfA] at this ⊢
      linarith
  have hj0 : ∀ (x : V) (p : Fin (N + 2)),
      (j x 0 = (p : ℕ) + 1 ∧ j x 1 = 0) ↔ x 0 = (p : ℕ) + 1 ∧ x 1 = 0 := fun x p => by
    have := hfm.injective.eq_iff (a := x 0) (b := (p : ℕ) + 1)
    rw [hfp] at this
    simp [j, BraidWord.coordMap, this]
  set q : ℝ → ℝ := fun z => 1 / 2 + 1 / 4 * (z - 1 / 2) with hq
  have hej : ∀ (p : Fin (N + 2)) z, (e₀ ∘ barShrink (1 / 4) ∘ j) (slotLine p z) =
      e₀ (slotLine p (q z)) :=
    fun p z => by
      simp only [comp_apply]
      congr 1
      ext i
      fin_cases i <;> simp [j, BraidWord.coordMap, barShrink, slotLine_eq, hfp, q]
  have hqm : ∀ z ∈ Icc (-1 : ℝ) 2, q z ∈ Icc (-1 : ℝ) 2 := fun z hz =>
    ⟨by simp only [q]; linarith [hz.1], by simp only [q]; linarith [hz.2]⟩
  refine ⟨e₀ ∘ barShrink (1 / 4) ∘ j, isPositiveEmbedding_comp_coordMap
    (isPositiveEmbedding_comp_barShrink hc.isPositiveEmbedding (by norm_num)) hf contDiff_id hfd
    (fun x => by simp), fun x hx => ⟨hS.mem_slab _ (hj hx), ?_, ?_⟩, fun p z hz => ?_,
    fun c₀ c₁ hc₀ hc₁ hlt a b => ?_⟩
  · exact (hS.lines _ (hj hx)).trans (exists_congr fun p => and_congr_right' (hj0 x p))
  · exact (hS.slots _ (hj hx)).trans (exists_congr fun p => and_congr_right' (hj0 x p))
  · have hm := hline p (q z) (hqm z hz)
    rw [hej, hcomp _ _ (Ioo_subset_Icc_self
      (hc.height _ (slotLine_mem_slotBox p (hqm z hz))))]
    exact hm.symm
  · have hqi : ∀ β : Bool, q (if β then c₁ else c₀) = if β then q c₁ else q c₀ := fun β => by
      cases β <;> rfl
    rw [hle, hej, hej, hqi, hqi]
    exact and_congr_right fun hab => (hord _ _ (hqm _ hc₀) (hqm _ hc₁)
      (by simp only [q]; linarith) a b hab).symm

end SlabTangle

end Canon
