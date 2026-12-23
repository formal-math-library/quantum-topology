import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Skein.Grading

/-!
# Arcs in the slots of a box

Where a tangle crosses a box in straight slots, any arcs in the box that continue them and avoid
the obstacles may take their place. In this way insertions exist, and smooth families of arcs
give isotopic tangles.

## Main definitions

* `Canon.SlabTangle.Crosses`: a tangle crosses a box in straight slots;
* `Canon.SlabTangle.IsSlotArcs`: arcs that may take the place of the slots;
* `Canon.SlabTangle.Crosses.insertArcs`: the tangle with arcs in the place of the slots.

## Main results

* `Canon.SlabTangle.IsInsertion.exists_arcs`
* `Canon.SlabTangle.Crosses.joined_insertArcs`
* `Canon.SlabTangle.Crosses.exists_inserted`
-/

noncomputable section

open scoped ContDiff Manifold Topology
open Set Filter Function
open Canon.BraidWord (strand)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ} {e : V → V} {obst : Finset (Fin N)} {γ γ' : SlabTangle n h}
  {A : Fin N → ℝ → V}

/-- The line of the slot `p`, parametrised by height. -/
abbrev slotLine (p : Fin N) : ℝ → V := strand ([] : BraidWord N) p

lemma slotLine_eq (p : Fin N) (z : ℝ) : slotLine p z = !₂[(p : ℝ) + 1, 0, z] :=
  BraidWord.strand_nil p z

lemma slotLine_two (p : Fin N) (z : ℝ) : slotLine p z 2 = z := BraidWord.strand_two _ p z

lemma slotLine_mem_slotBox (p : Fin N) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 2) :
    slotLine p z ∈ slotBox N := by
  have hp : (p : ℝ) + 1 ≤ N := by exact_mod_cast p.isLt
  have h0 : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [slotLine_eq, h0, hz.1, hz.2]

theorem strand_mem_slotBox (w : BraidWord N) (p : Fin N) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 2) :
    strand w p z ∈ slotBox N := by
  obtain ⟨⟨a, b⟩, c⟩ := BraidWord.strand_mem_box w p (w.length * (1 - z))
  rw [abs_le] at c
  simp [slotBox, strand]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [c.1], by linarith [c.2]⟩, hz⟩

lemma isCompact_slotBox (N : ℕ) : IsCompact (slotBox N) := by
  have h : slotBox N = (EuclideanSpace.equiv (Fin 3) ℝ).symm '' pi univ
      ![Icc (0 : ℝ) (N + 1), Icc (-1 : ℝ) 1, Icc (-1 : ℝ) 2] := by
    rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    ext x
    simp [slotBox, Fin.forall_fin_succ]
  rw [h]
  refine (isCompact_univ_pi fun i => ?_).image (ContinuousLinearEquiv.continuous _)
  fin_cases i <;> exact isCompact_Icc

/-- A map that is the identity outside the box fixes what is level with its top and bottom
faces. -/
lemma eq_self_of_height {Φ : V → V} (hc : Continuous Φ) (hout : ∀ x ∉ slotBox N, Φ x = x) {x : V}
    (hx : x 2 ∉ Ioo (-1 : ℝ) 2) : Φ x = x := by
  have hd : Continuous fun t : ℝ => x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by fun_prop
  have he : ∀ t : ℝ, (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : V) 2 = x 2 + t :=
    fun t => by simp
  have key : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 0 → (∀ᶠ t in l, x 2 + t ∉ Icc (-1 : ℝ) 2) →
      Φ x = x := fun l _ hl hev => by
    refine tendsto_nhds_unique (l := l)
      (((hc.comp hd).tendsto' 0 (Φ x) (by simp)).mono_left hl)
      (((hd.tendsto' 0 x (by simp)).mono_left hl).congr' ?_)
    filter_upwards [hev] with t ht
    exact (hout _ fun hb => ht (he t ▸ hb.2.2)).symm
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with h | h
  · exact key (𝓝[<] 0) nhdsWithin_le_nhds
      (eventually_nhdsWithin_of_forall fun t (ht : t < 0) hm => by linarith [hm.1])
  · exact key (𝓝[>] 0) nhdsWithin_le_nhds
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) hm => by linarith [hm.2])

/-- The tangle `γ` crosses the box of the chart `e` in straight slots off the obstacles, and the
fixed lines cross it in the obstacles. -/
structure Crosses (e : V → V) (obst : Finset (Fin N)) (γ : SlabTangle n h) : Prop where
  isPositiveEmbedding : Skein.IsPositiveEmbedding (standardOrientation 3) e
  height : ∀ x ∈ slotBox N, e x 2 ∈ Ioo (0 : ℝ) 1
  fixed : fixedLines n h ∩ e '' slotBox N = e '' ⋃ p ∈ obst, slot p
  straight : γ.image ∩ e '' slotBox N = e '' ⋃ p ∉ obst, slot p

/-- Where something is inserted, the tangle crosses the box in straight slots. -/
lemma IsInserted.crosses {X : Fin N → Set V} (h : IsInserted e obst X γ γ') : Crosses e obst γ :=
  let ⟨he, hht, hf, hs, _⟩ := h
  ⟨he, hht, hf, hs⟩

/-- Arcs that may take the place of the slots: they continue the slots beyond the box, stay in
it, are disjoint, and those off the obstacles avoid the obstacles. -/
structure IsSlotArcs (obst : Finset (Fin N)) (A : Fin N → ℝ → V) : Prop where
  contDiff : ∀ p, ContDiff ℝ ∞ (A p)
  deriv_ne_zero : ∀ p z, deriv (A p) z ≠ 0
  straight : ∀ p, ∀ z ∉ Ioo (-1 : ℝ) 2, A p z = slotLine p z
  mem : ∀ p, ∀ z ∈ Icc (-1 : ℝ) 2, A p z ∈ slotBox N
  injective : ∀ p q, ∀ z ∈ Icc (-1 : ℝ) 2, ∀ z' ∈ Icc (-1 : ℝ) 2, A p z = A q z' → p = q ∧ z = z'
  avoids : ∀ p ∉ obst, ∀ q ∈ obst, ∀ z ∈ Icc (-1 : ℝ) 2, A p z ∉ slot q

lemma hasDerivAt_slotLine (p : Fin N) (z : ℝ) :
    HasDerivAt (slotLine p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) z := by
  have : slotLine p = fun z => slotLine p 0 + z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext z
    ext i
    fin_cases i <;> simp [slotLine_eq]
  rw [this]
  simpa using ((hasDerivAt_id' z).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
    (slotLine p 0)

/-- The straight slots themselves. -/
lemma isSlotArcs_slotLine (obst : Finset (Fin N)) : IsSlotArcs obst (slotLine (N := N)) where
  contDiff p := BraidWord.contDiff_strand _ p
  deriv_ne_zero p z := by
    rw [(hasDerivAt_slotLine p z).deriv]
    simp
  straight _ _ _ := rfl
  mem p _ hz := slotLine_mem_slotBox p hz
  injective p q _ _ _ _ e := BraidWord.strand_injective _ e
  avoids p hp q hq z _ := by
    rintro ⟨z', -, e⟩
    exact hp ((BraidWord.strand_injective _ e).1 ▸ hq)

/-- A diffeomorphism supported in the box takes arcs that continue the slots to arcs in the slots,
if the images off the obstacles avoid the obstacles. -/
theorem isSlotArcs_map {Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (hout : ∀ x ∉ slotBox N, Φ x = x)
    (hs : ∀ p, ContDiff ℝ ∞ (A p)) (hd : ∀ p z, deriv (A p) z ≠ 0)
    (hstr : ∀ p, ∀ z ∉ Ioo (-1 : ℝ) 2, A p z = slotLine p z)
    (hmem : ∀ p, ∀ z ∈ Icc (-1 : ℝ) 2, A p z ∈ slotBox N)
    (hinj : ∀ p q, ∀ z ∈ Icc (-1 : ℝ) 2, ∀ z' ∈ Icc (-1 : ℝ) 2, A p z = A q z' → p = q ∧ z = z')
    (hav : ∀ p ∉ obst, ∀ q ∈ obst, ∀ z ∈ Icc (-1 : ℝ) 2, Φ (A p z) ∉ slot q) :
    IsSlotArcs obst fun p z => Φ (A p z) where
  contDiff p := Φ.contMDiff.contDiff.comp (hs p)
  deriv_ne_zero p z h0 := by
    have ha : HasDerivAt (A p) (deriv (A p) z) z :=
      ((hs p).differentiable (by simp) z).hasDerivAt
    have hΦ := ((Φ.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
      ha).deriv
    rw [Function.comp_def, h0] at hΦ
    have hb : Injective (fderiv ℝ Φ (A p z)) := by
      rw [← mfderiv_eq_fderiv]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) (A p z)).injective
    exact hd p z (hb (hΦ.symm.trans (map_zero _).symm))
  straight p z hz := by
    rw [hstr p z hz]
    exact eq_self_of_height Φ.continuous hout (by rwa [slotLine_two])
  mem p z hz := by
    by_contra hn
    have e : Φ (A p z) = A p z := Φ.injective (hout _ hn)
    exact hn (e.symm ▸ hmem p z hz)
  injective p q z hz z' hz' e := hinj p q z hz z' hz' (Φ.injective e)
  avoids := hav

/-- The tracks of a pure word, moved so that those at the obstacles are straight, are arcs in the
slots. -/
theorem isSlotArcs_map_strand {Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (hout : ∀ x ∉ slotBox N, Φ x = x)
    {w : BraidWord N} (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    (hobst : ∀ q ∈ obst, Φ '' (strand w q '' Icc (-1 : ℝ) 2) = slot q) :
    IsSlotArcs obst fun p z => Φ (strand w p z) := by
  refine isSlotArcs_map hout (BraidWord.contDiff_strand w) (fun p z h0 => ?_) (fun p z hz => ?_)
    (fun p z hz => ?_) (fun p q z _ z' _ e => BraidWord.strand_injective w e)
    fun p hp q hq z hz => ?_
  · have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt z
      ((BraidWord.contDiff_strand w p).differentiable (by simp) z).hasDerivAt
    rw [h0, map_zero] at this
    exact one_ne_zero ((hasDerivAt_id' z).unique
      (by simpa [Function.comp_def, BraidWord.strand_two] using this))
  · exact BraidWord.strand_eq_nil w hw p fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact strand_mem_slotBox w p hz
  · rw [← hobst q hq, image_image]
    rintro ⟨z', -, e⟩
    exact hp ((BraidWord.strand_injective w (Φ.injective e)).1 ▸ hq)

/-- The tracks of a pure insertion are arcs in the slots. -/
theorem IsInsertion.exists_arcs {g : BraidGroup N} {X : Fin N → Set V}
    (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1) :
    ∃ A, IsSlotArcs obst A ∧ ∀ p, X p = A p '' Icc (-1 : ℝ) 2 := by
  obtain ⟨w, Φ, hw, hout, hXw, hobst⟩ := hX
  exact ⟨fun p z => Φ (strand w p z), isSlotArcs_map_strand hout (by rw [hw, hg])
    fun q hq => (hXw q).symm.trans (hobst q hq), fun p => by rw [hXw, image_image]⟩

open Classical in
/-- The arcs `A` in the place of the slots of the box of `e`. -/
def replaceSlots (e : V → V) (A : Fin N → ℝ → V) (x : V) : V :=
  if hx : ∃ p, ∃ z ∈ Icc (-1 : ℝ) 2, e (slotLine p z) = x then
    e (A hx.choose hx.choose_spec.choose) else x

lemma replaceSlots_of_notMem (A : Fin N → ℝ → V) {x : V} (hx : x ∉ e '' slotBox N) :
    replaceSlots e A x = x :=
  dif_neg fun ⟨p, _, hz, hxe⟩ => hx ⟨_, slotLine_mem_slotBox p hz, hxe⟩

namespace Crosses

lemma injective (hc : Crosses e obst γ) : Injective e := hc.isPositiveEmbedding.1.injective

lemma contDiff (hc : Crosses e obst γ) : ContDiff ℝ ∞ e :=
  hc.isPositiveEmbedding.2.1.contDiff

lemma bijective_fderiv (hc : Crosses e obst γ) (x : V) : Bijective (fderiv ℝ e x) := by
  have h := hc.isPositiveEmbedding.bijective_mfderiv x
  rwa [mfderiv_eq_fderiv] at h

lemma isClosed_box (hc : Crosses e obst γ) : IsClosed (e '' slotBox N) :=
  ((isCompact_slotBox N).image hc.contDiff.continuous).isClosed

lemma replaceSlots_slot (hc : Crosses e obst γ) (A : Fin N → ℝ → V) (p : Fin N) {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 2) : replaceSlots e A (e (slotLine p z)) = e (A p z) := by
  have hx : ∃ q, ∃ y ∈ Icc (-1 : ℝ) 2, e (slotLine q y) = e (slotLine p z) := ⟨p, z, hz, rfl⟩
  rw [replaceSlots, dif_pos hx]
  have key : ∀ q y, slotLine q y = slotLine p z → e (A q y) = e (A p z) := fun q y hq => by
    obtain ⟨rfl, rfl⟩ := BraidWord.strand_injective _ hq
    rfl
  exact key _ _ (hc.injective hx.choose_spec.choose_spec.2)

/-- A point of the tangle in the box is on a slot off the obstacles. -/
lemma exists_slot (hc : Crosses e obst γ) {i : Fin n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : γ.toFun i t ∈ e '' slotBox N) :
    ∃ p ∉ obst, ∃ z ∈ Icc (-1 : ℝ) 2, γ.toFun i t = e (slotLine p z) := by
  obtain ⟨x, hx, hxe⟩ := hc.straight.subset ⟨mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩, hb⟩
  simp only [mem_iUnion] at hx
  obtain ⟨p, hp, z, hz, rfl⟩ := hx
  exact ⟨p, hp, z, hz, hxe.symm⟩

/-- Near the ends of the unit interval the tangle is away from the box. -/
lemma exists_margin (hc : Crosses e obst γ) : ∃ δ > (0 : ℝ), ∀ i t, t < δ ∨ 1 - δ < t →
    γ.toFun i t = !₂[(i : ℝ) + 1, 0, t] ∧ γ.toFun i t ∉ e '' slotBox N := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  have hne : (slotBox N).Nonempty :=
    ⟨0, by simp [slotBox]; positivity⟩
  have hcont : ContinuousOn (fun x => e x 2) (slotBox N) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hc.contDiff.continuous).continuousOn
  obtain ⟨a, ha, hmin⟩ := (isCompact_slotBox N).exists_isMinOn hne hcont
  obtain ⟨b, hb, hmax⟩ := (isCompact_slotBox N).exists_isMaxOn hne hcont
  refine ⟨min δ (min (e a 2) (1 - e b 2)), lt_min hδ (lt_min (hc.height a ha).1
    (sub_pos.2 (hc.height b hb).2)), fun i t ht => ?_⟩
  have h₁ := min_le_left δ (min (e a 2) (1 - e b 2))
  have h₂ := (min_le_right δ (min (e a 2) (1 - e b 2))).trans (min_le_left _ _)
  have h₃ := (min_le_right δ (min (e a 2) (1 - e b 2))).trans (min_le_right _ _)
  have hv' := hv i t (ht.imp (fun h => h.trans_le h₁) fun h => by linarith)
  refine ⟨hv', fun ⟨x, hx, hxe⟩ => ?_⟩
  have e2 : e x 2 = t := by rw [hxe, hv']; simp
  have hlo : e a 2 ≤ e x 2 := hmin hx
  have hhi : e x 2 ≤ e b 2 := hmax hx
  rcases ht with h | h <;> linarith

/-- The tangle is in the box only at times of the open unit interval. -/
lemma time_mem (hc : Crosses e obst γ) {i : Fin n} {t : ℝ}
    (hb : γ.toFun i t ∈ e '' slotBox N) : t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, h⟩ := hc.exists_margin
  by_contra hn
  simp only [mem_Ioo, not_and_or, not_lt] at hn
  exact (h i t (hn.imp (fun h => h.trans_lt hδ) fun h => by linarith)).2 hb

/-- Along smooth families of charts and tangles, near a time at which a tangle is on a slot it is
read in the chart, on that slot or beyond its ends. -/
lemma exists_chart {e : ℝ → V → V} {Ψ : ℝ → SlabTangle n h}
    (he : ContDiff ℝ ∞ fun q : ℝ × V => e q.1 q.2)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2)
    (hc : ∀ s, Crosses (e s) obst (Ψ s)) {i : Fin n} {s₀ t₀ : ℝ} {p : Fin N} {z₀ : ℝ}
    (ht₀ : (Ψ s₀).toFun i t₀ = e s₀ (slotLine p z₀)) :
    ∃ y : ℝ × ℝ → V, ContDiffAt ℝ ∞ y (s₀, t₀) ∧ y (s₀, t₀) = slotLine p z₀ ∧
      ∀ᶠ q in 𝓝 (s₀, t₀), (Ψ q.1).toFun i q.2 = e q.1 (y q) ∧
        (y q 2 ∈ Icc (-1 : ℝ) 2 → y q = slotLine p (y q 2)) := by
  set E : ℝ × V → ℝ × V := fun q => (q.1, e q.1 q.2) with hE
  have hEs : ContDiff ℝ ∞ E := contDiff_fst.prodMk he
  have hEb : Bijective (fderiv ℝ E (s₀, slotLine p z₀)) := by
    have hi : Injective (fderiv ℝ E (s₀, slotLine p z₀)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := (s₀, slotLine p z₀))).prodMk
        (he.differentiable (by simp) _).hasFDerivAt).fderiv] at hv
      obtain ⟨v₁, v₂⟩ := v
      simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero,
        ContinuousLinearMap.coe_fst'] at hv
      obtain ⟨rfl, hv₂⟩ := hv
      have h1 : HasFDerivAt (e s₀) ((fderiv ℝ (fun q : ℝ × V => e q.1 q.2)
          (s₀, slotLine p z₀)).comp ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V)))
          (slotLine p z₀) :=
        (he.differentiable (by simp) _).hasFDerivAt.comp (slotLine p z₀)
          ((hasFDerivAt_const s₀ _).prodMk (hasFDerivAt_id _))
      have := ((hc s₀).bijective_fderiv (slotLine p z₀)).1 (a₁ := v₂) (a₂ := 0) (by
        rw [h1.fderiv, map_zero]
        simpa using hv₂)
      simp [this]
    exact ⟨hi, LinearMap.surjective_of_injective
      (f := (fderiv ℝ E (s₀, slotLine p z₀)).toLinearMap) hi⟩
  obtain ⟨χ, hχm, -, hχe, -, hχi⟩ :=
    exists_smoothChart isOpen_univ hEs.contDiffOn (mem_univ _) hEb
  set G : ℝ × ℝ → ℝ × V := fun q => (q.1, (Ψ q.1).toFun i q.2) with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_fst.prodMk (hΨ i)
  have hval : χ (s₀, slotLine p z₀) = G (s₀, t₀) := by rw [hχe hχm, hG, hE]; simp [ht₀]
  have hGm : G (s₀, t₀) ∈ χ.target := hval ▸ χ.map_source hχm
  set y : ℝ × ℝ → V := fun q => (χ.symm (G q)).2
  have hy : ContDiffAt ℝ ∞ y (s₀, t₀) :=
    contDiffAt_snd.comp (s₀, t₀)
      ((hχi.contDiffAt (χ.open_target.mem_nhds hGm)).comp (s₀, t₀) hGs.contDiffAt)
  have hy₀ : y (s₀, t₀) = slotLine p z₀ := by simp only [y, ← hval, χ.left_inv hχm]
  refine ⟨y, hy, hy₀, ?_⟩
  have hopen : IsOpen {x : V | x 0 ∈ Ioo ((p : ℝ) + 1 / 2) ((p : ℝ) + 3 / 2) ∧
      x 1 ∈ Ioo (-1 : ℝ) 1} :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  filter_upwards [(χ.open_target.preimage hGs.continuous).mem_nhds hGm,
    hy.continuousAt.preimage_mem_nhds (hopen.mem_nhds (show slotLine p z₀ ∈ _ by
      simp [slotLine_eq]; norm_num) |> (hy₀ ▸ ·))] with q hqt hnear
  have he1 := χ.right_inv hqt
  rw [hχe (χ.map_target hqt)] at he1
  obtain ⟨hq1, hq2⟩ := Prod.mk.inj he1
  rw [hq1] at hq2
  refine ⟨hq2.symm, fun hz => ?_⟩
  obtain ⟨⟨h₀, h₀'⟩, h₁⟩ := hnear
  have hp : ((p : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast p.isLt
  have hb : y q ∈ slotBox N :=
    ⟨⟨by linarith [p.val.cast_nonneg (α := ℝ)], by linarith⟩, Ioo_subset_Icc_self h₁, hz⟩
  have hb' : (Ψ q.1).toFun i q.2 ∈ e q.1 '' slotBox N := ⟨_, hb, hq2⟩
  obtain ⟨r, -, z, -, hr⟩ :=
    (hc q.1).exists_slot (Ioo_subset_Icc_self ((hc q.1).time_mem hb')) hb'
  have hyr : y q = slotLine r z := (hc q.1).injective (hq2.trans hr)
  have e0 : y q 0 = (r : ℝ) + 1 := by rw [hyr, slotLine_eq]; simp
  obtain rfl : r = p := by
    have a₁ : (p : ℕ) < (r : ℕ) + 1 := by
      exact_mod_cast (show ((p : ℕ) : ℝ) < (r : ℕ) + 1 by linarith)
    have a₂ : (r : ℕ) < (p : ℕ) + 1 := by
      exact_mod_cast (show ((r : ℕ) : ℝ) < (p : ℕ) + 1 by linarith)
    exact Fin.ext (by omega)
  rw [hyr, slotLine_two]

/-- Near a time on a slot, replaced arcs are read in the chart. -/
lemma replaceSlots_eq (hc : Crosses e obst γ) (hA : IsSlotArcs obst A) {i : Fin n} {t : ℝ}
    {p : Fin N} {y : V} (hy : γ.toFun i t = e y)
    (hp : y 2 ∈ Icc (-1 : ℝ) 2 → y = slotLine p (y 2)) :
    replaceSlots e A (γ.toFun i t) = e (A p (y 2) + (y - slotLine p (y 2))) := by
  by_cases hz : y 2 ∈ Icc (-1 : ℝ) 2
  · rw [hy, sub_eq_zero.2 (hp hz), add_zero]
    conv_lhs => rw [hp hz]
    exact hc.replaceSlots_slot A p hz
  · rw [hy, replaceSlots_of_notMem, hA.straight p _ fun h => hz (Ioo_subset_Icc_self h),
      add_sub_cancel]
    rintro ⟨x, hx, hxe⟩
    exact hz (hc.injective hxe ▸ hx).2.2

/-- Along smooth families of charts, tangles and arcs, replaced arcs are smooth. -/
lemma contDiff_replace {e : ℝ → V → V} {Ψ : ℝ → SlabTangle n h}
    (he : ContDiff ℝ ∞ fun q : ℝ × V => e q.1 q.2)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2)
    (hc : ∀ s, Crosses (e s) obst (Ψ s)) {A : ℝ → Fin N → ℝ → V}
    (hA : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 p q.2) (hA' : ∀ s, IsSlotArcs obst (A s))
    (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => replaceSlots (e q.1) (A q.1) ((Ψ q.1).toFun i q.2) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨s₀, t₀⟩ => ?_
  by_cases ht₀ : (Ψ s₀).toFun i t₀ ∈ e s₀ '' slotBox N
  · obtain ⟨p, -, z₀, -, hp⟩ :=
      (hc s₀).exists_slot (Ioo_subset_Icc_self ((hc s₀).time_mem ht₀)) ht₀
    obtain ⟨y, hy, -, hev⟩ := exists_chart he hΨ hc hp
    have hz : ContDiffAt ℝ ∞ (fun q => y q 2) (s₀, t₀) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp _ hy
    have hF : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        e q.1 (A q.1 p (y q 2) + (y q - slotLine p (y q 2)))) (s₀, t₀) :=
      he.contDiffAt.comp (s₀, t₀) (contDiffAt_fst.prodMk
        (((hA p).contDiffAt.comp _ (contDiffAt_fst.prodMk hz)).add
          (hy.sub ((BraidWord.contDiff_strand _ p).contDiffAt.comp _ hz))))
    exact hF.congr_of_eventuallyEq (hev.mono fun q hq =>
      (hc q.1).replaceSlots_eq (hA' q.1) hq.1 hq.2)
  · refine (hΨ i).contDiffAt.congr_of_eventuallyEq ?_
    have hcl : IsClosed {q : ℝ × ℝ | (Ψ q.1).toFun i q.2 ∈ e q.1 '' slotBox N} := by
      have : CompactSpace (slotBox N) := isCompact_iff_compactSpace.1 (isCompact_slotBox N)
      have e1 : {q : ℝ × ℝ | (Ψ q.1).toFun i q.2 ∈ e q.1 '' slotBox N} =
          Prod.fst '' {r : (ℝ × ℝ) × slotBox N | e r.1.1 r.2 = (Ψ r.1.1).toFun i r.1.2} := by
        ext q
        exact ⟨fun ⟨x, hx, hxe⟩ => ⟨(q, ⟨x, hx⟩), hxe, rfl⟩,
          fun ⟨r, hr, hq⟩ => hq ▸ ⟨r.2, r.2.2, hr⟩⟩
      rw [e1]
      exact isClosedMap_fst_of_compactSpace _ (isClosed_eq
        (he.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) ((hΨ i).continuous.comp continuous_fst))
    filter_upwards [hcl.isOpen_compl.mem_nhds ht₀] with q hq
    exact replaceSlots_of_notMem _ hq

/-- Replaced arcs are regular. -/
lemma deriv_replace_ne_zero (hc : Crosses e obst γ) (hA : IsSlotArcs obst A) (i : Fin n) {t₀ : ℝ}
    (ht : t₀ ∈ Icc (0 : ℝ) 1) :
    deriv (fun t => replaceSlots e A (γ.toFun i t)) t₀ ≠ 0 := by
  by_cases ht₀ : γ.toFun i t₀ ∈ e '' slotBox N
  · obtain ⟨p, -, z₀, hz₀, hp⟩ := hc.exists_slot ht ht₀
    obtain ⟨Y, hY, hY₀, hev'⟩ := exists_chart (e := fun _ => e) (Ψ := fun _ => γ) (s₀ := 0)
      (hc.contDiff.comp contDiff_snd) (fun j => (γ.smooth j).comp contDiff_snd) (fun _ => hc) hp
    set y : ℝ → V := fun t => Y (0, t)
    have hy : ContDiffAt ℝ ∞ y t₀ := hY.comp t₀ (contDiffAt_const.prodMk contDiffAt_id)
    have hev : ∀ᶠ t in 𝓝 t₀, γ.toFun i t = e (y t) ∧
        (y t 2 ∈ Icc (-1 : ℝ) 2 → y t = slotLine p (y t 2)) :=
      (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually hev'
    set ζ : ℝ → ℝ := fun t => y t 2
    have hζ₀ : ζ t₀ = z₀ := by simp [ζ, y, hY₀, slotLine_two]
    have hyd : HasDerivAt y (deriv y t₀) t₀ := (hy.differentiableAt (by simp)).hasDerivAt
    have hζd : HasDerivAt ζ (deriv y t₀ 2) t₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t₀ hyd
    have hy'0 : deriv y t₀ ≠ 0 := fun h0 => by
      have hcomp : HasDerivAt (fun t => e (y t)) 0 t₀ := by
        have := ((hc.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t₀ hyd
        rw [h0, map_zero] at this
        exact this
      exact γ.deriv_ne_zero i t₀ ht
        (hcomp.congr_of_eventuallyEq (hev.mono fun t h => h.1)).deriv
    have hAd : HasDerivAt (A p) (deriv (A p) z₀) (ζ t₀) :=
      hζ₀.symm ▸ ((hA.contDiff p).differentiable (by simp) z₀).hasDerivAt
    set u : V := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    set v := deriv y t₀ 2 • deriv (A p) z₀ + (deriv y t₀ - deriv y t₀ 2 • u) with hv
    have hF : HasDerivAt (fun t => A p (ζ t) + (y t - slotLine p (ζ t))) v t₀ :=
      (hAd.scomp t₀ hζd).add (hyd.sub ((hasDerivAt_slotLine p _).scomp t₀ hζd))
    have hv0 : v ≠ 0 := by
      by_cases hz : z₀ ∈ Ioo (-1 : ℝ) 2
      · have hline : y =ᶠ[𝓝 t₀] fun t => slotLine p (ζ t) := by
          filter_upwards [hev, hζd.continuousAt.preimage_mem_nhds
            (Icc_mem_nhds (hζ₀.symm ▸ hz.1) (hζ₀.symm ▸ hz.2))] with t h h'
          exact h.2 h'
        have e1 : deriv y t₀ = deriv y t₀ 2 • u :=
          (hyd.congr_of_eventuallyEq hline.symm).unique
            ((hasDerivAt_slotLine p _).scomp t₀ hζd)
        rw [hv, sub_eq_zero.2 e1, add_zero]
        refine smul_ne_zero (fun h0 => hy'0 ?_) (hA.deriv_ne_zero p z₀)
        rw [e1, h0, zero_smul]
      · have hd : deriv (A p) z₀ = u := by
          have hs : ∀ S : Set ℝ, UniqueDiffWithinAt ℝ S z₀ → (∀ z ∈ S, z ∉ Ioo (-1 : ℝ) 2) →
              deriv (A p) z₀ = u := fun S hu hS =>
            hu.eq_deriv _ ((hA.contDiff p).differentiable (by simp) z₀).hasDerivAt.hasDerivWithinAt
              ((hasDerivAt_slotLine p z₀).hasDerivWithinAt.congr
                (fun z h => hA.straight p z (hS z h))
                (hA.straight p z₀ hz))
          rcases not_and_or.1 hz with h | h
          · exact hs (Iic z₀) (uniqueDiffOn_Iic z₀ z₀ self_mem_Iic) fun z hz' h' =>
              h (h'.1.trans_le hz')
          · exact hs (Ici z₀) (uniqueDiffOn_Ici z₀ z₀ self_mem_Ici) fun z hz' h' =>
              h (lt_of_le_of_lt hz' h'.2)
        rwa [hv, hd, add_sub_cancel]
    have hcomp := ((hc.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t₀ hF)
      |>.congr_of_eventuallyEq (hev.mono fun t h => hc.replaceSlots_eq hA h.1 h.2)
    rw [hcomp.deriv]
    exact fun h0 => hv0 ((hc.bijective_fderiv _).1 (h0.trans (map_zero _).symm))
  · have : (fun t => replaceSlots e A (γ.toFun i t)) =ᶠ[𝓝 t₀] γ.toFun i := by
      filter_upwards [(γ.smooth i).continuous.continuousAt
        (hc.isClosed_box.isOpen_compl.mem_nhds ht₀)] with t h
      exact replaceSlots_of_notMem _ h
    rw [this.deriv_eq]
    exact γ.deriv_ne_zero i t₀ ht

variable (hc : Crosses e obst γ)

include hc

/-- Points of the tangle after replacing are on arcs or off the box. -/
lemma replace_cases (A : Fin N → ℝ → V) {i : Fin n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ p ∉ obst, ∃ z ∈ Icc (-1 : ℝ) 2, γ.toFun i t = e (slotLine p z) ∧
        replaceSlots e A (γ.toFun i t) = e (A p z)) ∨
      γ.toFun i t ∉ e '' slotBox N ∧ replaceSlots e A (γ.toFun i t) = γ.toFun i t := by
  by_cases hb : γ.toFun i t ∈ e '' slotBox N
  · obtain ⟨p, hp, z, hz, he⟩ := hc.exists_slot ht hb
    exact Or.inl ⟨p, hp, z, hz, he, he ▸ hc.replaceSlots_slot A p hz⟩
  · exact Or.inr ⟨hb, replaceSlots_of_notMem A hb⟩

/-- The tangle with arcs in the place of the slots. -/
def insertArcs (hA : IsSlotArcs obst A) : SlabTangle n h where
  toFun i t := replaceSlots e A (γ.toFun i t)
  smooth i := (contDiff_replace (e := fun _ => e) (Ψ := fun _ => γ) (A := fun _ => A)
      (hc.contDiff.comp contDiff_snd) (fun j => (γ.smooth j).comp contDiff_snd) (fun _ => hc)
      (fun p => (hA.contDiff p).comp contDiff_snd) (fun _ => hA) i).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  deriv_ne_zero i _ ht := hc.deriv_replace_ne_zero hA i ht
  vertical := by
    obtain ⟨δ, hδ, h⟩ := hc.exists_margin
    exact ⟨δ, hδ, fun i t ht =>
      (replaceSlots_of_notMem _ (h i t ht).2).trans (h i t ht).1⟩
  mem_slab i t ht := by
    rcases hc.replace_cases A (i := i) (Ioo_subset_Icc_self ht) with
      ⟨p, -, z, hz, -, e'⟩ | ⟨-, e'⟩ <;> rw [e']
    exacts [hc.height _ (hA.mem p z hz), γ.mem_slab i t ht]
  injective i j s hs t ht hst := by
    rcases hc.replace_cases A (i := i) hs with ⟨p, -, z, hz, hi, ei⟩ | ⟨hi, ei⟩ <;>
      rcases hc.replace_cases A (i := j) ht with ⟨q, -, z', hz', hj, ej⟩ | ⟨hj, ej⟩ <;>
      rw [ei, ej] at hst
    · obtain ⟨rfl, rfl⟩ := hA.injective p q z hz z' hz' (hc.injective hst)
      exact γ.injective i j s hs t ht (hi.trans hj.symm)
    · exact absurd ⟨_, hA.mem p z hz, hst⟩ hj
    · exact absurd ⟨_, hA.mem q z' hz', hst.symm⟩ hi
    · exact γ.injective i j s hs t ht hst
  avoids i t ht := by
    rcases hc.replace_cases A (i := i) ht with ⟨p, hp, z, hz, -, e'⟩ | ⟨-, e'⟩ <;> rw [e']
    · intro hf
      obtain ⟨x, hx, hxe⟩ := hc.fixed.subset ⟨hf, _, hA.mem p z hz, rfl⟩
      simp only [mem_iUnion] at hx
      obtain ⟨q, hq, hx⟩ := hx
      exact hA.avoids p hp q hq z hz (hc.injective hxe ▸ hx)
    · exact γ.avoids i t ht

lemma insertArcs_toFun (hA : IsSlotArcs obst A) (i : Fin n) (t : ℝ) :
    (hc.insertArcs hA).toFun i t = replaceSlots e A (γ.toFun i t) := rfl

/-- The arcs are inserted. -/
theorem isInserted_insertArcs (hA : IsSlotArcs obst A) :
    IsInserted e obst (fun p => A p '' Icc (-1 : ℝ) 2) γ (hc.insertArcs hA) := by
  refine ⟨hc.isPositiveEmbedding, hc.height, hc.fixed, hc.straight, Subset.antisymm ?_ ?_,
    fun i => Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx, hb⟩
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [insertArcs_toFun] at hb ⊢
    rcases hc.replace_cases A (i := i) ht with ⟨p, hp, z, hz, -, e'⟩ | ⟨hi, e'⟩
    · rw [e']
      exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨p, hp, mem_image_of_mem _ hz⟩)
    · exact absurd (e' ▸ hb) hi
  · rintro _ ⟨x, hx, rfl⟩
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, z, hz, rfl⟩ := hx
    refine ⟨?_, mem_image_of_mem _ (hA.mem p z hz)⟩
    obtain ⟨hm, -⟩ := hc.straight.symm.subset
      (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, hp, mem_image_of_mem _ hz⟩))
    obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, t, ht, by rw [insertArcs_toFun, he, hc.replaceSlots_slot A p hz]⟩
  · rintro _ ⟨⟨t, ht, rfl⟩, hb⟩
    exact ⟨⟨t, ht, replaceSlots_of_notMem _ hb⟩, hb⟩
  · rintro _ ⟨⟨t, ht, rfl⟩, hb⟩
    rw [insertArcs_toFun] at hb ⊢
    rcases hc.replace_cases A (i := i) ht with ⟨p, -, z, hz, -, e'⟩ | ⟨-, e'⟩
    · exact absurd (e' ▸ mem_image_of_mem _ (hA.mem p z hz)) hb
    · rw [e'] at hb ⊢
      exact ⟨⟨t, ht, rfl⟩, hb⟩

/-- A smooth family of arcs gives isotopic tangles. -/
theorem joined_insertArcs {A : ℝ → Fin N → ℝ → V}
    (hA : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 p q.2) (hA' : ∀ s, IsSlotArcs obst (A s)) :
    Joined (hc.insertArcs (hA' 0)) (hc.insertArcs (hA' 1)) := by
  obtain ⟨δ, hδ, h⟩ := hc.exists_margin
  exact ⟨fun u => hc.insertArcs (hA' u), contDiff_replace (e := fun _ => e) (Ψ := fun _ => γ)
      (hc.contDiff.comp contDiff_snd) (fun j => (γ.smooth j).comp contDiff_snd) (fun _ => hc)
        hA hA',
    ⟨δ, hδ, fun u i t ht => (replaceSlots_of_notMem _ (h i t ht).2).trans (h i t ht).1⟩,
    fun i t _ => ⟨rfl, rfl⟩⟩

/-- The straight slots give the tangle back. -/
lemma insertArcs_slotLine (i : Fin n) (t : ℝ) :
    (hc.insertArcs (isSlotArcs_slotLine obst)).toFun i t = γ.toFun i t := by
  rw [insertArcs_toFun]
  by_cases hb : γ.toFun i t ∈ e '' slotBox N
  · obtain ⟨p, -, z, hz, he⟩ := hc.exists_slot (Ioo_subset_Icc_self (hc.time_mem hb)) hb
    rw [he, hc.replaceSlots_slot _ p hz]
  · exact replaceSlots_of_notMem _ hb

/-- Insertions exist. -/
theorem exists_inserted {g : BraidGroup N} {X : Fin N → Set V} (hX : IsInsertion obst g X)
    (hg : BraidGroup.toPerm g = 1) : ∃ γ', IsInserted e obst X γ γ' := by
  obtain ⟨A, hA, hXA⟩ := hX.exists_arcs hg
  exact ⟨hc.insertArcs hA, funext hXA ▸ hc.isInserted_insertArcs hA⟩

end Crosses

end Canon.SlabTangle

end
