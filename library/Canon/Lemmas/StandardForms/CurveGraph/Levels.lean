/-
A level of a marked piece which is unmarked in a bounded backward image.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Transition
import Canon.Lemmas.Surface.FlatCover.Anchor.Turn

/-!
# Levels

Let bands start on both sides of a marked piece from the parameter `r` up to the next cut.  The
backward images of the cut are cuts or endpoints as long as the backward images of the levels
below it stay marked, and different ones are different points.  So some level below the cut lies
on a complete horizontal leaf and is unmarked after a bounded number of backward steps.

* `StandardForms.CurveGraph.starts_congr`, `exists_level`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {v v' : ℝ → X} {σ : ℤˣ} {r : ℝ} {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ}

/-- Translated prongs have the same starting bands. -/
theorem starts_congr {γ : G} (he : ∀ t > 0, v t = γ • v' t) :
    Starts D v σ r ↔ Starts D v' σ r := by
  refine ⟨fun ⟨f, a, J, h⟩ => ⟨fun z => γ⁻¹ • f z, a, J, isBand_smul h.1 γ⁻¹, h.2.1, fun y hy =>
      ⟨(h.2.2 y hy).1, ?_⟩⟩,
    fun ⟨f, a, J, h⟩ => ⟨fun z => γ • f z, a, J, isBand_smul h.1 γ, h.2.1, fun y hy =>
      ⟨(h.2.2 y hy).1, ?_⟩⟩⟩
  · show γ⁻¹ • f _ = _
    rw [(h.2.2 y hy).2, he _ (h.2.2 y hy).1, inv_smul_smul]
  · show γ • f _ = _
    rw [(h.2.2 y hy).2, he _ (h.2.2 y hy).1]

/-- Translated prongs have the same cuts. -/
theorem isCut_congr {γ : G} (he : ∀ t > 0, v t = γ • v' t) :
    IsCut D v σ r ↔ IsCut D v' σ r := by
  refine and_congr_right fun hr => ?_
  rw [he r hr, smul_mem_marked, smul_mem_shortSet, starts_congr he]

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special]
  {κ κ' : Type*} [Finite κ] [Finite κ'] {rp : κ → ℝ → X} {w : κ' → ℝ → X}

/-- **The preimage of a level in the image of a band starts one there.** -/
theorem starts_of_stretch (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹)
    (hs : Starts D (fun t => Φ.symm (v (t * c⁻¹))) σ (r * c)) : Starts D v σ r := by
  have hc0 : 0 < c := one_pos.trans hc
  obtain ⟨f, a, J, hf⟩ := hs
  obtain ⟨hseg, h0, hea, -⟩ := stretched_spec P.noSaddle_rotate hc.le hΦ hΦ'
    (linked_band hf.1 hf.2.1 hf.2.1)
  obtain ⟨u, ⟨⟨huI, hum⟩, hu0⟩, humin⟩ := exists_min_image
    ({x ∈ Icc 0 (c * a) | stretched Φ c (fun x => f ⟨x, 0⟩) x ∈ marked D} ∩ Ioi 0) id
    ((finite_marked_inter P hw hseg).subset inter_subset_left)
    ⟨c * a, ⟨right_mem_Icc.2 (mul_nonneg hc0.le hf.1.1.le), hea⟩, mul_pos hc0 hf.1.1⟩
  have hband := band_image_sub P hr hw hc hΦ hΦ' hf.1 (u₁ := 0) (u₂ := u) (y := 0) le_rfl hu0
    huI.2 (by simpa using hf.2.1) (by simpa [stretched] using h0) (by simpa [stretched] using hum)
    fun x hx hm => (humin x ⟨⟨⟨hx.1.le, hx.2.le.trans huI.2⟩, by simpa [stretched] using hm⟩,
      hx.1⟩).not_gt hx.2
  refine ⟨_, _, _, hband, by simpa using hf.2.1, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hf.2.2 (y * c) hy
  have e : r * c + ((σ : ℤ) : ℝ) * (y * c) = (r + ((σ : ℤ) : ℝ) * y) * c := by ring
  rw [e] at h1 h2
  refine ⟨pos_of_mul_pos_left h1 hc0.le, ?_⟩
  simp only [add_zero, zero_div, h2, Homeomorph.apply_symm_apply]
  rw [mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one]

/-- **A level unmarked in a bounded backward image.** -/
theorem exists_level (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hv : IsVProng D v) (hr0 : 0 < r)
    (hm : v r ∈ marked D) (hns : v r ∉ shortSet D) (hstart : ∀ σ, Starts D v σ r) :
    ∃ r' > r, (∀ t ∈ Icc r r', ∀ σ, Starts D v σ t) ∧
      (∃ m, D.IsHSeg m univ ∧ m 0 = v r') ∧
        (Φ ^ (Nat.card κ + 3 * Nat.card κ')).symm (v r') ∉ marked D := by
  classical
  set Q := Nat.card κ + 3 * Nat.card κ' with hQ
  have hc0 : 0 < c := one_pos.trans hc
  have hwv : ∀ k, IsVProng D (w k) := fun k => isVProng_iff_rotate.2 (hw.1 k)
  choose e he hes hem hfirst using fun k => exists_endpoint P hr (hwv k)
  obtain ⟨hCfin, hCcard⟩ := ncard_cuts_le P hr hw
  set Cuts := {p : κ' × ℤˣ × ℝ | IsCut D (w p.1) p.2.1 p.2.2}
  set E := (fun p : κ' × ℤˣ × ℝ => (p.1, p.2.2)) '' Cuts ∪ range fun k => (k, e k)
  have hEfin : E.Finite := (hCfin.image _).union (finite_range _)
  have hEcard : E.ncard ≤ Q := by
    have h1 : (range fun k : κ' => (k, e k)).ncard ≤ Nat.card κ' := by
      rw [← Nat.card_coe_set_eq]
      exact Finite.card_range_le _
    exact ((Set.ncard_union_le _ _).trans (Nat.add_le_add ((Set.ncard_image_le hCfin).trans hCcard)
      h1)).trans (by omega)
  obtain ⟨⟨i, γ⟩, hγ⟩ := exists_rep hw (isVProng_iff_rotate.1 hv)
  -- the next cut or the endpoint
  obtain ⟨ev, hev, hevs, hevm, hevf⟩ := exists_endpoint P hr hv
  have hre : r < ev := (marked_notMem_short_iff P.noSaddle_rotate hv hev hevs hevf hr0).1 ⟨hm, hns⟩
  set S := {t | r < t ∧ ((∃ σ, IsCut D v σ t) ∨ t = ev)}
  have hSfin : S.Finite := by
    refine ((hEfin.image Prod.snd).union (finite_singleton ev)).subset ?_
    rintro t ⟨-, ⟨σ, hσ⟩ | rfl⟩
    · exact Or.inl ⟨(i, t), Or.inl ⟨(i, σ, t), (isCut_congr hγ).1 hσ, rfl⟩, rfl⟩
    · exact Or.inr rfl
  obtain ⟨s, hsS, hsmin⟩ := exists_min_image S id hSfin ⟨ev, hre, Or.inr rfl⟩
  have hrs : r < s := hsS.1
  have hse : s ≤ ev := hsmin ev ⟨hre, Or.inr rfl⟩
  have hbelow : ∀ t, r ≤ t → t < s → ∀ σ, Starts D v σ t := fun t h1 h2 σ => by
    rcases h1.eq_or_lt with rfl | h1
    · exact hstart σ
    by_contra hno
    have ht : 0 < t := hr0.trans h1
    obtain ⟨a1, a2⟩ :=
      (marked_notMem_short_iff P.noSaddle_rotate hv hev hevs hevf ht).2 (h2.trans_le hse)
    exact (hsmin t ⟨h1, Or.inl ⟨σ, ht, a1, a2, hno⟩⟩).not_gt h2
  by_contra hcon
  push Not at hcon
  have hall : ∀ t ∈ Ioo r s, (∃ m, D.IsHSeg m univ ∧ m 0 = v t) →
      (Φ ^ Q).symm (v t) ∈ marked D := fun t ht hcomp =>
    hcon t ht.1 (fun u hu => hbelow u hu.1 (hu.2.trans_lt ht.2)) hcomp
  set vj : ℕ → ℝ → X := fun j t => (Φ ^ j).symm (v (t * (c ^ j)⁻¹))
  have hck : ∀ j : ℕ, 0 < c ^ j := fun j => pow_pos hc0 j
  have hvj : ∀ j, IsVProng D (vj j) := fun j =>
    isVProng_stretch (inv_pos.2 (hck j)) (isStretch_pow_symm hΦ' j)
      (by simpa using hΦ.pow j) hv
  have hs0 : 0 < s := hr0.trans hrs
  -- the backward image of the cut is a cut or an endpoint
  have hkey : ∀ j ≤ Q, ∃ k, (∀ t > 0, ∃ δ : G, vj j t = δ • w k t) ∧ (k, s * c ^ j) ∈ E := by
    intro j hj
    obtain ⟨⟨k, δ⟩, hk⟩ := exists_rep hw (isVProng_iff_rotate.1 (hvj j))
    refine ⟨k, fun t ht => ⟨δ, hk t ht⟩, ?_⟩
    have hkk : ∀ t > 0, vj j t = δ • w k t := hk
    have hke : s * c ^ j ≤ e k := by
      by_contra! hlt
      have hlt' : e k / c ^ j < s := (div_lt_iff₀ (hck j)).2 hlt
      obtain ⟨t, ht, hcomp⟩ := (hv.1.mono (s' := Ioo (max r (e k / c ^ j)) s) fun t ht =>
        hr0.trans ((le_max_left _ _).trans_lt ht.1)).exists_complete (max_lt hrs hlt') subset_rfl
      have htr : r < t := (le_max_left _ _).trans_lt ht.1
      have hmQ := hall t ⟨htr, ht.2⟩ hcomp
      have e1 : (Φ ^ j).symm (v t) = (Φ ^ (Q - j)) ((Φ ^ Q).symm (v t)) := by
        rw [Homeomorph.symm_apply_eq]
        show _ = ((Φ ^ j) * (Φ ^ (Q - j))) ((Φ ^ Q).symm (v t))
        rw [← pow_add, Nat.add_sub_cancel' hj, Homeomorph.apply_symm_apply]
      have hmj : vj j (t * c ^ j) ∈ marked D := by
        show (Φ ^ j).symm (v (t * c ^ j * (c ^ j)⁻¹)) ∈ _
        rw [mul_inv_cancel_right₀ (hck j).ne', e1]
        exact stretch_mem_marked (one_le_pow₀ hc.le) (hΦ.pow _) (isStretch_pow_symm hΦ' _) hmQ
      have htj : 0 < t * c ^ j := mul_pos (hr0.trans htr) (hck j)
      rw [hkk _ htj, smul_mem_marked,
        mem_marked_iff_le P.noSaddle_rotate (hwv k) (he k) (hes k) (hfirst k) htj] at hmj
      exact ((div_lt_iff₀ (hck j)).1 ((le_max_right _ _).trans_lt ht.1)).not_ge hmj
    rcases hke.eq_or_lt with heq | hlt
    · exact Or.inr ⟨k, by rw [heq]⟩
    have hsj : 0 < s * c ^ j := mul_pos hs0 (hck j)
    obtain ⟨a1, a2⟩ :=
      (marked_notMem_short_iff P.noSaddle_rotate (hwv k) (he k) (hes k) (hfirst k) hsj).2 hlt
    by_contra hE
    have hboth : ∀ σ, Starts D v σ s := fun σ => by
      have hσ : Starts D (vj j) σ (s * c ^ j) := (starts_congr hkk).2 (by
        by_contra hno
        exact hE (Or.inl ⟨(k, σ, s * c ^ j), ⟨hsj, a1, a2, hno⟩, rfl⟩))
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [pow_zero, mul_one] at hσ
        exact (starts_congr (γ := 1) fun t _ => by
          simp [vj, Homeomorph.symm_apply_eq]).1 hσ
      · exact starts_of_stretch P hr hw (one_lt_pow₀ hc (by omega)) (hΦ.pow j)
          (isStretch_pow_symm hΦ' j) hσ
    rcases hsS.2 with ⟨σ, hσ⟩ | rfl
    · exact hσ.2.2.2 (hboth σ)
    · obtain ⟨f, a, J, hf⟩ := hboth 1
      have := (band_side P.noSaddle_rotate hf.1 hf.2.1).1
      rw [(hf.2.2 0 hf.2.1).2, mul_zero, add_zero] at this
      exact this hevs
  choose k hk hkE using fun j : Fin (Q + 1) => hkey j.1 (Nat.le_of_lt_succ j.2)
  have hinj : Function.Injective fun j : Fin (Q + 1) => (⟨(k j, s * c ^ j.1), hkE j⟩ : E) := by
    intro j j' h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Fin.ext ((pow_right_strictMono₀ hc).injective (mul_left_cancel₀ hs0.ne' h.2))
  have : Finite E := hEfin.to_subtype
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin, Nat.card_coe_set_eq] at this
  omega

end StandardForms.CurveGraph
