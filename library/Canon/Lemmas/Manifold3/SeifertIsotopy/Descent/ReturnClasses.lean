/-
The classes of the pieces in a part where a passage returns to its side.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TurnSpots

/-!
# The pieces of a part with a return

Let a passage return to its side in a strip of a part, and let another one cross. Then the
passages from the spots of that side turn back to it and none joins two spots, so a piece of the
part is one passage or two that meet at a spot, one of them a turn: it crosses one strip at most.
So modulo the multiplicity it winds as nothing or as one strip crossed, in either direction.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_torus_winding`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.abs_crossed_le_one_of_return`
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

omit [T2Space M] in
/-- A piece of a periodic curve is no longer than a period. -/
theorem IsPiece.le_add_one {e : ℝ → M} (hper : Periodic e 1) {i : Fin 3} {a b : ℝ}
    (h : F.IsPiece e i a b) : b ≤ a + 1 :=
  le_of_not_gt fun hlt => h.notMem (a + 1) ⟨lt_add_one a, hlt⟩ (by rw [hper]; exact h.start_mem)

omit [T2Space M] in
/-- A piece of a periodic curve moved by periods, with its winding. -/
theorem IsPiece.add_int {e : ℝ → M} (hper : Periodic e 1) {i : Fin 3} {a b : ℝ}
    (h : F.IsPiece e i a b) {W : M → Circle} {n : ℤ} (hn : HasWinding W e a b n) (l : ℤ) :
    F.IsPiece e i (a + l) (b + l) ∧ HasWinding W e (a + l) (b + l) n := by
  have hsub : MapsTo (fun t : ℝ => t - l) (Icc (a + l) (b + l)) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : ∀ t, e (t - l) = e t := fun t => by simpa using hper.sub_int_mul_eq l (x := t)
  have he' : ∀ t, e (t + l) = e t := fun t => by simpa using hper.int_mul l t
  obtain ⟨θ, hθ, hθW, hθn⟩ := hn
  refine ⟨⟨by linarith [h.lt], ?_, fun t ht => ?_, by rw [he']; exact h.start_mem,
    by rw [he']; exact h.end_mem, fun t ht => ?_⟩, fun t => θ (t - l),
    hθ.comp (by fun_prop) hsub, fun t ht => ?_, ?_⟩
  · exact ((h.continuousOn.comp (f := fun t : ℝ => t - l) (by fun_prop) hsub)).congr
      fun t _ => (he t).symm
  · rw [← he]
    exact h.mapsTo (hsub ht)
  · rw [← he]
    exact h.notMem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [← he]
    exact hθW _ (hsub ht)
  · simpa using hθn

/-- A passage between two points of the sides off the spots is a piece of the part. -/
theorem IsPassage.isPiece {k : ℤ} {u w : ℝ} {c : ℝ → ℂ} (h : F.IsPassage γ k u w c)
    (hu : c u ∉ spots) (hw : c w ∉ spots) :
    F.IsPiece (fun t => (γ t : M)) (stripPart k) u w := by
  have hoff : ∀ t ∈ Icc u w, c t ∈ spotStrip k \ spots ∧ (γ t : M) = F.chart (c t) := fun t ht => by
    refine ⟨⟨h.mem_spotStrip ht, ?_⟩, ?_⟩ <;> rcases ht.1.eq_or_lt with e | e
    · exact e ▸ hu
    · rcases ht.2.eq_or_lt with g | g
      exacts [g ▸ hw, h.notMem_spots ⟨e, g⟩]
    · exact e ▸ h.eq_chart_end (.inl rfl) hu
    · rcases ht.2.eq_or_lt with g | g
      exacts [g ▸ h.eq_chart_end (.inr rfl) hw, (h.lift t ⟨e, g⟩).symm]
  have hside : ∀ τ, c τ ∈ stripSides k → ∃ m : ℤ, (c τ).re = m / 2 := fun τ hτ =>
    hτ.elim (fun g => ⟨k, g⟩) fun g => ⟨k + 1, by push_cast; exact g⟩
  refine ⟨h.lt, (continuous_subtype_val.comp γ.continuous).continuousOn, fun t ht => ?_, ?_, ?_,
    fun t ht hd => ?_⟩
  · show (γ t : M) ∈ _
    rw [(hoff t ht).2]
    exact ⟨F.image_strip k ⟨_, (hoff t ht).1, rfl⟩, (F.chart_mem (hoff t ht).1.2).1⟩
  · show (γ u : M) ∈ D'
    rw [(hoff u (left_mem_Icc.2 h.lt.le)).2, F.chart_mem_dividing _ hu]
    exact hside u h.left_mem
  · show (γ w : M) ∈ D'
    rw [(hoff w (right_mem_Icc.2 h.lt.le)).2, F.chart_mem_dividing _ hw]
    exact hside w h.right_mem
  · have ht' := Ioo_subset_Icc_self ht
    replace hd : (γ t : M) ∈ D' := hd
    rw [(hoff t ht').2, F.chart_mem_dividing _ (hoff t ht').1.2] at hd
    obtain ⟨m, hm⟩ := hd
    obtain ⟨h1, h2⟩ := h.re_mem t ht
    rw [hm] at h1 h2
    have e1 : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
    have e2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < k + 1 by linarith)
    omega

namespace IsTautCircle

variable (hT : F.IsTautCircle γ)
include hT

omit [T2Space M] in
/-- **The winding of a piece in the torus of its part.** -/
theorem exists_torus_winding {i : Fin 3} (hi : i ≠ 0) {W : M → Circle} {G : M → Circle × Circle}
    {R : M → ℝ} (hM : F.IsPartMap i W G R) {a b : ℝ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) :
    ∃ θ : ℝ → ℂ, ContinuousOn θ (Icc a b) ∧ (∀ t ∈ Icc a b, G (γ t) =
        (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) ∧
      ∃ x y : ℤ, (θ b).re - (θ a).re = x ∧ (x = 0 → y ≠ 0) ∧
        HasWinding W (fun t => (γ t : M)) a b (α i * x + β i * y) := by
  have hGγ : ContinuousOn (fun t => G (γ t)) (Icc a b) :=
    hM.continuousOn.comp hpiece.continuousOn hpiece.mapsTo
  obtain ⟨θ₁, hθ₁, he₁⟩ := exists_real_lift hpiece.lt.le hGγ.fst
  obtain ⟨θ₂, hθ₂, he₂⟩ := exists_real_lift hpiece.lt.le hGγ.snd
  set θ : ℝ → ℂ := fun t => ⟨θ₁ t, θ₂ t⟩
  have hθ : ContinuousOn θ (Icc a b) := by
    have : θ = fun t => (θ₁ t : ℂ) + θ₂ t * Complex.I :=
      funext fun t => Complex.ext (by simp [θ]) (by simp [θ])
    rw [this]
    fun_prop
  have hθG : ∀ t ∈ Icc a b, G (γ t) = (Circle.exp (2 * π * (θ t).re),
      Circle.exp (2 * π * (θ t).im)) := fun t ht => Prod.ext (he₁ t ht) (he₂ t ht)
  have hend : ∀ t ∈ Icc a b, (γ t : M) ∈ D' →
      ∃ m n : ℤ, (θ t).re = m ∧ (θ t).im = n := fun t ht hD' => by
    have e := (hθG t ht).symm.trans ((hM.eq_one_iff _ (hpiece.mapsTo ht)).2 hD')
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq ((congrArg Prod.fst e).trans
      (show (1 : Circle) = Circle.exp (2 * π * 0) by simp))
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq ((congrArg Prod.snd e).trans
      (show (1 : Circle) = Circle.exp (2 * π * 0) by simp))
    exact ⟨m, n, by linarith, by linarith⟩
  obtain ⟨m, n, hm, hn⟩ := hend a (left_mem_Icc.2 hpiece.lt.le) hpiece.start_mem
  obtain ⟨m', n', hm', hn'⟩ := hend b (right_mem_Icc.2 hpiece.lt.le) hpiece.end_mem
  refine ⟨θ, hθ, hθG, m' - m, n' - n, by rw [hm, hm']; push_cast; ring, fun hx hy => ?_,
    hasWinding_of_torusLift hM.continuousOn_defect hM.defect_eq_zero hM.turn_eq hpiece hθ hθG
      (by rw [hm, hm', hn, hn']; push_cast; ring)⟩
  refine hT.essential i hi G hM.continuousOn hM.eq_one_iff hM.injOn hM.image_eq hM.fst_eq_one a b
    hpiece (hpiece.le_add_one fun t => congrArg Subtype.val (hT.isCrossingCircle.periodic t)) θ hθ
    hθG (Complex.ext ?_ ?_)
  · rw [hm, hm', show m = m' by omega]
  · rw [hn, hn', show n = n' by omega]

/-- **A piece beside a return crosses one strip at most.** -/
theorem abs_crossed_le_one_of_return {i : Fin 3} (hi : i ≠ 0) {W : M → Circle}
    {G : M → Circle × Circle} {R : M → ℝ} (hM : F.IsPartMap i W G R) {k : ℤ}
    (hk : stripPart k = i) {j : ℤ} (hj : HasLevel (F.crossingEnds γ k) j) {u w : ℝ} {c : ℝ → ℂ}
    (hc : F.IsPassage γ k u w c) (hu : c u ∉ spots) (hw : c w ∉ spots)
    (hre : (c u).re = (c w).re) {a b : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) i a b)
    {θ : ℝ → ℂ} (hθ : ContinuousOn θ (Icc a b))
    (hθG : ∀ t ∈ Icc a b, G (γ t) =
      (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) {x : ℤ}
    (hx : (θ b).re - (θ a).re = x) : |x| ≤ 1 := by
  have hγ := hT.isCrossingCircle
  obtain ⟨right, hX⟩ : ∃ right : Bool, (c u).re = (sideSpot k right).re :=
    hc.left_mem.elim (fun g => ⟨false, g⟩) fun g => ⟨true, g⟩
  have hgap : ∀ τ, c τ ∈ stripSides k → c τ ∉ spots → IsGap (c τ).im := fun τ hτ hs =>
    hτ.elim (fun g => isGap_of_notMem_spots (m := k) g hs)
      fun g => isGap_of_notMem_spots (m := k + 1) (by simpa using g) hs
  -- the return in each strip of the part
  have hstrips : ∀ k', stripPart k' = i → ∃ (c₀ : ℝ → ℂ) (p q : ℝ), F.IsPassage γ k' u w c₀ ∧
      (c₀ u = ⟨(sideSpot k' right).re, p⟩ ∧ c₀ w = ⟨(sideSpot k' right).re, q⟩ ∨
        c₀ u = ⟨(sideSpot k' right).re, q⟩ ∧ c₀ w = ⟨(sideSpot k' right).re, p⟩) ∧
      IsGap p ∧ IsGap q ∧ p < q := by
    intro k' hk'
    obtain ⟨m, rfl⟩ := exists_eq_add_two_mul (hk'.trans hk.symm)
    have hX' : (sideSpot (k + 2 * m) right).re = (sideSpot k right).re + m := by
      cases right <;> simp [sideSpot] <;> ring
    have hne : (c u).im ≠ (c w).im := fun e => hT.notNull _ _ _ _ hc (Complex.ext hre e)
    have hval : ∀ τ, (c τ).re = (c u).re →
        c τ + (m + (0 : ℤ) * Complex.I) = ⟨(sideSpot (k + 2 * m) right).re, (c τ).im⟩ :=
      fun τ e => Complex.ext (by simp [hX', e, hX]) (by simp)
    rcases lt_or_gt_of_ne hne with g | g
    · exact ⟨_, _, _, hc.add_lattice m 0, .inl ⟨hval u rfl, hval w hre.symm⟩,
        hgap u hc.left_mem hu, hgap w hc.right_mem hw, g⟩
    · exact ⟨_, _, _, hc.add_lattice m 0, .inr ⟨hval u rfl, hval w hre.symm⟩,
        hgap w hc.right_mem hw, hgap u hc.left_mem hu, g⟩
  -- from the side of the return a spot turns back to a gap
  have hturn : ∀ {k' : ℤ} {a' b' : ℝ} {d : ℝ → ℂ}, stripPart k' = i →
      F.IsPassage γ k' a' b' d → ∀ {τ τ' : ℝ}, τ = a' ∧ τ' = b' ∨ τ = b' ∧ τ' = a' →
      d τ ∈ spots → (d τ).re = (sideSpot k' right).re → (d τ').re = (d τ).re ∧ d τ' ∉ spots := by
    intro k' a' b' d hk' hd τ τ' hτ hs he
    obtain ⟨c₀, p, q, hc₀, hends, hp, hq, hpq⟩ := hstrips k' hk'
    obtain ⟨-, n, -, hn⟩ := id hs
    have hτv : d τ = ⟨(sideSpot k' right).re, n⟩ := Complex.ext he hn
    obtain ⟨hre', ⟨hg, -⟩, -⟩ := hT.exists_turn_of_spot hc₀ hends hp hq hpq hd (N := n)
      (z := d τ') (by
        rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl ⟨hτv, rfl⟩, .inr ⟨rfl, hτv⟩])
    refine ⟨hre'.trans he.symm, fun ⟨_, l, _, hl⟩ => ?_⟩
    rw [hl] at hg
    simp [IsGap] at hg
  -- no passage joins two spots
  have hchord : ∀ {k' : ℤ} {a' b' : ℝ} {d : ℝ → ℂ}, stripPart k' = i →
      F.IsPassage γ k' a' b' d → d a' ∈ spots → d b' ∈ spots → False := by
    intro k' a' b' d hk' hd ha' hb'
    by_cases ea : (d a').re = (sideSpot k' right).re
    · exact (hturn hk' hd (.inl ⟨rfl, rfl⟩) ha' ea).2 hb'
    by_cases eb : (d b').re = (sideSpot k' right).re
    · exact (hturn hk' hd (.inr ⟨rfl, rfl⟩) hb' eb).2 ha'
    have hsame : (d b').re = (d a').re := by
      rcases hd.left_mem with g | g <;> rcases hd.right_mem with g' | g' <;> cases right <;>
        simp [sideSpot, g, g'] at ea eb ⊢
    have hj' : HasLevel (F.crossingEnds γ k') j := by
      rwa [F.crossingEnds_eq_of_stripPart (hk'.trans hk.symm)]
    have e := (hd.step_of_spot hγ hT.cross_dividing hj' (hT.notNull _ _ _ _ hd) (.inl ⟨rfl, rfl⟩)
      ha' 0 0).1 hb'
    simp only [endHeight_of_mem _ ha', endHeight_of_mem _ hb', hsame] at e
    exact hT.notNull _ _ _ _ hd (Complex.ext hsame.symm (by linarith))
  have hlen := hpiece.le_add_one fun t => congrArg Subtype.val (hγ.periodic t)
  rcases hT.exists_passages hi (fun h h' h'' => hchord h h' h'') hpiece hlen with
    ⟨k₁, d, hd, hk₁, -⟩ | ⟨t, ht, k₁, d, k₂, d', hd, hd', hk₁, hk₂, -, hdt, hdt', -⟩
  · obtain ⟨x₁, hx₁, e⟩ := hd.re_cases
    rw [(hT.lift_step hM hpiece hθ hθG hd hk₁ le_rfl le_rfl).1, e] at hx
    obtain rfl : x₁ = x := by exact_mod_cast hx
    exact hx₁
  · obtain ⟨x₁, hx₁, e⟩ := hd.re_cases
    obtain ⟨x₂, hx₂, e'⟩ := hd'.re_cases
    have h₁ := (hT.lift_step hM hpiece hθ hθG hd hk₁ le_rfl ht.2.le).1
    have h₂ := (hT.lift_step hM hpiece hθ hθG hd' hk₂ ht.1.le le_rfl).1
    have hsum : x = x₁ + x₂ := by exact_mod_cast (show (x : ℝ) = x₁ + x₂ by linarith)
    -- one of the two passages turns back
    by_cases e₁ : (d t).re = (sideSpot k₁ right).re
    · have := (hturn hk₁ hd (.inr ⟨rfl, rfl⟩) hdt e₁).1
      rw [this, sub_self, mul_zero] at e
      have : x₁ = 0 := by exact_mod_cast e.symm
      simpa [hsum, this] using hx₂
    by_cases e₂ : (d' t).re = (sideSpot k₂ right).re
    · have := (hturn hk₂ hd' (.inl ⟨rfl, rfl⟩) hdt' e₂).1
      rw [this, sub_self, mul_zero] at e'
      have : x₂ = 0 := by exact_mod_cast e'.symm
      simpa [hsum, this] using hx₁
    exfalso
    obtain ⟨m, hm⟩ := exists_eq_add_two_mul (hk₂.trans hk₁.symm)
    have hclass : latticeClass (d t) = latticeClass (d' t) := by
      obtain ⟨-, n, -, hn⟩ := id hdt
      obtain ⟨-, n', -, hn'⟩ := id hdt'
      refine latticeClass_eq_iff.2 ⟨m, n' - n, Complex.ext ?_ (by simp [hn, hn'])⟩
      rcases hd.right_mem with g | g <;> rcases hd'.left_mem with g' | g' <;> cases right <;>
        simp [sideSpot, g, g', hm] at e₁ e₂ ⊢ <;> linarith
    have hleft := F.tendsto_torusPoint_of_lift (γ := fun s => (γ s : M))
      (((hd.continuousOn t (right_mem_Icc.2 hd.lt.le)).tendsto).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hd.lt)))
      (eventually_of_mem (Ioo_mem_nhdsLT hd.lt) fun s hs => ⟨hd.notMem_spots hs, hd.lift s hs⟩)
    have hright := F.tendsto_torusPoint_of_lift (γ := fun s => (γ s : M))
      (((hd'.continuousOn t (left_mem_Icc.2 hd'.lt.le)).tendsto).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hd'.lt)))
      (eventually_of_mem (Ioo_mem_nhdsGT hd'.lt) fun s hs => ⟨hd'.notMem_spots hs, hd'.lift s hs⟩)
    obtain ⟨-, -, -, -, ⟨-, hr, hl⟩ | ⟨-, hl, hr⟩⟩ :=
      hγ.exists_sides_cases F zero_mem_spots (hd.mem_disc_of_spot (.inr rfl) hdt)
    · have e1 := tendsto_nhds_unique hleft hl
      have e2 := tendsto_nhds_unique hright hr
      exact latticeClass_half_ne _ ((e1.symm.trans hclass).trans e2)
    · have e1 := tendsto_nhds_unique hleft hl
      have e2 := tendsto_nhds_unique hright hr
      exact latticeClass_half_ne _ ((e2.symm.trans hclass.symm).trans e1)

end IsTautCircle

end Manifold3.SeifertIsotopy.LevelFrame
