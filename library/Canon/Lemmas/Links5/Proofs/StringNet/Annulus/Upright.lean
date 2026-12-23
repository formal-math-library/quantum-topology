/-
Vertical strands of the cylinder with given heights.
-/
import Canon.Lemmas.Published5.StringNet.Pieces
import Canon.Lemmas.Published5.StringNet.StackNear

/-!
# Vertical strands with given heights

Lists of vertical strands of the cylinder, given by the heights of their starts and ends, are
compared above and below a height, and after changes of the height.

## Main definitions

* `Links5.StringNet.upright`: the strand at a coloured point with given heights.

## Main results

* `Links5.StringNet.upright_occursOutside`: strands with different heights.
* `Links5.StringNet.mapData_upright`: strands after a change of the height.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet

noncomputable section

namespace Links5.StringNet

universe v u

variable {C : Type u}

/-- The vertical strand at a coloured point, with the heights of its start and its end. -/
def upright (p : (ℝ × ℝ) × ℝ × C) : (ℝ → Cylinder) × C :=
  vertical p.1.1 p.1.2 p.2

theorem upright_apply (p : (ℝ × ℝ) × ℝ × C) (t : ℝ) :
    (upright p).1 t = proj ⟨p.2.1, p.1.1 + t * (p.1.2 - p.1.1)⟩ := by
  refine congrArg proj (Complex.ext ?_ (lineMap_im _ _ _))
  rw [lineMap_re]
  simp

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {L L' : List ((ℝ × ℝ) × ℝ × C)}

/-- **Strands with different heights**: outside a set of heights `K` the strands of `L` occur among
those of `L'` if those of them that are not in `K` are there with the same direction, run as far and
have the same starts and ends. -/
theorem upright_occursOutside {K : Set ℝ} (h : ∀ p ∈ L, uIcc p.1.1 p.1.2 ⊆ K ∨
    ∃ q : ℝ × ℝ, (q, p.2) ∈ L' ∧ 0 < (p.1.2 - p.1.1) * (q.2 - q.1) ∧
      uIcc p.1.1 p.1.2 \ K ⊆ uIcc q.1 q.2 ∧ (p.1.1 ∉ K → q.1 = p.1.1) ∧ (p.1.2 ∉ K → q.2 = p.1.2)) :
    (strands (L.map upright)).OccursOutside (strands (L'.map upright)) {x | x.2 ∈ K} := by
  refine strands_occursOutside fun r hr a b ha hab hb hn => ?_
  obtain ⟨⟨⟨s, e⟩, x⟩, hp, rfl⟩ := List.mem_map.1 hr
  simp only [upright_apply] at hn
  have hn : ∀ t ∈ Icc a b, s + t * (e - s) ∈ uIcc s e \ K := fun t ht => by
    refine ⟨?_, hn t ht⟩
    have h0 := ha.trans ht.1
    have h1 := ht.2.trans hb
    rcases le_total s e with h | h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith
  obtain h | ⟨⟨s', e'⟩, hq, hd, hK, h0, h1⟩ := h _ hp
  · exact ((hn a ⟨le_rfl, hab⟩).2 (h (hn a ⟨le_rfl, hab⟩).1)).elim
  simp only at hd hK h0 h1
  have hne : e' - s' ≠ 0 := fun h => by simp [h] at hd
  have hα : 0 < (e - s) / (e' - s') := by
    rw [← mul_div_mul_right _ _ hne]
    exact div_pos hd (mul_self_pos.2 hne)
  have hψ : ∀ t, affineIso hα ((s - s') / (e' - s')) t = (s + t * (e - s) - s') / (e' - s') :=
    fun t => by
      rw [affineIso_apply]
      ring
  have hr : ∀ t ∈ Icc a b, affineIso hα ((s - s') / (e' - s')) t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have := hK (hn t ht)
    rw [hψ]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [uIcc_of_ge (by linarith)] at this
      exact ⟨div_nonneg_of_nonpos (by linarith [this.2]) h.le,
        (div_le_one_of_neg h).2 (by linarith [this.1])⟩
    · rw [uIcc_of_le (by linarith)] at this
      exact ⟨div_nonneg (by linarith [this.1]) h.le, (div_le_one h).2 (by linarith [this.2])⟩
  refine ⟨_, List.mem_map_of_mem hq, rfl, affineIso hα ((s - s') / (e' - s')), fun t => ?_,
    (hr a ⟨le_rfl, hab⟩).1, (hr b ⟨hab, le_rfl⟩).2, ?_, ?_⟩
  · rw [upright_apply, upright_apply, hψ]
    simp only
    rw [div_mul_cancel₀ _ hne, add_sub_cancel]
  · rintro rfl
    rw [hψ, h0 (by simpa using (hn 0 ⟨le_rfl, hab⟩).2)]
    simp
  · rintro rfl
    obtain rfl := h1 (by simpa using (hn 1 ⟨hab, le_rfl⟩).2)
    rw [hψ, div_eq_one_iff_eq hne]
    ring

/-- **The strands that matter**: outside a set of heights `K` two lists of strands agree if those
that are not in `K` are at the points of `P`, in each list with heights of their own, and agree
there. -/
theorem upright_agreeOutside {K : Set ℝ} {P : List (ℝ × C)} {s e s' e' : ℝ}
    (hL : ∀ p ∈ L, (∃ x ∈ P, ((s, e), x) = p) ∨ uIcc p.1.1 p.1.2 ⊆ K)
    (hL' : ∀ p ∈ L', (∃ x ∈ P, ((s', e'), x) = p) ∨ uIcc p.1.1 p.1.2 ⊆ K)
    (hP : ∀ x ∈ P, ((s, e), x) ∈ L) (hP' : ∀ x ∈ P, ((s', e'), x) ∈ L')
    (hd : 0 < (e - s) * (e' - s')) (h : uIcc s e \ K = uIcc s' e' \ K)
    (hs : s = s' ∨ s ∈ K ∧ s' ∈ K) (he : e = e' ∨ e ∈ K ∧ e' ∈ K) :
    (strands (L.map upright)).AgreeOutside (strands (L'.map upright)) {x | x.2 ∈ K} := by
  refine ⟨upright_occursOutside fun p hp => ?_, upright_occursOutside fun p hp => ?_⟩
  · obtain ⟨x, hx, rfl⟩ | h' := hL p hp
    · exact .inr ⟨(s', e'), hP' x hx, hd, h.subset.trans sdiff_subset,
        fun hK => (hs.resolve_right fun h => hK h.1).symm,
        fun hK => (he.resolve_right fun h => hK h.1).symm⟩
    · exact .inl h'
  · obtain ⟨x, hx, rfl⟩ | h' := hL' p hp
    · exact .inr ⟨(s, e), hP x hx, by rwa [mul_comm] at hd, h.superset.trans sdiff_subset,
        fun hK => hs.resolve_right fun h => hK h.2, fun hK => he.resolve_right fun h => hK h.2⟩
    · exact .inl h'

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A change of the height changes the times of a strand. -/
theorem exists_upright_comp (f : ℝ ≃o ℝ) {p : (ℝ × ℝ) × ℝ × C} (h : p.1.1 ≠ p.1.2) :
    ∃ ψ : ℝ ≃o ℝ, (∀ t, (upright (Prod.map (Prod.map f f) id p)).1 (ψ t) =
      heightMap f ((upright p).1 t)) ∧ ψ 0 = 0 ∧ ψ 1 = 1 := by
  obtain ⟨⟨s, e⟩, x⟩ := p
  have hd : e - s ≠ 0 := sub_ne_zero.2 h.symm
  have hd' : f e - f s ≠ 0 := sub_ne_zero.2 fun e => h (f.injective e).symm
  have key : StrictMono fun t => (f (s + t * (e - s)) - f s) / (f e - f s) := fun t t' htt => by
    rcases lt_or_gt_of_ne hd with h | h
    · refine div_lt_div_of_neg_of_lt (sub_neg.2 (f.strictMono (sub_neg.1 h))) ?_
      have := f.strictMono (show s + t' * (e - s) < s + t * (e - s) by nlinarith)
      linarith
    · refine div_lt_div_of_pos_right ?_ (sub_pos.2 (f.strictMono (sub_pos.1 h)))
      have := f.strictMono (show s + t * (e - s) < s + t' * (e - s) by nlinarith)
      linarith
  refine ⟨key.orderIsoOfSurjective _ fun y => ⟨(f.symm (f s + y * (f e - f s)) - s) / (e - s), ?_⟩,
    fun t => ?_, ?_, ?_⟩
  · simp only
    rw [div_mul_cancel₀ _ hd, add_sub_cancel, OrderIso.apply_symm_apply, add_sub_cancel_left,
      mul_div_cancel_right₀ _ hd']
  · rw [upright_apply, upright_apply]
    refine Prod.ext rfl ?_
    change f s + (f (s + t * (e - s)) - f s) / (f e - f s) * (f e - f s) = f (s + t * (e - s))
    rw [div_mul_cancel₀ _ hd', add_sub_cancel]
  · change (f (s + 0 * (e - s)) - f s) / (f e - f s) = 0
    simp
  · change (f (s + 1 * (e - s)) - f s) / (f e - f s) = 1
    rw [one_mul, add_sub_cancel, div_self hd']

/-- **Strands after a change of the height.** -/
theorem mapData_upright (f : ℝ ≃o ℝ) (hL : ∀ p ∈ L, p.1.1 ≠ p.1.2) (K : Set Cylinder) :
    (mapData (heightMap f) (strands (L.map upright))).AgreeOutside
      (strands ((L.map (Prod.map (Prod.map f f) id)).map upright)) K := by
  rw [mapData_strands, List.map_map, List.map_map]
  constructor
  · refine strands_occursOutside fun r hr a b ha hab hb hn => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨ψ, hψ, h0, h1⟩ := exists_upright_comp f (hL p hp)
    exact ⟨_, List.mem_map_of_mem hp, rfl, ψ, hψ, h0 ▸ ψ.monotone ha, h1 ▸ ψ.monotone hb,
      fun _ => h0, fun _ => h1⟩
  · refine strands_occursOutside fun r hr a b ha hab hb hn => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨ψ, hψ, h0, h1⟩ := exists_upright_comp f (hL p hp)
    refine ⟨_, List.mem_map_of_mem hp, rfl, ψ.symm, fun t => ?_, ψ.le_symm_apply.2 (h0.symm ▸ ha),
      ψ.symm_apply_le.2 (h1.symm ▸ hb), fun _ => ψ.symm_apply_eq.2 h0.symm,
      fun _ => ψ.symm_apply_eq.2 h1.symm⟩
    exact (hψ (ψ.symm t)).symm.trans (by rw [ψ.apply_symm_apply]; rfl)

/-- Vertical strands at the points of `P`, from the height `a` to the height `b`, and at the points
of `Q`, from the height `c` to the height `d`. -/
def pillars (P Q : List (ℝ × C)) (a b c d : ℝ) : List ((ℝ → Cylinder) × C) :=
  P.map (vertical a b) ++ Q.map (vertical c d)

variable {P Q P' Q' : List (ℝ × C)} {a b c d a' b' c' d' m : ℝ}

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem pillars_eq : pillars P Q a b c d =
    (P.map (Prod.mk (a, b)) ++ Q.map (Prod.mk (c, d))).map upright := by
  rw [List.map_append, List.map_map, List.map_map]
  rfl

/-- Pillars after a change of the height. -/
theorem mapData_pillars (f : ℝ ≃o ℝ) (h : a ≠ b) (h' : c ≠ d) (K : Set Cylinder) :
    (mapData (heightMap f) (strands (pillars P Q a b c d))).AgreeOutside
      (strands (pillars P Q (f a) (f b) (f c) (f d))) K := by
  have key := mapData_upright (L := P.map (Prod.mk (a, b)) ++ Q.map (Prod.mk (c, d))) f
    (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => h,
      List.forall_mem_map.2 fun _ _ => h'⟩) K
  rw [List.map_append (f := Prod.map _ _), List.map_map, List.map_map] at key
  rw [pillars_eq, pillars_eq]
  exact key

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_pillars {K : Set ℝ} (h : uIcc c d ⊆ K) (p : (ℝ × ℝ) × ℝ × C)
    (hp : p ∈ P.map (Prod.mk (a, b)) ++ Q.map (Prod.mk (c, d))) :
    (∃ x ∈ P, ((a, b), x) = p) ∨ uIcc p.1.1 p.1.2 ⊆ K := by
  obtain hp | hp := List.mem_append.1 hp
  · exact .inl (List.mem_map.1 hp)
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    exact .inr h

/-- Above a height only the pillars that reach there matter. -/
theorem pillars_above (h : 0 < (b - a) * (b' - a'))
    (h' : a = a' ∧ b ≤ m ∧ b' ≤ m ∨ b = b' ∧ a ≤ m ∧ a' ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (hc' : c' ≤ m) (hd' : d' ≤ m) : (strands (pillars P Q a b c d)).AgreeOutside
      (strands (pillars P Q' a' b' c' d')) {x | x.2 ≤ m} := by
  rw [pillars_eq, pillars_eq]
  refine upright_agreeOutside (K := Iic m) (P := P)
    (mem_pillars (ordConnected_Iic.uIcc_subset hc hd))
    (mem_pillars (ordConnected_Iic.uIcc_subset hc' hd'))
    (fun x hx => List.mem_append_left _ (List.mem_map_of_mem hx))
    (fun x hx => List.mem_append_left _ (List.mem_map_of_mem hx)) h (ext fun y => ?_)
    (h'.imp And.left And.right) (h'.symm.imp And.left And.right)
  simp only [mem_sdiff, mem_uIcc, mem_Iic, not_le]
  rcases h' with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> refine and_congr_left fun hy => ?_
  · exact ⟨fun h => .inr ⟨by linarith, by rcases h with h | h <;> linarith [h.1, h.2]⟩,
      fun h => .inr ⟨by linarith, by rcases h with h | h <;> linarith [h.1, h.2]⟩⟩
  · exact ⟨fun h => .inl ⟨by linarith, by rcases h with h | h <;> linarith [h.1, h.2]⟩,
      fun h => .inl ⟨by linarith, by rcases h with h | h <;> linarith [h.1, h.2]⟩⟩

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_pillars' {K : Set ℝ} (h : uIcc a b ⊆ K) (p : (ℝ × ℝ) × ℝ × C)
    (hp : p ∈ P.map (Prod.mk (a, b)) ++ Q.map (Prod.mk (c, d))) :
    (∃ x ∈ Q, ((c, d), x) = p) ∨ uIcc p.1.1 p.1.2 ⊆ K :=
  mem_pillars h p (List.mem_append.2 (List.mem_append.1 hp).symm)

/-- Below a height only the pillars that reach there matter. -/
theorem pillars_below (h : 0 < (d - c) * (d' - c'))
    (h' : c = c' ∧ m ≤ d ∧ m ≤ d' ∨ d = d' ∧ m ≤ c ∧ m ≤ c') (ha : m ≤ a) (hb : m ≤ b)
    (ha' : m ≤ a') (hb' : m ≤ b') : (strands (pillars P Q a b c d)).AgreeOutside
      (strands (pillars P' Q a' b' c' d')) {x | m ≤ x.2} := by
  rw [pillars_eq, pillars_eq]
  refine upright_agreeOutside (K := Ici m) (P := Q)
    (mem_pillars' (ordConnected_Ici.uIcc_subset ha hb))
    (mem_pillars' (ordConnected_Ici.uIcc_subset ha' hb'))
    (fun x hx => List.mem_append_right _ (List.mem_map_of_mem hx))
    (fun x hx => List.mem_append_right _ (List.mem_map_of_mem hx)) h (ext fun y => ?_)
    (h'.imp And.left And.right) (h'.symm.imp And.left And.right)
  simp only [mem_sdiff, mem_uIcc, mem_Ici, not_le]
  rcases h' with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> refine and_congr_left fun hy => ?_
  · exact ⟨fun h => .inl ⟨by rcases h with h | h <;> linarith [h.1, h.2], by linarith⟩,
      fun h => .inl ⟨by rcases h with h | h <;> linarith [h.1, h.2], by linarith⟩⟩
  · exact ⟨fun h => .inr ⟨by rcases h with h | h <;> linarith [h.1, h.2], by linarith⟩,
      fun h => .inr ⟨by rcases h with h | h <;> linarith [h.1, h.2], by linarith⟩⟩

end Links5.StringNet

end
