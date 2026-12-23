/-
Spaces that are products off a compact core.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Product ends

A space is a product end about a compact core if it carries a proper level in `(0, 1]`, equal to
one on the core, and off the core every point can be slid to every other level below one.  Then
a compact set can be compressed into any neighbourhood of the core by a homeomorphism fixed near
the core, and two such spaces are homeomorphic as soon as neighbourhoods of their cores are: the
homeomorphism is the limit of open embeddings, each agreeing with the one before on a larger
compact set and covering more of the target.

## Main results

* `Topology.ProductEnd`: the level and the slides.
* `Topology.ProductEnd.exists_homeomorph`: uniqueness of the space from a neighbourhood of the core.
-/

noncomputable section

open Set Function

universe u v

namespace Topology

/-- A proper level in `(0, 1]` with slides between all levels below one. -/
structure ProductEnd (W : Type u) [TopologicalSpace W] where
  /-- The level. -/
  level : W → ℝ
  /-- The slide of a point to a given level. -/
  ray : W → ℝ → W
  /-- The level is continuous. -/
  continuous_level : Continuous level
  /-- The level lies in `(0, 1]`. -/
  level_mem : ∀ x, level x ∈ Ioc (0 : ℝ) 1
  /-- A slide ends at the level asked. -/
  level_ray : ∀ x t, level x < 1 → t ∈ Ioo (0 : ℝ) 1 → level (ray x t) = t
  /-- Slides compose. -/
  ray_ray : ∀ x s t, level x < 1 → s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
    ray (ray x s) t = ray x t
  /-- The slide to its own level fixes a point. -/
  ray_level : ∀ x, level x < 1 → ray x (level x) = x
  /-- The slide is continuous. -/
  continuousOn_ray : ContinuousOn (fun p : W × ℝ => ray p.1 p.2) ({x | level x < 1} ×ˢ Ioo 0 1)
  /-- The points above a positive level make a compact set. -/
  isCompact_ge : ∀ a > 0, IsCompact {x | a ≤ level x}

namespace ProductEnd

variable {W : Type u} [TopologicalSpace W] (P : ProductEnd W)

/-- The core: the points of level one. -/
def core : Set W := {x | P.level x = 1}

theorem level_lt_one {x : W} (h : P.level x ≠ 1) : P.level x < 1 := (P.level_mem x).2.lt_of_ne h

theorem isOpen_level_gt (a : ℝ) : IsOpen {x | a < P.level x} :=
  isOpen_lt continuous_const P.continuous_level

theorem isCompact_core : IsCompact P.core := by
  have h : P.core = {x | 1 ≤ P.level x} :=
    ext fun x => ⟨fun h => le_of_eq (Eq.symm h), fun h => le_antisymm (P.level_mem x).2 h⟩
  exact h ▸ P.isCompact_ge 1 one_pos

/-- A neighbourhood of the core holds all points above some level. -/
theorem exists_level_subset [T2Space W] {V : Set W} (hV : IsOpen V) (hcV : P.core ⊆ V) :
    ∃ a ∈ Ioo (0 : ℝ) 1, {x | a < P.level x} ⊆ V := by
  set K := {x | (1 / 2 : ℝ) ≤ P.level x} ∩ Vᶜ
  have hK : IsCompact K := (P.isCompact_ge _ (by norm_num)).inter_right hV.isClosed_compl
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1 / 2, by norm_num, fun x hx => by_contra fun hx' =>
      h.subset (show x ∈ K from ⟨le_of_lt (show (1 : ℝ) / 2 < _ from hx), hx'⟩)⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn h P.continuous_level.continuousOn
  have hz1 : P.level z < 1 := P.level_lt_one fun h => hz.2 (hcV h)
  refine ⟨P.level z, ⟨(P.level_mem z).1, hz1⟩, fun x hx => by_contra fun hx' => ?_⟩
  exact (show P.level z < P.level x from hx).not_ge
    (hmax ⟨hz.1.trans (le_of_lt (show P.level z < P.level x from hx)), hx'⟩)

open Classical in
/-- A change of level, the core being fixed. -/
def move (φ : ℝ → ℝ) (x : W) : W := if P.level x = 1 then x else P.ray x (φ (P.level x))

theorem move_of_eq {φ : ℝ → ℝ} {x : W} (h : φ (P.level x) = P.level x) : P.move φ x = x := by
  unfold move
  split_ifs with h1
  · rfl
  · rw [h, P.ray_level x (P.level_lt_one h1)]

theorem level_move {φ : ℝ → ℝ} {x : W} (h1 : φ 1 = 1)
    (h : P.level x < 1 → φ (P.level x) ∈ Ioo (0 : ℝ) 1) :
    P.level (P.move φ x) = φ (P.level x) := by
  unfold move
  split_ifs with hx
  · rw [hx, h1]
  · exact P.level_ray _ _ (P.level_lt_one hx) (h (P.level_lt_one hx))

theorem move_move {φ ψ : ℝ → ℝ} {x : W} (h1 : φ 1 = 1)
    (h : P.level x < 1 → φ (P.level x) ∈ Ioo (0 : ℝ) 1)
    (h' : P.level x < 1 → ψ (φ (P.level x)) ∈ Ioo (0 : ℝ) 1) :
    P.move ψ (P.move φ x) = P.move (fun t => ψ (φ t)) x := by
  by_cases hx : P.level x = 1
  · simp [move, hx]
  · have hlt := P.level_lt_one hx
    have hm : P.level (P.move φ x) = φ (P.level x) := P.level_move h1 h
    have he : P.move φ x = P.ray x (φ (P.level x)) := if_neg hx
    conv_lhs => rw [move, if_neg (by rw [hm]; exact (h hlt).2.ne), hm, he]
    rw [P.ray_ray _ _ _ hlt (h hlt) (h' hlt), move, if_neg hx]

/-- A change of level that is the identity near one is continuous. -/
theorem continuousOn_move {φ : ℝ → ℝ} {a c : ℝ} (hc : c < 1) (hid : ∀ t, c ≤ t → φ t = t)
    (hφ : ContinuousOn φ (Ioo a 1)) (hm : MapsTo φ (Ioo a 1) (Ioo 0 1)) :
    ContinuousOn (P.move φ) {x | a < P.level x} := by
  intro x hx
  rcases lt_or_ge c (P.level x) with h | h
  · refine ContinuousAt.continuousWithinAt (continuousAt_id.congr ?_)
    filter_upwards [(P.isOpen_level_gt c).mem_nhds h] with y hy
    exact (P.move_of_eq (hid _ (le_of_lt hy))).symm
  · set s : Set W := {y | a < P.level y} ∩ {y | P.level y < 1}
    have hs : IsOpen s :=
      (P.isOpen_level_gt a).inter (isOpen_lt P.continuous_level continuous_const)
    have hcont : ContinuousOn (P.move φ) s := by
      refine ContinuousOn.congr (f := fun y => P.ray y (φ (P.level y))) ?_
        fun y hy => if_neg (ne_of_lt hy.2)
      exact P.continuousOn_ray.comp (continuousOn_id.prodMk
        (hφ.comp P.continuous_level.continuousOn fun y hy => hy))
        fun y hy => ⟨hy.2, hm hy⟩
    exact (hcont.continuousAt (hs.mem_nhds ⟨hx, h.trans_lt hc⟩)).continuousWithinAt

/-- An increasing change of level fixed near the two ends as a homeomorphism of the space. -/
def moveHomeomorph (φ : ℝ ≃o ℝ) {b c : ℝ} (hb : 0 < b) (hc : c < 1)
    (hlo : ∀ t, t ≤ b → φ t = t) (hhi : ∀ t, c ≤ t → φ t = t) : W ≃ₜ W :=
  have hlo' : ∀ t, t ≤ b → φ.symm t = t := fun t ht => φ.symm_apply_eq.2 (hlo t ht).symm
  have hhi' : ∀ t, c ≤ t → φ.symm t = t := fun t ht => φ.symm_apply_eq.2 (hhi t ht).symm
  have hm : ∀ ψ : ℝ ≃o ℝ, (∀ t, t ≤ b → ψ t = t) → (∀ t, c ≤ t → ψ t = t) →
      MapsTo ψ (Ioo 0 1) (Ioo 0 1) := fun ψ h h' t ht =>
    ⟨h 0 hb.le ▸ ψ.strictMono ht.1, h' 1 hc.le ▸ ψ.strictMono ht.2⟩
  have key : ∀ ψ : ℝ ≃o ℝ, (∀ t, t ≤ b → ψ t = t) → (∀ t, c ≤ t → ψ t = t) →
      Continuous (P.move ψ) ∧ ∀ x, P.move ψ.symm (P.move ψ x) = x := fun ψ h h' => by
    refine ⟨?_, fun x => ?_⟩
    · rw [← continuousOn_univ, show (univ : Set W) = {x | 0 < P.level x} from
        (eq_univ_of_forall fun x => (P.level_mem x).1).symm]
      exact P.continuousOn_move hc h' ψ.continuous.continuousOn (hm ψ h h')
    · rw [P.move_move (h' 1 hc.le) (fun hx => hm ψ h h' ⟨(P.level_mem x).1, hx⟩)
        fun hx => by rw [ψ.symm_apply_apply]; exact ⟨(P.level_mem x).1, hx⟩]
      exact P.move_of_eq (ψ.symm_apply_apply _)
  { toFun := P.move φ
    invFun := P.move φ.symm
    left_inv := (key φ hlo hhi).2
    right_inv := fun x => by simpa using (key φ.symm hlo' hhi').2 x
    continuous_toFun := (key φ hlo hhi).1
    continuous_invFun := (key φ.symm hlo' hhi').1 }

/-- **Compression**: any compact set is carried above a given level by a homeomorphism that is
fixed above a level depending on that level alone and outside some compact set. -/
theorem exists_compression {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {K : Set W} (hK : IsCompact K) :
    ∃ (h : W ≃ₜ W) (S : Set W), IsCompact S ∧ (∀ x ∉ S, h x = x) ∧
      (∀ x, (2 + a) / 3 ≤ P.level x → h x = x) ∧ ∀ x ∈ K, a < P.level (h x) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Homeomorph.refl W, ∅, isCompact_empty, fun x _ => rfl, fun x _ => rfl, by simp⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne P.continuous_level.continuousOn
  set b := min (P.level z) a
  have hb : 0 < b := lt_min (P.level_mem z).1 ha.1
  have hba : b ≤ a := min_le_right _ _
  -- `b` goes to `a'`, the identity outside `(b / 2, c)`
  set a' := (1 + 2 * a) / 3
  set c := (2 + a) / 3
  have h1 : a < a' ∧ a' < c ∧ c < 1 := by simp only [a', c]; refine ⟨?_, ?_, ?_⟩ <;> linarith [ha.2]
  let l₁ : ℝ → ℝ := fun t => b / 2 + (t - b / 2) * ((a' - b / 2) / (b - b / 2))
  let l₂ : ℝ → ℝ := fun t => a' + (t - b) * ((c - a') / (c - b))
  have hs₁ : 1 ≤ (a' - b / 2) / (b - b / 2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hs₂ : 0 < (c - a') / (c - b) ∧ (c - a') / (c - b) ≤ 1 :=
    ⟨div_pos (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  let φ : ℝ → ℝ := fun t => max t (min (l₁ t) (l₂ t))
  have hφm : StrictMono φ := fun s t h =>
    max_lt_max h (min_lt_min (by simp only [l₁]; nlinarith)
      (by simp only [l₂]; nlinarith [hs₂.1]))
  have hφc : Continuous φ := by fun_prop
  have hlo : ∀ t, t ≤ b / 2 → φ t = t := fun t ht =>
    max_eq_left (min_le_of_left_le (by simp only [l₁]; nlinarith))
  have hl₂c : l₂ c = c := by
    simp only [l₂]; rw [mul_div_cancel₀ _ (by linarith)]; ring
  have hhi : ∀ t, c ≤ t → φ t = t := fun t ht => by
    refine max_eq_left (min_le_of_right_le ?_)
    have : l₂ t - l₂ c = (t - c) * ((c - a') / (c - b)) := by simp only [l₂]; ring
    nlinarith [hs₂.2]
  have hsurj : Surjective φ := by
    intro y
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := min y (b / 2)) (b := max y c)
      ((min_le_left _ _).trans (le_max_left _ _)) hφc.continuousOn
      (show y ∈ Icc _ _ from ⟨by rw [hlo _ (min_le_right _ _)]; exact min_le_left _ _,
        by rw [hhi _ (le_max_right _ _)]; exact le_max_left _ _⟩)
    exact ⟨t, ht⟩
  let e : ℝ ≃o ℝ := hφm.orderIsoOfSurjective φ hsurj
  have hlev : ∀ x, P.level (P.move e x) = φ (P.level x) := fun x =>
    P.level_move (hhi 1 h1.2.2.le) fun hx =>
      ⟨(P.level_mem x).1.trans_le (le_max_left _ _),
        (hφm hx).trans_eq (hhi 1 h1.2.2.le)⟩
  refine ⟨P.moveHomeomorph e (half_pos hb) h1.2.2 hlo hhi, {x | b / 2 ≤ P.level x},
    P.isCompact_ge _ (half_pos hb),
    fun x hx => P.move_of_eq (hlo _ (le_of_lt (not_le.1 hx))),
    fun x hx => P.move_of_eq (hhi _ hx), fun x hx => ?_⟩
  show a < P.level (P.move e x)
  rw [hlev]
  have hbx : φ b ≤ φ (P.level x) := hφm.monotone ((min_le_left _ _).trans (hmin hx))
  have hφb : a' ≤ φ b := le_max_of_le_right (le_min
    (by simp only [l₁]; rw [mul_div_cancel₀ _ (by linarith)]; linarith)
    (by simp [l₂]))
  linarith [h1.1]

/-- **Squeeze**: the space embeds as an open set above any level, fixed near the core. -/
theorem exists_squeeze {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ s : W → W, IsOpenEmbedding s ∧ (∀ x, a < P.level (s x)) ∧
      ∀ x, (1 + a) / 2 ≤ P.level x → s x = x := by
  set c := (1 + a) / 2
  have hc : c < 1 ∧ a < c := by simp only [c]; constructor <;> linarith [ha.2]
  have hc0 : 0 < c := ha.1.trans hc.2
  let φ : ℝ → ℝ := fun t => max t (a + t * ((c - a) / c))
  let ψ : ℝ → ℝ := fun t => min t ((t - a) * (c / (c - a)))
  have hr : 0 < (c - a) / c ∧ (c - a) / c < 1 :=
    ⟨div_pos (by linarith) hc0, by rw [div_lt_one hc0]; linarith [ha.1]⟩
  have hφid : ∀ t, c ≤ t → φ t = t := fun t ht => max_eq_left (by
    nlinarith [mul_div_cancel₀ (c - a) hc0.ne'])
  have hψid : ∀ t, c ≤ t → ψ t = t := fun t ht => min_eq_left (by
    have h : 1 ≤ c / (c - a) := by rw [le_div_iff₀ (by linarith)]; linarith [ha.1]
    have h' : (c - a) * (c / (c - a)) = c := mul_div_cancel₀ _ (by linarith)
    nlinarith)
  have hφm : MapsTo φ (Ioo 0 1) (Ioo a 1) := fun t ht =>
    ⟨lt_max_of_lt_right (by nlinarith [ht.1]), max_lt ht.2 (by
      nlinarith [ht.2, mul_div_cancel₀ (c - a) hc0.ne'])⟩
  have hψm : MapsTo ψ (Ioo a 1) (Ioo 0 1) := fun t ht =>
    ⟨lt_min (ha.1.trans ht.1) (mul_pos (by linarith [ht.1]) (div_pos hc0 (by linarith))),
      min_lt_of_left_lt ht.2⟩
  have hinv : (c - a) / c * (c / (c - a)) = 1 := by
    rw [div_mul_div_cancel₀ hc0.ne', div_self (by linarith)]
  have hψφ : ∀ t ∈ Ioo (0 : ℝ) 1, ψ (φ t) = t := fun t ht => by
    rcases le_or_gt c t with h | h
    · rw [hφid t h, hψid t h]
    · have h' : φ t = a + t * ((c - a) / c) := max_eq_right (by
        nlinarith [mul_div_cancel₀ (c - a) hc0.ne'])
      have hle : t ≤ φ t := le_max_left _ _
      show min (φ t) ((φ t - a) * (c / (c - a))) = t
      rw [h', add_sub_cancel_left, mul_assoc, hinv, mul_one]
      exact min_eq_right (h' ▸ hle)
  have hφψ : ∀ t ∈ Ioo a 1, φ (ψ t) = t := fun t ht => by
    rcases le_or_gt c t with h | h
    · rw [hψid t h, hφid t h]
    · have h' : ψ t = (t - a) * (c / (c - a)) := min_eq_right (by
        have : (c - a) * (c / (c - a)) = c := mul_div_cancel₀ _ (by linarith)
        nlinarith [ha.1, ht.1])
      have hle : ψ t ≤ t := min_le_left _ _
      show max (ψ t) (a + ψ t * ((c - a) / c)) = t
      rw [h', mul_assoc, mul_comm (c / (c - a)), hinv, mul_one, add_sub_cancel]
      exact max_eq_right (h' ▸ hle)
  have hsc : Continuous (P.move φ) := by
    rw [← continuousOn_univ, show (univ : Set W) = {x | 0 < P.level x} from
      (eq_univ_of_forall fun x => (P.level_mem x).1).symm]
    exact P.continuousOn_move hc.1 hφid (by fun_prop) fun t ht =>
      ⟨ha.1.trans (hφm ht).1, (hφm ht).2⟩
  have hic : ContinuousOn (P.move ψ) {x | a < P.level x} :=
    P.continuousOn_move hc.1 hψid (by fun_prop) hψm
  have hlev : ∀ x, P.level x < 1 → φ (P.level x) ∈ Ioo a 1 :=
    fun x hx => hφm ⟨(P.level_mem x).1, hx⟩
  have hgt : ∀ x, a < P.level (P.move φ x) := fun x => by
    rw [P.level_move (hφid 1 hc.1.le) fun hx => ⟨ha.1.trans (hlev x hx).1, (hlev x hx).2⟩]
    rcases (P.level_mem x).2.lt_or_eq with h | h
    · exact (hlev x h).1
    · rw [h, hφid 1 hc.1.le]; exact ha.2
  have hleft : ∀ x, P.move ψ (P.move φ x) = x := fun x => by
    rw [P.move_move (hφid 1 hc.1.le) (fun hx => ⟨ha.1.trans (hlev x hx).1, (hlev x hx).2⟩)
      fun hx => hψm (hlev x hx)]
    refine P.move_of_eq ?_
    rcases (P.level_mem x).2.lt_or_eq with h | h
    · exact hψφ _ ⟨(P.level_mem x).1, h⟩
    · rw [h, hφid 1 hc.1.le, hψid 1 hc.1.le]
  have hright : ∀ y, a < P.level y → P.move φ (P.move ψ y) = y := fun y hy => by
    rw [P.move_move (hψid 1 hc.1.le) (fun h => hψm ⟨hy, h⟩) fun h => by
      rw [hφψ _ ⟨hy, h⟩]; exact ⟨ha.1.trans hy, h⟩]
    refine P.move_of_eq ?_
    rcases (P.level_mem y).2.lt_or_eq with h | h
    · exact hφψ _ ⟨hy, h⟩
    · rw [h, hψid 1 hc.1.le, hφid 1 hc.1.le]
  refine ⟨P.move φ, .of_continuous_injective_isOpenMap hsc
    (LeftInverse.injective hleft) fun U hU => ?_, hgt,
    fun x hx => P.move_of_eq (hφid _ hx)⟩
  have : P.move φ '' U = {y | a < P.level y} ∩ P.move ψ ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hgt x, by rw [mem_preimage, hleft]; exact hx⟩
    · exact fun hy => ⟨_, hy.2, hright y hy.1⟩
  rw [this]
  exact hic.isOpen_inter_preimage (P.isOpen_level_gt a) hU

variable {W' : Type v} [TopologicalSpace W'] [T2Space W] [T2Space W']

omit [T2Space W] in
open Classical in
/-- A homeomorphism supported in a compact set, moved along an open embedding. -/
theorem exists_conjugate {g : W → W'} (hg : IsOpenEmbedding g) (k : W ≃ₜ W) {S : Set W}
    (hS : IsCompact S) (hk : ∀ x ∉ S, k x = x) :
    ∃ φ : W' ≃ₜ W', (∀ x, φ (g x) = g (k x)) ∧ ∀ y ∉ range g, φ y = y := by
  let F : (W ≃ₜ W) → W' → W' := fun k => extend g (g ∘ k) id
  have hFg : ∀ (k : W ≃ₜ W) x, F k (g x) = g (k x) := fun k x => hg.injective.extend_apply _ _ x
  have hFo : ∀ (k : W ≃ₜ W), ∀ y ∉ range g, F k y = y := fun k y hy => extend_apply' _ _ _ hy
  have hc : ∀ k : W ≃ₜ W, (∀ x ∉ S, k x = x) → Continuous (F k) := fun k hk => by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ g '' S
    · obtain ⟨x, -, rfl⟩ := hy
      rw [ContinuousAt, ← hg.map_nhds_eq x, Filter.tendsto_map'_iff]
      exact ((hg.continuous.comp k.continuous).congr fun x => (hFg k x).symm).continuousAt
    · refine continuousAt_id.congr ?_
      filter_upwards [(hS.image hg.continuous).isClosed.isOpen_compl.mem_nhds hy] with z hz
      by_cases hzr : z ∈ range g
      · obtain ⟨x, rfl⟩ := hzr
        rw [hFg, hk x fun hx => hz ⟨x, hx, rfl⟩]
        rfl
      · rw [hFo k z hzr]
        rfl
  have hk' : ∀ x ∉ S, k.symm x = x := fun x hx => k.symm_apply_eq.2 (hk x hx).symm
  have hinv : ∀ k : W ≃ₜ W, ∀ y, F k.symm (F k y) = y := fun k y => by
    by_cases hy : y ∈ range g
    · obtain ⟨x, rfl⟩ := hy
      rw [hFg, hFg, k.symm_apply_apply]
    · rw [hFo k y hy, hFo k.symm y hy]
  exact ⟨⟨⟨F k, F k.symm, hinv k, fun y => by simpa using hinv k.symm y⟩, hc k hk, hc _ hk'⟩,
    hFg k, hFo k⟩

/-- **The step**: an open embedding carrying core into core is changed off a given compact set so
as to cover a given compact set. -/
theorem exists_step (P' : ProductEnd W') {g : W → W'} (hg : IsOpenEmbedding g)
    (hcore : g '' P.core = P'.core) {K : Set W} (hK : IsCompact K) {L : Set W'}
    (hL : IsCompact L) :
    ∃ g' : W → W', IsOpenEmbedding g' ∧ EqOn g' g (P.core ∪ K) ∧ L ⊆ range g' := by
  obtain ⟨a, ha, haV⟩ := P'.exists_level_subset hg.isOpen_range (hcore ▸ image_subset_range _ _)
  set c := (2 + a) / 3
  have hpre : P.core ⊆ g ⁻¹' {y | c < P'.level y} := fun x hx => by
    rw [mem_preimage, mem_ofPred_eq, show P'.level (g x) = 1 from hcore.subset ⟨x, hx, rfl⟩]
    simp only [c]; linarith [ha.2]
  obtain ⟨a₀, ha₀, ha₀V⟩ :=
    P.exists_level_subset ((P'.isOpen_level_gt c).preimage hg.continuous) hpre
  obtain ⟨k, S, hS, hkS, hkfix, hkK⟩ := P.exists_compression ha₀ hK
  obtain ⟨φ, hφg, -⟩ := exists_conjugate hg k hS hkS
  obtain ⟨h, -, -, -, hfix, hhL⟩ := P'.exists_compression ha (hL.image φ.continuous)
  let T : W' ≃ₜ W' := (φ.trans h.symm).trans φ.symm
  have hfix' : ∀ x, c ≤ P'.level (g (k x)) → T (g x) = g x := fun x hx => by
    show φ.symm (h.symm (φ (g x))) = g x
    rw [hφg, h.symm_apply_eq.2 (hfix _ hx).symm, ← hφg, φ.symm_apply_apply]
  refine ⟨T ∘ g, T.isOpenEmbedding.comp hg, ?_, fun y hy => ?_⟩
  · rintro x (hx | hx)
    · refine hfix' x ?_
      have h1 : k x = x := hkfix x (by
        rw [show P.level x = 1 from hx]; linarith [ha₀.2])
      rw [h1]
      exact le_of_lt (show c < P'.level (g x) from hpre hx)
    · exact hfix' x (le_of_lt (show c < P'.level (g (k x)) from ha₀V (hkK x hx)))
  · -- `h` carries `φ y` into the range of `g`
    obtain ⟨z, hz⟩ := haV (hhL _ (mem_image_of_mem φ hy))
    refine ⟨k.symm z, ?_⟩
    show φ.symm (h.symm (φ (g (k.symm z)))) = y
    rw [hφg, k.apply_symm_apply, hz, h.symm_apply_apply, φ.symm_apply_apply]

/-- **Uniqueness**: two product ends with homeomorphic neighbourhoods of the cores are
homeomorphic, by a homeomorphism that near the core is the given one. -/
theorem exists_homeomorph (P' : ProductEnd W') {O : Set W} (hO : IsOpen O) (hcO : P.core ⊆ O)
    {f : W → W'} (hf : IsOpenEmbedding (O.domRestrict f)) (hfc : f '' P.core = P'.core) :
    ∃ (G : W ≃ₜ W') (U : Set W), IsOpen U ∧ P.core ⊆ U ∧ EqOn G f U := by
  obtain ⟨a, ha, haO⟩ := P.exists_level_subset hO hcO
  set c := (1 + a) / 2
  have hc1 : c < 1 := by simp only [c]; linarith [ha.2]
  obtain ⟨s, hs, hsa, hsc⟩ := P.exists_squeeze ha
  let g₀ : W → W' := f ∘ s
  have hg₀ : IsOpenEmbedding g₀ :=
    hf.comp ((IsOpenEmbedding.of_comp (fun x => (⟨s x, haO (hsa x)⟩ : O))
      hO.isOpenEmbedding_subtypeVal hs))
  let G := {g : W → W' // IsOpenEmbedding g ∧ EqOn g f P.core}
  have hcore : ∀ g : G, g.1 '' P.core = P'.core := fun g => (image_congr g.2.2).trans hfc
  let C : ℕ → Set W := fun n => {x | (1 : ℝ) / (n + 1) ≤ P.level x}
  let D : ℕ → Set W' := fun n => {y | (1 : ℝ) / (n + 1) ≤ P'.level y}
  have hC : ∀ n, IsCompact (C n) := fun n => P.isCompact_ge _ (by positivity)
  have hD : ∀ n, IsCompact (D n) := fun n => P'.isCompact_ge _ (by positivity)
  -- each state carries the compact set to be kept
  let S := {p : G × Set W // IsCompact p.2}
  have hstep : ∀ (n : ℕ) (p : S), ∃ q : S, EqOn q.1.1.1 p.1.1.1 p.1.2 ∧
      p.1.2 ⊆ q.1.2 ∧ C (n + 1) ⊆ q.1.2 ∧ D n ⊆ q.1.1.1 '' q.1.2 := fun n p => by
    obtain ⟨g', hg', heq, hrange⟩ :=
      P.exists_step P' p.1.1.2.1 (hcore p.1.1) p.2 (hD n)
    have hG : EqOn g' f P.core :=
      ((heq.mono subset_union_left)).trans p.1.1.2.2
    refine ⟨⟨(⟨g', hg', hG⟩, p.1.2 ∪ C (n + 1) ∪ g' ⁻¹' D n),
      (p.2.union (hC _)).union ((hg'.isInducing.isCompact_preimage_iff hrange).2 (hD n))⟩,
      heq.mono subset_union_right, fun x hx => .inl (.inl hx), fun x hx => .inl (.inr hx),
      fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := hrange hy
    exact ⟨x, .inr hy, rfl⟩
  choose next hnext using hstep
  have hf0 : EqOn g₀ f P.core := fun x hx =>
    congrArg f (hsc x (hc1.le.trans (le_of_eq (Eq.symm hx))))
  let p : ℕ → S := fun n => n.rec ⟨(⟨g₀, hg₀, hf0⟩, {x | c ≤ P.level x}),
    P.isCompact_ge c (by simp only [c]; linarith [ha.1])⟩ next
  let g : ℕ → W → W' := fun n => (p n).1.1.1
  let K : ℕ → Set W := fun n => (p n).1.2
  have hKsucc : ∀ n, EqOn (g (n + 1)) (g n) (K n) ∧ K n ⊆ K (n + 1) ∧ C (n + 1) ⊆ K (n + 1) ∧
      D n ⊆ g (n + 1) '' K (n + 1) := fun n => hnext n (p n)
  have hmono : Monotone K := monotone_nat_of_le_succ fun n => (hKsucc n).2.1
  have hagree : ∀ n m, n ≤ m → EqOn (g m) (g n) (K n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact eqOn_refl _ _
    | succ m hnm ih => exact ((hKsucc m).1.mono (hmono hnm)).trans ih
  have hnbhd : ∀ x, ∃ n, K n ∈ 𝓝 x := fun x => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (P.level_mem x).1
    refine ⟨n + 1, Filter.mem_of_superset ((P.isOpen_level_gt _).mem_nhds hn) fun y hy => ?_⟩
    refine (hKsucc n).2.2.1 ?_
    show (1 : ℝ) / ((n + 1 : ℕ) + 1) ≤ P.level y
    refine le_trans ?_ (le_of_lt hy)
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  choose N hN using hnbhd
  let H : W → W' := fun x => g (N x) x
  have hH : ∀ n, EqOn H (g n) (K n) := fun n x hx => by
    rcases le_total n (N x) with h | h
    · exact hagree _ _ h hx
    · exact (hagree _ _ h (mem_of_mem_nhds (hN x))).symm
  have hloc : ∀ x, H =ᶠ[𝓝 x] g (N x) := fun x => Filter.mem_of_superset (hN x) fun y hy => hH _ hy
  have hHo : IsOpenEmbedding H := by
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x =>
      ((p (N x)).1.1.2.1.continuous.continuousAt).congr (hloc x).symm) (fun x y h => ?_) ?_
    · have hx : x ∈ K (max (N x) (N y)) := hmono (le_max_left _ _) (mem_of_mem_nhds (hN x))
      have hy : y ∈ K (max (N x) (N y)) := hmono (le_max_right _ _) (mem_of_mem_nhds (hN y))
      exact (p _).1.1.2.1.injective ((hH _ hx).symm.trans (h.trans (hH _ hy)))
    · exact IsOpenMap.of_nhds_le fun x =>
        (le_of_eq (congrArg _ (hloc x).eq_of_nhds)).trans
          (((p (N x)).1.1.2.1.isOpenMap.nhds_le x).trans
            (le_of_eq (Filter.map_congr (hloc x)).symm))
  have hHs : Surjective H := fun y => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (P'.level_mem y).1
    obtain ⟨x, hx, hxy⟩ := (hKsucc n).2.2.2 (le_of_lt hn)
    exact ⟨x, (hH (n + 1) hx).trans hxy⟩
  exact ⟨hHo.toIsEmbedding.toHomeomorphOfSurjective hHs, {x | c < P.level x}, P.isOpen_level_gt c,
    fun x hx => hc1.trans_eq (Eq.symm hx), fun x hx =>
      (hH 0 (show x ∈ K 0 from le_of_lt (show c < P.level x from hx))).trans
        (congrArg f (hsc x (le_of_lt (show c < P.level x from hx))))⟩

end ProductEnd

end Topology
