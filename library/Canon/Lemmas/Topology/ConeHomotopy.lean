import Canon.Lemmas.Topology.CompactlyNull
import Mathlib.Topology.Homotopy.Basic

/-!
# Coning off outside a collar

Let a map of a compact space into a compactly null set factor, on a sublevel set of a function,
through one end of a homotopy to a constant.  Then it can be moved, without touching a smaller
sublevel set, to the map that runs along that homotopy in a collar and is constant beyond it.

* `IsCompactlyNull.exists_coneHomotopy`: the homotopy.
-/

open Set Topology
open scoped unitInterval

namespace IsCompactlyNull

variable {X : Type*} [TopologicalSpace X]

/-- Let `f` be `h (0, ν k)` where `w k ≤ e`, with `h` ending at the constant `c`. For `a < b < e`
there is a homotopy of `f`, fixed where `w k ≤ a`, to the map which is `h (ψ (w k), ν k)` where
`w k ≤ e` and `c` where `b ≤ w k`, `ψ` rising linearly from `0` at `a` to `1` at `b`. -/
theorem exists_coneHomotopy {V : Set X} (hV : IsCompactlyNull V) {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {G : Type} [TopologicalSpace G] (h : C(I × G, V)) {c : V}
    (hc : ∀ z, h (1, z) = c) (w : C(K, ℝ)) {a b e : ℝ} (hab : a < b) (hbe : b < e)
    (f : C(K, V)) (ν : C({k // w k ≤ e}, G))
    (hf : ∀ k (hk : w k ≤ e), f k = h (0, ν ⟨k, hk⟩)) :
    ∃ H : C(I × K, V), (∀ k, H (0, k) = f k) ∧ (∀ s k, w k ≤ a → H (s, k) = f k) ∧
      (∀ k (hk : w k ≤ e),
        H (1, k) = h (projIcc 0 1 zero_le_one ((w k - a) / (b - a)), ν ⟨k, hk⟩)) ∧
      ∀ k, b ≤ w k → H (1, k) = c := by
  set m : ℝ := (b + e) / 2 with hm
  have hbm : b < m := by linarith
  have hme : m < e := by linarith
  let β : ℝ → I := fun r =>
    projIcc 0 1 zero_le_one (min ((r - a) / (b - a)) ((e - r) / (e - m)))
  let γ : ℝ → I := fun r => projIcc 0 1 zero_le_one ((r - b) / (m - b))
  have hβ : Continuous β := continuous_projIcc.comp (by fun_prop)
  have hγ : Continuous γ := continuous_projIcc.comp (by fun_prop)
  have hβm : ∀ r, r ≤ m → β r = projIcc 0 1 zero_le_one ((r - a) / (b - a)) := by
    intro r hr
    refine Subtype.ext ?_
    have h1 : (1 : ℝ) ≤ (e - r) / (e - m) := by rw [le_div_iff₀ (by linarith)]; linarith
    simp only [β, coe_projIcc]
    grind
  have hβ0 : ∀ r, r ≤ a ∨ e ≤ r → β r = 0 := fun r hr => projIcc_of_le_left _ <| by
    rcases hr with hr | hr
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hψ1 : ∀ r, b ≤ r → (projIcc 0 1 zero_le_one ((r - a) / (b - a)) : I) = 1 := fun r hr =>
    projIcc_of_right_le _ (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hγb : γ b = 0 := projIcc_of_le_left _ (by simp)
  have hγm : ∀ r, m ≤ r → γ r = 1 := fun r hr =>
    projIcc_of_right_le _ (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hw : Continuous fun z : I × K => w z.2 := by fun_prop
  -- slide along `h` on a bump
  let slide : I × K → V := fun z =>
    if hz : w z.2 ≤ e then h (z.1 * β (w z.2), ν ⟨z.2, hz⟩) else f z.2
  have hslide : Continuous slide := by
    rw [← continuousOn_univ,
      show (univ : Set (I × K)) = {z | w z.2 ≤ e} ∪ {z | e ≤ w z.2} from
        (eq_univ_of_forall fun (z : I × K) => le_total (w z.2) e).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hw continuous_const)
      (isClosed_le continuous_const hw)
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun z : {z : I × K | w z.2 ≤ e} =>
          h (z.1.1 * β (w z.1.2), ν ⟨z.1.2, z.2⟩) :=
        h.continuous.comp ((Continuous.mul (by fun_prop) (hβ.comp (by fun_prop))).prodMk
          (ν.continuous.comp ((by fun_prop : Continuous fun z : {z : I × K | w z.2 ≤ e} =>
            z.1.2).subtype_mk _)))
      exact this.congr fun z => by
        simp only [slide, Set.domRestrict_apply]
        rw [dif_pos (show w z.1.2 ≤ e from z.2)]
    · refine (f.continuous.comp continuous_snd).continuousOn.congr fun z hz => ?_
      by_cases hz' : w z.2 ≤ e
      · simp only [slide, dif_pos hz', hβ0 _ (Or.inr hz), mul_zero, Function.comp_apply]
        exact (hf _ hz').symm
      · simp only [slide, dif_neg hz', Function.comp_apply]
  let f₁ : C(K, V) := ⟨fun k => slide (1, k), hslide.comp (by fun_prop)⟩
  let low : Set K := {k | w k ≤ a}
  have h₁ : f.HomotopicRel f₁ low := by
    refine ⟨⟨⟨⟨slide, hslide⟩, fun k => ?_, fun _ => rfl⟩, fun s k hk => ?_⟩⟩
    · by_cases hk : w k ≤ e
      · simp only [slide, dif_pos hk, zero_mul]
        exact (hf k hk).symm
      · simp only [slide, dif_neg hk]
    · have hk' : w k ≤ e := by simp only [low, mem_ofPred_eq] at hk; linarith
      change slide (s, k) = f k
      simp only [slide, dif_pos hk', hβ0 _ (Or.inl hk), mul_zero]
      exact (hf k hk').symm
  have hband : ∀ k, b ≤ w k → w k ≤ m → f₁ k = c := fun k hk hk' => by
    change slide (1, k) = c
    simp only [slide, dif_pos (hk'.trans hme.le), one_mul, hβm _ hk', hψ1 _ hk, hc]
  -- contract what lies beyond the collar
  let g : C(K, V) := ⟨fun k => if w k ≤ b then c else f₁ k,
    continuous_const.if_le f₁.continuous w.continuous continuous_const
      fun k hk => (hband k hk.ge (hk.le.trans hbm.le)).symm⟩
  have hg : ∀ k ∈ {k | w k ≤ m}, g k = c := fun k hk => by
    change (if w k ≤ b then c else f₁ k) = c
    split_ifs with h'
    · rfl
    · exact hband k (le_of_not_ge h') hk
  obtain ⟨L, p, hL0, hL1, hp, hLA⟩ :=
    hV.exists_homotopy g (isClosed_le w.continuous continuous_const) hg
  let beyond : I × K → V := fun z => if w z.2 ≤ m then p (z.1 * γ (w z.2)) else L z
  have hbeyond : Continuous beyond := (p.continuous.comp (continuous_fst.mul
    (hγ.comp hw))).if_le L.continuous hw continuous_const fun z hz => by
      simp only [Pi.mul_apply, Function.comp_apply, hγm _ hz.ge, mul_one]
      exact (hLA z.1 z.2 hz.le).symm
  have hbeyond0 : ∀ k, b ≤ w k → beyond (0, k) = f₁ k := fun k hk => by
    simp only [beyond, zero_mul]
    split_ifs with h'
    · rw [hp, hband k hk h']
    · rw [hL0]
      change (if w k ≤ b then c else f₁ k) = _
      rw [if_neg (by linarith)]
  have hseam : ∀ (s : I) (k : K), w k = b → f₁ k = beyond (s, k) := fun s k hk => by
    simp only [beyond, hk, hbm.le, if_true, hγb, mul_zero, hp]
    exact hband k hk.ge (hk.le.trans hbm.le)
  let f₂ : C(K, V) := ⟨fun k => if w k ≤ b then f₁ k else p (γ (w k)),
    f₁.continuous.if_le (p.continuous.comp (hγ.comp w.continuous)) w.continuous continuous_const
      fun k hk => by
        simp only [hk, hγb, hp]
        exact hband k hk.ge (hk.le.trans hbm.le)⟩
  have h₂ : f₁.HomotopicRel f₂ low := by
    refine ⟨⟨⟨⟨fun z => if w z.2 ≤ b then f₁ z.2 else beyond z,
      (f₁.continuous.comp continuous_snd).if_le hbeyond hw continuous_const
        fun z hz => hseam z.1 z.2 hz⟩, fun k => ?_, fun k => ?_⟩, fun s k hk => ?_⟩⟩
    · change (if w k ≤ b then f₁ k else beyond (0, k)) = f₁ k
      split_ifs with h'
      · rfl
      · exact hbeyond0 k (le_of_not_ge h')
    · change (if w k ≤ b then f₁ k else beyond (1, k)) = if w k ≤ b then f₁ k else p (γ (w k))
      split_ifs with h'
      · rfl
      · simp only [beyond, one_mul]
        split_ifs with h''
        · rfl
        · rw [hγm _ (le_of_not_ge h''), hL1]
    · change (if w k ≤ b then f₁ k else beyond (s, k)) = f₁ k
      exact if_pos (le_trans hk hab.le)
  let f₃ : C(K, V) := ⟨fun k => if w k ≤ b then f₁ k else c,
    f₁.continuous.if_le continuous_const w.continuous continuous_const
      fun k hk => hband k hk.ge (hk.le.trans hbm.le)⟩
  have h₃ : f₂.HomotopicRel f₃ low := by
    refine ⟨⟨⟨⟨fun z => if w z.2 ≤ b then f₁ z.2 else p (σ z.1 * γ (w z.2)),
      (f₁.continuous.comp continuous_snd).if_le (p.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).mul (hγ.comp hw))) hw continuous_const
        fun z hz => ?_⟩, fun k => ?_, fun k => ?_⟩, fun s k hk => ?_⟩⟩
    · simp only [Function.comp_apply, hz, hγb, mul_zero, hp]
      exact hband z.2 hz.ge (hz.le.trans hbm.le)
    · change (if w k ≤ b then f₁ k else p (σ 0 * γ (w k))) = if w k ≤ b then f₁ k else p (γ (w k))
      simp
    · change (if w k ≤ b then f₁ k else p (σ 1 * γ (w k))) = if w k ≤ b then f₁ k else c
      simp [hp]
    · change (if w k ≤ b then f₁ k else p (σ s * γ (w k))) =
        if w k ≤ b then f₁ k else p (γ (w k))
      rw [if_pos (le_trans hk hab.le), if_pos (le_trans hk hab.le)]
  obtain ⟨H⟩ := (h₁.trans h₂).trans h₃
  refine ⟨⟨H, H.continuous⟩, fun k => H.apply_zero k, fun s k hk => H.eq_fst s hk,
    fun k hk => ?_, fun k hk => ?_⟩
  · refine (H.apply_one k).trans ?_
    change (if w k ≤ b then f₁ k else c) = _
    split_ifs with h'
    · change slide (1, k) = _
      simp only [slide, dif_pos hk, one_mul, hβm _ (h'.trans hbm.le)]
    · rw [hψ1 _ (le_of_not_ge h'), hc]
  · refine (H.apply_one k).trans ?_
    change (if w k ≤ b then f₁ k else c) = c
    split_ifs with h'
    · exact hband k hk (h'.trans hbm.le)
    · rfl

end IsCompactlyNull
