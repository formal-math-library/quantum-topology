/-
The components of a tangle, arcs and closed curves, as one family of curves, with the basic
facts about them in this form, and the tangle obtained by displacing the components.
-/
import Canon.Lemmas.Tangle.ProductWords
import Canon.Tangle.Diagram

/-!
# The components of a tangle

* `TangleB.comp T`: the arcs of `T`, then its closed curves, as one family of curves indexed by
  `Fin a ⊕ Fin c`; only the parameters in `[0, 1]` are needed to describe the tangle.
* `TangleB.comp_injective`: a point of a component at a parameter of the open interval `(0, 1)`
  determines the component and the parameter among the parameters of `[0, 1]`.
* `TangleB.mem_carrier_iff_comp`, `TangleB.mem_jets_iff_comp`: the points of a tangle, and its
  points with velocities, in terms of the components.
* `TangleB.eventually_mem_carrier_imp_comp`: the points of a tangle near an interior point of a
  component lie on that component, at nearby parameters.
* `TangleB.exists_modify`: displacing the components of a tangle on closed sets of parameters
  inside `(0, 1)` gives a tangle, if the displaced curves are regular, stay in the open box and
  acquire no double points.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ}

/-- The components of a tangle: the arcs, then the closed curves. -/
def comp (T : TangleB a c) : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ := Sum.elim T.arc T.circle

/-- The components of a tangle are smooth curves. -/
theorem comp_contDiff (T : TangleB a c) (κ : Fin a ⊕ Fin c) : ContDiff ℝ ∞ (T.comp κ) := by
  rcases κ with i | j
  · exact T.arc_contDiff i
  · exact T.circle_contDiff j

/-- The velocity of a component of a tangle does not vanish on the parameter interval. -/
theorem comp_deriv_ne_zero (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (T.comp κ) t ≠ 0 := by
  rcases κ with i | j
  · exact T.arc_deriv_ne_zero i t ht
  · exact T.circle_deriv_ne_zero j t

/-- A closed curve of a tangle takes at `t` the value that it takes at the fractional part of
`t`. -/
theorem circle_fract (T : TangleB a c) (j : Fin c) (t : ℝ) :
    T.circle j (Int.fract t) = T.circle j t := by
  have h := (T.circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at h
  exact h

/-- The velocity of a closed curve of a tangle at `t` is its velocity at the fractional part of
`t`. -/
theorem deriv_circle_fract (T : TangleB a c) (j : Fin c) (t : ℝ) :
    deriv (T.circle j) (Int.fract t) = deriv (T.circle j) t := by
  have h := deriv_add_intCast_of_periodic (T.circle_periodic j) (Int.fract t) ⌊t⌋
  rw [Int.fract_add_floor] at h
  exact h.symm

/-- The points of a tangle are the points of its components at the parameters of `[0, 1]`. -/
theorem mem_carrier_iff_comp (T : TangleB a c) {p : ℝ × ℝ × ℝ} :
    p ∈ T.carrier ↔ ∃ κ, ∃ t ∈ Icc (0 : ℝ) 1, T.comp κ t = p := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
      exact ⟨Sum.inl i, t, ht, e⟩
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
      exact ⟨Sum.inr j, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        (T.circle_fract j t).trans e⟩
  · rintro ⟨i | j, t, ht, e⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, e⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, t, e⟩)

/-- The points of the components at the parameters of `[0, 1]`, and of the closed components at
all parameters, are points of the tangle. -/
theorem comp_mem_carrier (T : TangleB a c) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : ∀ i, κ = Sum.inl i → t ∈ Icc (0 : ℝ) 1) : T.comp κ t ∈ T.carrier := by
  rcases κ with i | j
  · exact Or.inl (mem_iUnion.2 ⟨i, t, ht i rfl, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- A parameter in the open interval is determined by its point (for a closed curve the
parameters `0` and `1` give the same point, which is why one parameter is taken inside). -/
theorem comp_injective (T : TangleB a c) {κ κ' : Fin a ⊕ Fin c} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : T.comp κ t = T.comp κ' t') : κ = κ' ∧ t = t' := by
  rcases κ with i | j <;> rcases κ' with i' | j'
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t (Ioo_subset_Icc_self ht) t' ht' h
    exact ⟨rfl, rfl⟩
  · exact absurd h (T.arc_ne_circle i j' t (Ioo_subset_Icc_self ht) t')
  · exact absurd h.symm (T.arc_ne_circle i' j t' ht' t)
  · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp h
    have h1 : (-1 : ℝ) < n := by rw [← hn]; linarith [ht.1, ht'.2]
    have h2 : (n : ℝ) < 1 := by rw [← hn]; linarith [ht.2, ht'.1]
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    have h5 : n = 0 := by omega
    rw [h5, Int.cast_zero] at hn
    exact ⟨rfl, by linarith⟩

/-- The points of the components at the parameters of the open interval lie in the open box. -/
theorem comp_mem_openBox (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    T.comp κ t ∈ openBox T.width T.height := by
  rcases κ with i | j
  · exact T.arc_mem_openBox i t ht
  · exact T.circle_mem_openBox j t

/-- The points of a tangle with their velocities are those of its components at the parameters
of `[0, 1]`. -/
theorem mem_jets_iff_comp (T : TangleB a c) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T.jets ↔ ∃ κ, ∃ t ∈ Icc (0 : ℝ) 1, j = (T.comp κ t, deriv (T.comp κ) t) := by
  constructor
  · rintro (⟨i, t, ht, e⟩ | ⟨k, t, e⟩)
    · exact ⟨Sum.inl i, t, ht, e⟩
    · refine ⟨Sum.inr k, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      rw [e]
      show (T.circle k t, deriv (T.circle k) t) =
        (T.circle k (Int.fract t), deriv (T.circle k) (Int.fract t))
      rw [T.circle_fract, T.deriv_circle_fract]
  · rintro ⟨i | k, t, ht, e⟩
    · exact Or.inl ⟨i, t, ht, e⟩
    · exact Or.inr ⟨k, t, e⟩

/-! ### Points near a component, and displaced tangles -/

/-- The points of a tangle near an interior point of a component are points of that component at
nearby parameters. -/
theorem eventually_mem_carrier_imp_comp (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {U : Set ℝ} (hU : U ∈ 𝓝 t₀) :
    ∀ᶠ q in 𝓝 (T.comp κ t₀), q ∈ T.carrier → ∃ t ∈ U ∩ Ioo (0 : ℝ) 1, T.comp κ t = q := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Set ℝ, V = interior (U ∩ Ioo (0 : ℝ) 1) := ⟨_, rfl⟩
  have hVt : t₀ ∈ V := by
    rw [hV]
    exact mem_interior_iff_mem_nhds.2 (inter_mem hU (Ioo_mem_nhds ht₀.1 ht₀.2))
  have hVo : IsOpen V := by
    rw [hV]
    exact isOpen_interior
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ × ℝ), K =
      ⋃ κ', T.comp κ' '' (Icc (0 : ℝ) 1 \ (if κ' = κ then V else ∅)) := ⟨_, rfl⟩
  have hcomp : IsCompact K := by
    rw [hK]
    refine isCompact_iUnion fun κ' =>
      (isCompact_Icc.diff ?_).image (T.comp_contDiff κ').continuous
    split_ifs
    · exact hVo
    · exact isOpen_empty
  have hp : T.comp κ t₀ ∉ K := by
    rw [hK]
    intro h
    obtain ⟨κ', t, ⟨ht, hnot⟩, e⟩ := mem_iUnion.1 h
    obtain ⟨rfl, rfl⟩ := T.comp_injective ht₀ ht e.symm
    rw [if_pos rfl] at hnot
    exact hnot hVt
  filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hp] with q hq hqc
  obtain ⟨κ', t, ht, e⟩ := T.mem_carrier_iff_comp.1 hqc
  by_cases hκ : κ' = κ
  · subst hκ
    by_cases htV : t ∈ V
    · rw [hV] at htV
      exact ⟨t, interior_subset htV, e⟩
    · refine absurd ?_ hq
      rw [hK]
      exact mem_iUnion.2 ⟨κ', t, ⟨ht, by rwa [if_pos rfl]⟩, e⟩
  · refine absurd ?_ hq
    rw [hK]
    exact mem_iUnion.2 ⟨κ', t, ⟨ht, by rw [if_neg hκ]; exact notMem_empty t⟩, e⟩

/-- A map of the line that vanishes off a closed subset of the open interval `(0, 1)` agrees,
near every point of `[0, 1]`, with its composition with the fractional part. -/
theorem eventuallyEq_comp_fract {E : Type*} [Zero E] {D : ℝ → E} {W : Set ℝ} (hW : IsClosed W)
    (hW01 : W ⊆ Ioo (0 : ℝ) 1) (hD0 : ∀ t, t ∉ W → D t = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (fun s => D (Int.fract s)) =ᶠ[𝓝 t] D := by
  have h0 : (0 : ℝ) ∉ W := fun h => lt_irrefl _ (hW01 h).1
  have h1 : (1 : ℝ) ∉ W := fun h => lt_irrefl _ (hW01 h).2
  rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | hI
  · have hA : Wᶜ ∈ 𝓝 (0 : ℝ) := hW.isOpen_compl.mem_nhds h0
    have hB : (fun s : ℝ => s + 1) ⁻¹' Wᶜ ∈ 𝓝 (0 : ℝ) := by
      have hc : ContinuousAt (fun s : ℝ => s + 1) 0 := by fun_prop
      refine hc.preimage_mem_nhds ?_
      show Wᶜ ∈ 𝓝 ((0 : ℝ) + 1)
      rw [zero_add]
      exact hW.isOpen_compl.mem_nhds h1
    filter_upwards [hA, hB, Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos]
      with s hsA hsB hs
    rw [hD0 s hsA]
    by_cases hs0 : 0 ≤ s
    · rw [Int.fract_eq_self.2 ⟨hs0, hs.2⟩, hD0 s hsA]
    · have e : Int.fract s = s + 1 := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith [hs.1], by linarith, ⟨-1, by simp⟩⟩
      rw [e]
      exact hD0 _ hsB
  · have hA : Wᶜ ∈ 𝓝 (1 : ℝ) := hW.isOpen_compl.mem_nhds h1
    have hB : (fun s : ℝ => s - 1) ⁻¹' Wᶜ ∈ 𝓝 (1 : ℝ) := by
      have hc : ContinuousAt (fun s : ℝ => s - 1) 1 := by fun_prop
      refine hc.preimage_mem_nhds ?_
      show Wᶜ ∈ 𝓝 ((1 : ℝ) - 1)
      rw [sub_self]
      exact hW.isOpen_compl.mem_nhds h0
    filter_upwards [hA, hB, Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 2 by norm_num)] with s hsA hsB hs
    rw [hD0 s hsA]
    by_cases hs1 : s < 1
    · rw [Int.fract_eq_self.2 ⟨hs.1.le, hs1⟩, hD0 s hsA]
    · have e : Int.fract s = s - 1 := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith [hs.2], ⟨1, by simp⟩⟩
      rw [e]
      exact hD0 _ hsB
  · filter_upwards [Ioo_mem_nhds hI.1 hI.2] with s hs
    rw [Int.fract_eq_self.2 ⟨hs.1.le, hs.2⟩]

/-- **Displacing the components of a tangle.**  Let `Δ κ` be smooth and vanish off a closed set
`W κ` of parameters inside the open interval `(0, 1)`. If the displaced curves have nonzero
velocity on the sets `W`, stay in the open box there, and a displaced point at a parameter of `W`
is no other displaced point, then the displaced curves are the components of a tangle in the
same box. -/
theorem exists_modify (T : TangleB a c) (Δ : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ)
    (W : Fin a ⊕ Fin c → Set ℝ) (hW : ∀ κ, IsClosed (W κ)) (hW01 : ∀ κ, W κ ⊆ Ioo (0 : ℝ) 1)
    (hΔ : ∀ κ, ContDiff ℝ ∞ (Δ κ)) (hΔ0 : ∀ κ t, t ∉ W κ → Δ κ t = 0)
    (hd : ∀ κ, ∀ t ∈ W κ, deriv (T.comp κ) t + deriv (Δ κ) t ≠ 0)
    (hbox : ∀ κ, ∀ t ∈ W κ, T.comp κ t + Δ κ t ∈ openBox T.width T.height)
    (hinj : ∀ κ, ∀ t ∈ W κ, ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1,
      T.comp κ t + Δ κ t = T.comp κ' t' + Δ κ' t' → κ = κ' ∧ t = t') :
    ∃ T' : TangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, T'.comp κ t = T.comp κ t + Δ κ t := by
  have h0W : ∀ κ, (0 : ℝ) ∉ W κ := fun κ h => lt_irrefl _ (hW01 κ h).1
  have h1W : ∀ κ, (1 : ℝ) ∉ W κ := fun κ h => lt_irrefl _ (hW01 κ h).2
  have hfr : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hΔd : ∀ κ t, t ∉ W κ → deriv (Δ κ) t = 0 := by
    intro κ t ht
    have h : Δ κ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(hW κ).isOpen_compl.mem_nhds ht] with s hs using hΔ0 κ s hs
    rw [h.deriv_eq]
    exact deriv_const t 0
  obtain ⟨P, hP⟩ : ∃ P : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ, P = fun κ t => T.comp κ t + Δ κ t :=
    ⟨_, rfl⟩
  have hPapp : ∀ κ t, P κ t = T.comp κ t + Δ κ t := fun κ t => by rw [hP]
  have hPs : ∀ κ, ContDiff ℝ ∞ (P κ) := fun κ => by
    rw [hP]
    exact (T.comp_contDiff κ).add (hΔ κ)
  have hPne : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, deriv (P κ) t ≠ 0 := by
    intro κ t ht
    have e : deriv (P κ) t = deriv (T.comp κ) t + deriv (Δ κ) t := by
      rw [hP]
      exact deriv_add ((T.comp_contDiff κ).differentiable (by simp) t)
        ((hΔ κ).differentiable (by simp) t)
    rw [e]
    by_cases htW : t ∈ W κ
    · exact hd κ t htW
    · rw [hΔd κ t htW, add_zero]
      exact T.comp_deriv_ne_zero κ ht
  have hPoff : ∀ κ t, t ∉ W κ → P κ t = T.comp κ t := by
    intro κ t ht
    rw [hP]
    show T.comp κ t + Δ κ t = T.comp κ t
    rw [hΔ0 κ t ht, add_zero]
  have hPeq : ∀ κ κ', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, P κ t = P κ' t' →
      (κ = κ' ∧ t = t') ∨ T.comp κ t = T.comp κ' t' := by
    intro κ κ' t ht t' ht' h
    by_cases htW : t ∈ W κ
    · rw [hP] at h
      exact Or.inl (hinj κ t htW κ' t' ht' h)
    · by_cases htW' : t' ∈ W κ'
      · rw [hP] at h
        obtain ⟨e1, e2⟩ := hinj κ' t' htW' κ t ht h.symm
        exact Or.inl ⟨e1.symm, e2.symm⟩
      · rw [hPoff κ t htW, hPoff κ' t' htW'] at h
        exact Or.inr h
  have hPbox : ∀ κ, ∀ t ∈ Ioo (0 : ℝ) 1, P κ t ∈ openBox T.width T.height := by
    intro κ t ht
    by_cases htW : t ∈ W κ
    · rw [hP]
      exact hbox κ t htW
    · rw [hPoff κ t htW]
      exact T.comp_mem_openBox κ ht
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin c → ℝ → ℝ × ℝ × ℝ,
      Q = fun j t => T.circle j t + Δ (Sum.inr j) (Int.fract t) := ⟨_, rfl⟩
  have hQev : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q j =ᶠ[𝓝 t] P (Sum.inr j) := by
    intro j t ht
    filter_upwards [eventuallyEq_comp_fract (hW _) (hW01 _) (hΔ0 (Sum.inr j)) ht] with s hs
    rw [hQ, hP]
    show T.circle j s + Δ (Sum.inr j) (Int.fract s) = T.circle j s + Δ (Sum.inr j) s
    rw [hs]
  have hQper : ∀ j, Function.Periodic (Q j) 1 := by
    intro j t
    rw [hQ]
    show T.circle j (t + 1) + Δ (Sum.inr j) (Int.fract (t + 1)) =
      T.circle j t + Δ (Sum.inr j) (Int.fract t)
    rw [T.circle_periodic j t, Int.fract_add_one]
  have hQfract : ∀ j t, Q j t = P (Sum.inr j) (Int.fract t) := by
    intro j t
    rw [hQ, hP]
    show T.circle j t + Δ (Sum.inr j) (Int.fract t) =
      T.circle j (Int.fract t) + Δ (Sum.inr j) (Int.fract t)
    rw [T.circle_fract]
  have hQshift : ∀ j (n : ℤ), (fun s => Q j (s - n)) = Q j := by
    intro j n
    funext s
    have h := (hQper j).sub_int_mul_eq (x := s) n
    rw [mul_one] at h
    exact h
  have hQs : ∀ j, ContDiff ℝ ∞ (Q j) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro t
    have h1 : ContDiffAt ℝ ∞ (Q j) (t - ⌊t⌋) :=
      (hPs (Sum.inr j)).contDiffAt.congr_of_eventuallyEq (hQev j _ (hfr t))
    have h2 : ContDiffAt ℝ ∞ (fun s => Q j (s - ⌊t⌋)) t :=
      ContDiffAt.comp t h1 (contDiffAt_id.sub contDiffAt_const)
    rw [hQshift j ⌊t⌋] at h2
    exact h2
  have hQne : ∀ j t, deriv (Q j) t ≠ 0 := by
    intro j t
    have h := deriv_add_intCast_of_periodic (hQper j) (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at h
    rw [h, (hQev j _ (hfr t)).deriv_eq]
    exact hPne _ _ (hfr t)
  refine ⟨{
    width := T.width
    height := T.height
    width_pos := T.width_pos
    height_pos := T.height_pos
    arc := fun i => P (Sum.inl i)
    circle := Q
    arc_contDiff := fun i => hPs (Sum.inl i)
    circle_contDiff := hQs
    circle_periodic := hQper
    arc_deriv_ne_zero := fun i t ht => hPne (Sum.inl i) t ht
    circle_deriv_ne_zero := hQne
    arc_injective := ?_
    circle_injective := ?_
    arc_ne_circle := ?_
    arc_mem_openBox := fun i t ht => hPbox (Sum.inl i) t ht
    circle_mem_openBox := ?_
    arc_zero_mem := ?_
    arc_one_mem := ?_ }, rfl, rfl, ?_⟩
  · intro i i' t ht t' ht' h
    rcases hPeq _ _ t ht t' ht' h with ⟨e1, e2⟩ | h'
    · exact ⟨Sum.inl.inj e1, e2⟩
    · exact T.arc_injective i i' t ht t' ht' h'
  · intro j j' t ht t' ht' h
    rw [hQfract, hQfract, Int.fract_eq_self.2 ⟨ht.1, ht.2⟩, Int.fract_eq_self.2 ⟨ht'.1, ht'.2⟩] at h
    rcases hPeq _ _ t ⟨ht.1, ht.2.le⟩ t' ⟨ht'.1, ht'.2.le⟩ h with ⟨e1, e2⟩ | h'
    · exact ⟨Sum.inr.inj e1, e2⟩
    · exact T.circle_injective j j' t ht t' ht' h'
  · intro i j t ht t' h
    rw [hQfract] at h
    rcases hPeq _ _ t ht _ (hfr t') h with ⟨e1, -⟩ | h'
    · exact Sum.inl_ne_inr e1
    · exact T.arc_ne_circle i j t ht _ h'
  · intro j t
    rw [hQfract]
    by_cases htW : Int.fract t ∈ W (Sum.inr j)
    · rw [hP]
      exact hbox _ _ htW
    · rw [hPoff _ _ htW]
      exact T.circle_mem_openBox j _
  · intro i
    rw [hPoff _ _ (h0W _)]
    exact T.arc_zero_mem i
  · intro i
    rw [hPoff _ _ (h1W _)]
    exact T.arc_one_mem i
  · intro κ t ht
    rcases κ with i | j
    · exact hPapp (Sum.inl i) t
    · exact (hQev j t ht).eq_of_nhds.trans (hPapp (Sum.inr j) t)

end TangleB
