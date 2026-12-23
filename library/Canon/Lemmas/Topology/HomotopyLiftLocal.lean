/-
Homotopies lift through a map that has local transports.
-/
import Canon.Lemmas.Topology.PathLiftLocal
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.ProjIcc

/-!
# Lifting homotopies through a map with local transports

A *transport* for a map `π : P → B` over an open set `U` of `B` is a map `T : P → B → P` such
that, for `q` over `U` and `b` in `U`, the point `T q b` lies over `b` and depends continuously
on `(q, b)`, and `T q (π q) = q`.  A locally trivial map has a transport over each trivialising
open set: keep the coordinate in the fibre.  If every point of `B` has a neighbourhood with a
transport, then maps of the square to `B` lift to `P`, with a prescribed lift along the bottom
side: the covering homotopy property for paths.

The proof lifts a path in a space of paths twice, with
`ContinuousMap.exists_lift_of_forall_local_rel`: first across horizontal strips that each lie
over one open set with a transport, where a lift is extended from a cross to the square by a
retraction, then across the square.

## Main statements

* `ContinuousMap.exists_lift_cross`: lifting over a square inside one open set with a transport,
  with prescribed values on a horizontal and a vertical line.
* `ContinuousMap.exists_lift_homotopy_of_forall_local`: the covering homotopy property.
-/

open Set unitInterval

namespace ContinuousMap

variable {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]

/-- The function `(u, w) ↦ max (u - |w|) 0 + min (u + |w|) 0`, which moves `u` towards zero by
`|w|`, without passing zero. -/
theorem continuous_max_sub_abs_add_min :
    Continuous fun z : ℝ × ℝ => max (z.1 - |z.2|) 0 + min (z.1 + |z.2|) 0 :=
  ((continuous_fst.sub continuous_snd.abs).max continuous_const).add
    ((continuous_fst.add continuous_snd.abs).min continuous_const)

/-- Moving `u` towards zero by `0` leaves it unchanged. -/
theorem max_sub_abs_add_min_zero (u : ℝ) :
    max (u - |(0 : ℝ)|) 0 + min (u + |(0 : ℝ)|) 0 = u := by
  rw [abs_zero, sub_zero, add_zero, max_add_min, add_zero]

/-- Moving `u` towards zero by its own size gives zero. -/
theorem max_sub_abs_add_min_of_abs_eq {u w : ℝ} (h : |w| = |u|) :
    max (u - |w|) 0 + min (u + |w|) 0 = 0 := by
  rw [h, max_eq_right (sub_nonpos.2 (le_abs_self u)),
    min_eq_right (by linarith [neg_abs_le u]), add_zero]

/-- **Lifting over a square with data on a cross.**  Let `T` be a transport for `π : P → B` over
the open set `U`: `T q b` lies over `b` and depends continuously on `(q, b)`, for `q` over `U` and
`b` in `U`, and `T q (π q) = q`.  Let `k` be a map of the square into `U`, let `a` be a lift of
`k` along the horizontal line at height `τ₁` and `c` a lift of `k` along the vertical line at
`s₀`, with the same value at the crossing point.  Then `k` has a lift that restricts to `a` and
to `c`: retract the square onto the cross formed by the two lines, and transport. -/
theorem exists_lift_cross {π : P → B} {U : Set B} {T : P → B → P}
    (hT : ContinuousOn (fun z : P × B => T z.1 z.2) {z | π z.1 ∈ U ∧ z.2 ∈ U})
    (hπT : ∀ q b, π q ∈ U → b ∈ U → π (T q b) = b) (hTπ : ∀ q, π q ∈ U → T q (π q) = q)
    (k : C(I × I, B)) (hk : ∀ z, k z ∈ U) (s₀ τ₁ : I) (a c : C(I, P))
    (ha : ∀ s, π (a s) = k (s, τ₁)) (hc : ∀ τ, π (c τ) = k (s₀, τ)) (hac : a s₀ = c τ₁) :
    ∃ K : C(I × I, P), (∀ z, π (K z) = k z) ∧ (∀ s, K (s, τ₁) = a s) ∧
      ∀ τ, K (s₀, τ) = c τ := by
  let ρ₁ : I × I → I := fun z => projIcc 0 1 zero_le_one ((s₀ : ℝ) +
    (max ((z.1 : ℝ) - s₀ - |(z.2 : ℝ) - τ₁|) 0 + min ((z.1 : ℝ) - s₀ + |(z.2 : ℝ) - τ₁|) 0))
  let ρ₂ : I × I → I := fun z => projIcc 0 1 zero_le_one ((τ₁ : ℝ) +
    (max ((z.2 : ℝ) - τ₁ - |(z.1 : ℝ) - s₀|) 0 + min ((z.2 : ℝ) - τ₁ + |(z.1 : ℝ) - s₀|) 0))
  have hu : Continuous fun z : I × I => (z.1 : ℝ) - s₀ :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const
  have hw : Continuous fun z : I × I => (z.2 : ℝ) - τ₁ :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_const
  have hρ₁ : Continuous ρ₁ := continuous_projIcc.comp (continuous_const.add
    (continuous_max_sub_abs_add_min.comp (hu.prodMk hw)))
  have hρ₂ : Continuous ρ₂ := continuous_projIcc.comp (continuous_const.add
    (continuous_max_sub_abs_add_min.comp (hw.prodMk hu)))
  let G : I × I → P := fun z =>
    if |(z.2 : ℝ) - τ₁| ≤ |(z.1 : ℝ) - s₀| then a (ρ₁ z) else c (ρ₂ z)
  have hproj : ∀ x : I, projIcc (0 : ℝ) 1 zero_le_one (x : ℝ) = x := fun x => projIcc_val _ x
  have hG : Continuous G := by
    refine Continuous.if_le (a.continuous.comp hρ₁) (c.continuous.comp hρ₂) hw.abs hu.abs ?_
    intro z hz
    have h1 : ρ₁ z = s₀ := by
      change projIcc 0 1 zero_le_one ((s₀ : ℝ) + _) = s₀
      rw [max_sub_abs_add_min_of_abs_eq hz, add_zero, hproj]
    have h2 : ρ₂ z = τ₁ := by
      change projIcc 0 1 zero_le_one ((τ₁ : ℝ) + _) = τ₁
      rw [max_sub_abs_add_min_of_abs_eq hz.symm, add_zero, hproj]
    change a (ρ₁ z) = c (ρ₂ z)
    rw [h1, h2, hac]
  have hGU : ∀ z, π (G z) ∈ U := by
    intro z
    change π (if _ then a (ρ₁ z) else c (ρ₂ z)) ∈ U
    split_ifs
    · rw [ha]
      exact hk _
    · rw [hc]
      exact hk _
  have hGa : ∀ s, G (s, τ₁) = a s := by
    intro s
    have h1 : ρ₁ (s, τ₁) = s := by
      change projIcc 0 1 zero_le_one ((s₀ : ℝ) + _) = s
      rw [sub_self, max_sub_abs_add_min_zero, add_sub_cancel, hproj]
    change (if |(τ₁ : ℝ) - τ₁| ≤ |(s : ℝ) - s₀| then a (ρ₁ (s, τ₁)) else c (ρ₂ (s, τ₁))) = a s
    rw [if_pos (by rw [sub_self, abs_zero]; exact abs_nonneg _), h1]
  have hGc : ∀ τ, G (s₀, τ) = c τ := by
    intro τ
    have h2 : ρ₂ (s₀, τ) = τ := by
      change projIcc 0 1 zero_le_one ((τ₁ : ℝ) + _) = τ
      rw [sub_self, max_sub_abs_add_min_zero, add_sub_cancel, hproj]
    change (if |(τ : ℝ) - τ₁| ≤ |(s₀ : ℝ) - s₀| then a (ρ₁ (s₀, τ)) else c (ρ₂ (s₀, τ))) = c τ
    split_ifs with h
    · have hτ : τ = τ₁ := by
        rw [sub_self, abs_zero] at h
        exact Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _))))
      have h1 : ρ₁ (s₀, τ) = s₀ := by
        change projIcc 0 1 zero_le_one ((s₀ : ℝ) + _) = s₀
        rw [hτ, sub_self, sub_self, max_sub_abs_add_min_zero, add_zero, hproj]
      rw [h1, hac, hτ]
    · rw [h2]
  refine ⟨⟨fun z => T (G z) (k z), hT.comp_continuous (hG.prodMk k.continuous)
    (fun z => ⟨hGU z, hk z⟩)⟩, fun z => hπT _ _ (hGU z) (hk z), fun s => ?_, fun τ => ?_⟩
  · change T (G (s, τ₁)) (k (s, τ₁)) = a s
    rw [hGa, ← ha]
    exact hTπ _ (by rw [ha]; exact hk _)
  · change T (G (s₀, τ)) (k (s₀, τ)) = c τ
    rw [hGc, ← hc]
    exact hTπ _ (by rw [hc]; exact hk _)

/-- **Lifting over a square whose horizontal slices are small.**  Let `k` be a map of the
square to `B` such that every horizontal slice `s ↦ k (s, τ)` lies in an open set over which
`π : P → B` has a transport.  Let `g` be a lift of `k` along the bottom side and `m₀` a lift of
`k` along the vertical line at `s₀`, with the same value at `(s₀, 0)`.  Then `k` has a lift
that restricts to `g` and to `m₀`. -/
theorem exists_lift_of_slices {π : P → B} (k : C(I × I, B))
    (hk : ∀ τ : I, ∃ U : Set B, IsOpen U ∧ (∀ s, k (s, τ) ∈ U) ∧ ∃ T : P → B → P,
      ContinuousOn (fun z : P × B => T z.1 z.2) {z | π z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b, π q ∈ U → b ∈ U → π (T q b) = b) ∧ ∀ q, π q ∈ U → T q (π q) = q)
    (s₀ : I) (g m₀ : C(I, P)) (hg : ∀ s, π (g s) = k (s, 0)) (hm₀ : ∀ τ, π (m₀ τ) = k (s₀, τ))
    (hgm : g s₀ = m₀ 0) :
    ∃ K : C(I × I, P), (∀ z, π (K z) = k z) ∧ (∀ s, K (s, 0) = g s) ∧
      ∀ τ, K (s₀, τ) = m₀ τ := by
  let B' := {x : C(I, B) × P // π x.2 = x.1 s₀}
  let R : C(I, P) → B' → Prop := fun m x => (∀ s, π (m s) = x.1.1 s) ∧ m s₀ = x.1.2
  let sw : C(I × I, I × I) := ⟨Prod.swap, continuous_swap⟩
  let γ : C(I, B') := ⟨fun τ => ⟨((k.comp sw).curry τ, m₀ τ), hm₀ τ⟩,
    Continuous.subtype_mk ((k.comp sw).curry.continuous.prodMk m₀.continuous) _⟩
  have hloc : ∀ t : I, ∃ V : Set B', IsOpen V ∧ γ t ∈ V ∧ ∀ δ : C(I, B'), (∀ s, δ s ∈ V) →
      ∀ (s₁ : I) (q : C(I, P)), R q (δ s₁) → ∃ m : C(I, C(I, P)), m s₁ = q ∧
        ∀ s, R (m s) (δ s) := by
    intro τ
    obtain ⟨U, hUo, hkU, T, hT, hπT, hTπ⟩ := hk τ
    refine ⟨{x : B' | ∀ s, x.1.1 s ∈ U}, ?_, hkU, ?_⟩
    · have h1 : IsOpen {f : C(I, B) | MapsTo f univ U} :=
        isOpen_setOfPred_mapsTo isCompact_univ hUo
      have h2 : Continuous fun x : B' => x.1.1 := continuous_fst.comp continuous_subtype_val
      have h3 : {x : B' | ∀ s, x.1.1 s ∈ U} =
          (fun x : B' => x.1.1) ⁻¹' {f : C(I, B) | MapsTo f univ U} := by
        ext x
        simp [MapsTo]
      rw [h3]
      exact h1.preimage h2
    · intro δ hδ τ₁ a ha
      let k' : C(I × I, B) := (ContinuousMap.uncurry ⟨fun τ => (δ τ).1.1,
        continuous_fst.comp (continuous_subtype_val.comp δ.continuous)⟩).comp sw
      let c : C(I, P) := ⟨fun τ => (δ τ).1.2,
        continuous_snd.comp (continuous_subtype_val.comp δ.continuous)⟩
      obtain ⟨K, hK, hKa, hKc⟩ := exists_lift_cross hT hπT hTπ k' (fun z => hδ z.2 z.1) s₀ τ₁
        a c ha.1 (fun τ => (δ τ).2) ha.2
      refine ⟨(K.comp sw).curry, ?_, fun τ => ⟨fun s => hK (s, τ), hKc τ⟩⟩
      ext s
      exact hKa s
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_lift_of_forall_local_rel R γ hloc g ⟨fun s => hg s, hgm⟩
  refine ⟨ℓ.uncurry.comp sw, fun z => (hℓ z.2).1 z.1, fun s => ?_, fun τ => (hℓ τ).2⟩
  change ℓ 0 s = g s
  rw [hℓ0]

/-- **Homotopy lifting.**  Let `π : P → B` be a map such that every point of `B` has an open
neighbourhood `U` with a transport: a map `T` with `T q b` over `b`, continuous in `(q, b)` for
`q` over `U` and `b` in `U`, and with `T q (π q) = q`.  (A locally trivial map has transports:
keep the coordinate in the fibre.)  Then a map `h` of the square to `B` lifts to `P` with a
prescribed lift `f₀` along the bottom side. -/
theorem exists_lift_homotopy_of_forall_local {π : P → B}
    (hπ : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ T : P → B → P,
      ContinuousOn (fun z : P × B => T z.1 z.2) {z | π z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', π q ∈ U → b' ∈ U → π (T q b') = b') ∧ ∀ q, π q ∈ U → T q (π q) = q)
    (h : C(I × I, B)) (f₀ : C(I, P)) (hf₀ : ∀ s, π (f₀ s) = h (s, 0)) :
    ∃ H : C(I × I, P), (∀ s, H (s, 0) = f₀ s) ∧ ∀ z, π (H z) = h z := by
  choose U hUo hbU T hT hπT hTπ using hπ
  have hpath : ∀ (γ : C(I, B)) (p : P), π p = γ 0 →
      ∃ ℓ : C(I, P), ℓ 0 = p ∧ ∀ s, π (ℓ s) = γ s := by
    intro γ p hp
    refine exists_lift_of_forall_local_rel (fun q b => π q = b) γ
      (fun t => ⟨U (γ t), hUo _, hbU _, ?_⟩) p hp
    intro δ hδ s₀ q hq
    have hqU : π q ∈ U (γ t) := hq ▸ hδ s₀
    refine ⟨⟨fun s => T (γ t) q (δ s), (hT (γ t)).comp_continuous
      (continuous_const.prodMk δ.continuous) (fun s => ⟨hqU, hδ s⟩)⟩, ?_,
      fun s => hπT _ _ _ hqU (hδ s)⟩
    change T (γ t) q (δ s₀) = q
    rw [← hq]
    exact hTπ _ _ hqU
  let B' := {x : C(I, B) × P // π x.2 = x.1 0}
  let R : C(I, P) → B' → Prop := fun m x => (∀ τ, π (m τ) = x.1.1 τ) ∧ m 0 = x.1.2
  let γ : C(I, B') := ⟨fun s => ⟨(h.curry s, f₀ s), hf₀ s⟩,
    Continuous.subtype_mk (h.curry.continuous.prodMk f₀.continuous) _⟩
  obtain ⟨p, hp0, hp⟩ := hpath (h.curry 0) (f₀ 0) (hf₀ 0)
  have hloc : ∀ t : I, ∃ V : Set B', IsOpen V ∧ γ t ∈ V ∧ ∀ δ : C(I, B'), (∀ s, δ s ∈ V) →
      ∀ (s₁ : I) (q : C(I, P)), R q (δ s₁) → ∃ m : C(I, C(I, P)), m s₁ = q ∧
        ∀ s, R (m s) (δ s) := by
    intro s
    obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval
        (c := fun b : B => (h.curry s) ⁻¹' U b)
        (fun b => (hUo b).preimage (h.curry s).continuous)
        (fun τ _ => mem_iUnion.2 ⟨h (s, τ), hbU _⟩)
    choose bb hbb using ht
    have hcover : ∀ τ : I, ∀ n, τ ≤ t (n + 1) → ∃ j < n + 1, τ ∈ Icc (t j) (t (j + 1)) := by
      intro τ n
      induction n with
      | zero =>
        intro hτ
        exact ⟨0, Nat.zero_lt_one, by rw [ht0]; exact unitInterval.nonneg', hτ⟩
      | succ n ih =>
        intro hτ
        by_cases h1 : τ ≤ t (n + 1)
        · obtain ⟨j, hj, hjτ⟩ := ih h1
          exact ⟨j, hj.trans (Nat.lt_succ_self _), hjτ⟩
        · exact ⟨n + 1, Nat.lt_succ_self _, le_of_not_ge h1, hτ⟩
    refine ⟨{x : B' | ∀ n < N + 1, MapsTo x.1.1 (Icc (t n) (t (n + 1))) (U (bb n))}, ?_,
      fun n _ τ hτ => hbb n hτ, ?_⟩
    · have h3 : {x : B' | ∀ n < N + 1, MapsTo x.1.1 (Icc (t n) (t (n + 1))) (U (bb n))} =
          ⋂ n ∈ Finset.range (N + 1), (fun x : B' => x.1.1) ⁻¹'
            {f : C(I, B) | MapsTo f (Icc (t n) (t (n + 1))) (U (bb n))} := by
        ext x
        simp
      rw [h3]
      refine isOpen_biInter_finset fun n _ => ?_
      exact (isOpen_setOfPred_mapsTo isCompact_Icc (hUo _)).preimage
        (continuous_fst.comp continuous_subtype_val)
    · intro δ hδ s₁ m₁ hm₁
      let k : C(I × I, B) := ContinuousMap.uncurry ⟨fun s => (δ s).1.1,
        continuous_fst.comp (continuous_subtype_val.comp δ.continuous)⟩
      let g : C(I, P) := ⟨fun s => (δ s).1.2,
        continuous_snd.comp (continuous_subtype_val.comp δ.continuous)⟩
      have hk : ∀ τ : I, ∃ V : Set B, IsOpen V ∧ (∀ s', k (s', τ) ∈ V) ∧ ∃ T' : P → B → P,
          ContinuousOn (fun z : P × B => T' z.1 z.2) {z | π z.1 ∈ V ∧ z.2 ∈ V} ∧
          (∀ q b, π q ∈ V → b ∈ V → π (T' q b) = b) ∧ ∀ q, π q ∈ V → T' q (π q) = q := by
        intro τ
        obtain ⟨n, hnN, hn⟩ := hcover τ N (by
          rw [hN (N + 1) (Nat.le_succ N)]
          exact unitInterval.le_one')
        exact ⟨U (bb n), hUo _, fun s' => hδ s' n hnN hn, T (bb n), hT _, hπT _, hTπ _⟩
      obtain ⟨K, hK, hKg, hKm⟩ := exists_lift_of_slices (π := π) k hk s₁ g m₁
        (fun s => (δ s).2) hm₁.1 hm₁.2.symm
      refine ⟨K.curry, ?_, fun s => ⟨fun τ => hK (s, τ), hKg s⟩⟩
      ext τ
      exact hKm τ
  obtain ⟨L, hL0, hL⟩ := exists_lift_of_forall_local_rel R γ hloc p ⟨hp, hp0⟩
  exact ⟨L.uncurry, fun s => (hL s).2, fun z => (hL z.1).1 z.2⟩

end ContinuousMap
