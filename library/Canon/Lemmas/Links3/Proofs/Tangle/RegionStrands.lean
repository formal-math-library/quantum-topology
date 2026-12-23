import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.CircleShift
import Canon.Lemmas.Tangle.LayeredIsotopy
import Canon.Lemmas.Tangle.StrandWindows
import Canon.Lemmas.Tangle.WindowGluing
import Canon.Lemmas.Tangle.WindowSurgery

/-!
# Replacing the strands of a tangle over a region of the plane

The official Reidemeister moves change the diagram of a tangle over a rectangle, the moves of some
proofs over a round disc. Both are cases of one construction: two tangles agree outside a region of
the plane, over which each of them consists of finitely many strands, and strands with the same
number have the same ends.

## Main definition

* `Published3.Links.Region.Replaces V U S S' α α'`: the tangles `S` and `S'` agree outside `U`, and
  their parts over the region `V` are the strands `α` and `α'`.

## Main results

* `Published3.Links.Region.Replaces.exists_windows`: the strands are windows of parameters.
* `Published3.Links.Region.Replaces.exists_fixedEndIsotopic`: strands in the same layers are
  replaced by an isotopy.
-/

open Set Filter TangleB
open scoped ContDiff Topology

namespace Published3.Links.Region

variable {a c a' c' k : ℕ} {V U : Set (ℝ × ℝ)}

/-- The path `α` on `[0, 1]` runs once through the piece of the curve `γ` between the parameters
`lo` and `hi`, forwards or backwards, and `f` is the change of parameter. -/
structure Follows (γ : ℝ → ℝ × ℝ × ℝ) (lo hi : ℝ) (f : ℝ → ℝ) (α : ℝ → ℝ × ℝ × ℝ) : Prop where
  mono : StrictMonoOn f (Icc 0 1) ∧ f 0 = lo ∧ f 1 = hi ∨
    StrictAntiOn f (Icc 0 1) ∧ f 0 = hi ∧ f 1 = lo
  image_eq : f '' Icc 0 1 = Icc lo hi
  apply_eq : ∀ s ∈ Icc (0 : ℝ) 1, γ (f s) = α s

/-- The points of the path are those of the piece. -/
theorem Follows.image {γ α : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} {f : ℝ → ℝ} (h : Follows γ lo hi f α) :
    γ '' Icc lo hi = α '' Icc 0 1 := by
  rw [← h.image_eq, image_image]
  exact image_congr h.apply_eq

/-- A piece of a curve with the path that runs through it forwards. -/
theorem exists_follows_comp (γ : ℝ → ℝ × ℝ × ℝ) {lo hi : ℝ} (hlt : lo < hi) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ Follows γ lo hi f (γ ∘ f) ∧ f 0 = lo ∧ f 1 = hi := by
  have hd := sub_pos.2 hlt
  have hc : Continuous fun t : ℝ => lo + t * (hi - lo) := by fun_prop
  refine ⟨fun t => lo + t * (hi - lo), hc.continuousOn, ⟨Or.inl ⟨fun s _ t _ hst => ?_, by simp,
    by simp⟩, Subset.antisymm (image_subset_iff.2 fun t ht => ?_) ?_, fun _ _ => rfl⟩, by simp,
    by simp⟩
  · show lo + s * (hi - lo) < lo + t * (hi - lo)
    gcongr
  · exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · have := intermediate_value_Icc zero_le_one hc.continuousOn
    simpa using this

/-- A path run through backwards. -/
theorem Follows.reverse {γ α : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} {f : ℝ → ℝ} (h : Follows γ lo hi f α) :
    Follows γ lo hi (fun t => f (1 - t)) fun t => α (1 - t) := by
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨?_, ?_, fun s hs => h.apply_eq _ (hm s hs)⟩
  · rw [sub_zero, sub_self]
    rcases h.mono with ⟨hf, h0, h1⟩ | ⟨hf, h0, h1⟩
    · exact Or.inr ⟨fun s hs t ht hst => hf (hm t ht) (hm s hs) (by linarith), h1, h0⟩
    · exact Or.inl ⟨fun s hs t ht hst => hf (hm t ht) (hm s hs) (by linarith), h1, h0⟩
  · rw [← h.image_eq]
    refine Subset.antisymm (image_subset_iff.2 fun t ht => ⟨_, hm t ht, rfl⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨1 - t, hm t ht, by simp⟩

/-- The change of parameter takes no value twice. -/
theorem Follows.injOn {γ α : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} {f : ℝ → ℝ} (h : Follows γ lo hi f α) :
    InjOn f (Icc 0 1) :=
  h.mono.elim (fun h => h.1.injOn) fun h => h.1.injOn

/-- The inner points of the path are inner points of the piece. -/
theorem Follows.mapsTo {γ α : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} {f : ℝ → ℝ} (h : Follows γ lo hi f α) :
    MapsTo f (Ioo 0 1) (Ioo lo hi) := fun t ht => by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ht' := Ioo_subset_Icc_self ht
  rcases h.mono with ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
  exacts [⟨hm h0 ht' ht.1, hm ht' h1 ht.2⟩, ⟨hm ht' h1 ht.2, hm h0 ht' ht.1⟩]

/-- The inner points of the piece are inner points of the path. -/
theorem Follows.surjOn {γ α : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} {f : ℝ → ℝ} (h : Follows γ lo hi f α) :
    SurjOn f (Ioo 0 1) (Ioo lo hi) := fun u hu => by
  obtain ⟨t, ht, rfl⟩ := h.image_eq.superset (Ioo_subset_Icc_self hu)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩ <;> rintro rfl <;>
    rcases h.mono with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩
  exacts [hu.1.ne' h0, hu.2.ne h0, hu.2.ne h1, hu.1.ne' h1]

/-- The ends of the piece are those of the path. -/
theorem Follows.ends {γ α : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} {f : ℝ → ℝ} (h : Follows γ lo hi f α) :
    γ lo = α 0 ∧ γ hi = α 1 ∨ γ lo = α 1 ∧ γ hi = α 0 := by
  rw [← h.apply_eq 0 (left_mem_Icc.2 zero_le_one), ← h.apply_eq 1 (right_mem_Icc.2 zero_le_one)]
  rcases h.mono with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩ <;> rw [h0, h1]
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

/-- A path that starts at the first end of the piece runs forwards. -/
theorem Follows.strictMonoOn {γ α : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} {f : ℝ → ℝ}
    (h : Follows γ lo hi f α) (h0 : f 0 = lo) (hlt : lo < hi) : StrictMonoOn f (Icc 0 1) :=
  h.mono.elim (fun h => h.1) fun h => absurd (h0.symm.trans h.2.1) hlt.ne

/-- A change of parameter carries a path through one piece to a path through another one. -/
theorem Follows.comp {γ γ' α : ℝ → ℝ × ℝ × ℝ}
    {lo hi lo' hi' : ℝ} {f φ : ℝ → ℝ} (h : Follows γ lo' hi' f α) (hφ : ContDiff ℝ ∞ φ)
    (hlt : lo < hi) (hφ' : ((∀ t, 0 < deriv φ t) ∧ φ lo = lo' ∧ φ hi = hi') ∨
      ((∀ t, deriv φ t < 0) ∧ φ lo = hi' ∧ φ hi = lo'))
    (hγ : ∀ t ∈ Icc lo hi, γ' t = γ (φ t)) : ∃ f', Follows γ' lo hi f' α := by
  obtain ⟨hinj, hmaps, hsurj⟩ := injective_and_surjOn_of_deriv hφ hlt.le hφ'
  have hex (s : ℝ) : ∃ t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc lo hi ∧ φ t = f s := by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨t, ht, e⟩ := hsurj (h.image_eq.subset ⟨s, hs, rfl⟩)
      exact ⟨t, fun _ => ⟨ht, e⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose f' hf' using hex
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : φ t = f s) : f' s = t :=
    hinj ((hf' s hs).2.trans ht.symm)
  refine ⟨f', ?_, ?_, fun s hs => ?_⟩
  · rcases hφ' with ⟨hd, e1, e2⟩ | ⟨hd, e1, e2⟩ <;> rcases h.mono with ⟨hm, e3, e4⟩ | ⟨hm, e3, e4⟩
    · refine Or.inl ⟨fun s hs t ht hst => ?_, e 0 h0 (by rw [e1, e3]), e 1 h1 (by rw [e2, e4])⟩
      rw [← (strictMono_of_deriv_pos hd).lt_iff_lt, (hf' s hs).2, (hf' t ht).2]
      exact hm hs ht hst
    · refine Or.inr ⟨fun s hs t ht hst => ?_, e 0 h0 (by rw [e2, e3]), e 1 h1 (by rw [e1, e4])⟩
      rw [← (strictMono_of_deriv_pos hd).lt_iff_lt, (hf' s hs).2, (hf' t ht).2]
      exact hm hs ht hst
    · refine Or.inr ⟨fun s hs t ht hst => ?_, e 0 h0 (by rw [e2, e3]), e 1 h1 (by rw [e1, e4])⟩
      rw [← (strictAnti_of_deriv_neg hd).lt_iff_gt, (hf' s hs).2, (hf' t ht).2]
      exact hm hs ht hst
    · refine Or.inl ⟨fun s hs t ht hst => ?_, e 0 h0 (by rw [e1, e3]), e 1 h1 (by rw [e2, e4])⟩
      rw [← (strictAnti_of_deriv_neg hd).lt_iff_gt, (hf' s hs).2, (hf' t ht).2]
      exact hm hs ht hst
  · refine Subset.antisymm (image_subset_iff.2 fun s hs => (hf' s hs).1) fun t ht => ?_
    obtain ⟨s, hs, e⟩ := h.image_eq.superset (hmaps ht)
    exact ⟨s, hs, hinj ((hf' s hs).2.trans e)⟩
  · rw [hγ _ (hf' s hs).1, (hf' s hs).2, h.apply_eq s hs]

/-- An arc on a tangle is a piece of one component. The pieces of closed components avoid the points
with the parameters `β i`. -/
theorem exists_follows {S : TangleB a c} {α : ℝ → ℝ × ℝ × ℝ} (hα : ContinuousOn α (Icc 0 1))
    (hinj : InjOn α (Icc 0 1)) (hS : α '' Icc 0 1 ⊆ S.carrier)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, (α t).2.2 ∈ Ioo 0 S.height) {β : Fin c → ℝ}
    (hβ : ∀ i, S.circle i (β i) ∉ α '' Icc 0 1) :
    ∃ (x : Fin a ⊕ Fin c) (f : ℝ → ℝ) (lo hi : ℝ), Sum.elim (fun _ => 0) β x < lo ∧ lo < hi ∧
      hi < Sum.elim (fun _ => 0) β x + 1 ∧ Follows (S.comp x) lo hi f α := by
  obtain ⟨x, hx⟩ := exists_subset_of_isPreconnected (isPreconnected_Icc.image _ hα)
    ⟨α 0, 0, left_mem_Icc.2 zero_le_one, rfl⟩ (C := fun x : Fin a ⊕ Fin c => S.comp x '' Icc 0 1)
    (fun x => S.isClosed_comp_image x) (fun x y h => S.disjoint_comp_image h) fun p hp => by
      obtain ⟨x, t, ht, e⟩ := S.mem_carrier_iff_comp.1 (hS hp)
      exact mem_iUnion.2 ⟨x, t, ht, e⟩
  refine ⟨x, ?_⟩
  have key {u : ℝ} (hu : S.comp x u ∉ α '' Icc 0 1) (hu' : S.comp x (u + 1) ∉ α '' Icc 0 1)
      (hi : InjOn (S.comp x) (Ioo u (u + 1))) (hs : α '' Icc 0 1 ⊆ S.comp x '' Ioo u (u + 1)) :
      ∃ (f : ℝ → ℝ) (lo hi : ℝ), u < lo ∧ lo < hi ∧ hi < u + 1 ∧ Follows (S.comp x) lo hi f α := by
    obtain ⟨f, lo, hi, h1, h2, h3, -, h4, h5, h6⟩ := exists_window
      (S.comp_contDiff x).continuous.continuousOn hi hα hinj hs hu hu'
    exact ⟨f, lo, hi, h1, h2, h3, h4, h5, h6⟩
  rcases x with i | i
  · have h0 : S.comp (Sum.inl i) 0 ∉ α '' Icc 0 1 := by
      rintro ⟨t, ht, e⟩
      have h1 := hh t ht
      rw [e] at h1
      rcases (S.arc_zero_mem i).2.2.2 with h | h
      exacts [h1.1.ne' h, h1.2.ne h]
    have h1 : S.comp (Sum.inl i) 1 ∉ α '' Icc 0 1 := by
      rintro ⟨t, ht, e⟩
      have h1 := hh t ht
      rw [e] at h1
      rcases (S.arc_one_mem i).2.2.2 with h | h
      exacts [h1.1.ne' h, h1.2.ne h]
    refine key (u := 0) h0 (by rwa [zero_add]) ?_ ?_ <;> rw [zero_add]
    · exact fun t ht t' ht' e => (S.comp_injective ht (Ioo_subset_Icc_self ht') e).2
    · intro p hp
      obtain ⟨t, ht, rfl⟩ := hx hp
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · rintro rfl
        exact h0 hp
      · rintro rfl
        exact h1 hp
  · have hp1 : S.comp (Sum.inr i) (β i + 1) = S.circle i (β i) := S.circle_periodic i _
    refine key (u := β i) (hβ i) (hp1 ▸ hβ i) (fun t ht t' ht' e => ?_) fun p hp => ?_
    · obtain ⟨-, n, hn⟩ := S.circle_eq_imp e
      have h1 : (-1 : ℝ) < n := by linarith [ht.1, ht'.2]
      have h2 : (n : ℝ) < 1 := by linarith [ht.2, ht'.1]
      have h3 : n = 0 := by
        have h1' : -1 < n := by exact_mod_cast h1
        have h2' : n < 1 := by exact_mod_cast h2
        omega
      rw [h3, Int.cast_zero] at hn
      linarith
    · obtain ⟨t, -, rfl⟩ := hx hp
      have e : S.circle i (t - ⌊t - β i⌋) = S.circle i t := by
        simpa using (S.circle_periodic i).sub_int_mul_eq (x := t) ⌊t - β i⌋
      refine ⟨t - ⌊t - β i⌋, ⟨lt_of_le_of_ne ?_ fun h => ?_, ?_⟩, e⟩
      · linarith [Int.floor_le (t - β i)]
      · exact hβ i (h ▸ e.symm ▸ hp)
      · linarith [Int.lt_floor_add_one (t - β i)]

/-- The part of the tangle `S` over the region `V` of the open strip consists of the disjoint
strands `α j`: arcs that run over the open set `U` from a point of `V` outside `U` to another
one. -/
structure IsStrands (V U : Set (ℝ × ℝ)) (S : TangleB a c) (α : Fin k → ℝ → ℝ × ℝ × ℝ) : Prop where
  isOpen : IsOpen U
  inner_subset : U ⊆ V
  subset : V ⊆ Ioo 0 S.width ×ˢ Ioo 0 S.height
  continuousOn : ∀ j, ContinuousOn (α j) (Icc 0 1)
  injOn : ∀ j, InjOn (α j) (Icc 0 1)
  inner : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, proj (α j t) ∈ U
  start_mem : ∀ j, proj (α j 0) ∈ V \ U
  end_mem : ∀ j, proj (α j 1) ∈ V \ U
  disjoint : ∀ i j, i ≠ j → Disjoint (α i '' Icc 0 1) (α j '' Icc 0 1)
  carrier_inter : S.carrier ∩ proj ⁻¹' V = ⋃ j, α j '' Icc 0 1

namespace IsStrands

variable {S : TangleB a c} {α : Fin k → ℝ → ℝ × ℝ × ℝ}

/-- The points of the strands belong to the tangle and lie over the region. -/
theorem mem (h : IsStrands V U S α) (j : Fin k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    α j t ∈ S.carrier ∩ proj ⁻¹' V :=
  h.carrier_inter.superset (mem_iUnion.2 ⟨j, t, ht, rfl⟩)

/-- The strands in another order. -/
theorem reindex (h : IsStrands V U S α) (e : Equiv.Perm (Fin k)) :
    IsStrands V U S fun j => α (e j) where
  isOpen := h.isOpen
  inner_subset := h.inner_subset
  subset := h.subset
  continuousOn j := h.continuousOn (e j)
  injOn j := h.injOn (e j)
  inner j := h.inner (e j)
  start_mem j := h.start_mem (e j)
  end_mem j := h.end_mem (e j)
  disjoint _ _ hij := h.disjoint _ _ (e.injective.ne hij)
  carrier_inter := h.carrier_inter.trans (e.surjective.iUnion_comp fun j => α j '' Icc 0 1).symm

/-- Every closed component has a point that lies on no strand. -/
theorem exists_base (h : IsStrands V U S α) :
    ∃ β : Fin c → ℝ, ∀ i j, S.circle i (β i) ∉ α j '' Icc 0 1 := by
  refine ⟨_, fun i => (exists_notMem_iUnion_image (S.circle_contDiff i).continuous
    (S.circle_periodic i) (fun t ht t' ht' e => (S.circle_injective i i t ht t' ht' e).2)
    h.continuousOn h.injOn h.disjoint).choose_spec⟩

/-- The strands are pieces of the components. -/
theorem exists_follows (h : IsStrands V U S α) {β : Fin c → ℝ}
    (hβ : ∀ i j, S.circle i (β i) ∉ α j '' Icc 0 1) :
    ∃ (x : Fin k → Fin a ⊕ Fin c) (f : Fin k → ℝ → ℝ) (lo hi : Fin k → ℝ),
      ∀ j, Sum.elim (fun _ => 0) β (x j) < lo j ∧ lo j < hi j ∧
        hi j < Sum.elim (fun _ => 0) β (x j) + 1 ∧
          Follows (S.comp (x j)) (lo j) (hi j) (f j) (α j) := by
  choose x f lo hi hx using fun j => Region.exists_follows (h.continuousOn j) (h.injOn j)
    (image_subset_iff.2 fun t ht => (h.mem j ht).1) (fun t ht => (h.subset (h.mem j ht).2).2)
    fun i => hβ i j
  exact ⟨x, f, lo, hi, hx⟩

/-- The closed components can be parametrised so that they do not start over the region. -/
theorem exists_shift (h : IsStrands V U S α) : ∃ (S₀ : TangleB a c) (β : Fin c → ℝ),
      S.IsReparam S₀ ∧ IsStrands V U S₀ α ∧ S₀.carrier = S.carrier ∧ S₀.jets = S.jets ∧
      (∀ i, proj (S₀.circle i 0) ∉ V) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, S₀.comp x t = S.comp x (t + Sum.elim (fun _ => 0) β x) := by
  obtain ⟨β, hβ⟩ := h.exists_base
  obtain ⟨S₀, hrep, hw, hh, harc, hcirc, hcar, hjets⟩ := S.exists_shift β
  refine ⟨S₀, β, hrep, { h with
      subset := hw ▸ hh ▸ h.subset
      carrier_inter := hcar ▸ h.carrier_inter }, hcar, hjets, fun i hi => ?_, fun x t ht => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h.carrier_inter.subset
      ⟨Or.inr (mem_iUnion.2 ⟨i, β i, rfl⟩), by rwa [hcirc, zero_add] at hi⟩)
    exact hβ i j hj
  · rcases x with i | i
    · rw [Sum.elim_inl, add_zero]
      exact harc i t ht
    · exact hcirc i t

/-- If no closed component starts over the region, then the strands are windows of parameters. -/
theorem exists_isWindowing (h : IsStrands V U S α) (hb : ∀ i, proj (S.circle i 0) ∉ V) :
    ∃ (x : Fin k → Fin a ⊕ Fin c) (f : Fin k → ℝ → ℝ) (lo hi : Fin k → ℝ),
      IsWindowing S V x lo hi ∧ ∀ j, Follows (S.comp (x j)) (lo j) (hi j) (f j) (α j) := by
  obtain ⟨x, f, lo, hi, hx⟩ := h.exists_follows (β := fun _ => 0) fun i j ⟨t, ht, e⟩ =>
    hb i (e ▸ (h.mem j ht).2)
  have h0 (j : Fin k) : Sum.elim (fun _ => 0) (fun _ => 0) (x j) = (0 : ℝ) := by
    rcases x j with i | i <;> rfl
  simp only [h0, zero_add] at hx
  have hsub (j : Fin k) : Icc (lo j) (hi j) ⊆ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨(hx j).1.trans_le ht.1, ht.2.trans_lt (hx j).2.2.1⟩
  have himg (j : Fin k) := (hx j).2.2.2.image
  refine ⟨x, f, lo, hi, ⟨fun j => (hx j).1, fun j => (hx j).2.1, fun j => (hx j).2.2.1,
    fun y t ht => ⟨fun hV => ?_, ?_⟩, fun i j hij hxx => ?_⟩, fun j => (hx j).2.2.2⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1
      (h.carrier_inter.subset ⟨S.mem_carrier_iff_comp.2 ⟨y, t, ht, rfl⟩, hV⟩)
    rw [← himg] at hj
    obtain ⟨s, hs, e⟩ := hj
    obtain ⟨rfl, rfl⟩ := S.comp_injective (hsub j hs) ht e
    exact ⟨j, rfl, hs⟩
  · rintro ⟨j, rfl, hj⟩
    obtain ⟨s, hs, e⟩ := (himg j).subset ⟨t, hj, rfl⟩
    exact e ▸ (h.mem j hs).2
  · refine Set.disjoint_left.2 fun t hi hj => Set.disjoint_left.1 (h.disjoint i j hij)
      ((himg i).subset ⟨t, hi, rfl⟩) ((himg j).subset ⟨t, hj, ?_⟩)
    rw [hxx]

end IsStrands

/-- The first end of a window lies inside no window. -/
theorem notMem_Ioo_of_isWindowing {S : TangleB a c} {x : Fin k → Fin a ⊕ Fin c}
    {lo hi : Fin k → ℝ} (h : IsWindowing S V x lo hi) (j i : Fin k) (hx : x j = x i) :
    lo j ∉ Ioo (lo i) (hi i) := fun ht => by
  rcases eq_or_ne j i with rfl | hji
  · exact ht.1.ne rfl
  · exact Set.disjoint_left.1 (h.disjoint j i hji hx) (left_mem_Icc.2 (h.lt j).le)
      (Ioo_subset_Icc_self ht)

/-- The tangles `S` and `S'` in general position agree outside `U`, and their parts over the region
`V` consist of strands with the same ends. -/
structure Replaces (V U : Set (ℝ × ℝ)) (S : TangleB a c) (S' : TangleB a' c')
    (α α' : Fin k → ℝ → ℝ × ℝ × ℝ) : Prop where
  width_eq : S.width = S'.width
  height_eq : S.height = S'.height
  generic : S.HasGenericProjection
  generic' : S'.HasGenericProjection
  strands : IsStrands V U S α
  strands' : IsStrands V U S' α'
  carrier_diff : S.carrier \ proj ⁻¹' U = S'.carrier \ proj ⁻¹' U
  start_eq : ∀ j, α j 0 = α' j 0
  end_eq : ∀ j, α j 1 = α' j 1

namespace Replaces

variable {α α' : Fin k → ℝ → ℝ × ℝ × ℝ}

theorem symm {S : TangleB a c} {S' : TangleB a' c'} (h : Replaces V U S S' α α') :
    Replaces V U S' S α' α :=
  ⟨h.width_eq.symm, h.height_eq.symm, h.generic', h.generic, h.strands', h.strands,
    h.carrier_diff.symm, fun j => (h.start_eq j).symm, fun j => (h.end_eq j).symm⟩

theorem reindex {S : TangleB a c} {S' : TangleB a' c'} (h : Replaces V U S S' α α')
    (e : Equiv.Perm (Fin k)) : Replaces V U S S' (fun j => α (e j)) fun j => α' (e j) :=
  ⟨h.width_eq, h.height_eq, h.generic, h.generic', h.strands.reindex e, h.strands'.reindex e,
    h.carrier_diff, fun j => h.start_eq (e j), fun j => h.end_eq (e j)⟩

open Classical in
/-- A continuous map carries the first tangle to the second: it follows the strands and fixes the
points that do not lie over `U`. -/
theorem exists_map {S : TangleB a c} {S' : TangleB a' c'} (h : Replaces V U S S' α α') :
    ∃ g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContinuousOn g S.carrier ∧ MapsTo g S.carrier S'.carrier ∧
        (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, g (α j t) = α' j t) ∧
          ∀ p ∈ S.carrier, proj p ∉ V → g p = p := by
  have hex (j : Fin k) := exists_continuousOn_lift isCompact_Icc Subset.rfl
    (h.strands.continuousOn j) (h.strands.injOn j) (continuousOn_id (s := α j '' Icc 0 1))
    (fun p hp => hp) fun _ _ t ht _ => ht
  choose τ hτ hτ' using hex
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    if hp : ∃ j, p ∈ α j '' Icc 0 1 then α' hp.choose (τ hp.choose p) else p
  have hg (j : Fin k) (p : ℝ × ℝ × ℝ) (hp : p ∈ α j '' Icc 0 1) : g p = α' j (τ j p) := by
    have hp' : ∃ i, p ∈ α i '' Icc 0 1 := ⟨j, hp⟩
    have e : hp'.choose = j := by
      by_contra hne
      exact Set.disjoint_left.1 (h.strands.disjoint _ _ hne) hp'.choose_spec hp
    simp only [g, dif_pos hp', e]
  have hgα (j : Fin k) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g (α j t) = α' j t := by
    have hm : α j t ∈ α j '' Icc 0 1 := ⟨t, ht, rfl⟩
    rw [hg j _ hm, h.strands.injOn j (hτ' j _ hm).1 ht (hτ' j _ hm).2]
  have hgU (p : ℝ × ℝ × ℝ) (hp : proj p ∉ U) : g p = p := by
    by_cases hp' : ∃ j, p ∈ α j '' Icc 0 1
    · obtain ⟨j, t, ht, rfl⟩ := hp'
      rw [hgα j t ht]
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact (h.start_eq j).symm
      · rcases eq_or_lt_of_le ht.2 with rfl | h1
        · exact (h.end_eq j).symm
        · exact absurd (h.strands.inner j t ⟨h0, h1⟩) hp
    · exact dif_neg hp'
  have hgV (p : ℝ × ℝ × ℝ) (hp : proj p ∉ V) : g p = p :=
    hgU p fun hpU => hp (h.strands.inner_subset hpU)
  refine ⟨g, ?_, fun p hp => ?_, hgα, fun p _ => hgV p⟩
  · have hsub : S.carrier ⊆ (S.carrier \ proj ⁻¹' U) ∪ ⋃ j, α j '' Icc 0 1 := fun p hp => by
      by_cases hpU : proj p ∈ U
      · exact Or.inr (h.strands.carrier_inter.subset ⟨hp, h.strands.inner_subset hpU⟩)
      · exact Or.inl ⟨hp, hpU⟩
    refine ContinuousOn.mono (.union_of_isClosed ?_ ?_ ?_ ?_) hsub
    · exact continuousOn_id.congr fun p hp => hgU p hp.2
    · refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun j => (isCompact_Icc.image_of_continuousOn (h.strands.continuousOn j)).isClosed)
        fun j => ?_
      exact ((h.strands'.continuousOn j).comp (hτ j) fun p hp => (hτ' j p hp).1).congr
        fun p hp => hg j p hp
    · exact S.isCompact_carrier.isClosed.sdiff
        (h.strands.isOpen.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    · exact isClosed_iUnion_of_finite fun j =>
        (isCompact_Icc.image_of_continuousOn (h.strands.continuousOn j)).isClosed
  · by_cases hpV : proj p ∈ V
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 (h.strands.carrier_inter.subset ⟨hp, hpV⟩)
      exact hgα j t ht ▸ (h.strands'.mem j ht).1
    · rw [hgV p hpV]
      exact (h.carrier_diff.subset ⟨hp, fun hpU => hpV (h.strands.inner_subset hpU)⟩).1

/-- A continuous map from one tangle to another one carries components into components. -/
theorem exists_comp_subset {S : TangleB a c} {S' : TangleB a' c'} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ContinuousOn g S.carrier) (hg' : MapsTo g S.carrier S'.carrier) (x : Fin a ⊕ Fin c) :
    ∃ y, MapsTo g (S.comp x '' Icc 0 1) (S'.comp y '' Icc 0 1) := by
  have hx : S.comp x '' Icc 0 1 ⊆ S.carrier := image_subset_iff.2 fun t ht =>
    S.mem_carrier_iff_comp.2 ⟨x, t, ht, rfl⟩
  obtain ⟨y, hy⟩ := exists_subset_of_isPreconnected
    ((isPreconnected_Icc.image _ (S.comp_contDiff x).continuous.continuousOn).image g (hg.mono hx))
    ⟨_, _, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, rfl⟩
    (C := fun y : Fin a' ⊕ Fin c' => S'.comp y '' Icc 0 1)
    (fun y => S'.isClosed_comp_image y) (fun y z h => S'.disjoint_comp_image h) fun p hp => by
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨y, t, ht, e⟩ := S'.mem_carrier_iff_comp.1 (hg' (hx hq))
      exact mem_iUnion.2 ⟨y, t, ht, e⟩
  exact ⟨y, mapsTo_iff_image_subset.2 hy⟩

/-- Strands are replaced without a change of the number of components. -/
theorem card_le {S : TangleB a c} {S' : TangleB a' c'} (h : Replaces V U S S' α α') :
    a + c ≤ a' + c' := by
  obtain ⟨g, hg, hm, hgα, hgp⟩ := h.exists_map
  obtain ⟨g', hg', hm', hgα', hgp'⟩ := h.symm.exists_map
  have hinv : ∀ p ∈ S.carrier, g' (g p) = p := fun p hp => by
    by_cases hpV : proj p ∈ V
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 (h.strands.carrier_inter.subset ⟨hp, hpV⟩)
      rw [hgα j t ht, hgα' j t ht]
    · have hp' := hm hp
      rw [hgp p hp hpV] at hp' ⊢
      exact hgp' p hp' hpV
  choose F hF using exists_comp_subset hg hm
  choose F' hF' using exists_comp_subset hg' hm'
  have hinj : Function.LeftInverse F' F := fun x => by
    by_contra hne
    have h0 : S.comp x 0 ∈ S.comp x '' Icc 0 1 := ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    have h1 := hF' (F x) (hF x h0)
    rw [hinv _ (S.mem_carrier_iff_comp.2 ⟨x, 0, left_mem_Icc.2 zero_le_one, rfl⟩)] at h1
    exact Set.disjoint_left.1 (S.disjoint_comp_image hne) h1 h0
  simpa using Fintype.card_le_of_injective F hinj.injective

/-- **The strands are windows of parameters.** After a change of parameters of the closed components
of `S`, and with suitable parameters of `S'`, the two tangles are the same parametrised curves
outside the windows `[lo j, hi j]`, on which they run through the strands. -/
theorem exists_windows {S S' : TangleB a c} (h : Replaces V U S S' α α') :
    ∃ (S₀ S₁ : TangleB a c) (β : Fin c → ℝ) (x : Fin k → Fin a ⊕ Fin c) (f f' : Fin k → ℝ → ℝ)
      (lo hi : Fin k → ℝ), S.IsReparam S₀ ∧ S₀.jets = S.jets ∧ S₀.carrier = S.carrier ∧
      (∀ y, ∀ t ∈ Icc (0 : ℝ) 1, S₀.comp y t = S.comp y (t + Sum.elim (fun _ => 0) β y)) ∧
      S₁.width = S₀.width ∧ S₁.height = S₀.height ∧ S₁.carrier = S'.carrier ∧
      IsWindowing S₀ V x lo hi ∧ (∀ j, Follows (S₀.comp (x j)) (lo j) (hi j) (f j) (α j)) ∧
      (∀ j, Follows (S₁.comp (x j)) (lo j) (hi j) (f' j) (α' j)) ∧
      ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, (∀ j, y = x j → t ∉ Ioo (lo j) (hi j)) →
        S₁.comp y t = S₀.comp y t := by
  obtain ⟨S₀, β, hrep, hst, hcar, hjets, hb, hcomp⟩ := h.strands.exists_shift
  obtain ⟨R, -, hrep', hst', hcar', -, hb', -⟩ := h.strands'.exists_shift
  obtain ⟨x, f, lo, hi, hW, hf⟩ := hst.exists_isWindowing hb
  obtain ⟨y, g, lo', hi', hW', hg⟩ := hst'.exists_isWindowing hb'
  have hout : S₀.carrier \ proj ⁻¹' V = R.carrier \ proj ⁻¹' V := by
    have h1 (A : Set (ℝ × ℝ × ℝ)) : A \ proj ⁻¹' V = (A \ proj ⁻¹' U) \ proj ⁻¹' V := by
      rw [sdiff_sdiff_left, sup_eq_right.2 (preimage_mono h.strands.inner_subset)]
    rw [hcar, hcar', h1, h.carrier_diff, ← h1]
  have key (j : Fin k) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (htl : ∀ i, x j = x i → t ∉ Icc (lo i) (hi i)) :
      S₀.comp (x j) t ∈ R.carrier ∧ S₀.comp (x j) t ∉ R.comp (y j) '' Icc (lo' j) (hi' j) := by
    have h2 : S₀.comp (x j) t ∈ R.carrier \ proj ⁻¹' V := hout ▸
      ⟨S₀.mem_carrier_iff_comp.2 ⟨x j, t, Ioo_subset_Icc_self ht, rfl⟩,
        hW.proj_notMem (Ioo_subset_Icc_self ht) htl⟩
    refine ⟨h2.1, ?_⟩
    rintro ⟨s, hs, hs'⟩
    exact h2.2 (hs' ▸ hW'.proj_mem j hs)
  -- changes of parameter between the windows
  have hφ (j : Fin k) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (((∀ t, 0 < deriv φ t) ∧ φ (lo j) = lo' j ∧ φ (hi j) = hi' j) ∨
        ((∀ t, deriv φ t < 0) ∧ φ (lo j) = hi' j ∧ φ (hi j) = lo' j)) ∧
      (∀ᶠ t in 𝓝[≤] lo j, R.comp (y j) (φ t) = S₀.comp (x j) t) ∧
      ∀ᶠ t in 𝓝[≥] hi j, R.comp (y j) (φ t) = S₀.comp (x j) t := by
    have hl : ∀ᶠ t in 𝓝[<] lo j, S₀.comp (x j) t ∈ R.carrier ∧
        S₀.comp (x j) t ∉ R.comp (y j) '' Icc (lo' j) (hi' j) := by
      filter_upwards [hW.eventually_left j] with t ht using key j t ht.1 ht.2
    have hr : ∀ᶠ t in 𝓝[>] hi j, S₀.comp (x j) t ∈ R.carrier ∧
        S₀.comp (x j) t ∉ R.comp (y j) '' Icc (lo' j) (hi' j) := by
      filter_upwards [hW.eventually_right j] with t ht using key j t ht.1 ht.2
    have hpos := exists_gluing_pos (hW.pos j) (hW.lt j) (hW.lt_one j) (hW'.pos j) (hW'.lt j)
      (hW'.lt_one j) hl hr
    have hneg := exists_gluing_neg (hW.pos j) (hW.lt j) (hW.lt_one j) (hW'.pos j) (hW'.lt j)
      (hW'.lt_one j) hl hr
    rcases (hf j).ends with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases (hg j).ends with ⟨b0, b1⟩ | ⟨b0, b1⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ :=
        hpos (by rw [a0, b0, h.start_eq]) (by rw [a1, b1, h.end_eq])
      exact ⟨φ, c1, Or.inl ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hneg (by rw [a0, b1, h.start_eq]) (by rw [a1, b0, h.end_eq])
      exact ⟨φ, c1, Or.inr ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hneg (by rw [a0, b1, h.end_eq]) (by rw [a1, b0, h.start_eq])
      exact ⟨φ, c1, Or.inr ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hpos (by rw [a0, b0, h.end_eq]) (by rw [a1, b1, h.start_eq])
      exact ⟨φ, c1, Or.inl ⟨c2, c3, c4⟩, c5⟩
  choose φ hφ hφ' hφl hφr using hφ
  obtain ⟨S₁, hw, hh, hc, hon, hoff⟩ := exists_windowSurgery
    (hrep.width_eq.symm.trans (h.width_eq.trans hrep'.width_eq))
    (hrep.height_eq.symm.trans (h.height_eq.trans hrep'.height_eq)) hW hW' hout hφ hφ' hφl hφr
  choose f' hf' using fun j => (hg j).comp (hφ j) (hW.lt j) (hφ' j)
    fun t ht => (hon j t ht).self_of_nhds
  refine ⟨S₀, S₁, β, x, f, f', lo, hi, hrep, hjets, hcar, hcomp, hw, hh, hc.trans hcar', hW, hf,
    hf', fun z t ht hz => ?_⟩
  by_cases hj : ∃ j, z = x j ∧ t ∈ Icc (lo j) (hi j)
  · obtain ⟨j, rfl, ht'⟩ := hj
    refine (hon j t ht').self_of_nhds.trans ?_
    rcases eq_or_lt_of_le ht'.1 with rfl | h1
    · exact (hφl j).self_of_nhdsWithin self_mem_Iic
    · rcases eq_or_lt_of_le ht'.2 with rfl | h2
      · exact (hφr j).self_of_nhdsWithin self_mem_Ici
      · exact absurd ⟨h1, h2⟩ (hz j rfl)
  · exact hoff z t ht fun j hz' ht' => hj ⟨j, hz', ht'⟩

/-- **Replacing strands in layers.** Over a convex region the strands of `S` and `S'` are layered in
the same way: where two points of the strands of one tangle lie over one point of the plane, the one
on the strand of smaller rank `r` is in front, and on one strand the order is that of the parameter
or the reverse. Then `S` is isotopic, with fixed ends, to a tangle with the image of `S'`. -/
theorem exists_fixedEndIsotopic {S S' : TangleB a c} (h : Replaces V U S S' α α')
    (hV : Convex ℝ V) (r ε : Fin k → ℝ) (hr : ∀ j, |r j| ≤ 1 / 2)
    (hsep : ∀ j l, j ≠ l → 1 / 4 ≤ |r j - r l|) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hord : ∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, proj (α j s) = proj (α l t) →
      α j s ≠ α l t → ((α j s).2.1 < (α l t).2.1 ↔ r j < r l ∨ j = l ∧ ε j * s < ε j * t))
    (hord' : ∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, proj (α' j s) = proj (α' l t) →
      α' j s ≠ α' l t → ((α' j s).2.1 < (α' l t).2.1 ↔ r j < r l ∨ j = l ∧ ε j * s < ε j * t)) :
    ∃ S'' : TangleB a c, S''.carrier = S'.carrier ∧ S.FixedEndIsotopic S'' := by
  obtain ⟨S₀, S₁, -, x, f, f', lo, hi, hrep, hjets, hcar, -, hw, hh, hc, hW, hf, hf', hoff⟩ :=
    h.exists_windows
  have hG : S₀.HasGenericProjection := by
    unfold HasGenericProjection
    rw [hjets, hcar]
    exact h.generic
  have hG₁ : S₁.HasGenericProjection := hasGenericProjection_of_carrier_eq
    (h.width_eq.symm.trans (hrep.width_eq.trans hw.symm))
    (h.height_eq.symm.trans (hrep.height_eq.trans hh.symm)) hc.symm h.generic'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the sign with which the parameter of a window reads the order along the strand
  have he (j : Fin k) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (ε j * s < ε j * t ↔ e * f j s < e * f j t) ∧
        (ε j * s < ε j * t ↔ e * f' j s < e * f' j t) := by
    have hlo : S₁.comp (x j) (lo j) = S₀.comp (x j) (lo j) :=
      hoff _ _ (Ioo_subset_Icc_self (hW.Icc_subset j (left_mem_Icc.2 (hW.lt j).le)))
        (notMem_Ioo_of_isWindowing hW j)
    have hne : α j 0 ≠ α j 1 := fun e => zero_ne_one (h.strands.injOn j h0 h1 e)
    have e0 := (hf j).apply_eq 0 h0
    have e1 := (hf j).apply_eq 1 h1
    have e0' := (hf' j).apply_eq 0 h0
    have e1' := (hf' j).apply_eq 1 h1
    rcases (hf j).mono with ⟨hm, a0, a1⟩ | ⟨hm, a0, a1⟩ <;>
      rcases (hf' j).mono with ⟨hm', b0, b1⟩ | ⟨hm', b0, b1⟩
    · exact ⟨ε j, hε j, fun s hs t ht => ⟨sign_mul_lt_iff_of_strictMonoOn hm (hε j) hs ht,
        sign_mul_lt_iff_of_strictMonoOn hm' (hε j) hs ht⟩⟩
    · rw [a0, ← hlo, ← b1, e1', ← h.end_eq] at e0
      exact absurd e0.symm hne
    · rw [a1, ← hlo, ← b0, e0', ← h.start_eq] at e1
      exact absurd e1 hne
    · exact ⟨-ε j, by rcases hε j with h | h <;> simp [h], fun s hs t ht =>
        ⟨sign_mul_lt_iff_of_strictAntiOn hm (hε j) hs ht,
          sign_mul_lt_iff_of_strictAntiOn hm' (hε j) hs ht⟩⟩
  choose e he he' using he
  have hlay {R : TangleB a c} {δ : Fin k → ℝ → ℝ × ℝ × ℝ} {g : Fin k → ℝ → ℝ}
      (hg : ∀ j, Follows (R.comp (x j)) (lo j) (hi j) (g j) (δ j))
      (hge : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (ε j * s < ε j * t ↔ e j * g j s < e j * g j t))
      (ho : ∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, proj (δ j s) = proj (δ l t) →
        δ j s ≠ δ l t → ((δ j s).2.1 < (δ l t).2.1 ↔ r j < r l ∨ j = l ∧ ε j * s < ε j * t)) :
      ∀ j l, ∀ s ∈ Icc (lo j) (hi j), ∀ t ∈ Icc (lo l) (hi l),
        proj (R.comp (x j) s) = proj (R.comp (x l) t) → R.comp (x j) s ≠ R.comp (x l) t →
        ((R.comp (x j) s).2.1 < (R.comp (x l) t).2.1 ↔ r j < r l ∨ j = l ∧ e j * s < e j * t) := by
    intro j l s hs' t ht' hp hne
    obtain ⟨s, hs, rfl⟩ := (hg j).image_eq.superset hs'
    obtain ⟨t, ht, rfl⟩ := (hg l).image_eq.superset ht'
    rw [(hg j).apply_eq s hs, (hg l).apply_eq t ht] at hp hne ⊢
    rw [ho j l s hs t ht hp hne]
    refine or_congr_right (and_congr_right ?_)
    rintro rfl
    exact hge j s hs t ht
  refine ⟨S₁, hc, hrep.fixedEndIsotopic.trans (fixedEndIsotopic_of_layers hw hh hG hV hW
    (fun j t ht => ?_)
    (fun y t ht hy => hoff y t ht fun j hj ht' => hy j hj (Ioo_subset_Icc_self ht'))
    (fun j t ht => hG₁.1 _ (S₁.mem_jets_iff_comp.2
      ⟨x j, t, Ioo_subset_Icc_self (hW.Icc_subset j ht), rfl⟩)) r e hr hsep he
    (hlay hf (fun j s hs t ht => (he' j s hs t ht).1) hord)
    (hlay hf' (fun j s hs t ht => (he' j s hs t ht).2) hord'))⟩
  obtain ⟨s, hs, rfl⟩ := (hf' j).image_eq.superset ht
  exact (hf' j).apply_eq s hs ▸ (h.strands'.mem j hs).2

end Replaces

end Published3.Links.Region
