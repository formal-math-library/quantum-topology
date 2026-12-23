/-
Maps with countably many singular values modelled on maps of the ball are limits of homeomorphisms.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.BallToBall.Relation
import Mathlib.Data.Set.Countable

/-!
# The replication theorem

A surjection of compact metric spaces with countably many singular values, each of which is
modelled on some map of the ball, is as close as desired to a homeomorphism agreeing with it over
any closed set of regular values.  This is the iteration in M. Freedman's proof that such maps
are approximable by homeomorphisms.

* `TopologicalFour.BallToBall.IsState.exists_small`: all preimages and images become small.
* `TopologicalFour.BallToBall.exists_homeomorph_dist_lt`: the theorem.
* `TopologicalFour.BallToBall.IsBallMap.exists_homeomorph_dist_lt`: the ball-to-ball theorem.
-/

open Set Metric Filter Function
open scoped Topology

noncomputable section

namespace TopologicalFour.BallToBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {FX : Set X} {FY : Set Y} {P Γ : Set (X × Y)}

/-- All preimages become smaller than `η`, moving the values by at most `δ`. -/
theorem IsState.exists_small_left (hP : IsFrame FX FY P) (h : IsState E FX FY P Γ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ Γ', IsState E FX FY P Γ' ∧ (∀ p ∈ Γ', ∃ q ∈ Γ, q.1 = p.1 ∧ dist p.2 q.2 ≤ δ) ∧
      (∀ p ∈ Γ', ∀ q ∈ Γ', p.1 = q.1 → dist p.2 q.2 ≤ δ ∨ (p ∈ Γ ∧ q ∈ Γ)) ∧
      big Γ' η = ∅ := by
  obtain he | hne := (big Γ η).eq_empty_or_nonempty
  · exact ⟨Γ, h, fun p hp => ⟨p, hp, rfl, by simpa using hδ.le⟩,
      fun p hp q hq _ => Or.inr ⟨hp, hq⟩, he⟩
  have hcount : (big Γ η).Countable := by
    refine h.countable_left.mono ?_
    rintro y ⟨x, x', hx, hx', hd⟩ hs
    exact hη.not_ge (by simpa [hs hx hx'] using hd)
  obtain ⟨y, hy⟩ := hcount.exists_eq_range hne
  let d : ℕ → ℝ := fun n => δ / 2 / 2 ^ n
  have hd : ∀ n, 0 < d n := fun n => by positivity
  choose step hstep using fun (n : ℕ) (s : {s // IsState E FX FY P s}) =>
    IsState.exists_step hP s.2 hη (y n) (hd n)
  let seq : ℕ → {s // IsState E FX FY P s} :=
    Nat.rec ⟨Γ, h⟩ fun n s => ⟨step n s, (hstep n s).1⟩
  have hnear : ∀ n, ∀ p ∈ (seq n).1,
      ∃ q ∈ Γ, q.1 = p.1 ∧ dist p.2 q.2 ≤ δ - δ / 2 ^ n := by
    intro n
    induction n with
    | zero => exact fun p hp => ⟨p, hp, rfl, by simp⟩
    | succ n ih =>
      intro p hp
      obtain ⟨q, hq, e, hpq⟩ := (hstep n (seq n)).2.1 p hp
      obtain ⟨r, hr, e', hqr⟩ := ih q hq
      refine ⟨r, hr, e'.trans e, (dist_triangle _ q.2 _).trans ((add_le_add hpq hqr).trans ?_)⟩
      have : δ - δ / 2 ^ (n + 1) = d n + (δ - δ / 2 ^ n) := by
        simp only [d, pow_succ]; field_simp; ring
      exact this.ge
  have hpair : ∀ n, ∀ p ∈ (seq n).1, ∀ q ∈ (seq n).1, p.1 = q.1 →
      dist p.2 q.2 ≤ δ ∨ (p ∈ Γ ∧ q ∈ Γ) := by
    intro n
    induction n with
    | zero => exact fun p hp q hq _ => Or.inr ⟨hp, hq⟩
    | succ n ih =>
      intro p hp q hq e
      rcases (hstep n (seq n)).2.2.1 p hp q hq e with h' | ⟨hp', hq'⟩
      · refine Or.inl (h'.trans ?_)
        calc d n ≤ δ / 2 := div_le_self (half_pos hδ).le (one_le_pow₀ one_le_two)
          _ ≤ δ := half_le_self hδ.le
      · exact ih p hp' q hq' e
  have hanti : ∀ n, big (seq (n + 1)).1 η ⊆ big (seq n).1 η := fun n =>
    (hstep n (seq n)).2.2.2.1
  obtain ⟨N, hN⟩ : ∃ N, big (seq N).1 η = ∅ := by
    by_contra! hall
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => big (seq n).1 η) hanti hall (isCompact_big (seq 0).2.isCompact η)
      fun n => (isCompact_big (seq n).2.isCompact η).isClosed
    rw [mem_iInter] at hv
    obtain ⟨k, rfl⟩ : v ∈ range y := hy ▸ hv 0
    exact (hstep k (seq k)).2.2.2.2 (hv (k + 1))
  refine ⟨_, (seq N).2, fun p hp => ?_, hpair N, hN⟩
  obtain ⟨q, hq, e, hd'⟩ := hnear N p hp
  exact ⟨q, hq, e, hd'.trans (sub_le_self _ (by positivity))⟩

/-- All preimages and images become at most `η`, moving pairs by at most `δ`. -/
theorem IsState.exists_small (hP : IsFrame FX FY P) (h : IsState E FX FY P Γ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ Γ', IsState E FX FY P Γ' ∧ (∀ p ∈ Γ', ∃ q ∈ Γ, dist p q ≤ δ) ∧
      (∀ p ∈ Γ', ∀ q ∈ Γ', p.1 = q.1 → dist p.2 q.2 ≤ η) ∧
      ∀ p ∈ Γ', ∀ q ∈ Γ', p.2 = q.2 → dist p.1 q.1 ≤ η := by
  have hd : 0 < min δ η := lt_min hδ hη
  obtain ⟨Γ₁, h₁, hnear₁, -, hbig₁⟩ := h.exists_small_left hP hη hd
  obtain ⟨Γ₂, h₂, hnear₂, hpair₂, hbig₂⟩ := h₁.swap.exists_small_left hP.swap hη hd
  refine ⟨Prod.swap ⁻¹' Γ₂, h₂.swap, fun p hp => ?_, fun p hp q hq e => ?_, fun p hp q hq e => ?_⟩
  · obtain ⟨q, hq, e, hq'⟩ := hnear₂ p.swap hp
    obtain ⟨r, hr, e', hr'⟩ := hnear₁ q.swap hq
    refine ⟨r, hr, (Prod.dist_eq).le.trans (max_le ?_ ?_)⟩
    · rw [e']
      exact hq'.trans (min_le_left _ _)
    · rw [show p.2 = q.swap.2 from e.symm]
      exact hr'.trans (min_le_left _ _)
  · by_contra! hcon
    exact (hbig₂.subset ⟨p.2, q.2, hp, e ▸ hq, hcon.le⟩ : p.1 ∈ (∅ : Set X))
  · rcases hpair₂ p.swap hp q.swap hq e with h' | ⟨hp', hq'⟩
    · exact h'.trans (min_le_right _ _)
    · by_contra! hcon
      exact (hbig₁.subset ⟨p.1, q.1, hp', e ▸ hq', hcon.le⟩ : p.2 ∈ (∅ : Set Y))

/-- A compact relation with images at most `η` takes nearby points to points closer than `2η`. -/
theorem exists_pos_dist_lt {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Γ : Set (X × Y)}
    (hΓ : IsCompact Γ) {η : ℝ} (hη : 0 < η)
    (h : ∀ p ∈ Γ, ∀ q ∈ Γ, p.1 = q.1 → dist p.2 q.2 ≤ η) :
    ∃ τ > 0, ∀ p ∈ Γ, ∀ q ∈ Γ, dist p.1 q.1 ≤ τ → dist p.2 q.2 < 2 * η := by
  set K := (Γ ×ˢ Γ) ∩ {w : (X × Y) × (X × Y) | 2 * η ≤ dist w.1.2 w.2.2}
  have hK : IsCompact K := (hΓ.prod hΓ).inter_right (isClosed_le continuous_const
    ((continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)))
  obtain hemp | hne := K.eq_empty_or_nonempty
  · refine ⟨1, one_pos, fun p hp q hq _ => ?_⟩
    by_contra! hcon
    exact (hemp.subset (⟨⟨hp, hq⟩, hcon⟩ : (p, q) ∈ K) : (p, q) ∈ (∅ : Set _))
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne
    ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd)).continuousOn
  have hpos : 0 < dist w.1.1 w.2.1 := by
    refine dist_pos.2 fun e => ?_
    have := h _ hw.1.1 _ hw.1.2 e
    have : 2 * η ≤ dist w.1.2 w.2.2 := hw.2
    linarith
  refine ⟨dist w.1.1 w.2.1 / 2, half_pos hpos, fun p hp q hq hd => ?_⟩
  by_contra! hcon
  have : dist w.1.1 w.2.1 ≤ dist p.1 q.1 := hmin (⟨⟨hp, hq⟩, hcon⟩ : (p, q) ∈ K)
  linarith

/-- The pairs of a relation get a neighbourhood in which nearby points of one side correspond to
nearby points of the other. -/
theorem IsState.exists_tight (hP : IsFrame FX FY P) (h : IsState E FX FY P Γ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (Γ' : Set (X × Y)) (τ : ℝ), IsState E FX FY P Γ' ∧ 0 < τ ∧ τ ≤ η ∧ τ ≤ δ ∧
      (∀ p ∈ Γ', ∃ q ∈ Γ, dist p q ≤ δ) ∧
      (∀ p ∈ Γ', ∀ q ∈ Γ', dist p.1 q.1 ≤ 2 * τ → dist p.2 q.2 < 2 * η) ∧
      ∀ p ∈ Γ', ∀ q ∈ Γ', dist p.2 q.2 ≤ 2 * τ → dist p.1 q.1 < 2 * η := by
  obtain ⟨Γ', h', hnear, hr, hl⟩ := h.exists_small hP hη hδ
  obtain ⟨τ₁, h₁, hτ₁⟩ := exists_pos_dist_lt h'.isCompact hη hr
  obtain ⟨τ₂, h₂, hτ₂⟩ := exists_pos_dist_lt h'.swap.isCompact hη
    fun p hp q hq e => hl _ hp _ hq e
  refine ⟨Γ', min (min η δ) (min τ₁ τ₂ / 2), h', lt_min (lt_min hη hδ) (half_pos (lt_min h₁ h₂)),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), hnear,
    fun p hp q hq hd => ?_, fun p hp q hq hd => ?_⟩
  · refine hτ₁ p hp q hq ?_
    linarith [min_le_right (min η δ) (min τ₁ τ₂ / 2), min_le_left τ₁ τ₂]
  · refine hτ₂ p.swap hp q.swap hq (show dist p.2 q.2 ≤ τ₂ from ?_)
    linarith [min_le_right (min η δ) (min τ₁ τ₂ / 2), min_le_right τ₁ τ₂]

variable [CompactSpace X] [CompactSpace Y]

/-- **The limit.**  A state has a homeomorphism within any distance of it which is `P` over the
frame. -/
theorem IsState.exists_homeomorph (hP : IsFrame FX FY P) (h : IsState E FX FY P Γ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ e : X ≃ₜ Y, (∀ x, ∃ q ∈ Γ, dist (x, e x) q ≤ 2 * δ) ∧
      ∀ x ∈ FX, ∀ y, (x, y) ∈ P → e x = y := by
  let η : ℕ → ℝ := fun n => (2 ^ n)⁻¹
  have hη : ∀ n, 0 < η n := fun n => by positivity
  choose G τ hG hτ hτη hτδ hnear hL hR using
    fun (n : ℕ) (s : {s : Set (X × Y) × ℝ // IsState E FX FY P s.1 ∧ 0 < s.2}) =>
      s.2.1.exists_tight hP (hη n) (half_pos s.2.2)
  obtain ⟨Γ₀, τ₀, hΓ₀, hτ₀, -, hτ₀δ, hnear₀, -, -⟩ := h.exists_tight hP one_pos hδ
  let seq : ℕ → {s : Set (X × Y) × ℝ // IsState E FX FY P s.1 ∧ 0 < s.2} :=
    Nat.rec ⟨(Γ₀, τ₀), hΓ₀, hτ₀⟩ fun n s => ⟨(G n s, τ n s), hG n s, hτ n s⟩
  let C : ℕ → Set (X × Y) := fun n => {p | ∃ q ∈ (seq n).1.1, dist p q ≤ (seq n).1.2}
  have hC : ∀ n, IsCompact (C n) := fun n => by
    have : C n = Prod.fst '' {w : (X × Y) × (X × Y) |
        w.2 ∈ (seq n).1.1 ∧ dist w.1 w.2 ≤ (seq n).1.2} := by
      ext p
      exact ⟨fun ⟨q, hq, hd⟩ => ⟨(p, q), ⟨hq, hd⟩, rfl⟩,
        fun ⟨⟨_, q⟩, ⟨hq, hd⟩, e⟩ => ⟨q, hq, e ▸ hd⟩⟩
    rw [this]
    exact ((((seq n).2.1.isCompact.isClosed).preimage continuous_snd).inter
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const)).isCompact.image
        continuous_fst
  have hanti : ∀ n, C (n + 1) ⊆ C n := by
    rintro n p ⟨q, hq, hd⟩
    obtain ⟨q', hq', hd'⟩ := hnear n (seq n) q hq
    refine ⟨q', hq', (dist_triangle _ q _).trans ((add_le_add hd hd').trans ?_)⟩
    have : τ n (seq n) ≤ (seq n).1.2 / 2 := hτδ n (seq n)
    change τ n (seq n) + _ ≤ _
    linarith
  set L := ⋂ n, C n with hLdef
  have hLc : IsCompact L := (hC 0).of_isClosed_subset (isClosed_iInter fun n => (hC n).isClosed)
    fun p hp => mem_iInter.1 hp 0
  -- each point of either side has just one partner
  have hex : ∀ K : Set (X × Y), IsClosed K → (∀ n, ((seq n).1.1 ∩ K).Nonempty) →
      (L ∩ K).Nonempty := by
    intro K hK hne
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => C n ∩ K) (fun n => inter_subset_inter_left _ (hanti n))
      (fun n => by
        obtain ⟨p, hp, hpK⟩ := hne n
        exact ⟨p, ⟨p, hp, by simpa using (seq n).2.2.le⟩, hpK⟩)
      ((hC 0).inter_right hK) fun n => (hC n).isClosed.inter hK
    rw [mem_iInter] at hp
    exact ⟨p, mem_iInter.2 fun n => (hp n).1, (hp 0).2⟩
  have htend : ∀ {d : ℝ}, (∀ n, d ≤ 4 * η n) → d ≤ 0 := fun {d} hd => by
    have : Tendsto (fun n => 4 * η n) atTop (𝓝 0) := by
      simpa [η, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul 4
    exact ge_of_tendsto' this hd
  have hinj₁ : InjOn Prod.fst L := fun p hp q hq e => by
    refine Prod.ext e (dist_le_zero.1 (htend fun n => ?_))
    obtain ⟨p', hp', hd⟩ := mem_iInter.1 hp (n + 1)
    obtain ⟨q', hq', hd'⟩ := mem_iInter.1 hq (n + 1)
    rw [Prod.dist_eq, max_le_iff] at hd hd'
    have h2 : dist p'.1 q'.1 ≤ 2 * τ n (seq n) :=
      (dist_triangle_left _ _ p.1).trans (by
        have := hd'.1; rw [← e] at this; linarith [hd.1])
    have := hL n (seq n) p' hp' q' hq' h2
    have h4 := hτη n (seq n)
    calc dist p.2 q.2 ≤ dist p.2 p'.2 + dist p'.2 q'.2 + dist q'.2 q.2 := dist_triangle4 _ _ _ _
      _ ≤ 4 * η n := by
        have h5 : dist p.2 p'.2 ≤ τ n (seq n) := hd.2
        have h6 : dist q.2 q'.2 ≤ τ n (seq n) := hd'.2
        rw [dist_comm q'.2]
        linarith
  have hinj₂ : InjOn Prod.snd L := fun p hp q hq e => by
    refine Prod.ext (dist_le_zero.1 (htend fun n => ?_)) e
    obtain ⟨p', hp', hd⟩ := mem_iInter.1 hp (n + 1)
    obtain ⟨q', hq', hd'⟩ := mem_iInter.1 hq (n + 1)
    rw [Prod.dist_eq, max_le_iff] at hd hd'
    have h2 : dist p'.2 q'.2 ≤ 2 * τ n (seq n) :=
      (dist_triangle_left _ _ p.2).trans (by
        have := hd'.2; rw [← e] at this; linarith [hd.2])
    have := hR n (seq n) p' hp' q' hq' h2
    have h4 := hτη n (seq n)
    calc dist p.1 q.1 ≤ dist p.1 p'.1 + dist p'.1 q'.1 + dist q'.1 q.1 := dist_triangle4 _ _ _ _
      _ ≤ 4 * η n := by
        have h5 : dist p.1 p'.1 ≤ τ n (seq n) := hd.1
        have h6 : dist q.1 q'.1 ≤ τ n (seq n) := hd'.1
        rw [dist_comm q'.1]
        linarith
  have hb₁ : Bijective fun p : L => p.1.1 := by
    refine ⟨fun p q e => Subtype.ext (hinj₁ p.2 q.2 e), fun x => ?_⟩
    obtain ⟨p, hp, e⟩ := hex _ (isClosed_singleton (x := x).preimage continuous_fst) fun n => by
      obtain ⟨y, hy⟩ := (seq n).2.1.exists_right x
      exact ⟨(x, y), hy, rfl⟩
    exact ⟨⟨p, hp⟩, e⟩
  have hb₂ : Bijective fun p : L => p.1.2 := by
    refine ⟨fun p q e => Subtype.ext (hinj₂ p.2 q.2 e), fun y => ?_⟩
    obtain ⟨p, hp, e⟩ := hex _ (isClosed_singleton (x := y).preimage continuous_snd) fun n => by
      obtain ⟨x, hx⟩ := (seq n).2.1.exists_left y
      exact ⟨(x, y), hx, rfl⟩
    exact ⟨⟨p, hp⟩, e⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  set e₁ : L ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb₁)
    (continuous_fst.comp continuous_subtype_val)
  set e₂ : L ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb₂)
    (continuous_snd.comp continuous_subtype_val)
  have hmem : ∀ x, (x, e₂ (e₁.symm x)) ∈ L := fun x => by
    have h1 : (e₁.symm x).1.1 = x := e₁.apply_symm_apply x
    have : (x, e₂ (e₁.symm x)) = (e₁.symm x).1 := Prod.ext h1.symm rfl
    rw [this]
    exact (e₁.symm x).2
  refine ⟨e₁.symm.trans e₂, fun x => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨q, hq, hd⟩ := mem_iInter.1 (hmem x) 0
    obtain ⟨q', hq', hd'⟩ := hnear₀ q hq
    refine ⟨q', hq', (dist_triangle _ q _).trans ?_⟩
    have : dist (x, e₂ (e₁.symm x)) q ≤ τ₀ := hd
    change dist (x, e₂ (e₁.symm x)) q + _ ≤ _
    linarith
  · have hxy : (x, y) ∈ L := mem_iInter.2 fun n => by
      refine ⟨(x, y), ?_, by simpa using (seq n).2.2.le⟩
      obtain ⟨y', hy'⟩ := (seq n).2.1.exists_right x
      rwa [show y = y' from
        congrArg Prod.snd (hP.right_unique _ hy _ ((seq n).2.1.fixed _ hy' (Or.inl hx)) rfl)]
    exact congrArg Prod.snd (hinj₁ (hmem x) hxy rfl)

variable (E) in
/-- **Replication theorem.**  A continuous surjection of compact metric spaces with countably
many singular values, each modelled on some map of the ball, is as close as desired to a
homeomorphism which agrees with it over a given closed set of regular values. -/
theorem exists_homeomorph_dist_lt {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {F : Set Y} (hF : IsClosed F) (hFinj : ∀ y ∈ F, (f ⁻¹' {y}).Subsingleton)
    (hcount : {y | ¬ (f ⁻¹' {y}).Subsingleton}.Countable)
    (hmodel : ∀ y, ¬ (f ⁻¹' {y}).Subsingleton →
      ∃ (φ : E → E) (z : E) (r : ℝ) (a : E → X) (c : E → Y),
        IsBallMap φ ∧ IsModel φ {p : X × Y | f p.1 = p.2} y z r a c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : X ≃ₜ Y, (∀ x, dist (e x) (f x) < ε) ∧ ∀ x, f x ∈ F → e x = f x := by
  set P : Set (X × Y) := {p | f p.1 = p.2 ∧ p.2 ∈ F}
  have hP : IsFrame (f ⁻¹' F) F P :=
    { isClosed_left := hF.preimage hf
      isClosed_right := hF
      subset := fun p hp => ⟨show f p.1 ∈ F by rw [hp.1]; exact hp.2, hp.2⟩
      left_unique := fun p hp q hq e =>
        Prod.ext (hFinj p.2 hp.2 hp.1 (hq.1.trans e.symm)) e
      right_unique := fun p hp q hq e => Prod.ext e (by rw [← hp.1, ← hq.1, e]) }
  have hfib : ∀ x, {y | (x, y) ∈ {p : X × Y | f p.1 = p.2}}.Subsingleton :=
    fun x y hy y' hy' => hy.symm.trans hy'
  have h : IsState E (f ⁻¹' F) F P {p : X × Y | f p.1 = p.2} :=
    { isCompact := (isClosed_eq (hf.comp continuous_fst) continuous_snd).isCompact
      exists_right := fun x => ⟨f x, rfl⟩
      exists_left := fun y => hsurj y
      fixed := fun p hp hside => ⟨hp, hside.elim (fun h' => hp ▸ h') id⟩
      countable_left := hcount
      countable_right := countable_empty.mono fun x hx => hx (hfib x)
      model_left := hmodel
      model_right := fun x hx => absurd (hfib x) hx }
  obtain ⟨δ', hδ', hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  obtain ⟨e, he, heP⟩ := h.exists_homeomorph hP (δ := min δ' (ε / 2) / 4)
    (by positivity)
  refine ⟨e, fun x => ?_, fun x hx => heP x hx _ ⟨rfl, hx⟩⟩
  obtain ⟨⟨x', y'⟩, hq : f x' = y', hd⟩ := he x
  rw [Prod.dist_eq, max_le_iff] at hd
  subst hq
  have h1 := min_le_left δ' (ε / 2)
  have h2 := min_le_right δ' (ε / 2)
  have h3 : dist x x' < δ' := by linarith [hd.1, (lt_min hδ' (half_pos hε))]
  have h4 := hunif (a := x') (b := x) (by rwa [dist_comm])
  calc dist (e x) (f x) ≤ dist (e x) (f x') + dist (f x') (f x) := dist_triangle _ _ _
    _ < ε := by linarith [hd.2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompactSpace X] [CompactSpace Y] in
/-- A model in the graph of a map from a commuting square. -/
theorem isModel_graph {φ : E → E} {f : X → Y} {z : E} {r : ℝ} {a : E → X} {c : E → Y}
    (hr : 0 < r) (hz : z ∈ singular φ) (hsub : closedBall z r ⊆ ball 0 1)
    (ha : ContinuousOn a (over φ (closedBall z r))) (hai : InjOn a (over φ (closedBall z r)))
    (hao : IsOpen (a '' over φ (ball z r))) (hc : ContinuousOn c (closedBall z r))
    (hci : InjOn c (closedBall z r)) (hco : IsOpen (c '' ball z r))
    (hcomm : ∀ m ∈ over φ (closedBall z r), f (a m) = c (φ m))
    (hpre : f ⁻¹' (c '' closedBall z r) ⊆ a '' over φ (closedBall z r)) :
    IsModel φ {p : X × Y | f p.1 = p.2} (c z) z r a c where
  pos := hr
  mem_singular := hz
  subset := hsub
  continuousOn_a := ha
  injOn_a := hai
  isOpen_a := hao
  continuousOn_c := hc
  injOn_c := hci
  isOpen_c := hco
  center := rfl
  mem := hcomm
  eq_of_mem := by
    rintro ⟨x, y⟩ (hp : f x = y) hside
    obtain ⟨m, hm, rfl⟩ : x ∈ a '' over φ (closedBall z r) :=
      hside.elim id fun hy => hpre (show f x ∈ _ by rw [hp]; exact hy)
    exact ⟨m, hm, Prod.ext rfl (hp.symm.trans (hcomm m hm))⟩

/-- **Ball-to-ball theorem.**  A map of the closed ball onto itself, injective over the sphere,
with countably many singular values in a set without interior, is as close as desired to a
homeomorphism of the ball which agrees with it on the sphere. -/
theorem IsBallMap.exists_homeomorph_dist_lt {f : E → E} (hf : IsBallMap f) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1,
      (∀ x : closedBall (0 : E) 1, dist (e x : E) (f x) < ε) ∧
        ∀ x : closedBall (0 : E) 1, (x : E) ∈ sphere (0 : E) 1 → (e x : E) = f x := by
  let B := closedBall (0 : E) 1
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : Nonempty B := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  let F : B → B := hf.mapsTo.restrict f B B
  have hFc : Continuous F := hf.continuousOn.mapsToRestrict hf.mapsTo
  let π : E → B := Function.invFun Subtype.val
  have hπ : ∀ {u}, u ∈ B → (π u : E) = u := fun {u} hu => invFun_eq ⟨(⟨u, hu⟩ : B), rfl⟩
  have hπc : ContinuousOn π B :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((continuousOn_id (s := B)).congr fun u hu => hπ hu)
  have hπo : ∀ {O : Set E}, IsOpen O → O ⊆ B → IsOpen (π '' O) := fun {O} hO hOB => by
    have : π '' O = Subtype.val ⁻¹' O := by
      refine Subset.antisymm ?_ fun u hu => ⟨u, hu, leftInverse_invFun Subtype.val_injective u⟩
      rintro _ ⟨u, hu, rfl⟩
      change (π u : E) ∈ O
      rwa [hπ (hOB hu)]
    rw [this]
    exact hO.preimage continuous_subtype_val
  have hπi : InjOn π B := fun u hu v hv e => by rw [← hπ hu, ← hπ hv, e]
  have hfib : ∀ y : B, ¬ (F ⁻¹' {y}).Subsingleton → (y : E) ∈ singular f := fun y hy hs =>
    hy fun u hu v hv =>
      Subtype.ext (hs ⟨u.2, congrArg Subtype.val hu⟩ ⟨v.2, congrArg Subtype.val hv⟩)
  obtain ⟨e, he, heF⟩ := BallToBall.exists_homeomorph_dist_lt E (f := F) hFc
    (fun y => by
      obtain ⟨x, hx, e⟩ := hf.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩)
    (F := Subtype.val ⁻¹' sphere (0 : E) 1) (isClosed_sphere.preimage continuous_subtype_val)
    (fun y hy => not_not.1 fun hns => (mem_ball_zero_iff.1 (hf.singular_subset (hfib y hns))).ne
      (mem_sphere_zero_iff_norm.1 hy))
    ((hf.countable_singular.preimage Subtype.val_injective).mono fun y hy => hfib y hy)
    (fun y hy => by
      obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.1
        (isOpen_ball.mem_nhds (hf.singular_subset (hfib y hy)))
      have hrB : closedBall (y : E) r ⊆ B := hr'.trans ball_subset_closedBall
      refine ⟨f, y, r, π, π, hf, ?_⟩
      have := isModel_graph (f := F) hr (hfib y hy) hr' (hπc.mono inter_subset_left)
        (hπi.mono inter_subset_left)
        (hπo (hf.isOpen_over isOpen_ball (ball_subset_closedBall.trans hr')) inter_subset_left)
        (hπc.mono hrB) (hπi.mono hrB) (hπo isOpen_ball (ball_subset_closedBall.trans hrB))
        (fun m hm => Subtype.ext (by
          rw [MapsTo.val_restrict_apply, hπ hm.1, hπ (hrB hm.2)]))
        (fun x hx => by
          obtain ⟨q, hq, e⟩ := hx
          refine ⟨x, ⟨x.2, ?_⟩, leftInverse_invFun Subtype.val_injective x⟩
          change f x ∈ closedBall (y : E) r
          have e' := congrArg Subtype.val e
          rw [hπ (hrB hq)] at e'
          rwa [show f x = q from e'.symm])
      rwa [show π (y : E) = y from leftInverse_invFun Subtype.val_injective y] at this) hε
  exact ⟨e, fun x => he x, fun x hx => congrArg Subtype.val
    (heF x (show f x ∈ sphere (0 : E) 1 from (hf.sphere_iff _ x.2).2 hx))⟩

end TopologicalFour.BallToBall
