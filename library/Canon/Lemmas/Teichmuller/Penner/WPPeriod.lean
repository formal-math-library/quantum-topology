/-
One period of the strip of faces along a closed geodesic, against the two-form.
-/
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.Teichmuller.Penner.WPCutStrip
import Canon.Lemmas.Teichmuller.Penner.WPFlipForm
import Canon.Lemmas.Teichmuller.Penner.WPGlobal
import Canon.Lemmas.Teichmuller.Penner.WPShift

/-!
# The twist along a closed geodesic paired by the two-form

A deck element `g` moves a cut forward and so permutes the crossing edges by a shift of finitely
many steps.  The twist along all translates of the cut varies an edge by one term for every
crossing of the period over that edge, so the two-form of the triangulation, evaluated on the
twist and on any equivariant variation, is the sum over the faces of one period, which telescopes
to the trace of `g⁻¹ A δg`.
-/

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι} {L : Set C}

/-- A deck element keeping the cut carries crossing edges to crossing edges. -/
theorem IsCutCrossing.smul {h : G} (hh : ∀ c, h • c ∈ L ↔ c ∈ L) {e : C × C}
    (he : T.IsCutCrossing L e) : T.IsCutCrossing L (h • e) :=
  ⟨(hh _).2 he.1, fun H => he.2.1 ((hh _).1 H), (T.isEdge_smul_iff h).2 he.2.2⟩

/-- A deck element keeping the cut carries steps to steps. -/
theorem IsStep.smul {h : G} (hh : ∀ c, h • c ∈ L ↔ c ∈ L) {e f : C × C} (hs : T.IsStep L e f) :
    T.IsStep L (h • e) (h • f) := by
  have := T.isFareyAction
  obtain ⟨z, hz, h1, h2, rfl⟩ := hs
  refine ⟨h • z, (sbtw_smul_iff h).2 hz, (T.isEdge_smul_iff h).2 h1, (T.isEdge_smul_iff h).2 h2, ?_⟩
  by_cases hzL : z ∈ L
  · rw [if_pos hzL, if_pos ((hh z).2 hzL)]; rfl
  · rw [if_neg hzL, if_neg fun H => hzL ((hh z).1 H)]; rfl

/-- A deck element exchanges the ends of no edge. -/
theorem eq_of_smul_swap (T : IdealTriangulation G p cusp ι) {h : G} {a b : C} (h₁ : h • a = b)
    (h₂ : h • b = a) : a = b := by
  by_contra hne
  have h2 : h ^ 2 = 1 := T.eq_one_of_smul_eq _ a b hne
    (by rw [pow_two, mul_smul, h₁, h₂]) (by rw [pow_two, mul_smul, h₂, h₁])
  rw [T.eq_one_of_pow_eq_one h 2 two_ne_zero h2, one_smul] at h₁
  exact hne h₁

/-- **The period.**  The strip is one sequence of steps repeated by `g`, and every crossing edge is
the translate of exactly one of the first `N` by a power of `g`. -/
theorem exists_period (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (hL : ∀ a ∈ L, ∀ b ∈ L, ∀ x ∉ L, ∀ y ∉ L, ¬ Crosses s(a, b) s(x, y)) {g : G} (hg1 : g ≠ 1)
    (hg : ∀ c, g • c ∈ L ↔ c ∈ L) {e₀ : C × C} (he₀ : T.IsCutCrossing L e₀)
    (hfwd : IsAhead e₀ (g • e₀)) :
    ∃ (N : ℕ) (e : ℕ → C × C), 0 < N ∧ (∀ n, T.IsCutCrossing L (e n)) ∧
      (∀ n, T.IsStep L (e n) (e (n + 1))) ∧ (∀ n, e (n + N) = g • e n) ∧
      (∀ f, T.IsCutCrossing L f → ∃ k < N, ∃ m : ℤ, f = g ^ m • e k) ∧
      ∀ j < N, ∀ k < N, ∀ m : ℤ, g ^ m • e j = e k → j = k := by
  classical
  let σ : C × C → C × C := fun e => if h : ∃ f, T.IsStep L e f then h.choose else e
  have hσ : ∀ e, T.IsCutCrossing L e → T.IsStep L e (σ e) := fun e he => by
    have h := exists_isStep hin he
    simp only [σ, dif_pos h]
    exact h.choose_spec
  set e : ℕ → C × C := fun n => σ^[n] e₀ with hedef
  have hsucc : ∀ n, e (n + 1) = σ (e n) := fun n => Function.iterate_succ_apply' σ n e₀
  have hc : ∀ n, T.IsCutCrossing L (e n) := fun n => by
    induction n with
    | zero => exact he₀
    | succ n ih => rw [hsucc]; exact (hσ _ ih).isCutCrossing ih
  have hst : ∀ n, T.IsStep L (e n) (e (n + 1)) := fun n => by rw [hsucc]; exact hσ _ (hc n)
  have hchain : ∀ f, Relation.ReflTransGen (T.IsStep L) e₀ f → ∃ n, e n = f := fun f h => by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨n, rfl⟩ := ih
      exact ⟨n + 1, isStep_right_unique (hst n) hs⟩
  have hahead : ∀ f, T.IsCutCrossing L f → IsAhead e₀ f → ∃ n, e n = f := fun f hf h =>
    hchain f (reflTransGen_isStep_of_isAhead hL hin he₀ hf h)
  obtain ⟨N, hN⟩ := hahead _ (he₀.smul hg) hfwd
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · have h0 : e₀ = g • e₀ := hN
      exact absurd (T.eq_one_of_smul_eq g _ _ he₀.2.2.ne (congrArg Prod.fst h0).symm
        (congrArg Prod.snd h0).symm) hg1
    · exact h
  have hper : ∀ n, e (n + N) = g • e n := fun n => by
    induction n with
    | zero => rw [Nat.zero_add]; exact hN
    | succ n ih =>
      refine isStep_right_unique (?_ : T.IsStep L (e (n + N)) _) (ih ▸ (hst n).smul hg)
      rw [Nat.succ_add]
      exact hst (n + N)
  have hpow : ∀ m n, e (n + m * N) = g ^ m • e n := fun m n => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ← ih, ← hper, add_mul, one_mul, ← add_assoc]
  have hah : ∀ n d, IsAhead (e n) (e (n + d + 1)) ∧ e n ≠ e (n + d + 1) := fun n d => by
    induction d with
    | zero =>
      obtain ⟨h1, h2, -⟩ := (hst n).isAhead hL (hc n) (hc n)
      exact ⟨h2, h1⟩
    | succ d ih =>
      obtain ⟨h1, h2, -⟩ := (hst (n + d + 1)).isAhead hL (hc _) (hc n)
      refine ⟨isAhead_trans hL (hc _) (hc _) (hc _) ih.1 h2, fun he => h1 ?_⟩
      refine isAhead_antisymm hL (hc _) (hc _) h2 ?_
      rw [show n + d + 1 + 1 = n + (d + 1) + 1 by ring, ← he]
      exact ih.1
  have hinj : Function.Injective e := fun a b hab => by
    rcases lt_trichotomy a b with h | h | h
    · obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
      exact absurd hab (hah a d).2
    · exact h
    · obtain ⟨d, rfl⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
      exact absurd hab.symm (hah b d).2
  refine ⟨N, e, hN0, hc, hst, hper, fun f hf => ?_, fun j hj k hk m hm => ?_⟩
  · have key : ∀ n, ∃ k < N, ∃ m : ℤ, e n = g ^ m • e k := fun n =>
      ⟨n % N, Nat.mod_lt _ hN0, (n / N : ℕ), by
        rw [zpow_natCast, ← hpow, Nat.mod_add_div']⟩
    rcases isAhead_or_isAhead hL he₀ hf with h | h
    · obtain ⟨n, rfl⟩ := hahead f hf h
      exact key n
    · have hback : ∀ f', Relation.ReflTransGen (T.IsStep L) f' e₀ → T.IsCutCrossing L f' →
          ∃ M n, g ^ M • f' = e n := fun f' h => by
        induction h using Relation.ReflTransGen.head_induction_on with
        | refl => exact fun _ => ⟨0, 0, by rw [pow_zero, one_smul]; rfl⟩
        | head hs _ ih =>
          intro hf'
          obtain ⟨M, n, hn⟩ := ih (hs.isCutCrossing hf')
          have hgM : ∀ M : ℕ, ∀ c, g ^ M • c ∈ L ↔ c ∈ L := fun M => by
            induction M with
            | zero => simp
            | succ M ih' => exact fun c => by rw [pow_succ', mul_smul, hg, ih']
          refine ⟨M + 1, n + N - 1, ?_⟩
          refine isStep_left_unique (hf'.smul (hgM _)) (hc _) (hs.smul (hgM _)) ?_
          rw [pow_succ', mul_smul, hn, ← hper, show n + N = n + N - 1 + 1 by omega]
          exact hst _
      obtain ⟨M, n, hn⟩ := hback f (reflTransGen_isStep_of_isAhead hL hin hf he₀ h) hf
      obtain ⟨k, hk, m, hm⟩ := key n
      refine ⟨k, hk, -(M : ℤ) + m, ?_⟩
      rw [zpow_add, mul_smul, ← hm, ← hn, zpow_neg, zpow_natCast, inv_smul_smul]
  · rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, ← hpow] at hm
      have := hinj hm
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using this
      · have := Nat.le_mul_of_pos_left N hn
        omega
    · rw [zpow_neg, inv_smul_eq_iff, zpow_natCast, ← hpow] at hm
      have := hinj hm
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using this
      · have := Nat.le_mul_of_pos_left N hn
        omega

end FareySet.IdealTriangulation

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation

variable {K : Type*} [Field K] {F ι : Type*} [Fintype F]
  {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {P : Type*} [MulAction G P]

/-- **The twist against the length.**  The two-form evaluated on the infinitesimal twist along the
translates of the axis `k₀` of `g` and on an equivariant variation is the trace of `g⁻¹ A δg`. -/
theorem sideForm_twist_eq {T : FareySet.IdealTriangulation G p cusp ι} {side : F → Fin 3 → ι}
    (hlo : LiesOver G T.label side) (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    {u δu : C → Fin 2 → K} (hu : ∀ a b, a ≠ b → det (of ![u a, u b]) ≠ 0)
    {ρ δρ : G → Matrix (Fin 2) (Fin 2) K} (hρ : ∀ h, (ρ h).det = 1)
    (hequiv : ∀ h c, ∃ s : K, s ≠ 0 ∧ u (h • c) = s • (ρ h *ᵥ u c) ∧
      δu (h • c) = s • (δρ h *ᵥ u c + ρ h *ᵥ δu c))
    {A : P → Matrix (Fin 2) (Fin 2) K} {left : P → C → Prop} (hA₀ : ∀ k, A k 0 0 + A k 1 1 = 0)
    (hA : ∀ (h : G) k, A (h • k) = ρ h * A k * (ρ h).adjugate)
    (hleft : ∀ (h : G) k x, left (h • k) (h • x) ↔ left k x)
    (hfin : ∀ x y : C, {k | ¬(left k x ↔ left k y)}.Finite) {k₀ : P}
    (htrans : ∀ k, ∃ h : G, h • k₀ = k) {g : G} (hg1 : g ≠ 1)
    (hstab : ∀ h : G, h • k₀ = k₀ ↔ ∃ m : ℤ, g ^ m = h)
    (hL : ∀ a b x y, left k₀ a → left k₀ b → ¬ left k₀ x → ¬ left k₀ y →
      ¬ Crosses s(a, b) s(x, y))
    {e₀ : C × C} (he₀ : T.IsCutCrossing {c | left k₀ c} e₀) (hfwd : IsAhead e₀ (g • e₀))
    (b₀ : C) {X Y : ι → K} (hX : IsEdgeVariation T u (fun c => shift A left b₀ c *ᵥ u c) X)
    (hY : IsEdgeVariation T u δu Y) :
    sideForm side X Y = Matrix.trace ((ρ g).adjugate * A k₀ * δρ g) := by
  classical
  have := T.isFareyAction
  set L : Set C := {c | left k₀ c} with hLdef
  have hkeep : ∀ m : ℤ, ∀ c, g ^ m • c ∈ L ↔ c ∈ L := fun m c => by
    have h0 : g ^ m • k₀ = k₀ := (hstab _).2 ⟨m, rfl⟩
    have h := hleft (g ^ m) k₀ c
    rwa [h0] at h
  have hg : ∀ c, g • c ∈ L ↔ c ∈ L := fun c => by simpa using hkeep 1 c
  have hL' : ∀ a ∈ L, ∀ b ∈ L, ∀ x ∉ L, ∀ y ∉ L, ¬ Crosses s(a, b) s(x, y) :=
    fun a ha b hb x hx y hy => hL a b x y ha hb hx hy
  obtain ⟨N, e, hN, hc, hst, hper, hall, huniq⟩ := exists_period hin hL' hg1 hg he₀ hfwd
  have hnz : NeZero N := ⟨hN.ne'⟩
  choose z hz hz1 hz2 hzf using hst
  have hcor : ∀ n, IsCorner T.label (e n).1 (e n).2 (z n) := fun n =>
    ⟨hz n, (hc n).2.2, T.isEdge_comm.1 (hz2 n), T.isEdge_comm.1 (hz1 n)⟩
  have rot : ∀ {v x y : C}, IsCorner T.label v x y → IsCorner T.label x y v :=
    fun ⟨o, p, q, r⟩ => ⟨sbtw_cyclic_left o, q, r, p⟩
  obtain ⟨π, h1, h2, h3, h4⟩ := id hlo
  have hrot3 : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 2 + 1 = j ∧ j + 1 + 2 = j ∧
      j + 2 + 2 = j + 1 := by decide
  -- the two sides of a step and the labels
  have hp1 : ∀ n, π ((e n).2, z n, (e n).1) =
      ((π ((e n).1, (e n).2, z n)).1, (π ((e n).1, (e n).2, z n)).2 + 1) := fun n =>
    h2 _ _ _ (hcor n)
  have hp2 : ∀ n, π (z n, (e n).1, (e n).2) =
      ((π ((e n).1, (e n).2, z n)).1, (π ((e n).1, (e n).2, z n)).2 + 2) := fun n => by
    rw [h2 _ _ _ (rot (hcor n)), hp1 n]
    simp [(hrot3 _).1]
  let w : F × Fin 3 → K := fun s => Y (side s.1 (s.2 + 1)) - Y (side s.1 (s.2 + 2))
  let xw : ℕ → K := fun n => det (of ![A k₀ *ᵥ u (e n).1, u (e n).2]) / det (of ![u (e n).1, u (e n).2])
  let FP : ℕ → K := fun n =>
    framePairing (A k₀) (u (e n).1) (u (e n).2) (δu (e n).1) (δu (e n).2)
  let inn : ℕ → F × Fin 3 := fun n => π ((e n).1, (e n).2, z n)
  let out : ℕ → F × Fin 3 := fun n =>
    if z n ∈ L then π ((e n).2, z n, (e n).1) else π (z n, (e n).1, (e n).2)
  -- the corner on the far side of the next edge
  have hnext : ∀ n, ∃ y, IsCorner T.label (e (n + 1)).2 (e (n + 1)).1 y ∧
      π ((e (n + 1)).2, (e (n + 1)).1, y) = out n := fun n => by
    simp only [out]
    by_cases hzL : z n ∈ L
    · rw [hzf n, if_pos hzL, if_pos hzL]
      exact ⟨(e n).1, rot (hcor n), rfl⟩
    · rw [hzf n, if_neg hzL, if_neg hzL]
      exact ⟨(e n).2, rot (rot (hcor n)), rfl⟩
  have hlab : ∀ n, T.label s((e n).1, (e n).2) = some (side (inn n).1 (inn n).2) := fun n =>
    h1 _ _ _ (hcor n)
  have hout : ∀ n, side (out n).1 (out n).2 = side (inn (n + 1)).1 (inn (n + 1)).2 := fun n => by
    obtain ⟨y, hy, hπ⟩ := hnext n
    have h := h1 _ _ _ hy
    rw [hπ, Sym2.eq_swap, hlab] at h
    exact (Option.some.inj h).symm
  have hsw : ∀ a b δa δb : Fin 2 → K, dlogDet a b δa δb = dlogDet b a δb δa := fun a b δa δb => by
    simp only [dlogDet, det_pair]
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  -- each step is one difference of frame pairings
  have hstep : ∀ n, xw n * w (inn n) + xw (n + 1) * w (out n) = FP (n + 1) - FP n := fun n => by
    have l0 := hY _ _ _ (h1 _ _ _ (hcor n))
    have l1 := hY _ _ _ (h1 _ _ _ (rot (hcor n)))
    have l2 := hY _ _ _ (h1 _ _ _ (rot (rot (hcor n))))
    rw [hp1 n] at l1
    rw [hp2 n] at l2
    have d := hu _ _ (hc n).2.2.ne
    have d1 := hu _ _ (hz1 n).ne
    have d2 := hu _ _ (hz2 n).ne
    by_cases hzL : z n ∈ L
    · have hf : e (n + 1) = (z n, (e n).2) := by rw [hzf n, if_pos hzL]
      have d3 : det (of ![u (z n), u (e n).1]) ≠ 0 := hu _ _ (T.isEdge_comm.1 (hz1 n)).ne
      have key := twist_pairing_keep_right (hA₀ k₀) (δu (e n).1) (δu (z n)) (δu (e n).2) d d2 d3
      simp only [xw, FP, w, inn, out, if_pos hzL, hp1 n, hf, (hrot3 _).1, (hrot3 _).2.2.1]
      rw [l0, l1, l2, hsw (u (e n).2) (u (z n))]
      simp only [dlogDet] at key ⊢
      exact key
    · have hf : e (n + 1) = ((e n).1, z n) := by rw [hzf n, if_neg hzL]
      have d3 : det (of ![u (e n).2, u (z n)]) ≠ 0 := hu _ _ (T.isEdge_comm.1 (hz2 n)).ne
      have key := twist_pairing_keep_left (hA₀ k₀) (δu (e n).1) (δu (e n).2) (δu (z n)) d d1 d3
      simp only [xw, FP, w, inn, out, if_neg hzL, hp2 n, hf, (hrot3 _).2.1, (hrot3 _).2.2.2]
      rw [l0, l1, l2, hsw (u (z n)) (u (e n).1)]
      simp only [dlogDet] at key ⊢
      exact key
  -- moving an axis and an edge together keeps the term
  have hmove : ∀ (h : G) k a b, det (of ![A (h • k) *ᵥ u (h • a), u (h • b)]) /
      det (of ![u (h • a), u (h • b)]) = det (of ![A k *ᵥ u a, u b]) / det (of ![u a, u b]) := by
    intro h k a b
    obtain ⟨s, hs, ea, -⟩ := hequiv h a
    obtain ⟨t, ht, eb, -⟩ := hequiv h b
    have e1 : A (h • k) *ᵥ u (h • a) = s • (ρ h *ᵥ (A k *ᵥ u a)) := by
      rw [ea, hA, mulVec_smul, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
        Matrix.adjugate_mul, hρ, one_smul, Matrix.mul_one]
    have sm : ∀ (s t : K) (v v' : Fin 2 → K),
        det (of ![s • v, t • v']) = s * t * det (of ![v, v']) := fun s t v v' => by
      simp only [det_pair, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, ea, eb, sm, sm, det_mulVec_pair, det_mulVec_pair, hρ, one_mul, one_mul,
      mul_div_mul_left _ _ (mul_ne_zero hs ht)]
  have hg' : g • k₀ = k₀ := (hstab g).2 ⟨1, zpow_one g⟩
  have hxper : ∀ n, xw (n + N) = xw n := fun n => by
    have h := hmove g k₀ (e n).1 (e n).2
    rw [hg'] at h
    simp only [xw, hper n]
    exact h
  have hinnper : ∀ n, inn (n + N) = inn n := fun n => by
    have hz' : z (n + N) = g • z n := by
      refine T.face_unique (x := (e (n + N)).2) (y := (e (n + N)).1) ?_ ?_ ?_ ?_ ?_ ?_
      · exact sbtw_cyclic_left (hz _)
      · rw [hper]; exact sbtw_cyclic_left ((sbtw_smul_iff g).2 (hz n))
      · exact T.isEdge_comm.1 (hz2 _)
      · exact T.isEdge_comm.1 (hz1 _)
      · rw [hper]; exact (T.isEdge_smul_iff g).2 (T.isEdge_comm.1 (hz2 n))
      · rw [hper]; exact (T.isEdge_smul_iff g).2 (T.isEdge_comm.1 (hz1 n))
    refine ((h4 _ _ _ _ _ _ (hcor n) (hcor (n + N))).2 ⟨g, ?_⟩).symm
    rw [hper, hz']; rfl
  have hrot : ∀ k : Fin N, (finRotate N k).1 = if k.1 + 1 = N then 0 else k.1 + 1 := fun k => by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := k.2; omega)
  have hxnext : ∀ k : Fin N, xw (k.1 + 1) = xw (finRotate N k).1 := fun k => by
    rw [hrot]
    split_ifs with h
    · simpa [h] using hxper 0
    · rfl
  have hinext : ∀ k : Fin N, inn (k.1 + 1) = inn (finRotate N k).1 := fun k => by
    rw [hrot]
    split_ifs with h
    · simpa [h] using hinnper 0
    · rfl
  let ed : Fin N → ι := fun k => side (inn k).1 (inn k).2
  -- the variation of an edge is the sum of its crossings
  have hXsum : ∀ i, X i = ∑ k : Fin N, if ed k = i then xw k else 0 := by
    intro i
    obtain ⟨ee, hee⟩ := T.exists_label_eq i
    induction ee using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := (T.isEdge_of_label_eq_some hee).ne
      choose H hH using fun k : {k : Fin N // ed k = i} =>
        T.exists_smul_eq _ _ i ((hlab k.1).trans (congrArg some k.2)) hee
      have hHab : ∀ k : {k : Fin N // ed k = i},
          (H k • (e k.1).1 = a ∧ H k • (e k.1).2 = b) ∨
            (H k • (e k.1).1 = b ∧ H k • (e k.1).2 = a) := fun k => by
        simpa [Sym2.eq_iff] using hH k
      let pk : {k : Fin N // ed k = i} → P := fun k => H k • k₀
      have hpinj : Function.Injective pk := by
        intro k j hkj
        have h0 : ((H j)⁻¹ * H k) • k₀ = k₀ := by
          rw [mul_smul]
          exact inv_smul_eq_iff.2 hkj
        obtain ⟨m, hm⟩ := (hstab _).1 h0
        have hk := hc k.1
        have hj := hc j.1
        have hmk : ∀ c, ((H j)⁻¹ * H k) • c ∈ L ↔ c ∈ L := hm ▸ hkeep m
        have hk' := hk.smul hmk
        have hq : g ^ m • e k.1 = e j.1 := by
          rw [hm]
          rcases hHab k with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hHab j with ⟨r, s⟩ | ⟨r, s⟩
          · exact Prod.ext (by simp [mul_smul, p, inv_smul_eq_iff, r])
              (by simp [mul_smul, q, inv_smul_eq_iff, s])
          · exfalso
            refine hj.2.1 ?_
            have : ((H j)⁻¹ * H k) • (e k.1).1 = (e j.1).2 := by
              simp [mul_smul, p, inv_smul_eq_iff, s]
            exact this ▸ (hmk _).2 hk.1
          · exfalso
            refine hj.2.1 ?_
            have : ((H j)⁻¹ * H k) • (e k.1).1 = (e j.1).2 := by
              simp [mul_smul, p, inv_smul_eq_iff, s]
            exact this ▸ (hmk _).2 hk.1
          · exact Prod.ext (by simp [mul_smul, p, inv_smul_eq_iff, r])
              (by simp [mul_smul, q, inv_smul_eq_iff, s])
        exact Subtype.ext (Fin.ext (huniq _ k.1.2 _ j.1.2 m hq))
      have hterm : ∀ k, crossSign (K := K) left (pk k) b a *
          det (of ![A (pk k) *ᵥ u a, u b]) / det (of ![u a, u b]) = xw k.1 := by
        intro k
        have hk := hc k.1
        have hl : left (pk k) (H k • (e k.1).1) := (hleft _ _ _).2 hk.1
        have hr : ¬ left (pk k) (H k • (e k.1).2) := fun h => hk.2.1 ((hleft _ _ _).1 h)
        have hv := hmove (H k) k₀ (e k.1).1 (e k.1).2
        rcases hHab k with ⟨p, q⟩ | ⟨p, q⟩
        · rw [p, q] at hv; rw [p] at hl; rw [q] at hr
          rw [crossSign, if_pos hl, if_neg hr, sub_zero, one_mul]
          exact hv
        · rw [p, q] at hv; rw [p] at hl; rw [q] at hr
          rw [crossSign, if_neg hr, if_pos hl, zero_sub, neg_one_mul]
          have h := det_mulVec_add_det_mulVec (hA₀ (pk k)) (u a) (u b)
          refine Eq.trans ?_ hv
          simp only [pk, det_pair] at h ⊢
          rw [show u b 0 * u a 1 - u b 1 * u a 0 = -(u a 0 * u b 1 - u a 1 * u b 0) by ring,
            div_neg, ← neg_div]
          congr 1
          linear_combination -h
      have hsupp : (Function.support fun k => crossSign (K := K) left k b a • A k) ⊆
          ↑(Finset.univ.image pk) := by
        intro k hk
        have hsep : ¬(left k a ↔ left k b) := fun h => hk (by simp [crossSign, h])
        obtain ⟨h, rfl⟩ := htrans k
        have hla : ∀ x, left (h • k₀) x ↔ h⁻¹ • x ∈ L := fun x => by
          conv_lhs => rw [← smul_inv_smul h x]
          exact hleft _ _ _
        rw [hla, hla] at hsep
        obtain ⟨f, hf, hfab⟩ : ∃ f, T.IsCutCrossing L f ∧ s(h • f.1, h • f.2) = s(a, b) := by
          have he : T.IsEdge s(h⁻¹ • a, h⁻¹ • b) :=
            (T.isEdge_smul_iff _).2 (T.isEdge_of_label_eq_some hee)
          by_cases ha : h⁻¹ • a ∈ L
          · exact ⟨(h⁻¹ • a, h⁻¹ • b), ⟨ha, fun hb => hsep ⟨fun _ => hb, fun _ => ha⟩, he⟩,
              by simp⟩
          · exact ⟨(h⁻¹ • b, h⁻¹ • a), ⟨Classical.byContradiction fun hb =>
              hsep ⟨fun x => absurd x ha, fun x => absurd x hb⟩, ha, T.isEdge_comm.1 he⟩,
              by simp [Sym2.eq_swap]⟩
        obtain ⟨k, hk', m, rfl⟩ := hall f hf
        have hi : ed ⟨k, hk'⟩ = i := by
          have := T.label_smul (h * g ^ m) s((e k).1, (e k).2)
          rw [Sym2.map_mk, mul_smul, mul_smul] at this
          rw [show s(h • g ^ m • (e k).1, h • g ^ m • (e k).2) = s(a, b) from hfab, hee, hlab] at this
          exact (Option.some.inj this).symm
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
        refine ⟨⟨⟨k, hk'⟩, hi⟩, ?_⟩
        have hH' : s(H ⟨⟨k, hk'⟩, hi⟩ • (e k).1, H ⟨⟨k, hk'⟩, hi⟩ • (e k).2) =
            s((h * g ^ m) • (e k).1, (h * g ^ m) • (e k).2) := by
          have := hH ⟨⟨k, hk'⟩, hi⟩
          rw [Sym2.map_mk] at this
          rw [mul_smul, mul_smul]
          exact this.trans hfab.symm
        have hne := (hc k).2.2.ne
        have : H ⟨⟨k, hk'⟩, hi⟩ = h * g ^ m := by
          rcases Sym2.eq_iff.1 hH' with ⟨p, q⟩ | ⟨p, q⟩
          · refine inv_mul_eq_one.1 (T.eq_one_of_smul_eq _ _ _ hne ?_ ?_)
            · rw [mul_smul, ← p, inv_smul_smul]
            · rw [mul_smul, ← q, inv_smul_smul]
          · exact absurd (T.eq_of_smul_swap
              (h := (H ⟨⟨k, hk'⟩, hi⟩)⁻¹ * (h * g ^ m)) (a := (e k).1) (b := (e k).2)
              (by rw [mul_smul, ← q, inv_smul_smul])
              (by rw [mul_smul, ← p, inv_smul_smul])) hne
        show H _ • k₀ = h • k₀
        rw [this, mul_smul, (hstab _).2 ⟨m, rfl⟩]
      rw [hX a b i hee]
      show dlogDet (u a) (u b) (shift A left b₀ a *ᵥ u a) (shift A left b₀ b *ᵥ u b) = _
      rw [dlogDet, det_shift_mulVec_add A left hA₀ hfin, shift,
        finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun _ _ _ _ h => hpinj h,
        ← Finset.sum_filter, Finset.sum_subtype (p := fun k => ed k = i) _ (fun k => by simp)]
      rw [show ((∑ k, crossSign (K := K) left (pk k) b a • A (pk k)) *ᵥ u a) =
        ∑ k, crossSign (K := K) left (pk k) b a • (A (pk k) *ᵥ u a) by
          simp [Matrix.sum_mulVec, Matrix.smul_mulVec]]
      simp only [← hterm, det_pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
  -- regroup
  rw [sideForm, sum_cyclic_eq_sum_sides (fun s => side s.1 s.2) X Y]
  simp only [hXsum]
  rw [sum_sides_eq_sum_segments (fun s : F × Fin 3 => side s.1 s.2) w (fun k => xw k.1) ed
    (finRotate N) (fun k => inn k.1) (fun k => out k.1) (fun k => rfl) (fun k => ?_) (fun k => ?_)
    (fun k s hs => ?_)]
  · calc ∑ k : Fin N, (xw k.1 * w (inn k.1) + xw (finRotate N k).1 * w (out k.1))
        = ∑ k : Fin N, (FP (k.1 + 1) - FP k.1) :=
          Finset.sum_congr rfl fun k _ => by rw [← hxnext k]; exact hstep k
      _ = ∑ k ∈ Finset.range N, (FP (k + 1) - FP k) :=
          Fin.sum_univ_eq_sum_range (fun k => FP (k + 1) - FP k) N
      _ = _ := by
        obtain ⟨s, hs, ul, dl⟩ := hequiv g (e 0).1
        obtain ⟨t, ht, ur, dr⟩ := hequiv g (e 0).2
        have hN0 := hper 0
        rw [Nat.zero_add] at hN0
        refine sum_twist_pairing_eq (hρ g) ?_ (δρ g) N (fun n => u (e n).1) (fun n => u (e n).2)
          (fun n => δu (e n).1) (fun n => δu (e n).2) _ hs ht (hu _ _ (hc 0).2.2.ne)
          ?_ ?_ ?_ ?_ fun i _ => rfl
        · have h := hA g k₀
          rw [hg'] at h
          conv_lhs => rw [h]
          rw [Matrix.mul_assoc, Matrix.adjugate_mul, hρ, one_smul, Matrix.mul_one]
        all_goals simp only [hN0, Prod.smul_fst, Prod.smul_snd]
        exacts [ul, ur, dl, dr]
  · rw [hout]
    exact congrArg (fun s : F × Fin 3 => side s.1 s.2) (hinext k)
  · rw [← hinext k]
    obtain ⟨y, hy, hπ⟩ := hnext k
    intro hEq
    obtain ⟨h, hh⟩ := (h4 _ _ _ _ _ _ hy (hcor (k.1 + 1))).1 (hπ.trans hEq)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hh
    exact (hc (k.1 + 1)).2.2.ne (T.eq_of_smul_swap hh.2.1 hh.1)
  · rw [← hinext k]
    obtain ⟨v, x, y, hvxy, rfl⟩ := h3 s
    obtain ⟨y', hy', hπ⟩ := hnext k
    have hed : ed (finRotate N k) = side (inn (k.1 + 1)).1 (inn (k.1 + 1)).2 :=
      congrArg (fun s : F × Fin 3 => side s.1 s.2) (hinext k).symm
    obtain ⟨h, hh⟩ := T.exists_smul_eq _ _ _ ((h1 _ _ _ hvxy).trans (congrArg some (hs.trans hed)))
      (hlab (k.1 + 1))
    rw [Sym2.map_mk, Sym2.eq_iff] at hh
    have hsm : IsCorner T.label (h • v) (h • x) (h • y) :=
      ⟨(sbtw_smul_iff h).2 hvxy.1, (T.isEdge_smul_iff h).2 hvxy.2.1,
        (T.isEdge_smul_iff h).2 hvxy.2.2.1, (T.isEdge_smul_iff h).2 hvxy.2.2.2⟩
    have face : ∀ {v x y y' : C}, IsCorner T.label v x y → IsCorner T.label v x y' → y = y' :=
      fun ⟨a, _, c, d⟩ ⟨a', _, c', d'⟩ => T.face_unique (sbtw_cyclic_left a) (sbtw_cyclic_left a')
        c d c' d'
    rcases hh with ⟨p, q⟩ | ⟨p, q⟩
    · rw [p, q] at hsm
      have hy := face hsm (hcor _)
      exact Or.inr ((h4 _ _ _ _ _ _ hvxy (hcor _)).2 ⟨h, by rw [← hy, ← p, ← q]; rfl⟩)
    · rw [p, q] at hsm
      have hy := face hsm hy'
      refine Or.inl (Eq.trans ?_ hπ)
      exact (h4 _ _ _ _ _ _ hvxy hy').2 ⟨h, by rw [← hy, ← p, ← q]; rfl⟩

end Teichmuller.Penner
