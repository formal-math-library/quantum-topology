/-
The value of a vertex with its edges ending on a wall in positive order.
-/
import Canon.Lemmas.Skein.SLnCut.VertexStar
import Canon.Lemmas.Skein.SLnCut.StarValue
import Canon.Lemmas.Skein.SLnCut.Nest
import Canon.Lemmas.Skein.SLnCut.ParallelExchange

/-!
# A vertex at a wall in positive order

Exchanging neighbouring heights next to the wall one after the other turns positive order into
negative order, so the web is the coefficient of the vertex relation times the web without it.

## Main results

* `Skein.WallTangle.isNestable_spreadStar`: the edges are level legs next to the wall.
* `Skein.WallTangle.IsBase.mk_plug_spread_perm`: the value for any order of the heights.
* `Skein.WallTangle.IsBase.mk_plug_spread_pos`: the value in positive order.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture Garside.Perm

/-- The sub-box next to the wall in which spread edges are level. -/
def starBox : SubBox where
  lam := 1 / 12
  mu := 1
  nu := 1
  y₀ := 0
  h₀ := 0
  lam_pos := by norm_num
  mu_pos := one_pos
  nu_pos := one_pos
  lam_lt := by norm_num
  mu_le := by norm_num
  nu_le := by norm_num

variable {n m : ℕ}

/-- The curves of the spread star in terms of depth. -/
theorem pos_spreadStar (b : Bool) (h : Fin n → ℝ) (st : Fin n → Fin n) (a : Fin n) (τ : ℝ) :
    (spreadStar n b h st).pos (.inr a) τ = spreadCurve n h a (1 - depth (!b) τ) := by
  show spreadCurve n h a (depth b τ) = _
  cases b <;> simp [depth]

/-- Next to the wall a spread star consists of level legs. -/
theorem isNestable_spreadStar {side : Fin 0 → Bool} {b : Bool} {h : Fin n → ℝ}
    (hh : ∀ a, |h a| ≤ 3) (st : Fin n → Fin n) :
    IsNestable side (spreadStar n b h st) starBox (fun a => (.inr a, !b)) (fun _ => 1 / 3)
      (fun a => -strandPos n a) h where
  inner _ := trivial
  injective a a' he := by simpa using he
  eta_pos _ := by norm_num
  eta_lt _ := by norm_num
  line_le a := by
    rw [abs_neg]
    exact (abs_strandPos_lt_one a).le.trans (by norm_num)
  height_le := hh
  near a τ hτ hd := by
    refine ⟨?_, rfl⟩
    rw [pos_spreadStar]
    change depth (!b) τ ≤ 1 / 3 at hd
    set d := depth (!b) τ
    refine Prod.ext ?_ ?_
    · ext l
      fin_cases l
      · show 1 * (1 - (1 - d)) = 1 / 12 * (4 * (d / (1 / 3)))
        ring
      · show 0 + -strandPos n a * fan (2 * (1 - d)) =
          0 + 1 * (-strandPos n a + (-strandPos n a - -strandPos n a) * smoothTransition _)
        rw [fan_of_one_le (by linarith)]
        ring
    · show h a * smoothTransition (5 / 2 - 12 * (1 - (1 - d))) =
        0 + 1 * (h a * smoothTransition (5 / 2 - 4 * (d / (1 / 3))))
      ring_nf
  far := by
    rintro (i | a) τ _ x hx he
    · exact i.elim0
    refine ⟨a, !b, rfl, ?_⟩
    rw [pos_spreadStar] at he
    have h0 : 1 * (1 - (1 - depth (!b) τ)) = 1 / 12 * x.1 0 := congrArg (fun z => z.1 0) he
    have := (abs_le.1 (hx.2.1 0)).2
    linarith
  wall := by
    rintro ⟨i | a, e⟩ - h0
    · exact i.elim0
    refine ⟨a, Prod.ext rfl ?_⟩
    rcases Bool.eq_or_eq_not e b with rfl | rfl
    · exfalso
      rw [Data.endPos, pos_spreadStar] at h0
      have h1 : 1 * (1 - (1 - depth (!e) (endTime e))) = 0 := h0
      cases e <;> norm_num [depth, endTime] at h1
    · rfl

/-- Spread stars agree off the vertex. -/
theorem spreadStar_eq_off (b : Bool) (h h' : Fin n → ℝ) (st st' : Fin n → Fin n)
    (x : Fin 0 ⊕ Fin n) (τ : ℝ)
    (hτ : ∀ i e, ((Sum.inr i : Fin 0 ⊕ Fin n), !b) = (x, e) → (1 / 3 : ℝ) ≤ depth e τ) :
    (spreadStar n b h st).pos x τ = (spreadStar n b h' st').pos x τ ∧
      (spreadStar n b h st).framing x τ = (spreadStar n b h' st').framing x τ := by
  rcases x with i | a
  · exact i.elim0
  refine ⟨?_, rfl⟩
  have hd := hτ a (!b) rfl
  rw [pos_spreadStar, pos_spreadStar]
  refine Prod.ext rfl ?_
  show h a * spreadProfile _ = h' a * spreadProfile _
  rw [spreadProfile, smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin 0 → Fin nE × Bool} {δ : Fin 0 → ℝ} {line : Fin 0 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- One exchange: if of two edges with consecutive heights the upper one is on the lower line, the
web is expanded over the webs with the two heights exchanged. -/
theorem IsBase.mk_plug_spread_step (hB : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {b : Bool} {h : Fin n → ℝ} {st : Fin n → Fin n} {i j : Fin n}
    (hh : ∀ a, |h a| ≤ 3) (hinj : Function.Injective h) (hij : j < i) (hlt : h j < h i)
    (hcons : ∀ l, l ≠ i → l ≠ j → h l < h j ∨ h i < h l)
    (hT : IsTangle (fun i => (loc i).2) line (spreadStar n b h st)) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      SLnSkein.posStay v (st j) (st i) • StatedSLnSkein.mk o R v
          (hB.plug s (isTangle_spreadStar (b := b) (fun a => hh (Equiv.swap i j a))
            (hinj.comp (Equiv.injective _)) (st ∘ Equiv.swap i j))) +
        SLnSkein.posSwap v (st j) (st i) • StatedSLnSkein.mk o R v
          (hB.plug s (isTangle_spreadStar (b := b) (fun a => hh (Equiv.swap i j a))
            (hinj.comp (Equiv.injective _)) st)) := by
  have hN := isNestable_spreadStar (side := fun i => (loc i).2) (b := b) hh st
  have hN' : ∀ g, IsNestable (fun i => (loc i).2) (spreadStar n b (h ∘ Equiv.swap i j) g) starBox
      (fun a => (.inr a, !b)) (fun _ => 1 / 3) (fun a => -strandPos n a) (h ∘ Equiv.swap i j) :=
    fun g => isNestable_spreadStar (fun a => hh _) g
  have hB' := hN.isBase rfl hB hT
  set loc' := nestLoc loc fun a : Fin n => ((Sum.inr a : Fin 0 ⊕ Fin n), !b)
  set line' : Fin n → ℝ := fun a => -strandPos n a
  have hl : ∀ a, |line' a| ≤ 3 := hN.line_le
  have hline : Function.Injective line' := neg_injective.comp (strandPos_injective n)
  have hst : ∀ (g : Fin n → ℝ) (u : Fin n → Fin n) (a : Fin n),
      (spreadStar n b g u).state (.inr a) (!b) = u a := fun g u a => by
    simp [spreadStar, bandTangle, vertical]
  have hL : ∀ g, (∀ a, |g a| ≤ 3) → Function.Injective g → ∀ u : Fin n → Fin n,
      IsTangle (fun a => (loc' a).2) line' (levelTangle (fun a => (loc' a).2) line' line' g u) :=
    fun g h1 h2 _ => isTangle_level hl hline hl h1 h2
  have h0 := hB'.mk_plug_level_pos (R := R) (v := v) (i := i) (j := j)
    (plugState s loc (spreadStar n b h st))
    hl hline hl hh hinj (neg_lt_neg (strandPos_lt hij)) rfl hlt hcons
    (hL h hh hinj st) (hL _ (fun a => hh _) (hinj.comp (Equiv.injective _)) _)
    (hL _ (fun a => hh _) (hinj.comp (Equiv.injective _)) _)
  rw [hN.plug_nest hN rfl hB s hT hT (fun _ _ _ _ => ⟨rfl, rfl⟩) (hst h st) (hL h hh hinj st),
    hN.plug_nest (hN' _) rfl hB s hT (isTangle_spreadStar (fun a => hh (Equiv.swap i j a))
      (hinj.comp (Equiv.injective _)) (st ∘ Equiv.swap i j))
      (fun x τ _ hx => spreadStar_eq_off b _ _ _ _ x τ hx) (hst _ _),
    hN.plug_nest (hN' _) rfl hB s hT (isTangle_spreadStar (fun a => hh (Equiv.swap i j a))
      (hinj.comp (Equiv.injective _)) st)
      (fun x τ _ hx => spreadStar_eq_off b _ _ _ _ x τ hx) (hst _ _)] at h0
  exact h0

/-- A permutation has at most the inversions of the reversal. -/
theorem invCount_le (p : Equiv.Perm (Fin (m + 1))) : invCount p ≤ (m + 1).choose 2 :=
  invCount_rev m ▸ (invCount_revPerm_mul p).le.trans' (Nat.le_add_left _ _)

/-- A permutation other than the reversal has an ascent of its values. -/
theorem exists_ascent {p : Equiv.Perm (Fin (m + 1))} (hp : p ≠ Fin.revPerm) :
    ∃ k : Fin m, p⁻¹ k.castSucc < p⁻¹ k.succ := by
  obtain ⟨k, hk⟩ := exists_descent_of_ne_one (v := Fin.revPerm * p⁻¹) fun he => hp
    (mul_inv_eq_one.1 he).symm
  exact ⟨k, Fin.rev_lt_rev.1 hk⟩

/-- **A vertex with edges to the wall at any order of the heights.** -/
theorem IsBase.mk_plug_spread_perm {loc : Fin 0 → Fin nE × Bool}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hB : IsBase o ψ f (m + 1) c e loc δ line) (s : Fin nE → Bool → Fin (m + 1)) (b : Bool)
    {T₀ : Data (m + 1) 0 0} (h₀ : IsTangle (fun i => (loc i).2) line T₀) (d : ℕ)
    (p : Equiv.Perm (Fin (m + 1))) (hd : invCount p + d = (m + 1).choose 2)
    (u : Fin (m + 1) → Fin (m + 1))
    (hT : IsTangle (fun i => (loc i).2) line
      (spreadStar (m + 1) b (strandPos (m + 1) ∘ p) (u ∘ p))) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      (((exchangeFactor (m + 1) v ^ d : Rˣ) : R) * starValue v u) •
        StatedSLnSkein.mk o R v (hB.plug s h₀) := by
  induction d generalizing p u with
  | zero =>
    obtain rfl : p = Fin.revPerm := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_ascent hne
      have := invCount_le (adjSwap k * p)
      rw [invCount_adjSwap_mul_of_lt hk] at this
      omega
    have hneg : strandPos (m + 1) ∘ (Fin.revPerm : Equiv.Perm (Fin (m + 1))) =
        fun a => -strandPos (m + 1) a := funext fun a => strandPos_rev a
    have hT' : IsTangle (fun i => (loc i).2) line
        (spreadStar (m + 1) b (fun a => -strandPos (m + 1) a) fun a => u (Fin.rev a)) := by
      rw [← hneg]
      exact hT
    rw [pow_zero, Units.val_one, one_mul, starValue,
      ← hB.mk_plug_spread_neg (R := R) (v := v) m.succ_pos s b _ hT' h₀]
    congr 2
    rw [hneg]
    rfl
  | succ d ih =>
    obtain ⟨k, hk⟩ := exists_ascent (p := p) fun he => by
      rw [he, invCount_rev] at hd
      omega
    have hp₁ : invCount (adjSwap k * p) + d = (m + 1).choose 2 := by
      rw [invCount_adjSwap_mul_of_lt hk]
      omega
    set i := p⁻¹ k.succ with hi
    set j := p⁻¹ k.castSucc with hj
    have ei : p i = k.succ := by simp [hi]
    have ej : p j = k.castSucc := by simp [hj]
    have hb : ∀ a, |(strandPos (m + 1) ∘ p) a| ≤ 3 := fun a =>
      (abs_strandPos_lt_one _).le.trans (by norm_num)
    have hcons : ∀ l, l ≠ i → l ≠ j → (strandPos (m + 1) ∘ p) l < (strandPos (m + 1) ∘ p) j ∨
        (strandPos (m + 1) ∘ p) i < (strandPos (m + 1) ∘ p) l := by
      intro l h1 h2
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ei, ej]
      have e1 : (p l : ℕ) ≠ k + 1 := fun he =>
        h1 (p.injective ((Fin.ext he).trans ei.symm))
      have e2 : (p l : ℕ) ≠ k := fun he => h2 (p.injective ((Fin.ext he).trans ej.symm))
      rcases lt_or_gt_of_ne e2 with h | h
      · exact .inl (strandPos_lt h)
      · exact .inr (strandPos_lt (show (k : ℕ) + 1 < p l by omega))
    have hswap : (p : Fin (m + 1) → Fin (m + 1)) ∘ Equiv.swap i j = ⇑(adjSwap k * p) := by
      funext l
      show p (Equiv.swap i j l) = adjSwap k (p l)
      rw [adjSwap, Equiv.swap_comm k.castSucc, ← ei, ← ej, ← p.injective.swap_apply]
    rw [hB.mk_plug_spread_step (R := R) (v := v) s (i := i) (j := j) hb
      ((strandPos_injective _).comp p.injective) hk
      (by rw [Function.comp_apply, Function.comp_apply, ei, ej]
          exact strandPos_lt Fin.castSucc_lt_succ) hcons hT]
    have hu : ∀ (g : Fin (m + 1) → Fin (m + 1)) (w : Fin (m + 1) → Fin (m + 1)),
        g = w ∘ ⇑(adjSwap k * p) →
        StatedSLnSkein.mk o R v (hB.plug s (isTangle_spreadStar (b := b)
          (fun a => hb (Equiv.swap i j a))
          (((strandPos_injective _).comp p.injective).comp (Equiv.injective _)) g)) =
        (((exchangeFactor (m + 1) v ^ d : Rˣ) : R) * starValue v w) •
          StatedSLnSkein.mk o R v (hB.plug s h₀) := by
      rintro g w rfl
      rw [← ih (adjSwap k * p) hp₁ w (isTangle_spreadStar (fun a => hb (Equiv.swap i j a)
        |>.trans_eq' (by rw [← hswap]; rfl))
        ((strandPos_injective _).comp (adjSwap k * p).injective) _)]
      congr 2
      rw [← hswap]
      rfl
    rw [hu _ u (by rw [Function.comp_assoc, hswap]), hu _ (u ∘ adjSwap k)
      (funext fun l => by simp), Function.comp_apply, Function.comp_apply, ei, ej, smul_smul,
      smul_smul, ← add_smul]
    congr 1
    rw [pow_succ, Units.val_mul, mul_assoc, ← starValue_exchange u k]
    ring

/-- **A vertex with edges to the wall in positive order** is the coefficient of the vertex
relation. -/
theorem IsBase.mk_plug_spread_pos (hB : IsBase o ψ f n c e loc δ line) (hn : 0 < n)
    (s : Fin nE → Bool → Fin n) (b : Bool) (st : Fin n → Fin n) {T₀ : Data n 0 0}
    (hT : IsTangle (fun i => (loc i).2) line (spreadStar n b (strandPos n) st))
    (h₀ : IsTangle (fun i => (loc i).2) line T₀) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      (∑ σ : Equiv.Perm (Fin n), if st = (fun a => σ (Fin.rev a)) then vertexWeight v σ else 0) •
        StatedSLnSkein.mk o R v (hB.plug s h₀) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← exchangeFactor_pow_mul_starValue]
  exact hB.mk_plug_spread_perm s b h₀ _ 1 (by rw [invCount_one, zero_add]) st hT

end WallTangle

end Skein
