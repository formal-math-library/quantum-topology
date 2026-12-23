/-
Splits in which every dart has one partner.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Split
import Canon.Lemmas.Surface.FatGraph.Efficient.Turn
import Canon.Lemmas.Surface.FatGraph.Growth
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.Order

/-!
# Paired splits

When the chords of a split join every dart to one partner only, the classes are circles and the map
carries these circles to one another.  As the strands over a dart keep their order along a circle,
they all come back after one turn, so each circle is covered once and no edge is stretched.

* `Surface.FatGraph.FatMap.over_succ_strand`: successive strands along a circle lie over successive
  darts.
* `Surface.FatGraph.FatMap.IsSplit.false_of_paired`: no split of a growing irreducible map is
  paired.
-/

noncomputable section

open Classical Function

namespace Surface

namespace FatGraph

variable {G : FatGraph}

namespace FatMap

variable (g : FatMap G G) (μ : G.Dart → G.Dart)

/-- The strand after a strand along the circles of the pairs: the next one of its dart, or the
first one of the partner of the reversed dart. -/
def succStrand (s : g.Strands) : g.Strands :=
  if h : (s.2 : ℕ) + 1 < (g.word s.1).length then ⟨s.1, ⟨s.2 + 1, h⟩⟩
  else g.first (μ (G.τ s.1))

theorem succStrand_injective (hμ : Injective μ) : Injective (g.succStrand μ) := by
  intro s t h
  have hs := s.2.2
  have ht := t.2.2
  unfold succStrand at h
  split_ifs at h with h₁ h₂ h₂
  · have e := congrArg (fun x : g.Strands => (x.2 : ℕ)) h
    simp only at e
    exact strand_ext (congrArg Sigma.fst h :) (Nat.succ_injective e)
  · have e := congrArg (fun x : g.Strands => (x.2 : ℕ)) h
    simp [first] at e
  · have e := congrArg (fun x : g.Strands => (x.2 : ℕ)) h
    simp [first] at e
  · have e : s.1 = t.1 :=
      Involutive.injective G.τ_τ (hμ (g.first_injective h))
    refine strand_ext e ?_
    have hl : (g.word s.1).length = (g.word t.1).length := by rw [e]
    omega

/-- The strand before the head of a dart is the reverse of the first strand of its reverse. -/
theorem strandRev_eq_first {s : g.Strands} (h : ¬ (s.2 : ℕ) + 1 < (g.word s.1).length) :
    g.strandRev s = g.first (G.τ s.1) :=
  strand_ext rfl (by
    have := s.2.2
    simp only [strandRev, first]
    omega)

theorem first_eq_iterate_succStrand (d : G.Dart) :
    ∀ i, (hi : i < (g.word d).length) → (g.succStrand μ)^[i] (g.first d) = ⟨d, ⟨i, hi⟩⟩
  | 0, _ => rfl
  | i + 1, hi => by
    rw [iterate_succ_apply', first_eq_iterate_succStrand d i (by omega), succStrand,
      dif_pos (show i + 1 < (g.word d).length from hi)]

theorem first_next_eq_iterate (d : G.Dart) :
    g.first (μ (G.τ d)) = (g.succStrand μ)^[(g.word d).length] (g.first d) := by
  have hpos := List.length_pos_of_ne_nil (g.word_ne_nil d)
  rw [show (g.word d).length = (g.word d).length - 1 + 1 from (Nat.sub_add_cancel hpos).symm,
    iterate_succ_apply', first_eq_iterate_succStrand g μ d _ (Nat.sub_lt hpos Nat.one_pos),
    succStrand, dif_neg]
  simp only
  omega

variable {g μ} {E : Set (G.Dart × ℕ)}

section Paired

variable (h : g.IsSplit E) (hμμ : Involutive μ)
  (hμE : ∀ a r, (a, r) ∈ E → G.mateDart (a, r) = μ a)

include h hμμ hμE

/-- Successive strands along a circle lie over successive darts. -/
theorem over_succ_strand (s : g.Strands) :
    (g.succStrand μ s).over = μ (G.τ s.over) := by
  unfold succStrand
  split_ifs with hs
  · set s' : g.Strands := ⟨s.1, ⟨s.2 + 1, hs⟩⟩
    have h0 : (s'.2 : ℕ) ≠ 0 := Nat.succ_ne_zero _
    have hmem := h.turn_mem s' h0
    have hmate : G.mateDart (s'.over, g.turnKey s' (g.nextStrand s')) = μ s'.over :=
      hμE _ _ hmem
    have hne : s' ≠ g.strandCross s' h0 := fun e =>
      G.τ_ne s.1 (congrArg Sigma.fst e).symm
    have hnext : g.nextStrand s' = g.strandCross s' h0 :=
      (dif_neg h0 : g.strandStep G.σ s' = _)
    have key := (g.turnKey_mate (g.strandSameVertex_symm (g.sameVertex_strandCross h0))
      (g.not_isMarked_of_ne_zero h0) hne).2
      (hnext ▸ (h.isChordEnd _ hmem).1.ne')
    have hcross : g.strandCross s' h0 = g.strandRev s := strand_ext rfl (by
      show (g.word s.1).length - ((s.2 : ℕ) + 1) = (g.word s.1).length - 1 - (s.2 : ℕ)
      omega)
    have e := congrArg Prod.fst key.2
    rw [mate_fst, ← hnext, hmate, hnext, hcross, g.over_strandRev] at e
    -- the two ends of the turn are partners
    exact (hμμ _).symm.trans (congrArg μ e)
  · have hrev := g.strandRev_eq_first hs
    have hover : (g.first (G.τ s.1)).over = G.τ s.over := by rw [← hrev, g.over_strandRev]
    obtain ⟨r, hr⟩ := h.exists_mem (G.τ s.1)
    have hmem := h.endImage_mem _ hr
    have hspec := (g.endImage_spec (h.isChordEnd _ hr)).2 (h.isChordEnd _ hmem).1.ne'
    have e := congrArg Prod.fst hspec.2
    rw [endImage_fst, mate_fst, mate_fst, hμE _ _ hr,
      show g.endImage (G.τ s.1, r) = ((g.first (G.τ s.1)).over, g.imageKey (G.τ s.1, r)) from rfl,
      hμE _ _ hmem, hover] at e
    exact e

theorem over_iterate_succ_strand (s : g.Strands) (k : ℕ) :
    ((g.succStrand μ)^[k] s).over = (fun d => μ (G.τ d))^[k] s.over := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', over_succ_strand h hμμ hμE, ih]

/-- The strands over a dart keep their order along the circle. -/
theorem lt_succ_strand (hμ : ∀ a, μ a ≠ a) (hμv : ∀ a, G.SameVertex a (μ a))
    (hcross : ∀ a b, G.Btw a b (μ a) → G.Btw a (μ b) (μ a)) {s t : g.Strands}
    (hst : g.lt s t) : g.lt (g.succStrand μ s) (g.succStrand μ t) := by
  have hso := g.lt_over _ _ hst
  set xs := g.strandRev s with hxs
  set xt := g.strandRev t with hxt
  set ys := g.succStrand μ s with hys
  set yt := g.succStrand μ t with hyt
  have hrev : ∀ u : g.Strands, Strand.IsRev u (g.strandRev u) := fun u =>
    (g.isRev_iff _ _).2 rfl
  have hx : g.lt xt xs := g.lt_rev _ _ _ _ (hrev s) (hrev t) hst
  have hyo : ys.over = yt.over := by
    rw [hys, hyt, over_succ_strand h hμμ hμE, over_succ_strand h hμμ hμE, hso]
  rcases g.lt_total ys yt hyo
      ((g.succStrand_injective μ hμμ.injective).ne (g.ne_of_lt hst)) with hy | hy
  · exact hy
  exfalso
  have hxy : xt.over ≠ yt.over := by
    rw [hxt, g.over_strandRev, hyt, over_succ_strand h hμμ hμE]
    exact (hμ _).symm
  have hv : G.SameVertex xt.over yt.over := by
    rw [hxt, g.over_strandRev, hyt, over_succ_strand h hμμ hμE]
    exact hμv _
  have h1 : CycBtw g.lt xt xs yt := Or.inr (Or.inl ⟨g.lt_over _ _ hx, hxy, hv, hx⟩)
  have h2 : CycBtw g.lt yt ys xt := Or.inr (Or.inl ⟨hyo.symm, hxy.symm, hv.symm, hy⟩)
  -- the two strands after and before the head of a strand leave one vertex
  have hsame : ∀ u : g.Strands, (g.strandRev u).SameVertex (g.succStrand μ u) := fun u => by
    have := u.2.2
    unfold succStrand
    split_ifs with hu
    · refine g.strandSameVertex_symm (Or.inr ⟨Nat.succ_ne_zero _, Or.inr ⟨rfl, ?_⟩⟩)
      simp only [strandRev]
      omega
    · rw [g.strandRev_eq_first hu]
      exact g.sameVertex_first (hμv _)
  by_cases hab : xt.SameVertex xs
  · -- both end at one vertex of the source
    obtain ⟨ht0, hs0⟩ : (xt.2 : ℕ) = 0 ∧ (xs.2 : ℕ) = 0 := by
      rcases hab with ⟨ht0, hs0, -⟩ | ⟨ht0, hab⟩
      · exact ⟨ht0, hs0⟩
      rcases hab with e | ⟨e₁, e₂⟩
      · exact absurd e (g.ne_of_lt hx)
      have hty : xt.SameVertex yt := hsame t
      rcases hty with ⟨e₀, -⟩ | ⟨-, hyt'⟩
      · exact absurd e₀ ht0
      rcases hyt' with e | ⟨e₃, e₄⟩
      · exact absurd (congrArg Strand.over e) hxy
      · have e : xs = yt := strand_ext (e₁.trans e₃.symm) (by omega)
        exact absurd ((congrArg Strand.over e).symm.trans (g.lt_over _ _ hx).symm) hxy.symm
    have htl : ¬ (t.2 : ℕ) + 1 < (g.word t.1).length := fun hlt => by
      change (g.word t.1).length - 1 - (t.2 : ℕ) = 0 at ht0
      omega
    have hsl : ¬ (s.2 : ℕ) + 1 < (g.word s.1).length := fun hlt => by
      change (g.word s.1).length - 1 - (s.2 : ℕ) = 0 at hs0
      omega
    have ext' : xt = g.first (G.τ t.1) := g.strandRev_eq_first htl
    have exs : xs = g.first (G.τ s.1) := g.strandRev_eq_first hsl
    have eyt : yt = g.first (μ (G.τ t.1)) := dif_neg htl
    have eys : ys = g.first (μ (G.τ s.1)) := dif_neg hsl
    rw [ext', exs, eyt] at h1
    rw [ext', eyt, eys] at h2
    have hne : G.τ t.1 ≠ G.τ s.1 := fun e => g.ne_of_lt hx (by rw [ext', exs, e])
    have hne' : G.τ t.1 ≠ μ (G.τ t.1) := (hμ _).symm
    have hv' : G.SameVertex (G.τ t.1) (G.τ s.1) := by
      rcases hab with ⟨-, -, hv'⟩ | ⟨e, -⟩
      · exact hv'
      · exact absurd ht0 e
    rcases btw_or_btw hv' (hμv (G.τ t.1)) hne hne' (fun e => hxy (by
      rw [ext', eyt, ← e, ← exs, ← ext', g.lt_over _ _ hx])) with hb | hb
    · exact g.cycBtw_asymm (g.ordered _ _ _ rfl rfl rfl (hcross _ _ hb))
        (g.cycBtw_rotate (g.cycBtw_rotate h2))
    · exact g.cycBtw_asymm h1 (g.ordered _ _ _ rfl rfl rfl hb)
  · exact g.noncrossing xt xs yt ys (hsame t) (hsame s) hab h1 h2

end Paired

/-- **Paired splits.**  A split of an irreducible map of growth above one does not join every dart
to one partner only. -/
theorem IsSplit.false_of_paired {g : FatMap G G} {E : Set (G.Dart × ℕ)} (h : g.IsSplit E)
    (hirr : g.IsIrreducible) (hgrowth : 1 < g.growth) (μ : G.Dart → G.Dart)
    (hμ : ∀ a, μ a ≠ a) (hμμ : Function.Involutive μ) (hμv : ∀ a, G.SameVertex a (μ a))
    (hμE : ∀ a r, (a, r) ∈ E → G.mateDart (a, r) = μ a)
    (hcross : ∀ a b, G.Btw a b (μ a) → G.Btw a (μ b) (μ a)) : False := by
  have hinj : Injective (g.succStrand μ) := g.succStrand_injective μ hμμ.injective
  let S : Equiv.Perm g.Strands := Equiv.ofBijective _ hinj.bijective_of_finite
  let N : Equiv.Perm G.Dart := Equiv.ofBijective (fun d => μ (G.τ d))
    (hμμ.injective.comp (Involutive.injective G.τ_τ)).bijective_of_finite
  have hpow : ∀ (k : ℕ) s, ((S ^ k) s).over = (N ^ k) s.over := fun k s => by
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact over_iterate_succ_strand h hμμ hμE s k
  have hmono : ∀ (k : ℕ) s t, g.lt s t → g.lt ((S ^ k) s) ((S ^ k) t) := fun k s t hst => by
    induction k with
    | zero => exact hst
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact lt_succ_strand h hμμ hμE hμ hμv hcross ih
  -- a strand comes back after one turn of the circle under it
  have hback : ∀ s k, (N ^ k) s.over = s.over → (S ^ k) s = s := fun s k hk => by
    by_contra hne
    have ho : ((S ^ k) s).over = s.over := (hpow k s).trans hk
    have hiter : ∀ a b : g.Strands, g.lt a b → ∀ f : Equiv.Perm g.Strands,
        (∀ x y, g.lt x y → g.lt (f x) (f y)) → ∀ m : ℕ, g.lt ((f ^ m) a) ((f ^ m) b) := by
      intro a b hab f hf m
      induction m with
      | zero => exact hab
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact hf _ _ ih
    set f := S ^ k with hf
    have horder : (f ^ orderOf f) s = s := by rw [pow_orderOf_eq_one]; rfl
    rcases g.lt_total _ _ ho hne with hlt | hlt
    · have hdec : ∀ m : ℕ, g.lt ((f ^ (m + 1)) s) s := fun m => by
        induction m with
        | zero => simpa using hlt
        | succ m ih =>
          refine g.lt_trans _ _ _ ?_ ih
          rw [pow_succ (n := m + 1), Equiv.Perm.mul_apply]
          exact hiter _ _ hlt f (hmono k) (m + 1)
      have := hdec (orderOf f - 1)
      rw [Nat.sub_add_cancel (orderOf_pos f), horder] at this
      exact g.lt_irrefl _ this
    · have hinc : ∀ m : ℕ, g.lt s ((f ^ (m + 1)) s) := fun m => by
        induction m with
        | zero => simpa using hlt
        | succ m ih =>
          refine g.lt_trans _ _ _ ih ?_
          rw [pow_succ (n := m + 1), Equiv.Perm.mul_apply]
          exact hiter _ _ hlt f (hmono k) (m + 1)
      have := hinc (orderOf f - 1)
      rw [Nat.sub_add_cancel (orderOf_pos f), horder] at this
      exact g.lt_irrefl _ this
  -- the circles of darts and of strands correspond
  let sD := Equiv.Perm.SameCycle.setoid N
  let sS := Equiv.Perm.SameCycle.setoid S
  have hfirst : ∀ d d', N.SameCycle d d' → S.SameCycle (g.first d) (g.first d') := by
    intro d d' hd
    obtain ⟨n, rfl⟩ := hd.exists_nat_pow_eq
    clear hd
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      refine ih.trans ⟨((g.word ((N ^ n) d)).length : ℕ), ?_⟩
      rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_pow]
      exact (g.first_next_eq_iterate μ _).symm
  have hover : ∀ s t, S.SameCycle s t → N.SameCycle s.over t.over := by
    intro s t hst
    obtain ⟨k, rfl⟩ := hst.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, hpow]⟩
  let α : Quotient sD → Quotient sS := Quotient.map g.first hfirst
  let β : Quotient sS → Quotient sD := Quotient.map Strand.over hover
  have hα : Surjective α := fun q => q.inductionOn fun s =>
    ⟨Quotient.mk sD s.1, Quotient.sound ⟨((s.2 : ℕ) : ℤ), by
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact g.first_eq_iterate_succStrand μ s.1 s.2 s.2.2⟩⟩
  have hβ : Surjective β := fun q => q.inductionOn fun e => by
    obtain ⟨d, hd⟩ := hirr.exists_mem_word e
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
    exact ⟨Quotient.mk sS ⟨d, ⟨i, hi⟩⟩, congrArg (Quotient.mk sD) he⟩
  have hβi : Injective β := by
    have hcomp : Injective (β ∘ α) := Finite.injective_iff_surjective.2 (hβ.comp hα)
    intro a b hab
    obtain ⟨a, rfl⟩ := hα a
    obtain ⟨b, rfl⟩ := hα b
    exact congrArg α (hcomp hab)
  have hov : Injective (Strand.over : g.Strands → G.Dart) := fun s t hst => by
    have hc : S.SameCycle s t := Quotient.exact
      (hβi (congrArg (Quotient.mk sD) hst : β (Quotient.mk sS s) = β (Quotient.mk sS t)))
    obtain ⟨k, rfl⟩ := hc.exists_nat_pow_eq
    exact (hback s k ((hpow k s).symm.trans hst.symm)).symm
  -- every image has length one
  have hlen : ∀ d, (g.word d).length = 1 := fun d => by
    have hcard := Fintype.card_le_of_injective _ hov
    rw [Fintype.card_sigma] at hcard
    simp only [Fintype.card_fin] at hcard
    by_contra hd
    have h1 : ∀ x, 1 ≤ (g.word x).length := fun x => List.length_pos_of_ne_nil (g.word_ne_nil x)
    have : ∑ _x : G.Dart, 1 < ∑ x : G.Dart, (g.word x).length :=
      Finset.sum_lt_sum (fun x _ => h1 x) ⟨d, Finset.mem_univ d, by have := h1 d; omega⟩
    simp at this
    omega
  have : Nonempty G.Dart := by
    by_contra hempty
    have := not_nonempty_iff.1 hempty
    rw [growth_eq_zero g] at hgrowth
    linarith
  have hle : g.growth ≤ 1 := growth_le ⟨fun _ => 1, ⟨fun _ => one_pos, fun _ => rfl⟩, fun d => by
    simp [stretch, hlen d]⟩
  linarith

end FatMap

end FatGraph

end Surface

end
