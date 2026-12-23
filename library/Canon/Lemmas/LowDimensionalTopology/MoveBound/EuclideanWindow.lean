/-
A combinatorial lemma on deep Euclidean regions of surfaces in layered square complexes.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.EuclideanWindow.Periods

/-!
# A cycle from a large Euclidean window

A window of the integer lattice is mapped into a finite set of square patches, each of which carries
an ordered stack of sheets: the lattice point `z` goes to the sheet `i z` of the patch `p z`.
Neighbouring sheets of a stack move in parallel to neighbouring patches, except across the finitely
many breaks `Br`.  The main result `exists_cycle_of_window` says that, when the window is large
compared with the numbers of patches and breaks, some integral combination of the patches of the
window has zero boundary and a total coefficient that is not zero.

In the proof of a polynomial bound on Reidemeister moves this takes the place of the branched
surfaces and the torus summand in the argument of Lackenby, Theorem 7.3: only the injectivity of
the matching map on the support of a boundary-vertex surface is contradicted.

The proof finds two independent periods `v`, `u`.  The first is the least gap between two nearby
sheets over a connected set without breaks; the second is the least gap in directions other than `v`
along a staircase parallel to `v`.  The chain below a closed path with corners `a`, `a + v`,
`a + u + v`, `a + u` then has zero boundary on the patches, and its total is `det (v, u)`.
-/

namespace LowDimensionalTopology.EuclideanWindow

open Relation Finset

/-! ### The main theorem -/

/-- **A cycle from a large Euclidean window.**  The window is mapped to sheets `(p z, i z)` in
finitely many stacks.  Adjacent points have patches with a common side, and if no break lies
between two sheets of one stack, their neighbours lie in one stack with the same gap.  If the half
side of the window is at least `4 h + 1` with `h ≥ 50 (#P + #Br)`, then some integral combination
of the patches of the window has zero boundary and non-zero total. -/
theorem exists_cycle_of_window {P Eh Ev : Type*} [Fintype P] [DecidableEq P]
    (top bottom : P → Eh) (left right : P → Ev) (p : ℤ × ℤ → P) (i : ℤ × ℤ → ℤ)
    (Br : Finset (P × ℤ)) {h : ℕ} (hh : 50 * (Fintype.card P + Br.card) ≤ h) {R : ℤ}
    (hR : 4 * (h : ℤ) + 1 ≤ R)
    (htop : ∀ z, z ∈ box R → z + (0, 1) ∈ box R → top (p z) = bottom (p (z + (0, 1))))
    (hright : ∀ z, z ∈ box R → z + (1, 0) ∈ box R → right (p z) = left (p (z + (1, 0))))
    (hshift : ∀ z z' e, Adj z (z + e) → z ∈ box R → z' ∈ box R → z + e ∈ box R →
      z' + e ∈ box R → p z = p z' → i z ≤ i z' → Clean p i Br z (i z' - i z) →
      p (z + e) = p (z' + e) ∧ i (z' + e) - i (z + e) = i z' - i z) :
    ∃ c : P → ℤ, (∀ x, c x ≠ 0 → ∃ z ∈ box R, p z = x) ∧ ∑ x, c x ≠ 0 ∧
      (∀ φ : Eh → ℤ, ∑ x, c x * (φ (top x) - φ (bottom x)) = 0) ∧
      ∀ φ : Ev → ℤ, ∑ x, c x * (φ (right x) - φ (left x)) = 0 := by
  classical
  have hP : 0 < Fintype.card P := Fintype.card_pos_iff.2 ⟨p 0⟩
  have hh0 : 0 < h := by omega
  set A : ℤ := 3 * (h : ℤ) with hA
  have hr : (0 : ℤ) ≤ h := by omega
  have hq6 : 2 * A + 1 ≤ ((6 : ℕ) : ℤ) * ((h : ℤ) + 1) := by push_cast; omega
  set N := Fintype.card P + Br.card with hN
  have propagate := fun X z₀ w d => propagate_period (p := p) (i := i) (Br := Br) hshift
    (A := A) (R := R) (r := (h : ℤ)) (by rw [abs_of_nonneg hr]; omega) (X := X) (z₀ := z₀) (w := w)
    (d := d)
  -- first stage
  set C₁ : ℤ × ℤ → ℤ × ℤ → Prop := fun z s =>
    s ∈ box A ∧ s ≠ z ∧ Near h z s ∧ p z = p s ∧ i z ≤ i s with hC₁
  set good₁ : Set (ℤ × ℤ) :=
    {z | z ∈ box A ∧ ∃ s, C₁ z s ∧ Clean p i Br z (i s - i z)} with hgood₁
  set bad₁ := (box A).filter (fun z => z ∉ good₁) with hbad₁
  have hbad₁card : bad₁.card ≤ N * 36 := by
    have := card_image_bad_le p i Br bad₁ (id : ℤ × ℤ → ℤ × ℤ) C₁ (c := 0) hr hq6
      (fun z hz => by rw [sub_zero]; exact (Finset.mem_filter.1 hz).1) (fun z s hs => hs.1)
      (fun z _ z' hz' hn hne hp hle =>
        ⟨(Finset.mem_filter.1 hz').1, fun e => hne e.symm, hn, hp, hle⟩)
      (fun z hz s hs hc => (Finset.mem_filter.1 hz).2 ⟨(Finset.mem_filter.1 hz).1, s, hs, hc⟩)
    simpa using this
  -- a free value outside a small set of integers
  have free : ∀ T : Finset ℤ, T.card ≤ 100 * N → ∃ t : ℤ, |t| ≤ (h : ℤ) ∧ t ∉ T := by
    intro T hT
    have hlt : T.card < (Finset.Icc (-(h : ℤ)) h).card := by
      rw [Int.card_Icc]; omega
    obtain ⟨t, ht, htT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨t, abs_le.2 (Finset.mem_Icc.1 ht), htT⟩
  obtain ⟨y₀, hy₀, hy₀'⟩ := free (bad₁.image Prod.snd)
    (Finset.card_image_le.trans (by omega))
  obtain ⟨x₀, hx₀, hx₀'⟩ := free (bad₁.image Prod.fst)
    (Finset.card_image_le.trans (by omega))
  have hrow : ∀ x : ℤ, |x| ≤ A → (x, y₀) ∈ good₁ := fun x hx => by
    by_contra hc
    exact hy₀' (Finset.mem_image.2
      ⟨(x, y₀), Finset.mem_filter.2 ⟨mem_box.2 ⟨hx, hy₀.trans (by omega)⟩, hc⟩, rfl⟩)
  have hcolumn : ∀ y : ℤ, |y| ≤ A → (x₀, y) ∈ good₁ := fun y hy => by
    by_contra hc
    exact hx₀' (Finset.mem_image.2
      ⟨(x₀, y), Finset.mem_filter.2 ⟨mem_box.2 ⟨hx₀.trans (by omega), hy⟩, hc⟩, rfl⟩)
  set base : ℤ × ℤ := (x₀, y₀) with hbase
  have hbase₁ : base ∈ good₁ := hrow x₀ (by omega)
  set G : Set (ℤ × ℤ) := {z | Reach good₁ base z} with hG
  have hGgood : ∀ z ∈ G, z ∈ good₁ := fun z hz => Reach.mem hbase₁ hz
  have hGG : ∀ {z z'}, z ∈ G → Reach good₁ z z' → Reach G z z' := by
    intro z z' hz hzz
    induction hzz with
    | refl => exact ReflTransGen.refl
    | @tail b c hzb hbc ih =>
      have hb : b ∈ G := Reach.trans hz hzb
      exact ReflTransGen.tail ih ⟨hbc.1, hb, ReflTransGen.tail hb hbc⟩
  have hGconn : ∀ z ∈ G, ∀ z' ∈ G, Reach G z z' := fun z hz z' hz' =>
    hGG hz (Reach.trans (Reach.symm hz) hz')
  -- the axes through `base`
  have haxis : ∀ t : ℤ, |t| ≤ (h : ℤ) → (t, y₀) ∈ G ∧ (x₀, t) ∈ G := fun t ht =>
    ⟨reach_of_segment (fun x => (x, y₀)) hrow (fun x => Or.inl (by simp)) (A := A) (x := x₀)
      (by omega) (by omega),
    reach_of_segment (fun y => (x₀, y)) hcolumn (fun y => Or.inr (Or.inr (Or.inl (by simp))))
      (A := A) (x := y₀) (by omega) (by omega)⟩
  -- the first period
  set pairs₁ := ((box A) ×ˢ (box A)).filter
    (fun zs => zs.1 ∈ G ∧ C₁ zs.1 zs.2 ∧ Clean p i Br zs.1 (i zs.2 - i zs.1)) with hpairs₁
  have hbaseG : base ∈ G := ReflTransGen.refl
  obtain ⟨zs, hzs, hmin₁⟩ := Finset.exists_min_image pairs₁ (fun zs => i zs.2 - i zs.1) (by
    obtain ⟨hb, s, hs, hc⟩ := hbase₁
    exact ⟨(base, s), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, hs.1⟩, hbaseG, hs, hc⟩⟩)
  obtain ⟨-, hz₁G, hz₁C, -⟩ := Finset.mem_filter.1 hzs
  set v := zs.2 - zs.1 with hv
  set d₁ := i zs.2 - i zs.1 with hd₁
  have hvh : v ∈ box (h : ℤ) := hz₁C.2.2.1.sub_mem_box
  have hG₁ : ∀ q ∈ G, q ∈ box A ∧ Clean p i Br q d₁ := by
    intro q hq
    obtain ⟨hqb, s, hs, hc⟩ := hGgood q hq
    have := hmin₁ (q, s)
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hqb, hs.1⟩, hq, hs, hc⟩)
    exact ⟨hqb, hc.mono p i Br this⟩
  have hvper : ∀ q ∈ G, p (q + v) = p q := by
    intro q hq
    have e : zs.1 + v = zs.2 := by rw [hv]; abel
    exact (propagate G zs.1 v d₁ hG₁ hvh (by have := hz₁C.2.2.2.2; omega)
      (by rw [e]; exact hz₁C.2.2.2.1.symm) (by rw [e]) (hGconn _ hz₁G _ hq)).1
  have hv0 : v ≠ 0 := sub_ne_zero.2 hz₁C.2.1
  -- second stage
  set ψ : ℤ × ℤ → ℤ := fun z => v.1 * z.2 - v.2 * z.1 with hψ
  set H : Set (ℤ × ℤ) := {z | z ∈ G ∧ z - v ∈ G} with hH
  set C₂ : ℤ × ℤ → ℤ × ℤ → Prop := fun z s => s ∈ H ∧ C₁ z s ∧ ψ z ≠ ψ s with hC₂
  -- only the points near the staircases along `v` count
  set c : ℤ × ℤ := (v.1 / 2, v.2 / 2) with hc
  set B : ℤ := (5 * (h : ℤ) + 2) / 2 with hB
  have hq5 : 2 * B + 1 ≤ ((5 : ℕ) : ℤ) * ((h : ℤ) + 1) := by push_cast; omega
  set bad₂ := (box A).filter
    (fun z => z - c ∈ box B ∧ z ∈ H ∧ ∀ s, C₂ z s → ¬ Clean p i Br z (i s - i z)) with hbad₂
  set near₁ := bad₁.filter (fun z => z - c ∈ box B) with hnear₁
  set T := near₁.image ψ ∪ bad₂.image ψ with hT
  have hTcard : T.card ≤ 50 * N := by
    have h1 := card_image_bad_le p i Br near₁ (id : ℤ × ℤ → ℤ × ℤ) C₁ (c := c) hr hq5
      (fun z hz => (Finset.mem_filter.1 hz).2) (fun z s hs => hs.1)
      (fun z _ z' hz' hn hne hp hle => ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hz').1).1,
        fun e => hne e.symm, hn, hp, hle⟩)
      (fun z hz s hs hcl => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2
        ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1, s, hs, hcl⟩)
    have h2 := card_image_bad_le p i Br bad₂ ψ C₂ (c := c) hr hq5
      (fun z hz => (Finset.mem_filter.1 hz).2.1) (fun z s hs => hs.2.1.1)
      (fun z _ z' hz' hn hne hp hle => ⟨(Finset.mem_filter.1 hz').2.2.1,
        ⟨(Finset.mem_filter.1 hz').1, fun e => hne (congrArg ψ e.symm), hn, hp, hle⟩, hne⟩)
      (fun z hz => (Finset.mem_filter.1 hz).2.2.2)
    rw [Finset.image_id] at h1
    have h3 := (Finset.card_image_le (s := near₁) (f := ψ)).trans h1
    have := Finset.card_union_le (near₁.image ψ) (bad₂.image ψ)
    rw [← hT] at this
    omega
  obtain ⟨a, ⟨t, ht, hat⟩, n, f, hfn, hfadd, hfA, hfbox, hfψ⟩ :=
    exists_staircase_avoiding hvh hv0 hx₀ hy₀ T (by omega)
  have haG : a ∈ G := by
    rcases hat with rfl | rfl
    · exact (haxis t ht).1
    · exact (haxis t ht).2
  have hfgood : ∀ k ≤ 3 * n, f k ∈ good₁ := by
    intro k hk
    by_contra hc
    exact hfψ k (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨f k, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨(hfbox k hk).1, hc⟩, (hfbox k hk).2⟩, rfl⟩))
  have hfreach : ∀ k ≤ 3 * n, Reach good₁ (f 0) (f k) :=
    reach_of_sequence f (3 * n) hfgood (fun j _ => hfA j)
  have hfG : ∀ k ≤ 3 * n, f k ∈ G := fun k hk => by
    have h1 := Reach.symm (hfreach n (by omega))
    rw [hfn] at h1
    exact Reach.trans haG (Reach.trans h1 (hfreach k hk))
  set γ : ℕ → ℤ × ℤ := fun k => f (n + k) with hγ
  have hγadd : ∀ k, γ k + v = γ (n + k) := fun k => (hfadd (n + k)).symm
  have hγsub : ∀ k, γ k - v = f k := fun k => by simp [hγ, hfadd]
  have hγH : ∀ k ≤ 2 * n, γ k ∈ H := fun k hk =>
    ⟨hfG (n + k) (by omega), by rw [hγsub]; exact hfG k (by omega)⟩
  have hγbox : ∀ k ≤ 2 * n, γ k ∈ box A := fun k hk => (hfbox (n + k) (by omega)).1
  have hγ0 : γ 0 = a := hfn
  have hγA : ∀ k, Adj (γ k) (γ (k + 1)) := fun k => by simpa [hγ, add_assoc] using hfA (n + k)
  have hγψ : ∀ k, ψ (γ k) ∉ T := fun k => hfψ (n + k)
  have hgap : ∀ k ≤ 2 * n, ∃ s, C₂ (γ k) s ∧ Clean p i Br (γ k) (i s - i (γ k)) := by
    intro k hk
    by_contra hc
    push Not at hc
    exact hγψ k (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨γ k, Finset.mem_filter.2
        ⟨hγbox k hk, (hfbox (n + k) (by omega)).2, hγH k hk, hc⟩, rfl⟩))
  set pairs₂ := ((Finset.range (2 * n + 1)) ×ˢ (box A)).filter
    (fun ks => C₂ (γ ks.1) ks.2 ∧ Clean p i Br (γ ks.1) (i ks.2 - i (γ ks.1))) with hpairs₂
  obtain ⟨ks, hks, hmin₂⟩ := Finset.exists_min_image pairs₂ (fun ks => i ks.2 - i (γ ks.1)) (by
    obtain ⟨s, hs, hc⟩ := hgap 0 (by omega)
    exact ⟨(0, s), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨by simp, hs.2.1.1⟩, hs, hc⟩⟩)
  obtain ⟨hksmem, hC₂0, -⟩ := Finset.mem_filter.1 hks
  have hk₀ : ks.1 ≤ 2 * n := by
    have := Finset.mem_range.1 (Finset.mem_product.1 hksmem).1; omega
  set u := ks.2 - γ ks.1 with hu
  set d₂ := i ks.2 - i (γ ks.1) with hd₂
  have hsu : γ ks.1 + u = ks.2 := by rw [hu]; abel
  set X : Set (ℤ × ℤ) := γ '' {k | k ≤ 2 * n} with hX
  have huh : u ∈ box (h : ℤ) := hC₂0.2.1.2.2.1.sub_mem_box
  have hX₂ : ∀ q ∈ X, q ∈ box A ∧ Clean p i Br q d₂ := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨s, hs, hc⟩ := hgap k hk
    have := hmin₂ (k, s) (Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), hs.2.1.1⟩, hs, hc⟩)
    exact ⟨hγbox k hk, hc.mono p i Br this⟩
  have hXreach : ∀ k ≤ 2 * n, Reach X (γ 0) (γ k) :=
    reach_of_sequence γ (2 * n) (fun j hj => ⟨j, hj, rfl⟩) (fun j _ => hγA j)
  have huper : ∀ k ≤ 2 * n, p (γ k + u) = p (γ k) := fun k hk =>
    (propagate X (γ ks.1) u d₂ hX₂ huh
      (by have := hC₂0.2.1.2.2.2.2; omega) (by rw [hsu]; exact hC₂0.2.1.2.2.2.1.symm)
      (by rw [hsu]) (Reach.trans (Reach.symm (hXreach _ hk₀)) (hXreach k hk))).1
  -- the two sides
  set V : Set (ℤ × ℤ) := {q | q ∈ box R ∧ q + v ∈ box R ∧ p (q + v) = p q} with hV
  have hGV : G ⊆ V := fun q hq =>
    ⟨box_mono (by omega) (hG₁ q hq).1, add_mem_box (hG₁ q hq).1 hvh (by omega), hvper q hq⟩
  have hshiftV : ∀ k ≤ n, γ k + u ∈ V := by
    intro k hk
    refine ⟨add_mem_box (hγbox k (by omega)) huh (by omega), ?_, ?_⟩
    · rw [add_right_comm, hγadd]
      exact add_mem_box (hγbox (n + k) (by omega)) huh (by omega)
    · rw [add_right_comm, hγadd, huper (n + k) (by omega), ← hγadd,
        hvper _ (hγH k (by omega)).1, huper k (by omega)]
  have hδ : Reach V a (a + u) := by
    suffices hex : ∃ j ≤ n, γ j + u ∈ G by
      obtain ⟨j, hj, hjG⟩ := hex
      refine Reach.trans (Reach.mono hGV (hGconn a haG _ hjG)) ?_
      have h1 := reach_of_sequence (S := V) (fun l => γ l + u) n hshiftV
        (fun l _ => (hγA l).add_right u) j hj
      rw [hγ0] at h1
      exact h1.symm
    obtain ⟨hs2G, hs2G'⟩ := hC₂0.1
    by_cases hcase : ks.1 ≤ n
    · exact ⟨ks.1, hcase, by rw [hsu]; exact hs2G⟩
    · refine ⟨ks.1 - n, by omega, ?_⟩
      rw [← hsu, show γ ks.1 = γ (ks.1 - n) + v by rw [hγadd]; congr 1; omega,
        add_right_comm, add_sub_cancel_right] at hs2G'
      exact hs2G'
  obtain ⟨m, g, hg0, hgm, hgV, hgA⟩ := hδ.exists_sequence (hGV haG)
  refine exists_cycle_of_two_periods top bottom left right htop hright γ n hγ0
    (by rw [← hγ0, hγadd, add_zero]) ?_ (fun k _ => hγA k) g m hg0 hgm hgV hgA ?_
  · exact fun k hk => ⟨box_mono (by omega) (hγbox k (by omega)),
      add_mem_box (hγbox k (by omega)) huh (by omega), huper k (by omega)⟩
  · intro h0
    apply hC₂0.2.2
    simp only [hψ, hu] at h0 ⊢
    simp only [Prod.fst_sub, Prod.snd_sub] at h0
    linarith

end LowDimensionalTopology.EuclideanWindow
