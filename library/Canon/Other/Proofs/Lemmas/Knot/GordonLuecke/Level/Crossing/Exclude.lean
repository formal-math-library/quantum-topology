import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.NearFibres
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.StrandEnds
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.Turns

/-!
# A kind crossing excludes itself

At a kind crossing both tangencies are saddles, and near the pair every component from an end of
an arc trivial on one of the levels runs through both. Each half edge of the fibre through the
saddles that runs to an end has below it a strand of each knot, so by the joins at two saddles
the low and the high disc on one side have their ends on the same strands. Then a level of that
knot in the window meets it in two points.

## Main results

* `Canon.GordonLuecke.LevelWindow.false_of_crossing`
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.LevelWindow

open ThinPosition

/-- A window of thin knots other than unknots whose levels do not meet their knots in two points
has no kind crossing. -/
theorem false_of_crossing {S : SurgeryPair} {W : LevelWindow S} (hK : IsThin S.knot)
    (hK' : IsThin S.dual) (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage)
    (hunk' : ¬IsUnknotInSphere S.dual.1.sphereImage)
    (hcount : ∀ a ∈ Ioo W.lo W.hi, levelCount S.knot a ≠ 2)
    (hcount' : ∀ b ∈ Ioo W.dualLo W.dualHi, levelCount S.dual b ≠ 2)
    {p : ℝ × ℝ} {x y : SphereThree} {ψ χ : ℝ → ℝ} {δ : ℝ}
    (h : W.IsKindCrossing p x y ψ χ δ) : False := by
  have hp : p ∈ W.pairs := h.subset (mem_closedBall_self h.crossing.pos.le)
  obtain ⟨J, hmap, hval, hdom, hfx, hfy, hxJ, hyJ⟩ :=
    h.crossing.exists_doubleSaddle W h.subset h.hasSaddleCharts.1 h.hasSaddleCharts.2
  have hO : ∀ e ∈ J.ends, {z | W.strand z = W.strand e ∧
      W.symm.strand (S.map z) = W.symm.strand (S.map e)} ∈ 𝓝 e := by
    rintro e ⟨hef, heq⟩
    rw [hdom] at hef
    rw [hmap, hval] at heq
    exact (W.eventually_strand_eq hef (by rw [heq]; exact hp.1)).and
      (W.eventually_dual_strand_eq hef (by rw [heq]; exact hp.2))
  obtain ⟨V, hV, hrun⟩ := J.exists_nhds_component hO
  rw [hval] at hV
  rw [hdom, hmap] at hrun
  have htan := h.crossing.eventually_tangency_mem W h.subset
    ((J.isOpen_openBox false).mem_nhds hxJ) ((J.isOpen_openBox true).mem_nhds hyJ)
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hV htan)
  set t := min ρ δ
  have ht : t ∈ Ioc 0 δ := ⟨lt_min hρ h.crossing.pos, min_le_right _ _⟩
  have htV : closedBall p t ⊆ V ∩ _ :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hρV
  -- the resolutions on the two sides of the graphs
  have hside : ∀ (c b : Bool) (r : ℝ × ℝ), J.IsResolved r c b ↔
      0 < (bif b then -1 else 1) * saddleSign c * (r.2 - (bif c then χ else ψ) r.1) := by
    intro c b r
    cases c <;> simp [DoubleSaddle.IsResolved, hval, hfx, hfy]
  have hres : ∀ {a b : Bool} {r}, r ∈ crossingRegion p ψ χ δ a b →
      ∀ c, J.IsResolved r c (bif c then b else !a) := by
    intro a b r hr c
    obtain ⟨-, h1, h2⟩ := hr
    rw [hside]
    cases c
    · cases a <;> simp [saddleSign] at h1 ⊢ <;> linarith
    · cases b <;> simp [saddleSign] at h2 ⊢ <;> linarith
  have hturn : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → ∀ (c b : Bool) {r₀},
      r₀ ∈ turnPath p t σ (avoidingSign c σ) → J.IsResolved r₀ (!c) b →
      ∀ r ∈ turnPath p t σ (avoidingSign c σ), J.IsResolved r (!c) b := by
    intro σ hσ c b r₀ hr₀ hres₀ r hr
    rw [hside] at hres₀ ⊢
    have hg : (bif !c then χ else ψ) = bif c then ψ else χ := by cases c <;> rfl
    rw [hg] at hres₀ ⊢
    have h₀ := h.crossing.pos_of_mem_turnPath ht hσ c hr₀
    have h₁ := h.crossing.pos_of_mem_turnPath ht hσ c hr
    set k : ℝ := (bif b then -1 else 1) * saddleSign (!c)
    rcases avoidingSign_eq c hσ with hτ | hτ <;> rw [hτ] at h₀ h₁
    · exact mul_pos (pos_of_mul_pos_left hres₀ (by linarith)) (by linarith)
    · exact mul_pos_of_neg_of_neg (by nlinarith) (by linarith)
  -- the strands below the ends of the half edges
  set zl : HalfEdge → Set (Set SphereThree) := fun k =>
    {v | ∃ e, J.IsEndOf k e ∧ v = W.strand e}
  set wl : HalfEdge → Set (Set SphereThree) := fun k =>
    {v | ∃ e, J.IsEndOf k e ∧ v = W.symm.strand (S.map e)}
  have hthrough : ∀ (res : Bool → Bool) {q : ℝ × ℝ} {z z' : SphereThree},
      q ∈ closedBall p t → (∀ c, J.IsResolved q c (res c)) → z ∈ frontier S.outside →
      S.heights z = q → z' ∈ frontier S.outside →
      z' ∈ connectedComponentIn (S.outside ∩ S.heights ⁻¹' {q}) z → z' ≠ z →
      (∀ c, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ q ∈ turnPath p t σ (avoidingSign c σ) ∧
        ¬Disjoint (connectedComponentIn
          (S.outside ∩ S.heights ⁻¹' turnPath p t σ (avoidingSign c σ)) z) (J.openBox c)) →
      ∃ s o, SaddleJoins.IsThrough J.next res s o ∧
        (zl s = {W.strand z} ∧ zl o = {W.strand z'}) ∧
        wl s = {W.symm.strand (S.map z)} ∧ wl o = {W.symm.strand (S.map z')} := by
    intro res q z z' hqt hq hz hzq hz' hzz hne hmeet
    rcases hrun res q (htV hqt).1 hq z hz hzq with ⟨c, hc⟩ | ⟨s, o, e, e', hs, he, he', hze, hall⟩
    · obtain ⟨σ, hσ, hqσ, hnd⟩ := hmeet c
      exact absurd (hc _ (fun r hr => (htV (mem_turnPath_imp hr ht.1.le hσ
        (avoidingSign_eq c hσ)).1).1) (hturn hσ c _ hqσ (hq _))) hnd
    · obtain ⟨h₁, h₂⟩ := hze
      obtain ⟨h₁', h₂'⟩ := hall z' hz' hzz hne
      have hlab : ∀ (f : SphereThree → Set SphereThree) {k : HalfEdge} {a b : SphereThree},
          J.IsEndOf k a → f b = f a → {v | ∃ e, J.IsEndOf k e ∧ v = f e} = {f b} :=
        fun f k a b ha hab => Set.ext fun v =>
          ⟨fun ⟨u, hu, hv⟩ => hv.trans (by rw [hu.unique ha]; exact hab.symm),
            fun hv => ⟨a, ha, hv.trans hab⟩⟩
      exact ⟨s, o, hs, ⟨hlab _ he h₁, hlab _ he' h₁'⟩,
        hlab (fun u => W.symm.strand (S.map u)) he h₂,
        hlab (fun u => W.symm.strand (S.map u)) he' h₂'⟩
  -- the four axes
  obtain ⟨hu, hd, hr, hl⟩ := mem_crossingRegion_axes h.crossing.rising h.crossing.falling
    h.crossing.rising_self h.crossing.falling_self ht
  have hax : ∀ {a b : Bool} {r}, r ∈ crossingRegion p ψ χ δ a b → r ∈ W.pairs ∧
      S.IsRegularPair r := fun hr => ⟨h.subset hr.1, h.crossing.isRegularPair hr⟩
  have htan' : ∀ r ∈ closedBall p t, ∀ z ∈ S.tangencies, S.heights z = r →
      z ∈ J.openBox false ∧ r.2 = ψ r.1 ∨ z ∈ J.openBox true ∧ r.2 = χ r.1 := fun r hr =>
    (htV hr).2
  have hknot : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → ∀ {a b : Bool} {z z' : SphereThree},
      (p.1 + σ * t, p.2) ∈ crossingRegion p ψ χ δ a b →
      W.IsKnotArcEnds (p.1 + σ * t, p.2) z z' →
      ∃ s o, SaddleJoins.IsThrough J.next (fun c => bif c then b else !a) s o ∧
        (zl s = {W.strand z} ∧ zl o = {W.strand z'}) ∧ wl s = wl o := by
    intro σ hσ a b z z' hreg hz
    obtain ⟨hzf, hzf', hne, hco⟩ := hz.coreOf_eq
    obtain ⟨s, o, hs, hzl, hw, hw'⟩ := hthrough _
      (mem_turnPath_imp (left_mem_turnPath (σ := σ) (τ := σ)) ht.1.le hσ hσ).1
      (hres hreg) hzf hz.heights_eq.1 hzf' hz.mem_component hne.symm
      fun c => ⟨σ, hσ, left_mem_turnPath,
        h.not_disjoint_component_knot ht hσ (O := J.openBox) htan' hz c⟩
    exact ⟨s, o, hs, hzl, by rw [hw, hw', strand, strand, hco]⟩
  have hdual : ∀ {τ : ℝ}, (τ = 1 ∨ τ = -1) → ∀ {a b : Bool} {z z' : SphereThree},
      (p.1, p.2 + τ * t) ∈ crossingRegion p ψ χ δ a b →
      W.IsDualArcEnds (p.1, p.2 + τ * t) z z' →
      ∃ s o, SaddleJoins.IsThrough J.next (fun c => bif c then b else !a) s o ∧
        zl s = zl o ∧ wl s = {W.symm.strand (S.map z)} ∧ wl o = {W.symm.strand (S.map z')} := by
    intro τ hτ a b z z' hreg hz
    obtain ⟨hzf, hzf', hne, hco⟩ := hz.coreOf_eq
    obtain ⟨s, o, hs, ⟨hzl, hzl'⟩, hwl⟩ := hthrough _
      (mem_turnPath_imp (right_mem_turnPath (σ := τ) (τ := τ)) ht.1.le hτ hτ).1
      (hres hreg) hzf hz.heights_eq.1 hzf' hz.mem_component hne.symm
      fun c => ⟨avoidingSign c τ, avoidingSign_eq c hτ,
        by rw [avoidingSign_avoidingSign]; exact right_mem_turnPath,
        h.not_disjoint_component_dual ht (avoidingSign_eq c hτ) (O := J.openBox) htan' c
          (by rw [avoidingSign_avoidingSign]; exact hz)⟩
    exact ⟨s, o, hs, by rw [hzl, hzl', strand, strand, hco], hwl⟩
  -- ends in the four regions
  have hswap : ∀ {P : ℝ → ℝ → Prop} {q : ℝ × ℝ}, (∀ᶠ r in 𝓝 q, P r.2 r.1) →
      ∀ᶠ r in 𝓝 q.swap, P r.1 r.2 := fun {P q} hP =>
    (continuous_swap.tendsto' q.swap q q.swap_swap).eventually hP
  obtain ⟨x₁, x₁', hx₁, hne₁, D, hD, hDe⟩ :=
    exists_low_ends hK hunk (hax hl).1 (hax hl).2 (h.left _ hl).1 (h.left _ hl).2.2
  obtain ⟨x₂, x₂', hx₂, hne₂, E, hE, hEe⟩ :=
    exists_high_ends hK hunk (hax hr).1 (hax hr).2 (h.right _ hr).1 (h.right _ hr).2.2
  obtain ⟨y₁, y₁', hy₁, -, D', hD', hDe'⟩ := exists_low_ends (W := W.symm) hK' hunk'
    (W.swap_mem_pairs (hax hd).1) (hax hd).2.symm (W.hasDualArc_iff.1 (h.lower _ hd).1)
    (hswap (h.lower _ hd).2.2)
  obtain ⟨y₂, y₂', hy₂, -, E', hE', hEe'⟩ := exists_high_ends (W := W.symm) hK' hunk'
    (W.swap_mem_pairs (hax hu).1) (hax hu).2.symm (W.hasDualArc_iff.1 (h.upper _ hu).1)
    (hswap (h.upper _ hu).2.2)
  obtain ⟨z₁, z₁', hz₁, rfl, rfl⟩ := hy₁.exists_isDualArcEnds
  obtain ⟨z₂, z₂', hz₂, rfl, rfl⟩ := hy₂.exists_isDualArcEnds
  obtain ⟨sW, oW, hW, ⟨zW, zW'⟩, -⟩ := hknot (.inr rfl) (a := true) (b := false)
    (by simpa [sub_eq_add_neg] using hl) (by simpa [sub_eq_add_neg] using hx₁)
  obtain ⟨sE, oE, hEt, ⟨zE, zE'⟩, -⟩ := hknot (.inl rfl) (a := false) (b := true)
    (by simpa using hr) (by simpa using hx₂)
  obtain ⟨sS, oS, hS, zS, wS, wS'⟩ := hdual (.inr rfl) (a := false) (b := false)
    (by simpa [sub_eq_add_neg] using hd) (by simpa [sub_eq_add_neg] using hz₁)
  obtain ⟨sN, oN, hN, zN, wN, wN'⟩ := hdual (.inl rfl) (a := true) (b := true)
    (by simpa using hu) (by simpa using hz₂)
  rw [show (fun c => bif c then false else !true) = fun _ : Bool => false from
    funext fun c => by cases c <;> rfl] at hW
  rw [show (fun c => bif c then true else !false) = fun _ : Bool => true from
    funext fun c => by cases c <;> rfl] at hEt
  rw [show (fun c => bif c then false else !false) = not from
    funext fun c => by cases c <;> rfl] at hS
  rw [show (fun c => bif c then true else !true) = id from
    funext fun c => by cases c <;> rfl] at hN
  have hsing : ∀ {u u' v v' : Set SphereThree},
      s(({u} : Set (Set SphereThree)), {u'}) = s({v}, {v'}) → s(u, u') = s(v, v') := by
    intro u u' v v' e
    simpa [Sym2.eq_iff] using e
  rcases SaddleJoins.sym2_eq_or_sym2_eq J.next (fun _ _ => J.next_symm) J.next_irrefl
      (z := zl) (w := wl) hW hN hEt hS (by simpa [zW, zW'] using hne₁)
      (by simpa [zE, zE'] using hne₂) zN zS with e | e
  · rw [zW, zW', zE, zE'] at e
    exact hcount _ (hax hl).1.1 (levelCount_eq_two_of_strand_eq (hax hl).1 (hax hr).1
      (show p.1 - t ≤ p.1 + t by linarith [ht.1]) hD hDe hx₂ hE hEe (hsing e))
  · rw [wN, wN', wS, wS'] at e
    exact hcount' _ (hax hd).1.2 (levelCount_eq_two_of_strand_eq (W := W.symm)
      (W.swap_mem_pairs (hax hd).1) (W.swap_mem_pairs (hax hu).1)
      (show p.2 - t ≤ p.2 + t by linarith [ht.1]) hD' hDe' hy₂ hE' hEe' (hsing e).symm)

end Canon.GordonLuecke.LevelWindow

end
