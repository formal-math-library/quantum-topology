import Canon.Lemmas.Surface.DartPattern.Sink

/-!
# Finding a sink or a source with safe cuts

In a dart pattern without interior vertices in which every component has two boundary darts,
let some triangle have two interior sides.  Then flips lead to a pattern with an interior dart
`s` in sink or in source position and an interior dart `t` in the triangle of `s` such that the
cuts along `s` and along `t` are both safe.

The proof first finds, by flips, a boundary dart whose triangle has two interior sides, one of
them not a loop and the cut along the other one safe; each flip that is needed lowers the number
of loops.  Then the side that is not a loop is brought to sink or source position.
-/

namespace Surface

namespace DartPattern

variable {D : Type*} [DecidableEq D] {P : DartPattern D}

variable (P) in
/-- A *selected* boundary dart: the two other sides of its triangle are interior, and one of them
is not a loop while the cut along the other is safe. -/
def Selected (β : D) : Prop :=
  P.tw β = β ∧ P.tw (P.nx β) ≠ P.nx β ∧ P.tw (P.nx (P.nx β)) ≠ P.nx (P.nx β) ∧
    ((¬ P.IsLoop (P.nx (P.nx β)) ∧ P.Safe (P.nx β)) ∨
      (¬ P.IsLoop (P.nx β) ∧ P.Safe (P.nx (P.nx β))))

/-- A boundary dart whose triangle has two interior sides is selected, unless some loop can be
flipped to an edge that is not a loop. -/
theorem NoPuncture.selected_or_exists_loop (hP : P.NoPuncture) (h2 : P.TwoBdry) {β : D}
    (hβ : P.tw β = β) (hz : P.tw (P.nx β) ≠ P.nx β)
    (hy : P.tw (P.nx (P.nx β)) ≠ P.nx (P.nx β)) :
    P.Selected β ∨
      ∃ x, P.IsLoop x ∧ P.out (P.nx (P.nx x)) ≠ P.out (P.nx (P.nx (P.tw x))) := by
  have oy : P.out (P.tw (P.nx (P.nx β))) = β := by
    rw [hP.out_tw hy, P.nx_cube, out_of_bdry hβ]
  have oz : P.out (P.tw (P.nx β)) = P.out (P.nx (P.nx β)) := hP.out_tw hz
  by_cases ly : P.IsLoop (P.nx (P.nx β))
  · have hyβ : P.out (P.nx (P.nx β)) = β := ly.2.trans oy
    by_cases lz : P.IsLoop (P.nx β)
    · have hzβ : P.out (P.nx β) = β := (lz.2.trans oz).trans hyβ
      right
      by_contra hno
      push Not at hno
      have hnx : ∀ e ∈ {e | P.out e = β ∧ P.out (P.nx e) = β ∧ P.out (P.nx (P.nx e)) = β},
          P.nx e ∈ {e | P.out e = β ∧ P.out (P.nx e) = β ∧ P.out (P.nx (P.nx e)) = β} := by
        rintro e ⟨h1, h3, h4⟩
        exact ⟨h3, h4, by rw [P.nx_cube]; exact h1⟩
      have htw : ∀ e ∈ {e | P.out e = β ∧ P.out (P.nx e) = β ∧ P.out (P.nx (P.nx e)) = β},
          P.tw e ∈ {e | P.out e = β ∧ P.out (P.nx e) = β ∧ P.out (P.nx (P.nx e)) = β} := by
        rintro e ⟨h1, h3, h4⟩
        by_cases he : P.tw e = e
        · rw [he]
          exact ⟨h1, h3, h4⟩
        · have h5 : P.out (P.tw e) = β := (hP.out_tw he).trans h3
          refine ⟨h5, (hP.out_rot he).trans h1, ?_⟩
          rw [← hno e ⟨he, h1.trans h5.symm⟩]
          exact h4
      have hmem : β ∈ {e | P.out e = β ∧ P.out (P.nx e) = β ∧ P.out (P.nx (P.nx e)) = β} :=
        ⟨out_of_bdry hβ, hzβ, hyβ⟩
      obtain ⟨b, b', hbb', hb, hb', hc, hc'⟩ := h2 β
      have e1 := ((Conn.mem_iff hnx htw hc).1 hmem).1
      have e2 := ((Conn.mem_iff hnx htw hc').1 hmem).1
      rw [out_of_bdry hb] at e1
      rw [out_of_bdry hb'] at e2
      exact hbb' (e1.trans e2.symm)
    · by_cases hm : P.Mono (P.tw (P.nx (P.nx β)))
      · right
        refine ⟨_, ly, ?_⟩
        rw [hm.2, oy, P.nx_cube]
        exact fun h => lz ⟨hz, (h.trans hyβ.symm).trans oz.symm⟩
      · left
        refine ⟨hβ, hz, hy, Or.inr ⟨lz, hP.safe_of_not_mono h2 (fun hm' => lz ⟨hz, ?_⟩) hm⟩⟩
        rw [oz, ← hm'.2, P.nx_cube]
  · by_cases lz : P.IsLoop (P.nx β)
    · by_cases hm : P.Mono (P.tw (P.nx β))
      · right
        refine ⟨_, lz, ?_⟩
        rw [hm.2, oz, P.nx_cube, out_of_bdry hβ]
        exact fun h => ly ⟨hy, h.symm.trans oy.symm⟩
      · left
        refine ⟨hβ, hz, hy, Or.inl ⟨ly, hP.safe_of_not_mono h2 (fun hm' => ly ⟨hy, ?_⟩) hm⟩⟩
        rw [oy, hm'.1, ← hm'.2, P.nx_cube, out_of_bdry hβ]
    · left
      exact ⟨hβ, hz, hy, Or.inl ⟨ly, hP.safe_of_not_isLoop h2 hz lz⟩⟩

/-- If a component has two interior edges and no boundary dart whose triangle has two interior
sides, then one flip, whose new edge is not a loop, creates such a boundary dart. -/
theorem NoPuncture.exists_flip_two_interior (hP : P.NoPuncture) (h2 : P.TwoBdry)
    {d e₁ e₂ : D} (hc₁ : P.Conn d e₁) (hc₂ : P.Conn d e₂) (h₁ : P.tw e₁ ≠ e₁)
    (h₂ : P.tw e₂ ≠ e₂) (hne : e₂ ≠ e₁) (hne' : e₂ ≠ P.tw e₁)
    (hno : ∀ β, P.tw β = β → P.tw (P.nx β) = P.nx β ∨ P.tw (P.nx (P.nx β)) = P.nx (P.nx β)) :
    ∃ x β, P.tw x ≠ x ∧ P.out (P.nx (P.nx x)) ≠ P.out (P.nx (P.nx (P.tw x))) ∧ P.tw β = β ∧
      P.tw ((P.flip x).nx β) ≠ (P.flip x).nx β ∧
      P.tw ((P.flip x).nx ((P.flip x).nx β)) ≠ (P.flip x).nx ((P.flip x).nx β) := by
  -- a triangle of the component has an interior side
  have T : ∀ b, P.Conn d b → P.tw b = b → P.tw (P.nx b) = P.nx b →
      P.tw (P.nx (P.nx b)) ≠ P.nx (P.nx b) := by
    intro b hc hb hb1 hb2
    have hnx : ∀ e ∈ {e | e = b ∨ e = P.nx b ∨ e = P.nx (P.nx b)},
        P.nx e ∈ {e | e = b ∨ e = P.nx b ∨ e = P.nx (P.nx b)} := by
      rintro e (rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (P.nx_cube _)
    have hfix : ∀ e ∈ {e | e = b ∨ e = P.nx b ∨ e = P.nx (P.nx b)}, P.tw e = e := by
      rintro e (rfl | rfl | rfl)
      · exact hb
      · exact hb1
      · exact hb2
    have htw : ∀ e ∈ {e | e = b ∨ e = P.nx b ∨ e = P.nx (P.nx b)},
        P.tw e ∈ {e | e = b ∨ e = P.nx b ∨ e = P.nx (P.nx b)} := fun e he => by
      rw [hfix e he]
      exact he
    have hd := (Conn.mem_iff hnx htw hc).2 (Or.inl rfl)
    exact h₁ (hfix _ ((Conn.mem_iff hnx htw hc₁).1 hd))
  -- a boundary dart followed by a boundary dart and then an interior dart
  obtain ⟨u, hcu, hu, hβ, hz⟩ : ∃ u, P.Conn d u ∧ P.tw u = u ∧ P.tw (P.nx u) = P.nx u ∧
      P.tw (P.nx (P.nx u)) ≠ P.nx (P.nx u) := by
    obtain ⟨b, -, -, hb, -, hc, -⟩ := h2 d
    by_cases hb1 : P.tw (P.nx b) = P.nx b
    · exact ⟨b, hc, hb, hb1, T b hc hb hb1⟩
    · have hb2 : P.tw (P.nx (P.nx b)) = P.nx (P.nx b) := (hno b hb).resolve_left hb1
      refine ⟨P.nx (P.nx b), hc.trans (conn_nx_nx b), hb2, ?_, ?_⟩
      · rw [P.nx_cube]
        exact hb
      · rw [P.nx_cube]
        exact hb1
  have hz' := P.tw_tw_ne hz
  have hnz : P.nx (P.nx (P.nx u)) = u := P.nx_cube u
  -- the triangle beyond the interior side has an interior side
  have hmn : ¬ (P.tw (P.nx (P.tw (P.nx (P.nx u)))) = P.nx (P.tw (P.nx (P.nx u))) ∧
      P.tw (P.nx (P.nx (P.tw (P.nx (P.nx u))))) = P.nx (P.nx (P.tw (P.nx (P.nx u))))) := by
    rintro ⟨hm, hn⟩
    have hnx : ∀ e ∈ {e | (e = u ∨ e = P.nx u ∨ e = P.nx (P.nx u)) ∨
        e = P.tw (P.nx (P.nx u)) ∨ e = P.nx (P.tw (P.nx (P.nx u))) ∨
        e = P.nx (P.nx (P.tw (P.nx (P.nx u))))},
        P.nx e ∈ {e | (e = u ∨ e = P.nx u ∨ e = P.nx (P.nx u)) ∨
        e = P.tw (P.nx (P.nx u)) ∨ e = P.nx (P.tw (P.nx (P.nx u))) ∨
        e = P.nx (P.nx (P.tw (P.nx (P.nx u))))} := by
      rintro e ((rfl | rfl | rfl) | rfl | rfl | rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inl hnz)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl (P.nx_cube _))
    have hint : ∀ e ∈ {e | (e = u ∨ e = P.nx u ∨ e = P.nx (P.nx u)) ∨
        e = P.tw (P.nx (P.nx u)) ∨ e = P.nx (P.tw (P.nx (P.nx u))) ∨
        e = P.nx (P.nx (P.tw (P.nx (P.nx u))))}, P.tw e ≠ e →
        e = P.nx (P.nx u) ∨ e = P.tw (P.nx (P.nx u)) := by
      rintro e ((rfl | rfl | rfl) | rfl | rfl | rfl) he
      · exact absurd hu he
      · exact absurd hβ he
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hm he
      · exact absurd hn he
    have htw : ∀ e ∈ {e | (e = u ∨ e = P.nx u ∨ e = P.nx (P.nx u)) ∨
        e = P.tw (P.nx (P.nx u)) ∨ e = P.nx (P.tw (P.nx (P.nx u))) ∨
        e = P.nx (P.nx (P.tw (P.nx (P.nx u))))},
        P.tw e ∈ {e | (e = u ∨ e = P.nx u ∨ e = P.nx (P.nx u)) ∨
        e = P.tw (P.nx (P.nx u)) ∨ e = P.nx (P.tw (P.nx (P.nx u))) ∨
        e = P.nx (P.nx (P.tw (P.nx (P.nx u))))} := fun e he => by
      by_cases hfix : P.tw e = e
      · rw [hfix]
        exact he
      · rcases hint e he hfix with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr (P.tw_tw _)))
    have hd := (Conn.mem_iff hnx htw hcu).2 (Or.inl (Or.inl rfl))
    have m1 := hint _ ((Conn.mem_iff hnx htw hc₁).1 hd) h₁
    have m2 := hint _ ((Conn.mem_iff hnx htw hc₂).1 hd) h₂
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    · exact hne rfl
    · exact hne' rfl
    · exact hne' (P.tw_tw _).symm
    · exact hne rfl
  have F := hP.flipFacts hz
  have na := F.nx_a
  have nb := F.nx_b
  have nc := F.nx_c
  have nxx := F.nx_x
  rw [hnz] at na
  refine ⟨P.nx (P.nx u), ?_⟩
  have hloop : P.out (P.nx (P.nx (P.nx (P.nx u)))) ≠
      P.out (P.nx (P.nx (P.tw (P.nx (P.nx u))))) := by
    rw [hnz, out_of_bdry hβ]
    intro h
    have h3 := hP.eq_of_out_eq_nx hu h.symm
    have h4 := congrArg P.nx h3
    rw [P.nx_cube] at h4
    exact hz h4
  by_cases hm : P.tw (P.nx (P.tw (P.nx (P.nx u)))) = P.nx (P.tw (P.nx (P.nx u)))
  · have hn : P.tw (P.nx (P.nx (P.tw (P.nx (P.nx u))))) ≠
        P.nx (P.nx (P.tw (P.nx (P.nx u)))) := fun hn => hmn ⟨hm, hn⟩
    refine ⟨u, hz, hloop, hu, ?_, ?_⟩
    · rw [na]
      exact hz
    · rw [na, nxx]
      exact hn
  · refine ⟨P.nx u, hz, hloop, hβ, ?_, ?_⟩
    · rw [hnz] at nb
      rw [nb]
      exact hm
    · rw [hnz] at nb
      rw [nb, nc]
      exact hz'

/-- **Selection.**  If a component has two interior edges, then flips lead to a pattern with a
selected boundary dart. -/
theorem NoPuncture.exists_flips_selected [Finite D] (hP : P.NoPuncture) (h2 : P.TwoBdry)
    {d e₁ e₂ : D} (hc₁ : P.Conn d e₁) (hc₂ : P.Conn d e₂) (h₁ : P.tw e₁ ≠ e₁)
    (h₂ : P.tw e₂ ≠ e₂) (hne : e₂ ≠ e₁) (hne' : e₂ ≠ P.tw e₁) :
    ∃ P' β, Flips P P' ∧ P'.Selected β := by
  obtain ⟨n, hn⟩ : ∃ n, P.loopCount = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    -- first make sure that some boundary dart has a triangle with two interior sides
    obtain ⟨P₁, β, hf₁, hle, hβ, hz, hy⟩ : ∃ P₁ β, Flips P P₁ ∧ P₁.loopCount ≤ P.loopCount ∧
        P.tw β = β ∧ P.tw (P₁.nx β) ≠ P₁.nx β ∧ P.tw (P₁.nx (P₁.nx β)) ≠ P₁.nx (P₁.nx β) := by
      by_cases hE : ∃ β, P.tw β = β ∧ P.tw (P.nx β) ≠ P.nx β ∧
          P.tw (P.nx (P.nx β)) ≠ P.nx (P.nx β)
      · obtain ⟨β, h⟩ := hE
        exact ⟨P, β, Flips.refl P, le_rfl, h⟩
      · push Not at hE
        obtain ⟨x, β, hx, hl, h⟩ := hP.exists_flip_two_interior h2 hc₁ hc₂ h₁ h₂ hne hne'
          (fun β hβ => or_iff_not_imp_left.2 (hE β hβ))
        exact ⟨P.flip x, β, Flips.single hx, hP.loopCount_flip_le hx hl, h⟩
    have hP₁ := hf₁.noPuncture hP
    have h2₁ := hf₁.twoBdry hP h2
    have htw₁ : P₁.tw = P.tw := hf₁.tw_eq
    rcases hP₁.selected_or_exists_loop h2₁ (by rw [htw₁]; exact hβ) (by rw [htw₁]; exact hz)
      (by rw [htw₁]; exact hy) with hsel | ⟨x, hx, hl⟩
    · exact ⟨P₁, β, hf₁, hsel⟩
    · have hlt := hP₁.loopCount_flip_lt hx hl
      have hf₂ : Flips P (P₁.flip x) := hf₁.trans (Flips.single hx.1)
      have htw₂ : (P₁.flip x).tw = P.tw := hf₂.tw_eq
      obtain ⟨P', β', hf', hsel⟩ := ih (P₁.flip x).loopCount (by omega) (hf₂.noPuncture hP)
        (hf₂.twoBdry hP h2) ((hf₂.conn_iff hP).2 hc₁) ((hf₂.conn_iff hP).2 hc₂)
        (by rw [htw₂]; exact h₁) (by rw [htw₂]; exact h₂) (by rw [htw₂]; exact hne') rfl
      exact ⟨P', β', hf₂.trans hf', hsel⟩

/-- **A sink or a source with safe cuts.**  In a pattern without interior vertices, with two
boundary darts in every component and with a triangle that has two interior sides, flips lead to
a pattern with interior darts `s` and `t` such that `s` is in sink position and `t` is the dart
before `s`, or `s` is in source position and `t` is the dart after `s`; moreover the cuts along
`s` and along `t` are safe. -/
theorem NoPuncture.exists_flips_sink_or_source [Finite D] (hP : P.NoPuncture) (h2 : P.TwoBdry)
    {d : D} (hd : P.tw d ≠ d) (hd' : P.tw (P.nx d) ≠ P.nx d) :
    ∃ P' s t, Flips P P' ∧ P'.tw s ≠ s ∧ P'.tw t ≠ t ∧ P'.Safe s ∧ P'.Safe t ∧
      ((P'.tw (P'.nx s) = P'.nx s ∧ P'.tw (P'.nx (P'.tw s)) = P'.nx (P'.tw s) ∧
          t = P'.nx (P'.nx s)) ∨
        (P'.tw (P'.nx (P'.nx s)) = P'.nx (P'.nx s) ∧
          P'.tw (P'.nx (P'.nx (P'.tw s))) = P'.nx (P'.nx (P'.tw s)) ∧ t = P'.nx s)) := by
  obtain ⟨P₁, β, hf₁, hβ, hz, hy, hsel⟩ := hP.exists_flips_selected h2 (conn_refl d) (conn_nx d)
    hd hd' (P.nx_ne d) (fun h => hP.tw_ne_nx d h.symm)
  have hP₁ := hf₁.noPuncture hP
  have h2₁ := hf₁.twoBdry hP h2
  rcases hsel with ⟨hl, hs⟩ | ⟨hl, hs⟩
  · obtain ⟨P₂, hf₂, n1, n2, n3, hs'⟩ := hP₁.exists_flips_sink hy
      (by rw [P₁.nx_cube]; exact hβ) (fun h => hl ⟨hy, h⟩)
    have htw : P₂.tw = P₁.tw := hf₂.tw_eq
    have hP₂ := hf₂.noPuncture hP₁
    have h2₂ := hf₂.twoBdry hP₁ h2₁
    rw [P₁.nx_cube] at n1 n2 hs'
    refine ⟨P₂, P₁.nx (P₁.nx β), P₁.nx β, hf₁.trans hf₂, by rw [htw]; exact hy,
      by rw [htw]; exact hz, ?_, hs' hs, Or.inl ⟨?_, ?_, ?_⟩⟩
    · refine h2₂.safe_of_bdry (b := P₂.nx (P₁.nx (P₁.nx β)))
        (b' := P₂.nx (P₂.tw (P₁.nx (P₁.nx β)))) (by rw [htw]; exact hy) ?_ ?_
        (conn_nx (P := P₂.cut _) _) (conn_nx (P := P₂.cut _) _)
      · rw [n1, htw]
        exact hβ
      · rw [htw]
        exact n3
    · rw [n1, htw]
      exact hβ
    · rw [htw]
      exact n3
    · rw [n1, n2]
  · obtain ⟨P₂, hf₂, n1, n2, n3, hs'⟩ := hP₁.exists_flips_source hz
      (by rw [P₁.nx_cube]; exact hβ) (fun h => hl ⟨hz, h⟩)
    have htw : P₂.tw = P₁.tw := hf₂.tw_eq
    have hP₂ := hf₂.noPuncture hP₁
    have h2₂ := hf₂.twoBdry hP₁ h2₁
    rw [P₁.nx_cube] at n2
    refine ⟨P₂, P₁.nx β, P₁.nx (P₁.nx β), hf₁.trans hf₂, by rw [htw]; exact hz,
      by rw [htw]; exact hy, ?_, hs' hs, Or.inr ⟨?_, ?_, n1.symm⟩⟩
    · refine h2₂.safe_of_bdry (b := P₂.nx (P₂.nx (P₁.nx β)))
        (b' := P₂.nx (P₂.nx (P₂.tw (P₁.nx β)))) (by rw [htw]; exact hz) ?_ ?_
        (conn_nx_nx (P := P₂.cut _) _) (conn_nx_nx (P := P₂.cut _) _)
      · rw [n1, n2, htw]
        exact hβ
      · rw [htw]
        exact n3
    · rw [n1, n2, htw]
      exact hβ
    · rw [htw]
      exact n3

end DartPattern

end Surface
