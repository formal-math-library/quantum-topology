/-
Labels for the slides of two trees of paths.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.CommonLabels

/-!
# Labels for the slides of two trees

Two triangulated surfaces cut the circles alike and carry three paths of one length between the
same vertices on the circles.  On the first the second path is off the third after the start, on
the second the first is, and the second runs with the third up to a branch.  One labelling of the
second surface keeps the labels of the circles and of the third path and puts the inner vertices
of the first path, which are the new labels for the first surface, above those of that surface;
then the inner labels of the second path of the first surface are free on the second.

## Main results

* `exists_tree_labels`: the labels, monotone on every step of a path and on the circles.
-/

open Set Function BordismB TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S₂ : BordismB (ClosedOrientedManifold.empty 1) N} {T : SurfaceTriangulation reversed S p}
  {T₂ : SurfaceTriangulation reversed S₂ p}
  {φ : Fin T.triangulation.numVertices → Fin T₂.triangulation.numVertices} {n : ℕ}

/-- **Labels for the slides of two trees.**  The steps of the paths of the second surface and of
the third path of the first go up where `up` holds: at the start and at the branch `j`, not at the
end. -/
theorem exists_tree_labels (hφ : SurfaceTriangulation.IsCircleMap T T₂ φ)
    {v : Fin 3 → Fin (n + 2) → Fin T.triangulation.numVertices}
    {w : Fin 3 → Fin (n + 2) → Fin T₂.triangulation.numVertices}
    (hv : ∀ l, Injective (v l)) (hw : ∀ l, Injective (w l))
    (hvend : ∀ l c, T.OnCircles {v l c} ↔ c = 0 ∨ c = Fin.last (n + 1))
    (hwend : ∀ l c, T₂.OnCircles {w l c} ↔ c = 0 ∨ c = Fin.last (n + 1))
    (hstart : ∀ l, φ (v l 0) = w l 0)
    (hlast : ∀ l, φ (v l (Fin.last (n + 1))) = w l (Fin.last (n + 1)))
    (hv₁ : ∀ c : Fin n, v 1 c.castSucc.succ ∉ range (v 2))
    (hw₀ : ∀ c : Fin n, w 0 c.castSucc.succ ∉ range (w 2)) (hw₀' : w 0 0 = w 2 0) {j : ℕ}
    (hj : j < n) (hshared : ∀ c : Fin (n + 2), (c : ℕ) ≤ j → w 1 c = w 2 c)
    (hw₁ : ∀ c : Fin n, j ≤ c → w 1 c.castSucc.succ ∉ range (w 2)) {up : Fin (n + 1) → Prop}
    (hup₀ : up 0) (hupj : up ⟨j, Nat.lt_succ_of_lt hj⟩) (hupn : ¬up (Fin.last n))
    (hupv : ∀ c : Fin (n + 1), v 2 c.castSucc < v 2 c.succ ↔ up c)
    (hupw : ∀ l (c : Fin (n + 1)), w l c.castSucc < w l c.succ ↔ up c) :
    ∃ (ρ : Fin T₂.triangulation.numVertices → ℕ) (z : Fin n → ℕ), Injective ρ ∧
      (∀ i, T.OnCircles {i} → ρ (φ i) = i) ∧ (∀ c, ρ (w 2 c) = v 2 c) ∧
      (∀ c : Fin n, ρ (w 0 c.castSucc.succ) = z c) ∧
      StrictMonoOn ρ {x | T₂.OnCircles {x}} ∧
      (Injective z ∧ (∀ c, z c ∉ range (Fin.val : Fin T.triangulation.numVertices → ℕ)) ∧
        Injective (fun c : Fin n => (v 1 c.castSucc.succ : ℕ)) ∧
        ∀ c : Fin n, (v 1 c.castSucc.succ : ℕ) ∉ range ρ) ∧
      ∀ a b, (T₂.OnCircles {a} ∧ T₂.OnCircles {b}) ∨
        (∃ l, ∃ c : Fin (n + 1), (a = w l c.castSucc ∧ b = w l c.succ) ∨
          (b = w l c.castSucc ∧ a = w l c.succ)) → (a < b ↔ ρ a < ρ b) := by
  obtain ⟨ρ, hρ, hcirc, hpath, hmono, hfresh⟩ := exists_common_labels hφ (hv 2) (hw 2) fun c hc =>
    by
      rcases hc.elim (hvend 2 c).1 (hwend 2 c).1 with rfl | rfl
      exacts [⟨(hvend 2 _).2 (Or.inl rfl), hstart 2⟩, ⟨(hvend 2 _).2 (Or.inr rfl), hlast 2⟩]
  have hinner : ∀ l (c : Fin n), ¬T₂.OnCircles {w l c.castSucc.succ} := fun l c h => by
    rcases (hwend l _).1 h with e | e
    · exact Fin.succ_ne_zero _ e
    · exact (Fin.castSucc_lt_last c).ne (Fin.succ_injective _ (e.trans (Fin.succ_last n).symm))
  -- a vertex with an old label
  let Old : Fin T₂.triangulation.numVertices → Prop := fun x =>
    T₂.OnCircles {x} ∨ x ∈ range (w 2)
  have hlow : ∀ {x y}, Old x → ¬Old y → ρ x < ρ y := fun {x y} hx hy => by
    simp only [Old, not_or] at hy
    obtain ⟨-, hw', hc', -⟩ := hfresh y hy.1 hy.2
    rcases hx with hx | ⟨c, rfl⟩
    exacts [hc' x hx, hw' c]
  have hkeep : ∀ {x y}, ¬Old x → ¬Old y → (x < y ↔ ρ x < ρ y) := fun {x y} hx hy => by
    simp only [Old, not_or] at hx hy
    exact (hfresh y hy.1 hy.2).2.2.2 x hx.1 hx.2
  have htwo : ∀ c : Fin (n + 1),
      w 2 c.castSucc < w 2 c.succ ↔ ρ (w 2 c.castSucc) < ρ (w 2 c.succ) := fun c => by
    rw [hupw, hpath, hpath, Fin.val_fin_lt, hupv]
  -- the steps of a path which runs with the third one up to `i`
  have hstep : ∀ l (i : ℕ) (hi : i < n + 1), i < n → up ⟨i, hi⟩ →
      (∀ c : Fin (n + 2), (c : ℕ) ≤ i → w l c = w 2 c) →
      (∀ c : Fin n, i ≤ c → w l c.castSucc.succ ∉ range (w 2)) → ∀ c : Fin (n + 1),
      w l c.castSucc < w l c.succ ↔ ρ (w l c.castSucc) < ρ (w l c.succ) := by
    intro l i hi hin hupi hsame hoff c
    have hnew : ∀ d : Fin n, i ≤ d → ¬Old (w l d.castSucc.succ) := fun d hd h =>
      h.elim (hinner l d) (hoff d hd)
    rcases lt_trichotomy (c : ℕ) i with hc | hc | hc
    · rw [hsame _ (by simp; omega), hsame _ (by simp; omega)]
      exact htwo c
    · obtain rfl : c = ⟨i, hi⟩ := Fin.ext hc
      have hy : ¬Old (w l (⟨i, hi⟩ : Fin (n + 1)).succ) := hnew ⟨i, hin⟩ le_rfl
      have hx : Old (w l (⟨i, hi⟩ : Fin (n + 1)).castSucc) :=
        Or.inr ⟨_, (hsame _ le_rfl).symm⟩
      exact iff_of_true ((hupw l _).2 hupi) (hlow hx hy)
    · obtain ⟨d, hd⟩ : ∃ d : Fin n, d.castSucc.succ = c.castSucc :=
        ⟨⟨(c : ℕ) - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hdi : i ≤ (d : ℕ) := by
        have := congrArg Fin.val hd
        simp at this
        omega
      have hx : ¬Old (w l c.castSucc) := hd ▸ hnew d hdi
      by_cases hcn : c = Fin.last n
      · subst hcn
        have hy : Old (w l (Fin.last n).succ) := Or.inl ((hwend l _).2 (Or.inr (Fin.succ_last n)))
        exact iff_of_false (mt (hupw l _).1 hupn) (hlow hy hx).asymm
      · obtain ⟨e, rfl⟩ := Fin.exists_castSucc_eq.2 hcn
        exact hkeep hx (hnew e (le_of_lt hc))
  have hall : ∀ l (c : Fin (n + 1)),
      w l c.castSucc < w l c.succ ↔ ρ (w l c.castSucc) < ρ (w l c.succ) := by
    intro l
    fin_cases l
    · exact hstep 0 0 (Nat.succ_pos n) (by omega) hup₀
        (fun c hc => by obtain rfl : c = 0 := Fin.ext (Nat.le_zero.1 hc); exact hw₀')
        fun c _ => hw₀ c
    · exact hstep 1 j (Nat.lt_succ_of_lt hj) hj hupj hshared hw₁
    · exact htwo
  refine ⟨ρ, fun c => ρ (w 0 c.castSucc.succ), hρ, hcirc, hpath, fun _ => rfl, hmono,
    ⟨fun a b e => Fin.castSucc_injective _ (Fin.succ_injective _ (hw 0 (hρ e))), ?_,
      fun a b e => Fin.castSucc_injective _ (Fin.succ_injective _ (hv 1 (Fin.ext e))), ?_⟩, ?_⟩
  · rintro c ⟨x, hx : (x : ℕ) = ρ (w 0 c.castSucc.succ)⟩
    have := (hfresh _ (hinner 0 c) (hw₀ c)).1
    have := x.isLt
    omega
  · rintro c ⟨x, hx⟩
    by_cases hxc : T₂.OnCircles {x}
    · obtain ⟨i, hi, rfl⟩ := hφ.surjOn hxc
      rw [hcirc i hi] at hx
      rcases (hvend 1 _).1 (Fin.ext hx ▸ hi) with e | e
      · exact Fin.succ_ne_zero _ e
      · exact (Fin.castSucc_lt_last c).ne (Fin.succ_injective _ (e.trans (Fin.succ_last n).symm))
    by_cases hxw : x ∈ range (w 2)
    · obtain ⟨d, rfl⟩ := hxw
      rw [hpath d] at hx
      exact hv₁ c ⟨d, Fin.ext hx⟩
    · have := (hfresh x hxc hxw).1
      have := (v 1 c.castSucc.succ).isLt
      omega
  · rintro a b (⟨ha, hb⟩ | ⟨l, c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (hmono.lt_iff_lt ha hb).symm
    · exact hall l c
    · have hne := (hw l).ne c.castSucc_lt_succ.ne
      have hneρ := hρ.ne hne
      have := hall l c
      rcases lt_or_gt_of_ne hne with h | h
      · exact iff_of_false h.asymm (this.1 h).asymm
      · exact iff_of_true h ((lt_or_gt_of_ne hneρ).resolve_left fun h' => (this.2 h').asymm h)

end ShortProofs.TuraevViroExtended

end
