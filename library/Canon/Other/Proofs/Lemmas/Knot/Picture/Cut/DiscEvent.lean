import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscWindows
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimWindowsNear

/-!
# Codes over a disc during a short part of a moving link

Let a moving link in general position cross a circle cleanly and be calm outside it. During a
short part of its time the numbered ends over the circle stay in windows when they move
continuously, so the codes over the disc at the two times of the part are equivalent by moves.

## Main results

* `Canon.CurveFamily.exists_moveEquiv_near`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.CurveFamily

variable {F G : CurveFamily} {c : ℝ × ℝ} {r σ : ℝ}

/-- The link at a time of a part is that of the whole at that time. -/
private theorem subFamily_link (F : CurveFamily) {α β y x : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (h : α + y * (β - α) = x) : (F.subFamily hα hβ).link hy = F.link hx := by
  subst h
  rfl

/-- Numbered ends on the circle that move continuously and begin in their windows stay there. -/
private theorem exists_mem_window {k : ℕ} {comp : Fin k → Fin G.numComponents} {t : Fin k → ℝ}
    {η : ℝ} {flag : Fin k → Bool} (hw : G.HasRimWindows c r comp t η flag)
    {e : ℝ → Fin k → PictureEnd}
    (he : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (G.link hτ).IsRimList c r (e τ))
    (hc : ∀ j, ContinuousOn (fun τ => (e τ j).1) (Icc 0 1)) {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1}
    (hnum : ∀ j, (G.link h₀).curve (comp j) (t j) = (e 0 j).1) :
    ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ j, ∃ s ∈ Ioo (t j - η) (t j + η),
      (G.link hτ).curve (comp j) s = (e τ j).1 := by
  intro τ hτ j
  let P : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun j' z =>
    !₂[(G.plane (comp j') z).1, (G.plane (comp j') z).2, G.height (comp j') z]
  have hP : ∀ j', Continuous (P j') := fun j' => by
    have := (G.contDiff_plane (comp j')).continuous
    have := (G.contDiff_height (comp j')).continuous
    fun_prop
  have hη := hw.pos
  let A : Fin k → Set ℝ := fun j' =>
    Prod.fst '' {z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (t j' - η) (t j' + η) | P j' z = (e z.1 j).1}
  have hclosed : ∀ j', IsClosed (A j') := fun j' => by
    refine (IsCompact.image ?_ continuous_fst).isClosed
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun z hz => hz.1
    have h : ContinuousOn (fun z : ℝ × ℝ => (P j' z, (e z.1 j).1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (t j' - η) (t j' + η)) :=
      (hP j').continuousOn.prodMk ((hc j).comp continuousOn_fst fun z hz => hz.1)
    exact h.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_diagonal
  have hmem : ∀ {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {j' s},
      s ∈ Icc (t j' - η) (t j' + η) → (G.link hy).curve (comp j') s = (e y j).1 → y ∈ A j' :=
    fun {y} hy {j' s} hs h => ⟨(y, s), ⟨⟨hy, hs⟩, h⟩, rfl⟩
  have hcover : Icc (0 : ℝ) 1 ⊆ A j ∪ ⋃ j' ∈ ({j}ᶜ : Set (Fin k)), A j' := fun y hy => by
    obtain ⟨i, s, hs, -⟩ := (he y hy).1 j
    have hon : G.sqDist c i (y, s) = r ^ 2 := by
      have h := (he y hy).sq_add_sq j
      rw [← hs] at h
      exact h
    obtain ⟨j', u, hu, hsame⟩ := hw.exists_window hy hon
    have h := hmem hy (Ioo_subset_Icc_self hu)
      (((G.link hy).curve_eq_of_sameParam hsame).symm.trans hs)
    by_cases hj : j' = j
    · exact .inl (hj ▸ h)
    · exact .inr (mem_iUnion₂.2 ⟨j', hj, h⟩)
  have hdisj : ∀ {y}, y ∈ Icc (0 : ℝ) 1 → ∀ {j'}, y ∈ A j → y ∈ A j' → j = j' := by
    rintro y hy j' ⟨⟨_, s⟩, ⟨⟨-, hs⟩, hz⟩, rfl⟩ ⟨⟨_, u⟩, ⟨⟨-, hu⟩, hz'⟩, e₁⟩
    dsimp only at e₁
    subst e₁
    exact (hw.disjoint j j' s hs u hu ((G.link hy).eq_imp (comp j) (comp j') s u
      (show P j _ = P j' _ from hz.trans hz'.symm))).1
  have hin : τ ∈ A j := by
    by_contra hn
    obtain ⟨y, hy, hy₁, hy₂⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) _ _ (hclosed j)
      ((Set.toFinite _).isClosed_biUnion fun j' _ => hclosed j') hcover
      ⟨0, h₀, hmem h₀ ⟨by linarith, by linarith⟩ (hnum j)⟩
      ⟨τ, hτ, (hcover hτ).resolve_left hn⟩
    obtain ⟨j', hj', h⟩ := mem_iUnion₂.1 hy₂
    exact hj' (hdisj hy hy₁ h).symm
  obtain ⟨⟨y, s⟩, ⟨⟨-, hs⟩, hz⟩, rfl⟩ := hin
  dsimp only at hs hz hτ ⊢
  refine ⟨s, ?_, hz⟩
  obtain ⟨x, ⟨hx, hxe⟩, -⟩ := hw.existsUnique_crossing hτ j
  have hon : G.sqDist c (comp j) (y, s) = r ^ 2 := by
    have h := (he y hτ).sq_add_sq j
    rw [← hz] at h
    exact h
  rwa [(hw.strictMonoOn hτ j).injOn hs (Ioo_subset_Icc_self hx) (by simp only [hon, hxe])]

/-- **Codes over a disc during a short part of the time.** Near every time of a moving link in
general position that crosses a circle cleanly and is calm outside it, the codes over the disc at
two times of general position are equivalent by moves, if their ends are joined by numbered ends
that move continuously. -/
theorem exists_moveEquiv_near (hGP : F.IsInGeneralPosition) (hF : F.CrossesCleanly c r)
    (hcalm : F.IsCalmOutside c r) (hr : 0 < r) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ α β (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1), α < β → |α - σ| < ε →
      |β - σ| < ε → (F.link hα).IsGeneric → (F.link hβ).IsGeneric →
      ∀ {k : ℕ} (e : ℝ → Fin k → PictureEnd),
        (∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ∈ Icc α β → (F.link hτ).IsRimList c r (e τ)) →
        (∀ j, ContinuousOn (fun τ => (e τ j).1) (Icc α β)) →
        (∀ τ ∈ Icc α β, ∀ j, (e τ j).2 = (e α j).2) →
        ∀ {T T' : VirtualTangleDiagram k} {point ends circle},
          (F.link hα).IsTangleIn c r T point ends (e α) circle →
          ∀ {point' ends' circle'}, (F.link hβ).IsTangleIn c r T' point' ends' (e β) circle' →
            T.MoveEquiv T' := by
  classical
  let C := Finset.univ.filter fun i => ∃ s, F.sqDist c i (σ, s) ≤ r ^ 2
  obtain ⟨ε₁, hε₁, hreach, -⟩ := exists_hasRimWindows_near hr hF hcalm hσ
  obtain ⟨ε₂, hε₂, -, hwin⟩ :=
    exists_hasRimWindows_near hr (hF.restrict (C := C)) hcalm.restrict hσ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun α β hα hβ hαβ hαε hβε hgα hgβ k e he hc hflag T T' point
    ends circle hT point' ends' circle' hT' => ?_⟩
  have hsub : ∀ y ∈ Icc (0 : ℝ) 1, α + y * (β - α) ∈ Icc α β := fun y hy =>
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hnear : ∀ x ∈ Icc α β, |x - σ| < ε₁ := fun x hx => by
    obtain ⟨a₁, a₂⟩ := abs_lt.1 (hαε.trans_le (min_le_left ε₁ ε₂))
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (hβε.trans_le (min_le_left ε₁ ε₂))
    exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hC : ∀ x (hx : x ∈ Icc (0 : ℝ) 1), x ∈ Icc α β → ∀ i s,
      (F.link hx).shadow i s ∈ roundDisc c r → i ∈ C := fun x hx hxI i s h => by
    rw [congrFun (link_shadow hx i) s] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hreach x (hnear x hxI) i).1 ⟨s, h⟩⟩
  have hlist : ∀ y, ∀ hy : y ∈ Icc (0 : ℝ) 1, (((F.restrict C).subFamily hα hβ).link hy).IsRimList
      c r (e (α + y * (β - α))) := fun y hy =>
    (he _ (mem_Icc_subFamily hα hβ hy) (hsub y hy)).sublink
      (hC _ (mem_Icc_subFamily hα hβ hy) (hsub y hy))
  have hIα : α ∈ Icc α β := left_mem_Icc.2 hαβ.le
  have hIβ : β ∈ Icc α β := right_mem_Icc.2 hαβ.le
  obtain ⟨comp, t, η, hw, hnum⟩ := hwin α β hα hβ (hαε.trans_le (min_le_right _ _))
    (hβε.trans_le (min_le_right _ _)) (e α) ((he α hα hIα).sublink (hC α hα hIα))
  set e' : ℝ → Fin k → PictureEnd := fun y => e (α + y * (β - α))
  have he₀ : e' 0 = e α := by simp [e']
  have he₁ : e' 1 = e β := by simp [e']
  have hcont : ∀ j, ContinuousOn (fun y => (e' y j).1) (Icc 0 1) := fun j =>
    (hc j).comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hsub
  refine moveEquiv_of_hasRimWindows (h₀ := ⟨le_rfl, zero_le_one⟩) (h₁ := ⟨zero_le_one, le_rfl⟩)
    (hGP.restrict.subFamily hαβ hgα.sublink hgβ.sublink) hw hr (e := e') hlist
    (fun y hy j => (hflag _ (hsub y hy) j).trans (by rw [he₀]))
    (exists_mem_window hw hlist hcont (h₀ := ⟨le_rfl, zero_le_one⟩) fun j => ?_)
    (fun i => ?_) (point := point) (ends := ends) (circle := circle) ?_ (point' := point')
    (ends' := ends') (circle' := circle') ?_
  · show !₂[_, _, _] = (e (α + 0 * (β - α)) j).1
    simp only [← hnum j, zero_mul, add_zero, subFamily]
    rfl
  · obtain ⟨s, hs⟩ := (hreach α (hnear α hIα) _).2
      (Finset.mem_filter.1 (C.orderEmbOfFin_mem rfl i)).2
    refine ⟨s, ?_⟩
    show F.sqDist c _ (α + 0 * (β - α), s) ≤ r ^ 2
    rwa [zero_mul, add_zero]
  · rw [he₀]
    rw [subFamily_link (F.restrict C) hα hβ (y := 0) ⟨le_rfl, zero_le_one⟩ hα (by simp)]
    exact hT.sublink (hC α hα hIα)
  · rw [he₁]
    rw [subFamily_link (F.restrict C) hα hβ (y := 1) ⟨zero_le_one, le_rfl⟩ hβ (by simp)]
    exact hT'.sublink (hC β hβ hIβ)

end Canon.CurveFamily

end
