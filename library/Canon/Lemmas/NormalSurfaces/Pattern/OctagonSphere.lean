/-
A curve that meets an edge twice gives an octagonal sphere.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.OctagonKind
import Canon.Lemmas.NormalSurfaces.Pattern.SphereCoordinates

/-!
# One octagon

In a spherical state without returns, let no curve meet an edge more than twice and let all
meetings of a curve with an edge at two places belong to one curve.  If there is such a meeting,
that curve is an octagon and all others are triangles and squares, so some component is an
octagonal almost normal sphere
(`NormalSurfaces.State.exists_octagonal_sphere_of_crossesTwice`).

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing StateCircles Metric

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} (Q : State g N)

/-- Two crossings of one curve at different places of one edge. -/
def CrossesTwice (φ ψ : Q.Crossing) : Prop :=
  circleSetoid Q.endPerm Q.sidePerm φ ψ ∧
    ∃ p q, φ.OnEdge p q ∧ ψ.OnEdge p q ∧ φ.switchIndex p q ≠ ψ.switchIndex p q

/-- No curve meets an edge at three places. -/
def HasNoTriple : Prop :=
  ∀ (φ ψ χ : Q.Crossing) (p q : Fin 4), circleSetoid Q.endPerm Q.sidePerm φ ψ →
    circleSetoid Q.endPerm Q.sidePerm φ χ → φ.OnEdge p q → ψ.OnEdge p q → χ.OnEdge p q →
      φ.switchIndex p q = ψ.switchIndex p q ∨ φ.switchIndex p q = χ.switchIndex p q ∨
        ψ.switchIndex p q = χ.switchIndex p q

variable {Q}

/-- The arcs in one tetrahedron are those of triangles, squares of one kind and at most one
octagon, with an octagon exactly when a curve there meets an edge twice. -/
theorem exists_localCoordinates_of_crossesTwice (hn : Q.HasNoReturn) (h3 : Q.HasNoTriple)
    (ho : ∀ φ ψ φ' ψ', Q.CrossesTwice φ ψ → Q.CrossesTwice φ' ψ' →
      circleSetoid Q.endPerm Q.sidePerm φ φ') (t : τ) :
    ∃ x : Fin 10 → ℕ, (∀ a b, ∑ k, arcNumber k a b * x k = Q.arcCount t a b) ∧
      (∀ k, 7 ≤ k.val → x k ≤ 1) ∧
      (∀ k l, IsMiddleType k → IsMiddleType l → k ≠ l → x k = 0 ∨ x l = 0) ∧
      ((∀ k, 7 ≤ k.val → x k = 0) ↔
        ∀ φ ψ, Q.CrossesTwice φ ψ → φ.tetrahedron ≠ t) := by
  obtain ⟨r, cr, hjoin, hmin, hr, hend⟩ := exists_arcSetoid hn t
  -- ends of arcs of one class are crossings of one curve
  have hcurve : ∀ {α β : CornerArc (Q.arcCount t)} {p q : Fin 4}, r α β → α.EndsOn p q →
      β.EndsOn p q → ∃ φ ψ : Q.Crossing, φ.tetrahedron = t ∧
        circleSetoid Q.endPerm Q.sidePerm (cr α) φ ∧
        circleSetoid Q.endPerm Q.sidePerm φ ψ ∧ φ.OnEdge p q ∧ ψ.OnEdge p q ∧
        φ.switchIndex p q = α.indexFrom p q ∧ ψ.switchIndex p q = β.indexFrom p q := by
    intro α β p q h hα hβ
    obtain ⟨φ, hφt, hφe, hφi, hφc⟩ := hend α p q hα
    obtain ⟨ψ, -, hψe, hψi, hψc⟩ := hend β p q hβ
    exact ⟨φ, ψ, hφt, hφc, Setoid.trans' _ (Setoid.symm' _ hφc)
      (Setoid.trans' _ ((hr α β).1 h) hψc), hφe, hψe, hφi, hψi⟩
  have h2 : ∀ α, CrossesAtMostTwice r α := by
    intro α p q β γ δ hβ hγ hδ heβ heγ heδ
    have hβγ : r β γ := Setoid.trans' r (Setoid.symm' r hβ) hγ
    have hβδ : r β δ := Setoid.trans' r (Setoid.symm' r hβ) hδ
    obtain ⟨φ, ψ, hφt, hφc, hc, hφe, hψe, hφi, hψi⟩ := hcurve hβγ heβ heγ
    obtain ⟨χ, -, hχe, hχi, hχc⟩ := hend δ p q heδ
    rw [← hφi, ← hψi, ← hχi]
    exact h3 φ ψ χ p q hc (Setoid.trans' _ (Setoid.symm' _ hφc)
      (Setoid.trans' _ ((hr β δ).1 hβδ) hχc)) hφe hψe hχe
  obtain ⟨x, hx, hx1, hxc, -, hiff⟩ := exists_coordinates_of_crossing_le_two (hn.isArcBalanced t)
    hjoin hmin h2 fun α β γ δ p q p' q' hαβ hα hβ hne hγδ hγ hδ hne' => by
      obtain ⟨φ, ψ, -, hφc, hc, hφe, hψe, hφi, hψi⟩ := hcurve hαβ hα hβ
      obtain ⟨φ', ψ', -, hφc', hc', hφe', hψe', hφi', hψi'⟩ := hcurve hγδ hγ hδ
      exact (hr α γ).2 (Setoid.trans' _ hφc (Setoid.trans' _
        (ho φ ψ φ' ψ' ⟨hc, p, q, hφe, hψe, by omega⟩ ⟨hc', p', q', hφe', hψe', by omega⟩)
        (Setoid.symm' _ hφc')))
  refine ⟨x, hx, hx1, hxc, hiff.trans ⟨fun h φ ψ hφψ ht => ?_, fun h α β p q hαβ hα hβ => ?_⟩⟩
  · obtain ⟨hc, p, q, hφ, hψ, hne⟩ := hφψ
    have htψ : ψ.tetrahedron = t := (conn_of_sameCurve hc).1.trans ht
    obtain ⟨hα, hαi⟩ := hφ.arc_endsOn hn ht
    obtain ⟨hβ, hβi⟩ := hψ.arc_endsOn hn htψ
    obtain ⟨φ', hφ't, hφ'e, hφ'i, hφ'c⟩ := hend _ p q hα
    obtain ⟨ψ', hψ't, hψ'e, hψ'i, hψ'c⟩ := hend _ p q hβ
    have e : circleSetoid Q.endPerm Q.sidePerm φ φ' :=
      hφ.sameCurve hφ'e (hφ't.trans ht.symm) (by omega)
    have e' : circleSetoid Q.endPerm Q.sidePerm ψ ψ' :=
      hψ.sameCurve hψ'e (hψ't.trans htψ.symm) (by omega)
    have := h _ _ p q ((hr _ _).2 (Setoid.trans' _ hφ'c (Setoid.trans' _ (Setoid.symm' _ e)
      (Setoid.trans' _ hc (Setoid.trans' _ e' (Setoid.symm' _ hψ'c)))))) hα hβ
    omega
  · obtain ⟨φ, ψ, hφt, -, hc, hφe, hψe, hφi, hψi⟩ := hcurve hαβ hα hβ
    by_contra hne
    exact h φ ψ ⟨hc, p, q, hφe, hψe, by omega⟩ hφt

/-- **A spherical state in which all meetings of a curve with an edge at two places, and there is
one, are those of one curve has an octagonal almost normal sphere.** -/
theorem exists_octagonal_sphere_of_crossesTwice {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {Q : State g N} (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical) (hn : Q.HasNoReturn)
    (h3 : Q.HasNoTriple) (hex : ∃ φ ψ, Q.CrossesTwice φ ψ)
    (ho : ∀ φ ψ φ' ψ', Q.CrossesTwice φ ψ → Q.CrossesTwice φ' ψ' →
      circleSetoid Q.endPerm Q.sidePerm φ φ') :
    ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨φ, ψ, h⟩ := hex
  choose x hx hx1 hxc hiff using exists_localCoordinates_of_crossesTwice hn h3 ho
  have hother : ∀ t, t ≠ φ.tetrahedron → ∀ k, 7 ≤ k.val → x t k = 0 := fun t ht =>
    (hiff t).2 fun φ' ψ' h' e =>
      ht (e.symm.trans (conn_of_sameCurve (ho φ' ψ' φ ψ h' h)).1.symm)
  refine HasArcs.exists_octagonal_sphere (x := fun p => x p.1 p.2) (fun f b => hx f.1 f.2 b) hn
    (fun t => hxc t) ?_ hrev hs
  unfold octagonCount
  rw [Finset.sum_eq_single φ.tetrahedron
    (fun t _ ht => by simp [hother t ht 7 (by decide), hother t ht 8 (by decide),
      hother t ht 9 (by decide)]) (by simp)]
  obtain ⟨k, hk, hkx⟩ : ∃ k : Fin 10, 7 ≤ k.val ∧ x φ.tetrahedron k ≠ 0 := by
    by_contra! h0
    exact (hiff φ.tetrahedron).1 h0 φ ψ h rfl
  have h₁ := hx1 φ.tetrahedron k hk
  have h₂ : ∀ l : Fin 10, 7 ≤ l.val → l ≠ k → x φ.tetrahedron l = 0 := fun l hl hne =>
    (hxc φ.tetrahedron l k (le_trans (by decide : 4 ≤ 7) hl) (le_trans (by decide : 4 ≤ 7) hk)
      hne).resolve_right hkx
  obtain rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 := by omega
  · simp only [h₂ 8 (by decide) (by decide), h₂ 9 (by decide) (by decide)]
    omega
  · simp only [h₂ 7 (by decide) (by decide), h₂ 9 (by decide) (by decide)]
    omega
  · simp only [h₂ 7 (by decide) (by decide), h₂ 8 (by decide) (by decide)]
    omega

end NormalSurfaces.State
