import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Knot.Diagram.MorseMove

/-!
# Links in a horizontal plane

A link lying in the plane `z = 0` has no double points, so it is in general position and is drawn
by the code of crossingless circles, as is any link in general position without double points.
-/

noncomputable section

namespace Canon.LinkDiagram

/-- A renumbering of crossingless circles, as a relabelling of their code. -/
def circlesRelabelling {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (circles n).Relabelling (circles n) where
  crossing := Equiv.refl _
  circle := e
  isPositive_eq _ := rfl
  edge_eq x := x.1.elim0

/-- The drawing of a link in general position without double points by crossingless circles,
numbered as its components. -/
def crossinglessDrawing {L : Link} (hg : L.IsGeneric) (hn : ∀ p, ¬ L.IsDoublePoint p) :
    (circles L.numComponents).Drawing L where
  generic := hg
  strand x := x.1.elim0
  injective x := x.1.elim0
  mem_range p := ⟨fun ⟨x, _⟩ => x.1.elim0, fun hd => absurd hd.2 (hn p)⟩
  meets c := c.elim0
  higher c := c.elim0
  positive c := c.elim0
  next c := c.elim0
  free := by
    show L.numComponents = _
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => fun x => x.1.elim0)]
    simp
  freeCircle := (Equiv.subtypeUnivEquiv fun i => fun x => x.1.elim0).symm

end Canon.LinkDiagram

namespace Canon.FlatLink

variable {L : Link}

/-- A flat link has no double points. -/
theorem not_isDoublePoint (h : ∀ i t, L.curve i t 2 = 0) (p : Fin L.numComponents × ℝ) :
    ¬ L.IsDoublePoint p := by
  rintro ⟨q, -, hne, he⟩
  refine hne ?_
  obtain ⟨hi, k, hk⟩ := L.eq_imp q.1 p.1 q.2 p.2 (by
    simp only [Link.shadow, Prod.mk.injEq] at he
    ext j
    fin_cases j <;> simp [he.1, he.2, h])
  exact ⟨hi, k, hk⟩

/-- Parameters in the unit interval with one shadow are equal on a flat link. -/
theorem eq_of_shadow_eq (h : ∀ i t, L.curve i t 2 = 0) {p q : Fin L.numComponents × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) (hq : q.2 ∈ Set.Ico (0 : ℝ) 1)
    (he : L.shadow p.1 p.2 = L.shadow q.1 q.2) : p = q := by
  by_contra hne
  refine not_isDoublePoint h q ⟨p, hp, fun ⟨hi, k, hk⟩ => hne (Prod.ext hi ?_), he⟩
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by linarith [hq.2, hp.1]
    have h2 : (-1 : ℝ) < k := by linarith [hp.2, hq.1]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  simp [hk, hk0]

/-- A flat link is in general position. -/
theorem isGeneric (h : ∀ i t, L.curve i t 2 = 0) : L.IsGeneric := by
  refine ⟨fun i t h0 => ?_, fun p q r hp hq _ he _ => Or.inl (eq_of_shadow_eq h hp hq he),
    fun p q hp hq hne he => absurd (eq_of_shadow_eq h hp hq he) hne⟩
  have hd := ((L.smooth i).differentiable (by simp) t).hasDerivAt
  have hc : ∀ j : Fin 3, HasDerivAt (fun u => L.curve i u j) (deriv (L.curve i) t j) t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  have he : deriv (L.shadow i) t = (deriv (L.curve i) t 0, deriv (L.curve i) t 1) :=
    ((hc 0).prodMk (hc 1)).deriv
  rw [he, Prod.mk_eq_zero] at h0
  have h2 : deriv (L.curve i) t 2 = 0 := by
    have := (hc 2).deriv
    simp only [h] at this
    simpa using this.symm
  exact L.deriv_ne_zero i t (PiLp.ext fun j => by fin_cases j <;> simp [h0.1, h0.2, h2])

/-- The drawing of a flat link by crossingless circles, numbered as its components. -/
def drawing (h : ∀ i t, L.curve i t 2 = 0) : (LinkDiagram.circles L.numComponents).Drawing L :=
  LinkDiagram.crossinglessDrawing (isGeneric h) (not_isDoublePoint h)

end Canon.FlatLink
