import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Kink

/-!
# Faces of the cable of a cut planar diagram

A planar knot diagram has, for every cycle of edges modulo two, a function on its faces with that
boundary. The cable of the diagram cut on an edge, with the ends of the box as the boundary of a
disc, has the same property: inside the grid of a crossing the function is found from the four
faces of the crossing by adding up along the lines.
-/

noncomputable section

namespace Canon

open Finset Function

/-- In a square grid with a value on each side of each small square, the values round every small
square adding up to zero and agreeing on shared sides, the values are differences of a potential
on the corners. -/
theorem exists_gridPotential (N : ℕ) (g : ℕ → ℕ → Fin 4 → ZMod 2) (w : ZMod 2)
    (hsum : ∀ a b, a < N → b < N → ∑ s, g a b s = 0)
    (hH : ∀ a b, a < N → b + 1 < N → g a (b + 1) 0 = g a b 2)
    (hV : ∀ a b, a + 1 < N → b < N → g (a + 1) b 3 = g a b 1) :
    ∃ Φ : ℕ → ℕ → ZMod 2, Φ 0 0 = w ∧ ∀ a b, a < N → b < N →
      Φ (a + 1) b = Φ a b + g a b 0 ∧ Φ (a + 1) (b + 1) = Φ (a + 1) b + g a b 1 ∧
        Φ a (b + 1) = Φ (a + 1) (b + 1) + g a b 2 ∧ Φ a b = Φ a (b + 1) + g a b 3 := by
  let v : ℕ → ℕ → ZMod 2 := fun a b => if a < N then g a b 3 else g (N - 1) b 1
  let Φ : ℕ → ℕ → ZMod 2 := fun a b => w + ∑ i ∈ range a, g i 0 0 + ∑ i ∈ range b, v a i
  have hv : ∀ a b, a < N → b < N → v a b = g a b 3 ∧ v (a + 1) b = g a b 1 := by
    intro a b ha hb
    refine ⟨if_pos ha, ?_⟩
    by_cases h : a + 1 < N
    · exact (if_pos h).trans (hV a b h hb)
    · exact (if_neg h).trans (by rw [show N - 1 = a by omega])
  have hup : ∀ a b, Φ a (b + 1) = Φ a b + v a b := fun a b => by
    simp only [Φ, sum_range_succ, add_assoc]
  have hright : ∀ a b, a < N → b < N → Φ (a + 1) b = Φ a b + g a b 0 ∧
      Φ a (b + 1) = Φ (a + 1) (b + 1) + g a b 2 := by
    intro a b ha hb
    have top : ∀ b < N, Φ (a + 1) b = Φ a b + g a b 0 →
        Φ a (b + 1) = Φ (a + 1) (b + 1) + g a b 2 := by
      intro b hb h
      obtain ⟨h3, h1⟩ := hv a b ha hb
      have h4 := hsum a b ha hb
      rw [Fin.sum_univ_four] at h4
      rw [hup, hup, h1, h3, h]
      linear_combination -h4 + (g a b 3) * (CharTwo.two_eq_zero (R := ZMod 2))
    induction b with
    | zero =>
      have h : Φ (a + 1) 0 = Φ a 0 + g a 0 0 := by
        simp only [Φ, sum_range_succ, range_zero, sum_empty, add_zero, add_assoc]
      exact ⟨h, top 0 hb h⟩
    | succ b ih =>
      have h : Φ (a + 1) (b + 1) = Φ a (b + 1) + g a (b + 1) 0 := by
        rw [hH a b ha hb, (ih (by omega)).2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact ⟨h, top _ hb h⟩
  refine ⟨Φ, by simp [Φ], fun a b ha hb => ?_⟩
  obtain ⟨h0, h2⟩ := hright a b ha hb
  obtain ⟨h3, h1⟩ := hv a b ha hb
  refine ⟨h0, by rw [hup, h1], h2, ?_⟩
  rw [hup, h3, add_assoc, CharTwo.add_self_eq_zero, add_zero]

namespace CutDiagram

variable (K : CutDiagram) {N : ℕ}

/-- The numbering of the grid points of a cable. -/
def gridIndex (N : ℕ) :
    Fin K.numCrossings × Fin N × Fin N ≃ Fin (K.numCrossings * (N * N)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The box ends numbered round the rim of the disc outside the box. -/
def rimIndex (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (N + N) :=
  (Equiv.sumComm _ _).trans (stripBoundaryEquiv N N)

/-- The points of the cable as the places of a tangle code. -/
def placeEquiv (N : ℕ) :
    K.CablePoint N ≃ (Fin (K.numCrossings * (N * N)) × Fin 4) ⊕ Fin (N + N) :=
  Equiv.sumCongr ((Equiv.sumEmpty _ _).trans (Equiv.prodCongr (K.gridIndex N) (Equiv.refl _)))
    (rimIndex N)

/-- The cable of a cut diagram as a tangle code in the disc outside the box. -/
def tangle (N : ℕ) : UnorientedVirtualTangleDiagram (N + N) where
  numCrossings := K.numCrossings * (N * N)
  numFreeCircles := 0
  edge := (K.placeEquiv N).symm.trans ((K.cableEdge N).trans (K.placeEquiv N))
  edge_edge x := by simp [K.cableStep_involutive _]
  edge_ne x h := K.cableStep_ne _ ((K.placeEquiv N).injective
    (h.trans ((K.placeEquiv N).apply_symm_apply x).symm))

theorem tangle_edge (z : K.CablePoint N) :
    (K.tangle N).edge (K.placeEquiv N z) = K.placeEquiv N (K.cableStep N z) := by
  show K.placeEquiv N (K.cableEdge N ((K.placeEquiv N).symm (K.placeEquiv N z))) = _
  rw [Equiv.symm_apply_apply, cableEdge_apply]

/-- A step one turn round a point of the cable: round a crossing anticlockwise, round the box
against the numbering of its ends. -/
def cableTurn (N : ℕ) (z : K.CablePoint N) : K.CablePoint N :=
  (K.placeEquiv N).symm ((K.tangle N).turn (K.placeEquiv N z))

theorem cableTurn_slot (x : Fin K.numCrossings × Fin N × Fin N) (s : Fin 4) :
    K.cableTurn N (.inl (.inl (x, s))) = .inl (.inl (x, s + 1)) :=
  (K.placeEquiv N).symm_apply_eq.2 rfl

theorem rimIndex_inl (p : Fin N) : (rimIndex N (.inl p) : ℕ) = N + (N - 1 - p) := by
  simp [rimIndex, stripBoundaryEquiv, Fin.val_rev]
  omega

theorem rimIndex_inr (p : Fin N) : (rimIndex N (.inr p) : ℕ) = p := by
  simp [rimIndex, stripBoundaryEquiv]

/-- The next end of the box round the rim. -/
theorem cableTurn_end (v w : Fin N ⊕ Fin N)
    (h : ((rimIndex N v : ℕ) + (N + N - 1)) % (N + N) = rimIndex N w) :
    K.cableTurn N (.inr v) = .inr w :=
  (K.placeEquiv N).symm_apply_eq.2 (congrArg Sum.inr (Fin.ext h))

/-- The corner of a slot in a grid, among the lattice points of the grid. -/
def corner (a b : ℕ) (s : Fin 4) : ℕ × ℕ :=
  ![(a, b), (a + 1, b), (a + 1, b + 1), (a, b + 1)] s

/-- The parallels of a side follow each other round the grid. -/
theorem corner_gridPos_succ (s : Fin 4) (p q j : Fin N) (hpq : (p : ℕ) + 1 = q) :
    corner (gridPos s (q, j)).1 (gridPos s (q, j)).2 s =
      corner (gridPos s (p, j)).1 (gridPos s (p, j)).2 (s + 1) := by
  have := q.isLt
  fin_cases s <;> simp [gridPos_eq, corner, Fin.val_rev] <;> omega

/-- The last parallel of a side is followed by the first of the next side. -/
theorem corner_gridPos_last (s : Fin 4) (p z : Fin N) (hp : (p : ℕ) + 1 = N) (hz : (z : ℕ) = 0) :
    corner (gridPos (s + 1) (z, z)).1 (gridPos (s + 1) (z, z)).2 (s + 1) =
      corner (gridPos s (p, z)).1 (gridPos s (p, z)).2 (s + 1) := by
  fin_cases s <;> simp [gridPos_eq, corner, Fin.val_rev] <;> omega

/-- The two slots of an edge inside a grid have neighbouring corners. -/
theorem corner_gridPos_inner (s : Fin 4) (p j j' : Fin N) (h : (j : ℕ) + 1 = j') :
    corner (gridPos s (p, j)).1 (gridPos s (p, j)).2 (s + 2) =
      corner (gridPos s (p, j')).1 (gridPos s (p, j')).2 (s + 1) := by
  fin_cases s <;> simp [gridPos_eq, corner, Fin.val_rev] <;> omega

/-- The sum of a function over the first `k` parallels at a slot. -/
def sideSum (g : K.CablePoint N → ZMod 2) (x : Fin K.numCrossings × Fin 4) (k : ℕ) : ZMod 2 :=
  ∑ p with (p : Fin N).val < k, g (K.port (.inl x) p)

variable {K} {g : K.CablePoint N → ZMod 2}

theorem sideSum_zero (x : Fin K.numCrossings × Fin 4) : K.sideSum g x 0 = 0 := by
  simp [sideSum]

theorem sideSum_succ (x : Fin K.numCrossings × Fin 4) (p : Fin N) :
    K.sideSum g x (p + 1) = K.sideSum g x p + g (K.port (.inl x) p) := by
  have hins : univ.filter (fun q : Fin N => q.val < p + 1) =
      insert p (univ.filter fun q : Fin N => q.val < p) := by
    ext q; simp [Fin.ext_iff]; omega
  rw [sideSum, sideSum, hins, sum_insert (by simp), add_comm]

theorem sideSum_top (x : Fin K.numCrossings × Fin 4) :
    K.sideSum g x N = ∑ p, g (K.port (.inl x) p) := by
  simp [sideSum]

/-- In the grid of a crossing a cycle has a potential on the lattice points. -/
theorem exists_potential (hg : ∀ z, g (K.cableStep N z) = g z)
    (hcross : ∀ x, ∑ s, g (.inl (.inl (x, s))) = 0) (c : Fin K.numCrossings) (w : ZMod 2) :
    ∃ Φ : ℕ × ℕ → ZMod 2, Φ (0, 0) = w ∧ ∀ (ab : Fin N × Fin N) (s : Fin 4),
      Φ (corner ab.1 ab.2 (s + 1)) = Φ (corner ab.1 ab.2 s) + g (.inl (.inl ((c, ab), s))) := by
  let gN : ℕ → ℕ → Fin 4 → ZMod 2 := fun a b s =>
    if h : a < N ∧ b < N then g (.inl (.inl ((c, ⟨a, h.1⟩, ⟨b, h.2⟩), s))) else 0
  have gN_fin : ∀ (a b : Fin N) s, gN a b s = g (.inl (.inl ((c, a, b), s))) := fun a b s =>
    dif_pos ⟨a.isLt, b.isLt⟩
  have hinner : ∀ (s : Fin 4) (p j j' : Fin N), (j : ℕ) + 1 = j' →
      g (.inl (.inl ((c, gridPos s (p, j')), s))) =
        g (.inl (.inl ((c, gridPos s (p, j)), s + 2))) := fun s p j j' h => by
    rw [← K.cableStep_inner c s p j j' h, hg]
  obtain ⟨Φ, h0, hΦ⟩ := exists_gridPotential N gN w
    (fun a b ha hb => by
      rw [← hcross (c, ⟨a, ha⟩, ⟨b, hb⟩)]
      exact sum_congr rfl fun s _ => gN_fin ⟨a, ha⟩ ⟨b, hb⟩ s)
    (fun a b ha hb => by
      refine (gN_fin ⟨a, ha⟩ ⟨b + 1, hb⟩ 0).trans (.trans ?_ (gN_fin ⟨a, ha⟩ ⟨b, by omega⟩ 2).symm)
      have := hinner 0 ⟨a, ha⟩ ⟨b, by omega⟩ ⟨b + 1, hb⟩ rfl
      simpa [gridPos_eq] using this)
    fun a b ha hb => by
      refine (gN_fin ⟨a + 1, ha⟩ ⟨b, hb⟩ 3).trans (.trans ?_ (gN_fin ⟨a, by omega⟩ ⟨b, hb⟩ 1).symm)
      have := hinner 3 ⟨N - 1 - b, by omega⟩ ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl
      have e : Fin.rev (⟨N - 1 - b, by omega⟩ : Fin N) = ⟨b, hb⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      simp only [gridPos_eq, Matrix.cons_val, show (3 : Fin 4) + 2 = 1 from rfl, e] at this
      exact this
  refine ⟨fun ab => Φ ab.1 ab.2, h0, fun ab s => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hΦ ab.1 ab.2 ab.1.isLt ab.2.isLt
  rw [← Prod.mk.eta (p := ab), ← gN_fin]
  fin_cases s <;> assumption

/-- A potential in a grid along a side. -/
theorem potential_side {c : Fin K.numCrossings} {Φ : ℕ × ℕ → ZMod 2}
    (hΦ : ∀ (ab : Fin N × Fin N) (s : Fin 4),
      Φ (corner ab.1 ab.2 (s + 1)) = Φ (corner ab.1 ab.2 s) + g (.inl (.inl ((c, ab), s))))
    (hN : 0 < N) (s : Fin 4) :
    let start := fun t : Fin 4 => Φ (corner (gridPos t ((⟨0, hN⟩ : Fin N), ⟨0, hN⟩)).1
      (gridPos t ((⟨0, hN⟩ : Fin N), ⟨0, hN⟩)).2 t)
    (∀ p : Fin N, Φ (corner (gridPos s (p, ⟨0, hN⟩)).1 (gridPos s (p, ⟨0, hN⟩)).2 s) =
        start s + K.sideSum g (c, s) p) ∧
      start (s + 1) = start s + ∑ p, g (K.port (.inl (c, s)) (p : Fin N)) := by
  intro start
  have key : ∀ k (hk : k < N), Φ (corner (gridPos s ((⟨k, hk⟩ : Fin N), ⟨0, hN⟩)).1
      (gridPos s ((⟨k, hk⟩ : Fin N), ⟨0, hN⟩)).2 s) = start s + K.sideSum g (c, s) k := by
    intro k
    induction k with
    | zero => intro hk; rw [sideSum_zero, add_zero]
    | succ k ih =>
      intro hk
      rw [corner_gridPos_succ s ⟨k, by omega⟩ ⟨k + 1, hk⟩ ⟨0, hN⟩ rfl, hΦ, ih (by omega),
        add_assoc, sideSum_succ (c, s) ⟨k, by omega⟩]
      rfl
  refine ⟨fun p => key p p.isLt, ?_⟩
  show Φ (corner _ _ (s + 1)) = _
  have e := sideSum_succ (g := g) (c, s) ⟨N - 1, by omega⟩
  simp only [show N - 1 + 1 = N by omega, sideSum_top] at e
  rw [corner_gridPos_last s ⟨N - 1, by omega⟩ ⟨0, hN⟩ (by simp; omega) rfl, hΦ,
    key _ (by omega), add_assoc, e]
  rfl

/-- When the code with the ends joined has face functions, so has the cable of the cut diagram. -/
theorem exists_faceFunction {x₀ y₀ : Fin K.numCrossings × Fin 4}
    (hx₀ : K.edge (.inr 1) = .inl x₀) (hy₀ : K.edge (.inr 0) = .inl y₀)
    (hface : ∀ t : Fin K.numCrossings × Fin 4 → ZMod 2, (∀ x, t (K.closeEdge x) = t x) →
      (∀ c, ∑ s, t (c, s) = 0) → ∃ F : Fin K.numCrossings × Fin 4 → ZMod 2,
        (∀ c s, F (c, s + 1) = F (c, s) + t (c, s)) ∧ ∀ x, F (K.closeEdge x) = F x + t x)
    (hg : ∀ z, g (K.cableStep N z) = g z) (hcross : ∀ x, ∑ s, g (.inl (.inl (x, s))) = 0)
    (hrim : ∑ v, g (.inr v) = 0) :
    ∃ F : K.CablePoint N → ZMod 2,
      (∀ z, F (K.cableTurn N z) = F z + g z) ∧ ∀ z, F (K.cableStep N z) = F z + g z := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ => 0, fun z => ?_, fun z => ?_⟩ <;>
    · rcases z with (⟨⟨_, a, _⟩, _⟩ | e) | (v | v)
      exacts [a.elim0, e.elim, v.elim0, v.elim0]
  have hxe : K.edge (.inl x₀) = .inr 1 := by rw [← hx₀, K.edge_edge]
  have hye : K.edge (.inl y₀) = .inr 0 := by rw [← hy₀, K.edge_edge]
  have hcx : K.closeEdge x₀ = y₀ := by simp [closeEdge, hxe, hy₀]
  have hcy : K.closeEdge y₀ = x₀ := by simp [closeEdge, hye, hx₀]
  have hcl : ∀ x, x ≠ x₀ → x ≠ y₀ → K.edge (.inl x) = .inl (K.closeEdge x) := by
    intro x h h'
    rcases he : K.edge (.inl x) with y | u
    · simp [closeEdge, he]
    · have he' := congrArg K.edge he
      rw [K.edge_edge] at he'
      match u with
      | 0 => exact absurd (Sum.inl_injective (he'.trans hy₀)) h'
      | 1 => exact absurd (Sum.inl_injective (he'.trans hx₀)) h
  let t : Fin K.numCrossings × Fin 4 → ZMod 2 := fun x => ∑ p, g (K.port (.inl x) (p : Fin N))
  have hport : ∀ x (p : Fin N), g (K.port (K.edge x) p.rev) = g (K.port x p) := fun x p => by
    rw [← K.cableStep_port, hg]
  have hsum : ∀ x, ∑ p, g (K.port (K.edge x) p) = ∑ p, g (K.port x (p : Fin N)) := fun x => by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun p _ => hport x p
  have ht₀ : t y₀ = t x₀ := by
    have hends : ∑ p, g (K.port (.inr 0) (p : Fin N)) = ∑ p, g (K.port (.inr 1) (p : Fin N)) := by
      rw [Fintype.sum_sum_type] at hrim
      have e : ∑ p : Fin N, g (.inr (.inr p.rev)) = ∑ p, g (.inr (.inr p)) :=
        Equiv.sum_comp Fin.revPerm fun p => g (.inr (.inr p))
      simp only [port, if_true, show (1 : Fin 2) ≠ 0 from by decide, if_false, e]
      exact CharTwo.add_eq_zero.1 hrim
    show ∑ p, g (K.port (.inl y₀) p) = ∑ p, g (K.port (.inl x₀) p)
    rw [← hx₀, ← hy₀, hsum, hsum, hends]
  have htedge : ∀ x, t (K.closeEdge x) = t x := by
    intro x
    by_cases h : x = x₀
    · rw [h, hcx, ht₀]
    by_cases h' : x = y₀
    · rw [h', hcy, ht₀]
    have := hsum (.inl x)
    rwa [hcl x h h'] at this
  have htcross : ∀ c, ∑ s, t (c, s) = 0 := by
    intro c
    obtain ⟨Φ, -, hΦ⟩ := exists_potential hg hcross c 0
    have h0 := (potential_side hΦ hN 0).2
    have h1 := (potential_side hΦ hN 1).2
    have h2 := (potential_side hΦ hN 2).2
    have h3 := (potential_side hΦ hN 3).2
    simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl] at h0 h1 h2 h3
    rw [Fin.sum_univ_four]
    linear_combination -(h0 + h1 + h2 + h3)
  obtain ⟨F₀, hturn₀, hedge₀⟩ := hface t htedge htcross
  choose Φ hΦ₀ hΦ using fun c => exists_potential hg hcross c (F₀ (c, 0))
  let C : Fin K.numCrossings → Fin N × Fin N → Fin 4 → ZMod 2 := fun c ab s =>
    Φ c (corner ab.1 ab.2 s)
  have hC : ∀ x (p : Fin N), C x.1 (gridPos x.2 (p, ⟨0, p.pos⟩)) x.2 =
      F₀ x + K.sideSum g x p := by
    rintro ⟨c, s⟩ p
    refine ((potential_side (hΦ c) hN s).1 p).trans (congrArg (· + _) ?_)
    have h0 : Φ c (corner (gridPos 0 ((⟨0, hN⟩ : Fin N), ⟨0, hN⟩)).1
        (gridPos 0 ((⟨0, hN⟩ : Fin N), ⟨0, hN⟩)).2 0) = F₀ (c, 0) := by
      simpa [gridPos_eq, corner] using hΦ₀ c
    have h1 := fun r : Fin 4 => (potential_side (hΦ c) hN r).2
    have h2 := fun r : Fin 4 => hturn₀ c r
    fin_cases s
    · exact h0
    · exact (h1 0).trans ((congrArg (· + t (c, 0)) h0).trans (h2 0).symm)
    · exact (h1 1).trans ((congrArg (· + t (c, 1)) ((h1 0).trans ((congrArg (· + t (c, 0)) h0).trans
        (h2 0).symm))).trans (h2 1).symm)
    · exact (h1 2).trans ((congrArg (· + t (c, 2)) ((h1 1).trans ((congrArg (· + t (c, 1))
        ((h1 0).trans ((congrArg (· + t (c, 0)) h0).trans (h2 0).symm))).trans (h2 1).symm))).trans
          (h2 2).symm)
  -- backwards along the other end of a bundle
  have hback : ∀ x, x ≠ x₀ → x ≠ y₀ → ∀ p : Fin N,
      F₀ (K.closeEdge x) + K.sideSum g (K.closeEdge x) p.rev =
        F₀ x + K.sideSum g x (p + 1) := by
    intro x h h' p
    have e : K.sideSum g (K.closeEdge x) p.rev =
        ∑ q with p.val < (q : Fin N).val, g (K.port (.inl x) q) := by
      refine sum_equiv Fin.revPerm (fun q => by
        simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
        omega) fun q _ => ?_
      have := hport (.inl x) q.rev
      rwa [hcl x h h', Fin.rev_rev] at this
    have hs : K.sideSum g x (p + 1) + ∑ q with p.val < (q : Fin N).val, g (K.port (.inl x) q) =
        t x := by
      refine (congrArg (_ + ·) (sum_congr ?_ fun _ _ => rfl)).trans
        (sum_filter_add_sum_filter_not univ (fun q : Fin N => q.val < p + 1) _)
      ext q; simp
    rw [e, hedge₀, ← hs, add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hb : ∀ p : Fin N, g (.inr (.inl p)) = g (K.port (.inl y₀) p.rev) := fun p => by
    rw [← hy₀, hport]; rfl
  have htop : ∀ p : Fin N, g (.inr (.inr p)) = g (K.port (.inl x₀) p) := fun p => by
    have := hport (.inr 1) p.rev
    rw [hx₀, Fin.rev_rev] at this
    rw [this]; simp [port]
  have hend : F₀ y₀ = F₀ x₀ + t x₀ := by rw [← hedge₀, hcx]
  let F : K.CablePoint N → ZMod 2 := Sum.elim
    (Sum.elim (fun y => C y.1.1 y.1.2 y.2) Empty.elim)
    (Sum.elim (fun q => F₀ y₀ + K.sideSum g y₀ q.rev + g (.inr (.inl q)))
      fun j => F₀ x₀ + K.sideSum g x₀ j + g (.inr (.inr j)))
  have hinl : ∀ x (p : Fin N), F (K.port (.inl x) p) = F₀ x + K.sideSum g x p := hC
  refine ⟨F, fun z => ?_, fun z => ?_⟩
  · rcases z with (⟨x, s⟩ | e) | v
    · rw [K.cableTurn_slot]
      exact hΦ x.1 x.2 s
    · exact e.elim
    rcases v with p | j
    · show _ = F₀ y₀ + K.sideSum g y₀ p.rev + g _ + g _
      rw [add_assoc _ (g _) (g _), CharTwo.add_self_eq_zero, add_zero]
      by_cases hp : (p : ℕ) + 1 = N
      · rw [K.cableTurn_end (.inl p) (.inr ⟨N - 1, by omega⟩) (by
          rw [rimIndex_inl, rimIndex_inr, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)]
          simp; omega)]
        show F₀ x₀ + K.sideSum g x₀ (N - 1) + g _ = _
        have e := sideSum_succ (g := g) x₀ ⟨N - 1, by omega⟩
        simp only [show N - 1 + 1 = N by omega, sideSum_top] at e
        rw [htop, show p.rev.val = 0 by simp [Fin.val_rev]; omega, sideSum_zero, add_zero,
          add_assoc, ← e, hend]
      · let q : Fin N := ⟨p + 1, by omega⟩
        rw [K.cableTurn_end (.inl p) (.inl q) (by
          rw [rimIndex_inl, rimIndex_inl, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)]
          simp [q]; omega)]
        show F₀ y₀ + K.sideSum g y₀ q.rev + g (.inr (.inl q)) = _
        rw [hb, add_assoc, ← sideSum_succ]
        congr 2
        simp [q, Fin.val_rev]; omega
    · show _ = F₀ x₀ + K.sideSum g x₀ j + g _ + g _
      rw [add_assoc _ (g _) (g _), CharTwo.add_self_eq_zero, add_zero]
      by_cases hj : (j : ℕ) = 0
      · rw [K.cableTurn_end (.inr j) (.inl ⟨0, hN⟩) (by
          rw [rimIndex_inr, rimIndex_inl, hj, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          simp; omega)]
        show F₀ y₀ + K.sideSum g y₀ _ + g (.inr (.inl _)) = _
        rw [hb, add_assoc, ← sideSum_succ, show (Fin.rev (⟨0, hN⟩ : Fin N)).val + 1 = N by
          simp [Fin.val_rev]; omega, sideSum_top, hj, sideSum_zero, add_zero, hend]
        show F₀ x₀ + t x₀ + t y₀ = _
        rw [ht₀, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · let k : Fin N := ⟨j - 1, by omega⟩
        rw [K.cableTurn_end (.inr j) (.inr k) (by
          rw [rimIndex_inr, rimIndex_inr, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)]
          simp [k]; omega)]
        show F₀ x₀ + K.sideSum g x₀ k + g (.inr (.inr k)) = _
        rw [htop, add_assoc, ← sideSum_succ]
        congr 2
        simp [k]; omega
  · rcases K.cases_cablePoint z with ⟨x, p, rfl⟩ | ⟨c, s, p, j, j', h, rfl⟩
    · rw [K.cableStep_port]
      rcases x with x | u
      · by_cases hx : x = x₀
        · subst hx
          rw [hxe, hinl, show K.port (.inr 1) p.rev = .inr (.inr p) by simp [port]]
          show F₀ x + K.sideSum g x p + g (.inr (.inr p)) = _
          rw [htop]
        by_cases hx' : x = y₀
        · subst hx'
          rw [hye, hinl, show K.port (.inr 0) p.rev = .inr (.inl p.rev) from rfl]
          show F₀ x + K.sideSum g x p.rev.rev + g (.inr (.inl p.rev)) = _
          rw [hb, Fin.rev_rev]
        rw [hcl x hx hx', hinl, hinl, hback x hx hx', sideSum_succ, ← add_assoc]
      · match u with
        | 0 =>
          rw [hy₀, hinl]
          show _ = F₀ y₀ + K.sideSum g y₀ p.rev + g (.inr (.inl p)) + g (.inr (.inl p))
          rw [add_assoc _ (g _) (g _), CharTwo.add_self_eq_zero, add_zero]
        | 1 =>
          rw [hx₀, hinl, show K.port (.inr 1) p = .inr (.inr p.rev) by simp [port]]
          show _ = F₀ x₀ + K.sideSum g x₀ p.rev + g (.inr (.inr p.rev)) + g (.inr (.inr p.rev))
          rw [add_assoc _ (g _) (g _), CharTwo.add_self_eq_zero, add_zero]
    · rw [K.cableStep_inner c s p j j' h]
      show Φ c _ = C c (gridPos s (p, j')) s + _
      rw [corner_gridPos_inner s p j j' h]
      exact hΦ c _ s

variable {D : LinkDiagram} (hK : D.IsKnotDiagram) (hP : D.IsPlanar)
  (x₀ : Fin D.numCrossings × Fin 4)
include hP

/-- The arcs of a state of the cable of a cut planar knot diagram do not cross. -/
theorem stateOtherEnd_noncrossing_cutAt (N : ℕ)
    (B : Finset (Fin ((UnorientedDiagram.cutAt hK x₀).tangle N).numCrossings))
    (i j : Fin (N + N)) (h₁ : i < j)
    (h₂ : j < ((UnorientedDiagram.cutAt hK x₀).tangle N).stateOtherEnd B i) :
    ¬ ((UnorientedDiagram.cutAt hK x₀).tangle N).stateOtherEnd B i <
      ((UnorientedDiagram.cutAt hK x₀).tangle N).stateOtherEnd B j := by
  refine UnorientedVirtualTangleDiagram.stateOtherEnd_noncrossing_of_faceFunction
    (fun g hg hcross hrim => ?_) B i j h₁ h₂
  let K := UnorientedDiagram.cutAt hK x₀
  obtain ⟨F, hturn, hedge⟩ := exists_faceFunction (K := K) (N := N) (g := g ∘ K.placeEquiv N)
    (x₀ := x₀) (y₀ := D.edge x₀) rfl rfl
    (fun t ht hc => by
      obtain ⟨F, hF, hF'⟩ := hP.exists_faceFunction (g := t)
        (fun x => by rw [← UnorientedDiagram.closeEdge_cutAt (x₀ := x₀) hK]; exact ht x) hc
      exact ⟨F, fun c s => hF (c, s), fun x =>
        (congrArg F (UnorientedDiagram.closeEdge_cutAt hK x)).trans (hF' x)⟩)
    (fun z => by
      show g (K.placeEquiv N (K.cableStep N z)) = g (K.placeEquiv N z)
      rw [← K.tangle_edge]; exact hg _)
    (fun x => hcross (K.gridIndex N x))
    ((Equiv.sum_comp (rimIndex N) fun i => g (.inr i)).trans hrim)
  refine ⟨F ∘ (K.placeEquiv N).symm, fun x => ?_, fun x => ?_⟩ <;>
    obtain ⟨z, rfl⟩ := (K.placeEquiv N).surjective x
  · show F (K.cableTurn N z) = F ((K.placeEquiv N).symm (K.placeEquiv N z)) + g (K.placeEquiv N z)
    exact (hturn z).trans (by rw [Equiv.symm_apply_apply]; rfl)
  · show F ((K.placeEquiv N).symm ((K.tangle N).edge (K.placeEquiv N z))) =
      F ((K.placeEquiv N).symm (K.placeEquiv N z)) + g (K.placeEquiv N z)
    exact (congrArg F ((K.placeEquiv N).symm_apply_eq.2 (K.tangle_edge z))).trans
      ((hedge z).trans (by rw [Equiv.symm_apply_apply]; rfl))

end CutDiagram

end Canon
