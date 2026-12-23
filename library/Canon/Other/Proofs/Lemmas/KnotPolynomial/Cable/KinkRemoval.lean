import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.KinkWindow

/-!
# Taking a kink out of the cable of a cut diagram

When all crossings of the grid of a kink next to the cut have moved into the second box, that box,
unbent to a box with as many bottom as top ends, stands at the cut of the cable without the kink.
-/

noncomputable section

namespace Canon

open Finset CategoryTheory

namespace PlanarMatching

variable {N : ℕ}

/-- The points on one line as the ends of a box: the right half, reversed, at the bottom. -/
def unbentPoint (N : ℕ) : Fin (N + N) ≃ Fin N ⊕ Fin N :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans (Fin.revPerm.sumCongr (Equiv.refl _)))

@[simp] theorem unbentPoint_castAdd (j : Fin N) :
    unbentPoint N (Fin.castAdd N j) = .inr j := by simp [unbentPoint]

@[simp] theorem unbentPoint_natAdd (q : Fin N) :
    unbentPoint N (Fin.natAdd N q) = .inl q.rev := by
  simp [unbentPoint, -Fin.natAdd_eq_addNat]

theorem boundaryPosition_unbentPoint (i : Fin (N + N)) :
    boundaryPosition (unbentPoint N i) = boundaryPosition (.inr i : Fin 0 ⊕ Fin (N + N)) := by
  induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat] <;> omega

/-- The matching of two rows of `N` points given by a matching of `N + N` points on one line. -/
def unbend (τ : PlanarMatching 0 (N + N)) : PlanarMatching N N where
  partner v := unbentPoint N (BoxSum.topPartner τ ((unbentPoint N).symm v))
  partner_involutive v := by simp [BoxSum.topPartner_topPartner]
  partner_ne v h := by
    obtain ⟨i, rfl⟩ := (unbentPoint N).surjective v
    rw [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at h
    exact τ.partner_ne (.inr i) (by rw [BoxSum.partner_inr, h])
  noncrossing v w := by
    obtain ⟨i, rfl⟩ := (unbentPoint N).surjective v
    obtain ⟨j, rfl⟩ := (unbentPoint N).surjective w
    simp only [Equiv.symm_apply_apply, boundaryPosition_unbentPoint]
    simpa only [BoxSum.partner_inr] using τ.noncrossing (.inr i) (.inr j)

theorem unbend_partner (τ : PlanarMatching 0 (N + N)) (i : Fin (N + N)) :
    (unbend τ).partner (unbentPoint N i) = unbentPoint N (BoxSum.topPartner τ i) := by
  simp [unbend]

theorem unbend_nestedCup (N : ℕ) : unbend (nestedCup N) = PlanarMatching.id N := by
  refine PlanarMatching.ext (funext fun v => ?_)
  obtain ⟨i, rfl⟩ := (unbentPoint N).surjective v
  rw [unbend_partner, show BoxSum.topPartner (nestedCup N) i = i.rev from rfl]
  induction i using Fin.addCases with
  | left j => rw [rev_castAdd_self, unbentPoint_castAdd, unbentPoint_natAdd, Fin.rev_rev]; rfl
  | right q => rw [rev_natAdd_self, unbentPoint_castAdd, unbentPoint_natAdd]; rfl

theorem unbend_injective : Function.Injective (unbend : PlanarMatching 0 (N + N) → _) :=
  fun τ τ' h => PlanarMatching.ext (funext fun v => by
    rcases v with v | i
    · exact v.elim0
    · have := congrArg (fun T => T.partner (unbentPoint N i)) h
      simp only [unbend_partner, EmbeddingLike.apply_eq_iff_eq] at this
      rw [BoxSum.partner_inr, BoxSum.partner_inr, this])

end PlanarMatching

namespace TL

variable {R : Type*} [CommRing R]

/-- Unbending, extended linearly. -/
def unbendHom (d : R) (N : ℕ) :
    (TLCat.of d 0 ⟶ TLCat.of d (N + N)) →ₗ[R] (TLCat.of d N ⟶ TLCat.of d N) :=
  (TL.basis d 0 (N + N)).constr R fun τ => TL.diagram d τ.unbend

@[simp]
theorem unbendHom_diagram (d : R) {N : ℕ} (τ : PlanarMatching 0 (N + N)) :
    unbendHom d N (diagram d τ) = diagram d τ.unbend := by
  rw [unbendHom, ← TL.basis_apply, Module.Basis.constr_basis]

end TL

namespace CutDiagram

open PlanarMatching

variable {K K' : CutDiagram} {c : Fin K.numCrossings} {s : Fin 4}
  {e : Fin K'.numCrossings → Fin K.numCrossings} {N : ℕ}

variable (e) in
/-- The crossings of the smaller cable among those of the larger. -/
def liftCrossing (x : Fin K'.numCrossings × Fin N × Fin N) :
    Fin K.numCrossings × Fin N × Fin N := (e x.1, x.2)

variable (e) in
/-- The points of the smaller cable in the window: its top ends are left ends of the second box. -/
def liftWindow : K'.CablePoint N → K.WindowPoint N :=
  Sum.elim (Sum.elim (fun y => .inl (.inl (liftCrossing e y.1, y.2))) isEmptyElim)
    (Sum.elim (fun a => .inl (.inr (.inl a))) fun j => K.windowEnd (Fin.castAdd N j))

namespace IsKinkRemoval

variable (h : IsKinkRemoval K K' c s e)
include h

theorem apply_ne (x : Fin K'.numCrossings) : e x ≠ c := (h.mem_range _).1 ⟨x, rfl⟩

theorem edge_far :
    K.edge (.inl (c, s + 3)) =
      Sum.elim (fun y => .inl (e y.1, y.2)) ![.inr 0, .inl (c, s + 3)] (K'.edge (.inr 1)) :=
  h.edge_lift (.inr 1)

theorem far_ne (r : Fin 4) : K.edge (.inl (c, s + 3)) ≠ .inl (c, r) := by
  rw [h.edge_far]
  rcases hy : K'.edge (.inr 1) with y | u
  · simp [h.apply_ne]
  · match u with
    | 0 => simp
    | 1 => exact absurd hy (K'.edge_ne _)

theorem isWindow (N k : ℕ) (hk : k ≤ N * N) :
    IsWindow K c s (K.edge (.inl (c, s + 3))) N k := by
  induction k with
  | zero => exact K.isWindow_zero h.loop _
  | succ k ih => exact (ih (by omega)).succ K h.loop h.end_one rfl h.far_ne hk

omit h in
theorem absorbed_all (N : ℕ) :
    K.absorbedBefore c s N (N * N) =
      univ.filter fun x : Fin K.numCrossings × Fin N × Fin N => x.1 = c := by
  ext x
  simp [absorbedBefore, gridRank_lt]

omit h in
theorem mem_grid {x : Fin K.numCrossings × Fin N × Fin N} :
    x ∈ K.absorbedBefore c s N (N * N) ↔ x.1 = c := by
  simp [absorbed_all]

omit h in
theorem card_grid (N : ℕ) : (K.absorbedBefore c s N (N * N)).card = N * N := by
  have : K.absorbedBefore c s N (N * N) =
      univ.map (Function.Embedding.sectR c (Fin N × Fin N)) := by
    ext ⟨c', ab⟩
    simp [absorbed_all, eq_comm]
  simp [this]

theorem liftCrossing_injective :
    Function.Injective (liftCrossing (K := K) (N := N) e) := fun x y hxy => by
  simp only [liftCrossing, Prod.mk.injEq] at hxy
  exact Prod.ext (h.injective hxy.1) hxy.2

theorem notMem_grid_iff {x : Fin K.numCrossings × Fin N × Fin N} :
    x ∉ K.absorbedBefore c s N (N * N) ↔ x ∈ Set.range (liftCrossing (K := K) e) := by
  rw [mem_grid]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h.mem_range _).2 hx
    exact ⟨(y, x.2), Prod.ext hy rfl⟩
  · rintro ⟨y, rfl⟩
    exact h.apply_ne y.1

/-- Outside the grid and off the second end, the edges are those of the smaller cable. -/
theorem windowEdge_port (x : (Fin K'.numCrossings × Fin 4) ⊕ Fin 2) (hx : x ≠ .inr 1)
    (hx' : K'.edge x ≠ .inr 1) (p : Fin N) :
    K.windowEdge c s N (N * N) (liftWindow e (K'.port x p)) =
      liftWindow e (K'.port (K'.edge x) p.rev) := by
  have hw : ∀ (y : (Fin K'.numCrossings × Fin 4) ⊕ Fin 2) (q : Fin N), y ≠ .inr 1 →
      liftWindow e (K'.port y q) = K.windowPort
        (Sum.elim (fun y => .inl (e y.1, y.2)) ![.inr 0, .inl (c, s + 3)] y) q ∧
      ∃ v, liftWindow e (K'.port y q) = .inl v ∧ ∀ x' r, v = .inl (x', r) →
        x' ∉ K.absorbedBefore c s N (N * N) := by
    rintro (⟨y, r⟩ | u) q hy
    · exact ⟨rfl, _, rfl, fun x' r' hv => by cases hv; exact h.notMem_grid_iff.2 ⟨_, rfl⟩⟩
    · match u with
      | 0 => exact ⟨rfl, _, rfl, fun x' r' hv => nomatch hv⟩
      | 1 => exact absurd rfl hy
  obtain ⟨hv, v, hv₁, hv₂⟩ := hw x p hx
  obtain ⟨hw', w, hw₁, hw₂⟩ := hw (K'.edge x) p.rev hx'
  have hne : ∀ r, r ≠ s + 3 →
      Sum.elim (fun y => .inl (e y.1, y.2)) ![.inr 0, .inl (c, s + 3)] x ≠
        (.inl (c, r) : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) := by
    intro r _
    rcases x with y | u
    · simp [h.apply_ne]
    · match u with
      | 0 => simp
      | 1 => exact absurd rfl hx
  obtain ⟨-, r30, r31, -⟩ := BoxSum.slot_ne s
  have hs := K.loopStep_windowPort (N := N) h.loop (hne s r30.symm) (hne (s + 1) r31.symm) p
  rw [← hv, h.edge_lift, ← hw', hv₁, hw₁] at hs
  rw [hv₁, hw₁]
  exact (h.isWindow N _ le_rfl).rest v w hs hv₂ hw₂

theorem windowEdge_port_one (p : Fin N) :
    K.windowEdge c s N (N * N) (liftWindow e (K'.port (.inr 1) p)) =
      liftWindow e (K'.port (K'.edge (.inr 1)) p.rev) := by
  have hW := (h.isWindow N _ le_rfl).exit' ⟨0, p.pos⟩ p.rev rfl (gridRank_lt _)
    (Fin.castAdd N p.rev) rfl
  refine hW.trans ?_
  rw [h.edge_far]
  rcases hy : K'.edge (.inr 1) with y | u
  · rfl
  · match u with
    | 0 => rfl
    | 1 => exact absurd hy (K'.edge_ne _)

/-- The edges of the window on the points of the smaller cable. -/
theorem windowEdge_lift (z : K'.CablePoint N) :
    K.windowEdge c s N (N * N) (liftWindow e z) = liftWindow e (K'.cableStep N z) := by
  have hinv := (h.isWindow N _ le_rfl).involutive
  rcases K'.cases_cablePoint z with ⟨x, p, rfl⟩ | ⟨y, r, p, j, j', hj, rfl⟩
  · rw [K'.cableStep_port]
    by_cases hx : x = .inr 1
    · subst hx; exact h.windowEdge_port_one p
    by_cases hx' : K'.edge x = .inr 1
    · have := h.windowEdge_port_one (N := N) p.rev
      rw [← hx', K'.edge_edge, Fin.rev_rev] at this
      rw [← this]
      exact hinv _
    exact h.windowEdge_port x hx hx' p
  · rw [K'.cableStep_inner y r p j j' hj]
    have hv : ∀ q : Fin 4, ∀ i : Fin N, ∀ x' r',
        (.inl ((e y, gridPos r (p, i)), q) :
          ((Fin K.numCrossings × Fin N × Fin N) × Fin 4) ⊕ (Fin N ⊕ Fin N)) = .inl (x', r') →
        x' ∉ K.absorbedBefore c s N (N * N) := fun q i x' r' hxr => by
      cases hxr; exact h.notMem_grid_iff.2 ⟨(y, gridPos r (p, i)), rfl⟩
    have := (h.isWindow N _ le_rfl).rest _ _ (K.loopStep_inner (c := c) (s := s) (e y) r p j j' hj)
      (hv (r + 2) j) (hv r j')
    show K.windowEdge c s N (N * N) (.inl (.inl ((e y, gridPos r (p, j')), r))) = _
    rw [← this]
    exact hinv _

theorem windowEdge_end (q : Fin N) :
    K.windowEdge c s N (N * N) (K.windowEnd (Fin.natAdd N q)) = .inl (.inr (.inr q.rev)) :=
  (h.isWindow N _ le_rfl).exit q ⟨N - 1, by have := q.isLt; omega⟩
    (by have := q.isLt; simp; omega) (gridRank_lt _) _ (by simp)

theorem windowEdge_grid {x : Fin K.numCrossings × Fin N × Fin N}
    (hx : x ∈ K.absorbedBefore c s N (N * N)) (q : Fin 4) :
    ∃ q', K.windowEdge c s N (N * N) (.inl (.inl (x, q))) = .inl (.inl (x, q')) := by
  obtain ⟨t₀, t₁⟩ := (h.isWindow N _ le_rfl).turn x hx
  have hinv := (h.isWindow N _ le_rfl).involutive
  rcases BoxSum.four_slots s q with rfl | rfl | rfl | rfl
  exacts [⟨_, t₀⟩, ⟨_, t₁⟩, ⟨_, (congrArg _ t₁.symm).trans (hinv _)⟩,
    ⟨_, (congrArg _ t₀.symm).trans (hinv _)⟩]

/-- With the grid straight and absorbed, the circles of the window are those of the smaller cable
with the unbent box on the first, the loops of that stack and one for each crossing of the grid. -/
theorem circles_window (A : PlanarMatching N N) (τ : PlanarMatching 0 (N + N))
    (σ' : Fin K'.numCrossings × Fin N × Fin N → Fin 3)
    (σ : Fin K.numCrossings × Fin N × Fin N → Fin 3) (h₁ : ∀ y, σ (liftCrossing e y) = σ' y)
    (h₂ : ∀ x ∈ K.absorbedBefore c s N (N * N), σ x = 2) :
    BoxSum.circles (K.windowEdge c s N (N * N)) σ A.partner τ.partner =
      BoxSum.circles (K'.cableEdge N) σ' id (A.comp τ.unbend).partner +
        A.loopCount τ.unbend + N * N := by
  set G := K.absorbedBefore c s N (N * N)
  set h' := Sum.map (BoxSum.slotPairing σ') (id : Empty → Empty)
  set B := StackedBox.setoid (⇑(K'.cableEdge N)) h' A τ.unbend
  set f := K.windowEdge c s N (N * N)
  set g := BoxSum.pairs σ A.partner τ.partner
  set T := generatedSetoid f g
  let β := (((Fin K'.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty) ⊕
    (Fin N ⊕ (Fin N ⊕ Fin N))
  let F : K.WindowPoint N → Quotient B ⊕ {x // x ∈ G} :=
    Sum.elim
      (Sum.elim
        (fun y => if hy : y.1 ∈ G then .inr ⟨y.1, hy⟩ else
          .inl (Quotient.mk B (.inl (.inl ((h.notMem_grid_iff.1 hy).choose, y.2)))))
        (fun v => .inl (Quotient.mk B (.inr (v.map id .inl)))))
      (Sum.elim Fin.elim0 fun i => .inl (Quotient.mk B (.inr (.inr (unbentPoint N i)))))
  let Gb : β → K.WindowPoint N :=
    Sum.elim (Sum.elim (fun y => .inl (.inl (liftCrossing e y.1, y.2))) isEmptyElim)
      (Sum.elim (fun a => .inl (.inr (.inl a)))
        (Sum.elim (fun i => .inl (.inr (.inr i))) fun j => K.windowEnd (Fin.castAdd N j)))
  have F_slot : ∀ y q, F (.inl (.inl (liftCrossing e y, q))) =
      .inl (Quotient.mk B (.inl (.inl (y, q)))) := by
    intro y q
    have hy : liftCrossing (K := K) e y ∉ G := h.notMem_grid_iff.2 ⟨y, rfl⟩
    simp only [F, Sum.elim_inl, dif_neg hy]
    rw [h.liftCrossing_injective (h.notMem_grid_iff.1 hy).choose_spec]
  have F_grid : ∀ x (hx : x ∈ G) q, F (.inl (.inl (x, q))) = .inr ⟨x, hx⟩ := fun x hx q => by
    simp only [F, Sum.elim_inl, dif_pos hx]
  have F_lift : ∀ z, F (liftWindow e z) =
      .inl (Quotient.mk B (StackedBox.outerPoint z)) := by
    rintro ((⟨y, q⟩ | v) | (a | j))
    · exact F_slot y q
    · exact v.elim
    · rfl
    · simp [F, liftWindow, windowEnd, StackedBox.outerPoint, PlanarMatching.outer]
  have Gb_outer : ∀ z, Gb (StackedBox.outerPoint z) = liftWindow e z := by
    rintro ((y | v) | (a | j)) <;> first | exact v.elim | rfl
  have low : ∀ u, B (.inr u) (.inr (A.lowerStep u)) := fun u =>
    .rel _ _ (.inr (.inr ⟨u, rfl, .inl rfl⟩))
  have upp : ∀ u, B (.inr u) (.inr (τ.unbend.upperStep u)) := fun u =>
    .rel _ _ (.inr (.inr ⟨u, rfl, .inr rfl⟩))
  have hend : ∀ i, f (K.windowEnd (Fin.natAdd N i.rev)) = .inl (.inr (.inr i)) := fun i => by
    rw [h.windowEdge_end, Fin.rev_rev]
  have hinv := (h.isWindow N _ le_rfl).involutive
  have Gb_end : ∀ v, T (Gb (.inr (.inr v))) (K.windowEnd ((unbentPoint N).symm v)) := by
    rintro (i | j)
    · rw [(unbentPoint N).symm_apply_eq.2 (show (.inl i : Fin N ⊕ Fin N) =
        unbentPoint N (Fin.natAdd N i.rev) by simp [-Fin.natAdd_eq_addNat])]
      exact .symm _ _ (.rel _ _ (.inl (hend i)))
    · rw [(unbentPoint N).symm_apply_eq.2 (show (.inr j : Fin N ⊕ Fin N) =
        unbentPoint N (Fin.castAdd N j) by simp)]
      exact .refl _
  have hF : T ≤ Setoid.ker F := by
    refine Setoid.eqvGen_le ?_
    rintro z w (rfl | rfl)
    · show F z = F (f z)
      rcases z with (⟨x, q⟩ | (a | i)) | (v | i)
      · by_cases hx : x ∈ G
        · obtain ⟨q', hq'⟩ := h.windowEdge_grid hx q
          rw [hq', F_grid x hx, F_grid x hx]
        · obtain ⟨y, rfl⟩ := h.notMem_grid_iff.1 hx
          rw [show (.inl (.inl (liftCrossing e y, q)) : K.WindowPoint N) =
            liftWindow e (.inl (.inl (y, q))) from rfl, h.windowEdge_lift, F_lift, F_lift]
          exact congrArg Sum.inl (Quotient.sound (StackedBox.rel_outside _))
      · rw [show (.inl (.inr (.inl a)) : K.WindowPoint N) = liftWindow e (.inr (.inl a)) from rfl,
          h.windowEdge_lift, F_lift, F_lift]
        exact congrArg Sum.inl (Quotient.sound (StackedBox.rel_outside _))
      · rw [show f (.inl (.inr (.inr i))) = K.windowEnd (Fin.natAdd N i.rev) from
          (congrArg f (hend i).symm).trans (hinv _)]
        simp [F, windowEnd, -Fin.natAdd_eq_addNat]
      · exact v.elim0
      · induction i using Fin.addCases with
        | left j =>
          rw [show (.inr (.inr (Fin.castAdd N j)) : K.WindowPoint N) =
            liftWindow e (.inr (.inr j)) from rfl, h.windowEdge_lift, F_lift, F_lift]
          exact congrArg Sum.inl (Quotient.sound (StackedBox.rel_outside _))
        | right q =>
          rw [show f (.inr (.inr (Fin.natAdd N q))) = _ from h.windowEdge_end q]
          simp [F, -Fin.natAdd_eq_addNat]
    · show F z = F (g z)
      rcases z with (⟨x, q⟩ | v) | (v | i)
      · by_cases hx : x ∈ G
        · simp only [g, Sum.map_inl, BoxSum.slotPairing]
          rw [F_grid x hx, F_grid x hx]
        · obtain ⟨y, rfl⟩ := h.notMem_grid_iff.1 hx
          simp only [g, Sum.map_inl, BoxSum.slotPairing, h₁, F_slot]
          exact congrArg Sum.inl (Quotient.sound
            (StackedBox.rel_pairing (Sum.inl (y, q) : _ ⊕ Empty)))
      · refine congrArg Sum.inl (Quotient.sound ?_)
        have := low (Sum.map id Sum.inl v)
        rcases v with a | i
        · rcases hA : A.partner (.inl a) with w | w <;>
            simpa [g, PlanarMatching.lowerStep, hA] using this
        · rcases hA : A.partner (.inr i) with w | w <;>
            simpa [g, PlanarMatching.lowerStep, hA] using this
      · exact v.elim0
      · simp only [F, g, Sum.map_inr, Sum.elim_inr, BoxSum.partner_inr]
        refine congrArg Sum.inl (Quotient.sound ?_)
        have := upp (.inr (unbentPoint N i))
        simpa [PlanarMatching.upperStep, unbend_partner] using this
  have hG : B ≤ T.comap Gb := by
    refine StackedBox.le_of_steps (fun z => ?_) (fun v => ?_) (fun u => ?_) fun u => ?_
    · show T (Gb _) (Gb _)
      rw [Gb_outer, Gb_outer]
      exact .rel _ _ (.inl (h.windowEdge_lift z))
    · rcases v with ⟨y, q⟩ | v
      · refine .rel _ _ (.inr ?_)
        simp [Gb, g, h', BoxSum.slotPairing, h₁]
      · exact v.elim
    · show T (Gb _) (Gb _)
      rcases u with a | (i | j)
      · have : T (.inl (.inr (.inl a))) (g (.inl (.inr (.inl a)))) := .rel _ _ (.inr rfl)
        rcases hA : A.partner (.inl a) with w | w <;>
          simpa [Gb, g, PlanarMatching.lowerStep, hA] using this
      · have : T (.inl (.inr (.inr i))) (g (.inl (.inr (.inr i)))) := .rel _ _ (.inr rfl)
        rcases hA : A.partner (.inr i) with w | w <;>
          simpa [Gb, g, PlanarMatching.lowerStep, hA] using this
      · exact .refl _
    · show T (Gb _) (Gb _)
      rcases u with a | v
      · exact .refl _
      · obtain ⟨i, rfl⟩ := (unbentPoint N).surjective v
        refine T.trans' (Gb_end _) (T.trans' (.rel _ _ (.inr rfl)) (T.symm' ?_))
        have hw := Gb_end (unbentPoint N (BoxSum.topPartner τ i))
        simp only [PlanarMatching.upperStep, Equiv.symm_apply_apply] at hw ⊢
        simpa [g, windowEnd, BoxSum.partner_inr, unbend_partner] using hw
  have hgrid : ∀ x ∈ G, ∀ q, T (.inl (.inl (x, s))) (.inl (.inl (x, q))) := by
    intro x hx q
    obtain ⟨t₀, t₁⟩ := (h.isWindow N _ le_rfl).turn x hx
    have ht₀ : T (.inl (.inl (x, s))) (.inl (.inl (x, s + 3))) := .rel _ _ (.inl t₀)
    have ht₁ : T (.inl (.inl (x, s + 1))) (.inl (.inl (x, s + 2))) := .rel _ _ (.inl t₁)
    have h2 : T (.inl (.inl (x, s))) (.inl (.inl (x, s + 2))) :=
      .rel _ _ (.inr (by simp [g, BoxSum.slotPairing, h₂ x hx, BoxSum.pairing_two]))
    rcases BoxSum.four_slots s q with rfl | rfl | rfl | rfl
    exacts [.refl _, T.trans' h2 (T.symm' ht₁), h2, ht₀]
  have key : Quotient T ≃ Quotient B ⊕ {x // x ∈ G} :=
    { toFun := Quotient.lift F fun _ _ hab => hF hab
      invFun := Sum.elim (Quotient.map' Gb fun _ _ hab => hG hab)
        fun x => Quotient.mk T (.inl (.inl (x.1, s)))
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with | _ z => ?_
        rcases z with (⟨x, q⟩ | (a | i)) | (v | i)
        · by_cases hx : x ∈ G
          · simp only [Quotient.lift_mk, F_grid x hx, Sum.elim_inr]
            exact Quotient.sound (hgrid x hx q)
          · obtain ⟨y, rfl⟩ := h.notMem_grid_iff.1 hx
            simp only [Quotient.lift_mk, F_slot]
            rfl
        · rfl
        · rfl
        · exact v.elim0
        · refine Quotient.sound ?_
          have := Gb_end (unbentPoint N i)
          rwa [Equiv.symm_apply_apply] at this
      right_inv := by
        rintro (q | ⟨x, hx⟩)
        · induction q using Quotient.inductionOn with | _ b => ?_
          rcases b with (⟨y, q⟩ | v) | (a | (i | j))
          · exact F_slot y q
          · exact v.elim
          · rfl
          · rfl
          · exact F_lift (.inr (.inr j))
        · exact F_grid x hx s }
  rw [BoxSum.circles, Nat.card_congr key, Nat.card_sum, Nat.card_eq_finsetCard, card_grid,
    StackedBox.card_quotient_eq]
  rfl

/-- Cutting the parallels of the loop by nested cups changes no circle. -/
theorem circles_loop (A : PlanarMatching N N) (σ : Fin K.numCrossings × Fin N × Fin N → Fin 3) :
    BoxSum.circles (K.cableEdge N) σ id A.partner =
      BoxSum.circles (K.windowEdge c s N 0) σ A.partner (nestedCup N).partner := by
  set T := generatedSetoid (K.windowEdge c s N 0) (BoxSum.pairs σ A.partner (nestedCup N).partner)
  set S := generatedSetoid (K.cableEdge N) (BoxSum.pairs σ (id : Empty → Empty) A.partner)
  let G : K.CablePoint N → K.WindowPoint N := fun z => .inl (K.outerEquiv N z)
  let F : K.WindowPoint N → K.CablePoint N :=
    Sum.elim (K.outerEquiv N).symm (Sum.elim Fin.elim0 (Fin.addCases
      (fun p => K.port (.inl (c, s)) p) fun q => K.port (.inl (c, s + 1)) q))
  have hGport : ∀ x p, G (K.port x p) = K.windowPort x p := fun _ _ => rfl
  have hcup : ∀ p : Fin N, T (K.windowEnd (Fin.castAdd N p)) (K.windowEnd (Fin.natAdd N p.rev)) :=
    fun p => .rel _ _ (.inr (by simp [windowEnd, rev_castAdd_self, -Fin.natAdd_eq_addNat]))
  have hloop : ∀ p : Fin N, S (K.port (.inl (c, s)) p) (K.port (.inl (c, s + 1)) p.rev) :=
    fun p => .rel _ _ (.inl (by rw [cableEdge_apply, cableStep_port, h.loop]))
  have hL : ∀ p, T (K.windowPort (.inl (c, s)) p) (K.windowEnd (Fin.castAdd N p)) := fun p =>
    .symm _ _ (.rel _ _ (.inl (K.loopStep_end_left h.loop p).symm.symm))
  have hR : ∀ q, T (K.windowPort (.inl (c, s + 1)) q) (K.windowEnd (Fin.natAdd N q)) := fun q =>
    .symm _ _ (.rel _ _ (.inl (K.loopStep_end_right q)))
  have back : K.edge (.inl (c, s + 1)) = .inl (c, s) := by rw [← h.loop, K.edge_edge]
  refine card_quotient_eq_of_inverse G F (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_) ?_ ?_
  · rintro z w (rfl | rfl)
    · show T (G z) (G (K.cableStep N z))
      rcases K.cases_cablePoint z with ⟨x, p, rfl⟩ | ⟨y, r, p, j, j', hj, rfl⟩
      · rw [K.cableStep_port, hGport, hGport]
        by_cases hx₀ : x = .inl (c, s)
        · subst hx₀
          rw [h.loop]
          exact T.trans' (hL p) (T.trans' (hcup p) (T.symm' (hR _)))
        by_cases hx₁ : x = .inl (c, s + 1)
        · subst hx₁
          rw [back]
          refine T.trans' (hR p) (T.trans' (T.symm' ?_) (T.symm' (hL p.rev)))
          have := hcup p.rev
          rwa [Fin.rev_rev] at this
        · exact .rel _ _ (.inl (K.loopStep_windowPort h.loop hx₀ hx₁ p))
      · rw [K.cableStep_inner y r p j j' hj]
        exact .symm _ _ (.rel _ _ (.inl (K.loopStep_inner y r p j j' hj)))
    · rcases z with (z | v) | v
      · exact .rel _ _ (.inr rfl)
      · exact v.elim
      · exact .rel _ _ (.inr rfl)
  · rintro z w (rfl | rfl)
    · show S (F z) (F (K.loopStep c s N z))
      rcases z with v | (v | i)
      · obtain ⟨z, rfl⟩ := (K.outerEquiv N).surjective v
        rcases K.cases_cablePoint z with ⟨x, p, rfl⟩ | ⟨y, r, p, j, j', hj, rfl⟩
        · change S (F (K.windowPort x p)) (F (K.loopStep c s N (K.windowPort x p)))
          by_cases hx₀ : x = .inl (c, s)
          · subst hx₀
            rw [← K.loopStep_end_left h.loop p, K.loopStep_involutive]
            rw [K.loopStep_end_left h.loop p]
            simp [F, windowEnd, windowPort, -Fin.natAdd_eq_addNat]
          by_cases hx₁ : x = .inl (c, s + 1)
          · subst hx₁
            rw [← K.loopStep_end_right p, K.loopStep_involutive]
            rw [K.loopStep_end_right p]
            simp [F, windowEnd, windowPort, -Fin.natAdd_eq_addNat]
          · rw [K.loopStep_windowPort h.loop hx₀ hx₁ p]
            refine .rel _ _ (.inl ?_)
            simp [F, windowPort, cableStep_port]
        · have hst := K.loopStep_inner (c := c) (s := s) y r p j j' hj
          have : K.loopStep c s N (.inl (.inl ((y, gridPos r (p, j')), r))) =
              .inl (.inl ((y, gridPos r (p, j)), r + 2)) := by rw [← hst, K.loopStep_involutive]
          change S (F (.inl (.inl ((y, gridPos r (p, j')), r)))) (F (K.loopStep c s N _))
          refine .rel _ _ (.inl ?_)
          exact (K.cableStep_inner y r p j j' hj).trans (congrArg F this).symm
      · exact v.elim0
      · induction i using Fin.addCases with
        | left p =>
          rw [show (.inr (.inr (Fin.castAdd N p)) : K.WindowPoint N) =
            K.windowEnd (Fin.castAdd N p) from rfl, K.loopStep_end_left h.loop]
          simp [F, windowEnd, windowPort, -Fin.natAdd_eq_addNat]
        | right q =>
          rw [show (.inr (.inr (Fin.natAdd N q)) : K.WindowPoint N) =
            K.windowEnd (Fin.natAdd N q) from rfl, K.loopStep_end_right]
          simp [F, windowEnd, windowPort, -Fin.natAdd_eq_addNat]
    · rcases z with (z | v) | (v | i)
      · exact .rel _ _ (.inr rfl)
      · exact .rel _ _ (.inr rfl)
      · exact v.elim0
      · induction i using Fin.addCases with
        | left p =>
          show S (F _) (F _)
          simpa [F, rev_castAdd_self, -Fin.natAdd_eq_addNat] using hloop p
        | right q =>
          show S (F _) (F _)
          have := S.symm' (hloop q.rev)
          simpa [F, rev_natAdd_self, -Fin.natAdd_eq_addNat] using this
  · intro z
    simp [F, G]
  · intro z
    rcases z with v | (v | i)
    · simp [F, G]
    · exact v.elim0
    · induction i using Fin.addCases with
      | left p => simpa [F, windowEnd, hGport, -Fin.natAdd_eq_addNat] using hL p
      | right q => simpa [F, windowEnd, hGport, -Fin.natAdd_eq_addNat] using hR q

variable {R : Type*} [CommRing R] (a b d : R)

theorem pow_mul_boxEval (A : PlanarMatching N N) :
    ∀ k ≤ N * N, d ^ k * BoxSum.boxEval a b d (⇑(K.windowEdge c s N 0)) ∅ A.partner
        (TL.diagram d (nestedCup N)) =
      BoxSum.boxEval a b d (⇑(K.windowEdge c s N k)) (K.absorbedBefore c s N k) A.partner
        (BoxSum.curlBox d (if (s : ℕ) % 2 = 0 then b else a)
          (if (s : ℕ) % 2 = 0 then a else b) N k)
  | 0, _ => by simp [absorbedBefore, BoxSum.curlBox]
  | k + 1, hk => by
    have hlt := curlIndex_lt (N := N) hk
    have hW := h.isWindow N k (by omega)
    have hrank := K.gridRank_absorbed (c := c) (s := s) hk
    obtain ⟨P, J, hx⟩ : ∃ P J, K.absorbed c s k hk = (c, gridPos s (P, J)) := ⟨_, _, rfl⟩
    rw [hx, Equiv.symm_apply_apply] at hrank
    obtain ⟨hJ, hP⟩ := (gridRank_eq_iff _).1 hrank
    have hi : BoxSum.curlIndex N k = (P : ℕ) + J := by
      simp only [BoxSum.curlIndex] at *; omega
    have h₁ := hW.ready P J hrank.ge (fun J' hJ' => by
      have : (J' : ℕ) * N + N = J * N := by rw [← hJ', Nat.succ_mul]
      simp only [gridRank] at *
      omega) ⟨BoxSum.curlIndex N k, by omega⟩ hi
    have h₂ := hW.ready' P J hrank.ge (fun P' hP' => by
      simp only [gridRank] at *; omega) ⟨BoxSum.curlIndex N k + 1, hlt⟩ (by simp [hi])
    rw [← hx] at h₁ h₂
    rw [pow_succ', mul_assoc, pow_mul_boxEval A k (by omega),
      BoxSum.boxEval_absorb (i' := ⟨BoxSum.curlIndex N k + 1, hlt⟩) a b d hW.involutive rfl h₁ h₂
        (K.absorbed_notMem hk),
      ← K.absorbedBefore_succ hk]
    rw [windowEdge, dif_pos (show k < N * N from hk), BoxSum.curlBox,
      dif_pos (show BoxSum.curlIndex N k < N + N - 1 by omega)]

/-- With the grid absorbed, the second box stands at the cut of the smaller cable. -/
theorem boxEval_window (A : PlanarMatching N N) (w : TLCat.of d 0 ⟶ TLCat.of d (N + N)) :
    BoxSum.boxEval a b d (⇑(K.windowEdge c s N (N * N))) (K.absorbedBefore c s N (N * N))
        A.partner w =
      d ^ (N * N) * K'.eval a b d N (TL.diagram d A ≫ TL.unbendHom d N w) := by
  induction (TL.basis d 0 (N + N)).mem_span w using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, Preadditive.comp_add, map_add, mul_add]
  | smul t x _ hx =>
    rw [map_smul, hx, map_smul, Linear.comp_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  | mem _ hD =>
    obtain ⟨τ, rfl⟩ := hD
    rw [TL.basis_apply, TL.unbendHom_diagram, TL.diagram_comp, map_smul, smul_eq_mul,
      BoxSum.boxEval_diagram, CutDiagram.eval, BoxSum.boxEval_diagram, BoxSum.boxSum,
      BoxSum.boxSum, mul_sum, mul_sum]
    let ε : Fin K'.numCrossings × Fin N × Fin N ↪ Fin K.numCrossings × Fin N × Fin N :=
      ⟨liftCrossing e, h.liftCrossing_injective⟩
    have hT : (K.absorbedBefore c s N (N * N))ᶜ = univ.map ε := by
      ext x
      simp [ε, h.notMem_grid_iff]
    rw [hT, Finset.compl_empty]
    refine (Finset.sum_bij (fun B _ => B.map ε) (fun B _ => by simp [map_subset_map])
      (fun B _ B' _ hB => map_injective ε hB) (fun B hB => ?_) fun B _ => ?_).symm
    · obtain ⟨B', -, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hB)
      exact ⟨B', by simp, rfl⟩
    · rw [h.circles_window A τ (BoxSum.stateMark ∅ B)
        (BoxSum.stateMark (K.absorbedBefore c s N (N * N)) (B.map ε)) (fun y => ?_) fun x hx => ?_]
      · rw [card_map, card_map, pow_add, pow_add]
        ring
      · have : liftCrossing e y ∈ B.map ε ↔ y ∈ B := mem_map' ε
        simp [BoxSum.stateMark, h.notMem_grid_iff.2 ⟨y, rfl⟩, this]
      · simp [BoxSum.stateMark, hx]

/-- Taking the kink out puts the unbent box of the curl on top of what fills the box at the cut. -/
theorem eval_eq (N : ℕ) (u : TLCat.of d N ⟶ TLCat.of d N) :
    d ^ (N * N) * K.eval a b d N u = d ^ (N * N) * K'.eval a b d N (u ≫ TL.unbendHom d N
      (BoxSum.curlBox d (if (s : ℕ) % 2 = 0 then b else a) (if (s : ℕ) % 2 = 0 then a else b)
        N (N * N))) := by
  induction (TL.basis d N N).mem_span u using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, Preadditive.add_comp, map_add, mul_add]
  | smul t x _ hx =>
    rw [map_smul, Linear.smul_comp, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, hx,
      mul_left_comm]
  | mem _ hD =>
    obtain ⟨A, rfl⟩ := hD
    rw [TL.basis_apply, ← h.boxEval_window a b d A, ← h.pow_mul_boxEval a b d A _ le_rfl,
      CutDiagram.eval, BoxSum.boxEval_diagram, BoxSum.boxEval_diagram]
    refine congrArg _ (sum_congr rfl fun B _ => ?_)
    rw [h.circles_loop]

end IsKinkRemoval

end CutDiagram

end Canon
