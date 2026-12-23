import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.PlanarCode
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Reduction
import Mathlib.Data.ZMod.Basic

/-!
# Planar codes with virtually equivalent Gauss diagrams

The moves between the Gauss diagrams of two planar codes are carried out on one set of paired
points. By peak reduction they can be carried out through diagrams of form rank zero, and then each of
them is a planar Reidemeister move of codes.
-/

noncomputable section

open Function Relation

namespace Canon

namespace LinkDiagram

variable {D D' : LinkDiagram}

/-- Codes with isomorphic Gauss diagrams are isomorphic. -/
theorem isIso_of_gaussDiagram (h : D.gaussDiagram.IsIso D'.gaussDiagram) : D.IsIso D' := by
  obtain ⟨hf, e, hs, hn⟩ := h
  change Fin D.numCrossings ≃ Fin D'.numCrossings at e
  have hs' : ∀ a, D'.isPositive (e a) = D.isPositive a := hs
  have hout : ∀ v : Fin D.numCrossings × Bool,
      Prod.map e id (v.1, D.outSlot v.1 v.2) = (e v.1, D'.outSlot (e v.1) v.2) ∧
        Prod.map e id (v.1, D.inSlot v.1 v.2) = (e v.1, D'.inSlot (e v.1) v.2) := fun v => by
    constructor <;> simp [outSlot, inSlot, hs']
  have key : ∀ x, D.isOutgoing x = true → Prod.map e id (D.edge x) = D'.edge (Prod.map e id x) := by
    intro x hx
    have hx' := D.eq_slot_of_isOutgoing x
    rw [hx, if_pos rfl] at hx'
    let v : Fin D.numCrossings × Bool := (x.1, (D.visitOfSlot x).2)
    let w : Fin D.numCrossings × Bool := D.gaussDiagram.next v
    calc Prod.map e id (D.edge x) = Prod.map e id (w.1, D.inSlot w.1 w.2) :=
          congrArg (Prod.map e id) ((congrArg D.edge hx').trans (edge_exit v))
      _ = (e w.1, D'.inSlot (e w.1) w.2) := (hout w).2
      _ = D'.edge (e v.1, D'.outSlot (e v.1) v.2) :=
          ((edge_exit (D := D') (e v.1, v.2)).trans
            (congrArg (fun y : Fin D'.numCrossings × Bool => (y.1, D'.inSlot y.1 y.2)) (hn v))).symm
      _ = D'.edge (Prod.map e id x) :=
          congrArg D'.edge ((hout v).1.symm.trans (congrArg (Prod.map e id) hx'.symm))
  refine ⟨hf, e, hs', fun x => ?_⟩
  cases hx : D.isOutgoing x
  · have hx' : D.isOutgoing (D.edge x) = true := by
      refine (D.edge_outgoing x).trans ?_
      show (!D.isOutgoing x) = true
      rw [hx]; rfl
    have h₁ := key _ hx'
    rw [D.edge_edge] at h₁
    rw [h₁, D'.edge_edge]
  · exact key x hx

/-- A first move of Gauss diagrams is a first Reidemeister move of the codes. -/
theorem isReidemeisterOne_of_gaussDiagram (h : D.gaussDiagram.IsFirstMove D'.gaussDiagram) :
    D.IsReidemeisterOne D' := by
  obtain ⟨a, b, hn, he⟩ := h
  change Fin D.numCrossings at a
  obtain ⟨e, he, hs⟩ := isErasure_of_gaussDiagram he
  obtain ⟨h₁, h₂⟩ := edge_of_next (v := (a, b)) (w := (a, !b)) hn
  have adj : ∀ p b : Bool,
      let out : Fin 4 := if b then (if p then 1 else 3) else 2
      let inn : Fin 4 := if !b then (if p then 3 else 1) else 0
      inn = out + 1 ∨ out = inn + 1 := by decide
  rcases adj (D.isPositive a) b with h | h
  · exact ⟨a, _, e, show D.edge (a, D.outSlot a b) = (a, D.outSlot a b + 1) from
      h₁.trans (Prod.ext rfl h), he, hs⟩
  · exact ⟨a, _, e, show D.edge (a, D.inSlot a !b) = (a, D.inSlot a (!b) + 1) from
      h₂.trans (Prod.ext rfl h), he, hs⟩

/-- A move between the Gauss diagrams of planar codes is a planar move of the codes. -/
theorem reidemeisterEquiv_of_virtualStep (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : D.gaussDiagram.VirtualStep D'.gaussDiagram) : D.ReidemeisterEquiv D' := by
  rcases h with h | h | h | h
  · exact .rel _ _ (Or.inl (isIso_of_gaussDiagram h))
  · exact .rel _ _ (Or.inr ⟨D, D', isIso_refl D, isIso_refl D', hD, hD',
      Or.inl (Or.inl (isReidemeisterOne_of_gaussDiagram h))⟩)
  · exact .rel _ _ (Or.inr ⟨D, D', isIso_refl D, isIso_refl D', hD, hD',
      Or.inl (Or.inr (Or.inl (isReidemeisterTwo_of_gaussDiagram h)))⟩)
  · exact .rel _ _ (Or.inr ⟨D, D', isIso_refl D, isIso_refl D', hD, hD',
      Or.inl (Or.inr (Or.inr (isReidemeisterThree_of_gaussDiagram h)))⟩)

end LinkDiagram

namespace GaussDiagram

/-- A chain of moves of diagrams with at most a given number of arrows. -/
def BoundedPath (M : ℕ) : GaussDiagram → GaussDiagram → Prop :=
  ReflTransGen fun G H => (G.VirtualStep H ∨ H.VirtualStep G) ∧ G.numArrows ≤ M ∧ H.numArrows ≤ M

lemma IsVirtuallyEquivalent.exists_boundedPath {G H : GaussDiagram}
    (h : G.IsVirtuallyEquivalent H) : ∃ M, BoundedPath M G H := by
  induction h with
  | rel G H h =>
    exact ⟨max G.numArrows H.numArrows, .single ⟨Or.inl h, le_max_left _ _, le_max_right _ _⟩⟩
  | refl G => exact ⟨0, .refl⟩
  | symm G H _ ih =>
    obtain ⟨M, hM⟩ := ih
    exact ⟨M, ReflTransGen.mono (fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩) _ _
      (reflTransGen_swap.2 hM)⟩
  | trans G H K _ _ ih₁ ih₂ =>
    obtain ⟨M, hM⟩ := ih₁
    obtain ⟨N, hN⟩ := ih₂
    exact ⟨max M N, ReflTransGen.trans
      (ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1.trans (le_max_left _ _),
        h.2.2.trans (le_max_left _ _)⟩) _ _ hM)
      (ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1.trans (le_max_right _ _),
        h.2.2.trans (le_max_right _ _)⟩) _ _ hN)⟩

end GaussDiagram

/-- `c` circles with `N` points each. -/
def roundCircles (c N : ℕ) : Equiv.Perm (Fin c × ZMod N) :=
  (Equiv.refl (Fin c)).prodCongr (Equiv.addRight 1)

lemma roundCircles_iterate (c N n : ℕ) (p : Fin c × ZMod N) :
    (roundCircles c N)^[n] p = (p.1, p.2 + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih]; simp [roundCircles, add_assoc]

lemma roundCircles_injOn (c N : ℕ) [NeZero N] (p : Fin c × ZMod N) :
    Set.InjOn (fun i => (roundCircles c N)^[i] p) (Set.Iio N) := fun i hi j hj h => by
  simp only [roundCircles_iterate, Prod.mk.injEq, true_and, add_right_inj] at h
  have h' := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h'

lemma numCircleOrbits_roundCircles (c N : ℕ) [NeZero N] :
    numCircleOrbits (roundCircles c N) = c := by
  have hrel : ∀ p q : Fin c × ZMod N, (roundCircles c N).SameCycle p q ↔ p.1 = q.1 := fun p q => by
    refine ⟨fun h => ?_, fun h => ⟨((q.2 - p.2).val : ℕ), ?_⟩⟩
    · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [← hn, Equiv.Perm.coe_pow, roundCircles_iterate]
    · rw [zpow_natCast, Equiv.Perm.coe_pow, roundCircles_iterate, ZMod.natCast_val,
        ZMod.cast_id', id, add_sub_cancel]
      exact Prod.ext h rfl
  rw [numCircleOrbits, Nat.card_eq_of_bijective
    (Quotient.lift Prod.fst fun p q h => (hrel p q).1 h) ⟨fun a b => Quotient.inductionOn₂ a b
      fun p q h => Quotient.sound ((hrel p q).2 h), fun i => ⟨Quotient.mk _ (i, 0), rfl⟩⟩,
    Nat.card_fin]

namespace PairedPoints

variable {P : Type} [Finite P] [DecidableEq P] {τ : Equiv.Perm P}

/-- A path of Gauss diagrams is followed by paired points on the same circles. -/
lemma exists_reaches_of_boundedPath {M N : ℕ} (hτ : ∀ p, Set.InjOn (fun i => τ^[i] p) (Set.Iio N))
    (hN : 2 * M + 1 < N) {G H : GaussDiagram} (h : GaussDiagram.BoundedPath M G H)
    {A : PairedPoints P} {f} (hA : A.Realises τ G f) :
    ∃ B f', Reaches τ A B ∧ B.Realises τ H f' := by
  induction h with
  | refl => exact ⟨A, f, .refl, hA⟩
  | tail _ hs ih =>
    obtain ⟨B, f', hAB, hB⟩ := ih
    obtain ⟨C, f'', hBC, hC⟩ : ∃ C f'', Reaches τ B C ∧ C.Realises τ _ f'' := by
      rcases hs with ⟨hs | hs, hG, hH⟩
      · exact (exists_reaches_of_move hτ (by omega) hs).1 hB
      · exact (exists_reaches_of_move hτ (by omega) hs).2 hB
    exact ⟨C, f'', hAB.trans hBC, hC⟩

omit [DecidableEq P] in
/-- The code of a Gauss diagram realised with form rank zero is planar. -/
lemma Realises.isPlanar_toLinkDiagram {A : PairedPoints P} {G : GaussDiagram} {f}
    (hA : A.Realises τ G f) (h : A.formRank τ = 0) : G.toLinkDiagram.IsPlanar := by
  obtain ⟨f', hA'⟩ : ∃ f', A.Realises τ G.toLinkDiagram.gaussDiagram f' := by
    rw [G.gaussDiagram_toLinkDiagram_eq]; exact ⟨f, hA⟩
  exact hA'.isPlanar h

end PairedPoints

open PairedPoints in
/-- Planar codes with virtually equivalent Gauss diagrams are Reidemeister equivalent. -/
theorem LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent
    {D D' : LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : D.gaussDiagram.IsVirtuallyEquivalent D'.gaussDiagram) : D.ReidemeisterEquiv D' := by
  obtain ⟨M₀, hM⟩ := h.exists_boundedPath
  let M := max M₀ D.numCrossings
  let N := 2 * M + 2
  let τ := roundCircles D.gaussDiagram.numCircles N
  have hτ := roundCircles_injOn D.gaussDiagram.numCircles N
  have horb : D.gaussDiagram.numCircles = numCircleOrbits τ :=
    (numCircleOrbits_roundCircles _ N).symm
  obtain ⟨f, hf, -⟩ := exists_extension (X := Fin D.numCrossings × Bool) hτ
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
        have : D.numCrossings ≤ M := le_max_right _ _
        omega)
    D.gaussDiagram.next (by
      exact ((Nat.le_add_right _ _).trans D.gaussDiagram.numCircles_eq_numCircleOrbits.ge).trans horb.le)
    (Y := Empty) (f := Empty.elim) (e := Empty.elim) (h := Equiv.refl _)
    ⟨fun a => a.elim, fun a => a.elim⟩ ⟨fun a => a.elim, fun a => a.elim⟩
  obtain ⟨A, hA⟩ := exists_of_follows hf horb
  obtain ⟨B, f', hAB, hB⟩ := exists_reaches_of_boundedPath hτ (by omega)
    (ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1.trans (le_max_left M₀ D.numCrossings),
      h.2.2.trans (le_max_left _ _)⟩) _ _ hM) hA
  have hA₀ := hA.formRank_eq_zero hD
  have hB₀ := hB.formRank_eq_zero hD'
  have key : ∀ {C : PairedPoints _}, ReflTransGen
      (fun A B => A.Adjacent B τ ∧ A.formRank τ = 0 ∧ B.formRank τ = 0) A C →
      ∀ {G : GaussDiagram} {g}, C.Realises τ G g → D.ReidemeisterEquiv G.toLinkDiagram := by
    intro C hC
    induction hC with
    | refl =>
      intro G g hG
      refine .rel _ _ (Or.inl (LinkDiagram.isIso_of_gaussDiagram ?_))
      rw [G.gaussDiagram_toLinkDiagram_eq]
      exact hA.isIso hG
    | tail _ hs ih =>
      intro G g hG
      obtain ⟨hadj, h₁, h₂⟩ := hs
      obtain ⟨K, k, hK⟩ := exists_realises τ _
      refine .trans _ _ _ (ih hK) ?_
      have p₁ := hK.isPlanar_toLinkDiagram h₁
      have p₂ := hG.isPlanar_toLinkDiagram h₂
      rcases hadj with hs | hs
      · exact LinkDiagram.reidemeisterEquiv_of_virtualStep p₁ p₂
          (by simpa only [GaussDiagram.gaussDiagram_toLinkDiagram_eq] using hs.virtualStep hK hG)
      · exact .symm _ _ (LinkDiagram.reidemeisterEquiv_of_virtualStep p₂ p₁
          (by simpa only [GaussDiagram.gaussDiagram_toLinkDiagram_eq] using hs.virtualStep hG hK))
  refine .trans _ _ _ (key (exists_planar_path hAB hA₀ hB₀) hB) ?_
  exact .rel _ _ (Or.inl (LinkDiagram.isIso_of_gaussDiagram (by
    rw [GaussDiagram.gaussDiagram_toLinkDiagram_eq]; exact GaussDiagram.isIso_refl _)))

end Canon
