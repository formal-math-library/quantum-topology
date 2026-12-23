import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.OuterPart

/-!
# Replacing a local code

When the crossings of a local code are erased, what remains is the outside part with straight
strands spliced in; when the slots of a local code are permuted, the outside part with the
permuted local code.
-/

namespace Canon.VirtualTangleDiagram

open Sum Function

variable {b m : ℕ} {D D' : VirtualTangleDiagram b} {O : VirtualTangleDiagram (b + m)}
  {L L' : VirtualTangleDiagram m}

/-- Walking along a strand by edges and straight passages stays in its class. -/
lemma wiredSetoid_iterate (K : VirtualTangleDiagram b) (k : ℕ)
    (x : (Fin K.numCrossings × Fin 4) ⊕ Fin b) :
    K.wiredSetoid (· + 2) (fun _ _ => False) x ((fun y => K.opposite (K.edge y))^[k] x) ∧
      K.wiredSetoid (· + 2) (fun _ _ => False) x
        (K.edge ((fun y => K.opposite (K.edge y))^[k] x)) := by
  have step : ∀ y, K.wiredSetoid (· + 2) (fun _ _ => False) y (K.opposite (K.edge y)) := fun y => by
    refine Setoid.trans' _ (K.wiredSetoid_edge _ _ y) (.rel _ _ (.inl (.inr ?_)))
    rcases K.edge y with ⟨c, s⟩ | i <;> rfl
  have h : K.wiredSetoid (· + 2) (fun _ _ => False) x ((fun y => K.opposite (K.edge y))^[k] x) := by
    induction k with
    | zero => exact Setoid.refl' _ x
    | succ k ih => rw [iterate_succ_apply']; exact Setoid.trans' _ ih (step _)
  exact ⟨h, Setoid.trans' _ h (K.wiredSetoid_edge _ _ _)⟩

/-- The slots of a code permuted, each to one at which strands run the same way. -/
def relabelSlots (L : VirtualTangleDiagram m) (σ : Equiv.Perm (Fin L.numCrossings × Fin 4))
    (hσ : ∀ a, L.leaves (inl (σ a)) = L.leaves (inl a)) : VirtualTangleDiagram m where
  numCrossings := L.numCrossings
  numFreeCircles := L.numFreeCircles
  edge := (σ.sumCongr (Equiv.refl _)).permCongr L.edge
  edge_edge x := by simp [L.edge_edge]
  edge_ne x := by
    obtain ⟨y, rfl⟩ := (σ.sumCongr (Equiv.refl (Fin m))).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq]
    exact L.edge_ne y
  isPositive := L.isPositive
  isInward := L.isInward
  edge_outgoing x := by
    have h : ∀ y, L.leaves (σ.sumCongr (Equiv.refl _) y) = L.leaves y := by
      rintro (a | i)
      exacts [hσ a, rfl]
    obtain ⟨y, rfl⟩ := (σ.sumCongr (Equiv.refl (Fin m))).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact (h _).trans ((L.edge_outgoing y).trans (congrArg not (h y).symm))

namespace IsOuterPart

variable {g : Fin O.numCrossings → Fin D.numCrossings}
  {ψ : Fin L.numCrossings → Fin D.numCrossings} {z : Fin m → Fin L.numCrossings × Fin 4}

/-- Erasing the crossings of a local code leaves its straight strands spliced into the outside
part: `τ` says on which strand, named by an end, each slot lies. -/
theorem isIso_erasure (H : IsOuterPart D O L g ψ z) {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (he : D.IsErasure S D'.toUnorientedVirtualTangleDiagram e)
    (hS : ∀ c, c ∈ S ↔ c ∈ Set.range ψ) (hin : D'.isInward = D.isInward)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x))
    (hN : L'.numCrossings = 0) (hfree : L'.numFreeCircles = 0) (hin' : L'.isInward = L.isInward)
    (π : Fin m → Fin m) (hπ : ∀ j, L'.edge (inr j) = inr (π j))
    (τ : Fin L.numCrossings × Fin 4 → Fin m)
    (hτ₂ : ∀ a, τ (a.1, a.2 + 2) = τ a)
    (hτi : ∀ a a', L.edge (inl a) = inl a' → τ a = τ a')
    (hτe : ∀ j, (τ (z j) = j ∨ τ (z j) = π j) ∧ τ (z j) = τ (z (π j)))
    (hway : ∀ a, ∃ k : Fin 4,
      (fun y => L.opposite (L.edge y))^[(k : ℕ)] (inr (τ a)) = inl a ∨
        L.edge ((fun y => L.opposite (L.edge y))^[(k : ℕ)] (inr (τ a))) = inl a) :
    D'.IsIso (splice O L' fun j => hin'.symm ▸ H.isInward_new j) := by
  obtain ⟨hinj, hrange, hpath, hcomp⟩ := he
  have hrel := fun x => (mem_closureUnder_iff D.edge.injective
    (D.passThrough_involutive S).injective).1 (hpath x)
  have hf : ∀ c, ∃ u, H.crossingEquiv (e c) = inl u := fun c => by
    obtain ⟨u | u, hu⟩ := H.bijective.surjective (e c)
    · exact ⟨u, by rw [← hu]; exact H.crossingEquiv_outer u⟩
    · exact absurd ((hS _).2 ⟨u, hu⟩) ((hrange _).1 ⟨c, rfl⟩)
  choose f₀ hf₀ using hf
  have hf₀b : Bijective f₀ := by
    refine ⟨fun c c' h => hinj (H.crossingEquiv.injective (by rw [hf₀, hf₀, h])), fun u => ?_⟩
    obtain ⟨c, hc⟩ := (hrange (g u)).2 fun hg => by
      obtain ⟨w, hw⟩ := (hS _).1 hg
      exact Sum.inr_ne_inl (H.bijective.injective (show Sum.elim g ψ (inr w) =
        Sum.elim g ψ (inl u) from hw))
    exact ⟨c, Sum.inl_injective (by rw [← hf₀, hc, H.crossingEquiv_outer])⟩
  haveI : IsEmpty (Fin L'.numCrossings) := by rw [hN]; infer_instance
  let f : Fin D'.numCrossings ≃ Fin O.numCrossings ⊕ Fin L'.numCrossings :=
    (Equiv.ofBijective f₀ hf₀b).trans (Equiv.sumEmpty _ _).symm
  let Χ : (Fin D.numCrossings × Fin 4) ⊕ Fin b → SplicePlace O L' :=
    Sum.elim (fun x => (H.crossingEquiv x.1).elim (fun u => inl (inl (u, x.2)))
      fun u => inr (inr (τ (u, x.2)))) fun i => inl (inr (Fin.castAdd m i))
  have hΧe : ∀ x, Χ (Sum.map (Prod.map e id) id x) =
      Sum.elim (fun x => splicedPlace O L' (f x.1) x.2)
        (fun i => inl (inr (Fin.castAdd m i))) x := by
    rintro (⟨c, s⟩ | i)
    · simp [Χ, f, hf₀, splicedPlace]
    · rfl
  have hinner : ∀ a : Fin L.numCrossings × Fin 4, Χ (inl (ψ a.1, a.2)) = inr (inr (τ a)) :=
    fun a => by simp [Χ, H.crossingEquiv_inner]
  have hstrand : ∀ δ j, spliceSetoid O L' δ (inr (inr j)) (inr (inr (π j))) := fun δ j => by
    have := spliceSetoid_edge (O := O) (L := L') δ (inr (inr j))
    rwa [Equiv.sumCongr_apply, Sum.map_inr, hπ] at this
  have houter : ∀ δ y, spliceSetoid O L' δ (inl y) (Χ (outerPlace g ψ z y)) := fun δ y => by
    rcases y with ⟨c, s⟩ | i
    · simp [Χ, outerPlace, H.crossingEquiv_outer]
    · induction i using Fin.addCases with
      | left i => simp [Χ, outerPlace]
      | right j =>
        rw [show outerPlace g ψ z (inr (Fin.natAdd b j)) = inl (ψ (z j).1, (z j).2) by
          simp [outerPlace], hinner]
        refine Setoid.trans' _ (spliceSetoid_wire δ j) ?_
        rcases (hτe j).1 with h | h <;> rw [h]
        exact hstrand δ j
  have hedge : ∀ δ x, spliceSetoid O L' δ (Χ x) (Χ (D.edge x)) := fun δ x => by
    rcases H.place_cases x with ⟨y, rfl⟩ | ⟨a, a', rfl, ha⟩
    · rw [H.outer_edge]
      exact Setoid.trans' _ (Setoid.symm' _ (houter δ y))
        (Setoid.trans' _ (spliceSetoid_edge δ (inl y)) (houter δ (O.edge y)))
    · rw [H.inner_edge a a' ha, hinner, hinner, hτi a a' ha]
  refine isIso_splice O L' (fun j => hin'.symm ▸ H.isInward_new j) f (fun c => ?_)
    (fun i => (congrFun hin i).trans (H.isInward_old i).symm) (fun x => ?_) ?_
  · obtain ⟨u | u, hu⟩ := H.bijective.surjective (e c)
    · have : f₀ c = u := Sum.inl_injective (by rw [← hf₀, ← hu]; exact H.crossingEquiv_outer u)
      simpa [f, this, hsign, ← hu] using H.outer_sign u
    · exact absurd ((hS _).2 ⟨u, hu⟩) ((hrange _).1 ⟨c, rfl⟩)
  · rw [← hΧe, ← hΧe]
    refine (Setoid.eqvGen_le (s := Setoid.comap Χ (spliceSetoid O L' id)) ?_) (hrel x)
    rintro y _ (rfl | rfl)
    · exact hedge id y
    show spliceSetoid O L' id _ _
    rcases y with ⟨c, s⟩ | i
    · by_cases hc : c ∈ S
      · obtain ⟨u, rfl⟩ := (hS _).1 hc
        simp [UnorientedVirtualTangleDiagram.passThrough, UnorientedVirtualTangleDiagram.opposite,
          hc, Χ, H.crossingEquiv_inner, hτ₂ (u, s)]
      · simp [UnorientedVirtualTangleDiagram.passThrough, hc]
    · exact Setoid.refl' _ _
  rw [H.freeCircles_outer, hfree, add_zero]
  refine (show D'.numComponents = D.numComponents from hcomp).trans ?_
  rw [numComponents_eq_card_wiredSetoid]
  congr 1
  let Ψ : SplicePlace O L' → (Fin D.numCrossings × Fin 4) ⊕ Fin b :=
    Sum.elim (outerPlace g ψ z) (Sum.elim (fun a => isEmptyElim a.1)
      fun j => outerPlace g ψ z (inr (Fin.natAdd b j)))
  have hψ : ∀ {x y}, L.wiredSetoid (· + 2) (fun _ _ => False) x y →
      D.wiredSetoid (· + 2) (fun _ _ => False)
        (Sum.elim (fun a => inl (ψ a.1, a.2)) (fun j => outerPlace g ψ z (inr (Fin.natAdd b j))) x)
        (Sum.elim (fun a => inl (ψ a.1, a.2)) (fun j => outerPlace g ψ z (inr (Fin.natAdd b j))) y) := by
    intro x y hxy
    refine wiredSetoid_map _ _ (fun x => ?_) (fun a => Relation.EqvGen.rel _ _ (.inl (.inr rfl)))
      (fun _ _ => False.elim) hxy
    rcases x with a | j
    · rcases h : L.edge (inl a) with a' | j
      · exact .rel _ _ (.inl (.inl (H.inner_edge a a' h)))
      · have hz : z j = a := Sum.inl_injective
          ((H.end_edge j).symm.trans (by rw [← h, L.edge_edge]))
        simp [outerPlace, hz]
    · rw [H.end_edge]
      simp [outerPlace]
  have hslot : ∀ a, D.wiredSetoid (· + 2) (fun _ _ => False)
      (outerPlace g ψ z (inr (Fin.natAdd b (τ a)))) (inl (ψ a.1, a.2)) := fun a => by
    obtain ⟨k, hk | hk⟩ := hway a
    · exact hψ (hk ▸ (wiredSetoid_iterate L k (inr (τ a))).1)
    · exact hψ (hk ▸ (wiredSetoid_iterate L k (inr (τ a))).2)
  refine card_quotient_eq_of_maps _ _ Χ Ψ
    (fun x y => wiredSetoid_map _ Χ (hedge _) (fun y => ?_) fun _ _ => False.elim)
    (fun x y => spliceSetoid_map _ Ψ (fun y => ?_) (fun x => ?_) (fun y => ?_) (fun y => ?_)
      fun j => Setoid.refl' _ _)
    (fun x => ?_) fun y => ?_
  · obtain ⟨c, s⟩ := y
    obtain ⟨u | u, rfl⟩ := H.bijective.surjective c
    · simp [Χ, H.crossingEquiv_outer]
      exact .rel _ _ (.inl (.inr rfl))
    · simp [Χ, H.crossingEquiv_inner, hτ₂ (u, s)]
  · exact .rel _ _ (.inl (.inl (H.outer_edge y)))
  · rcases x with a | j
    · exact isEmptyElim a.1
    · rw [hπ]
      have h1 := hslot (z j)
      have h2 := hslot (z (π j))
      rw [← (hτe j).2] at h2
      simp only [outerPlace, Sum.elim_inr, Fin.append_right] at h1 h2
      simp [Ψ, outerPlace]
      exact Setoid.trans' _ (Setoid.symm' _ h1) h2
  · exact .rel _ _ (.inl (.inr rfl))
  · exact isEmptyElim y.1
  · rcases x with ⟨c, s⟩ | i
    · obtain ⟨u | u, rfl⟩ := H.bijective.surjective c
      · simp [Ψ, Χ, outerPlace, H.crossingEquiv_outer]
      · simpa [Ψ, Χ, H.crossingEquiv_inner] using hslot (u, s)
    · simp [Ψ, Χ, outerPlace]
  · rcases y with y | a | j
    · exact Setoid.symm' _ (houter _ y)
    · exact isEmptyElim a.1
    · exact Setoid.trans' _ (Setoid.symm' _ (houter _ _)) (spliceSetoid_wire _ j)

/-- A code got by permuting the slots of the local code has the same outside part and the permuted
local code. -/
theorem relabel (H : IsOuterPart D O L g ψ z) (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (σ : Equiv.Perm (Fin L.numCrossings × Fin 4))
    (hσ : ∀ a, L.leaves (inl (σ a)) = L.leaves (inl a))
    (σD : Equiv.Perm ((Fin D.numCrossings × Fin 4) ⊕ Fin b))
    (hinner : ∀ a, σD (inl (ψ a.1, a.2)) = inl (ψ (σ a).1, (σ a).2))
    (houter : ∀ c s, c ∉ Set.range ψ → σD (inl (c, s)) = inl (c, s))
    (hends : ∀ i, σD (inr i) = inr i)
    (hedge : ∀ x, Sum.map (Prod.map e id) id (σD (D.edge x)) =
      D'.edge (Sum.map (Prod.map e id) id (σD x)))
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c) (hin : D'.isInward = D.isInward)
    (hfree : D'.numFreeCircles = D.numFreeCircles) :
    IsOuterPart D' O (L.relabelSlots σ hσ) (e ∘ g) (e ∘ ψ) (σ ∘ z) := by
  have hplace : ∀ y, outerPlace (L := L.relabelSlots σ hσ) (D := D') (e ∘ g) (e ∘ ψ) (σ ∘ z) y =
      Sum.map (Prod.map e id) id (σD (outerPlace g ψ z y)) := by
    rintro (⟨c, s⟩ | i)
    · have hc : g c ∉ Set.range ψ := fun ⟨u, hu⟩ =>
        Sum.inr_ne_inl (H.bijective.injective (show Sum.elim g ψ (inr u) =
          Sum.elim g ψ (inl c) from hu))
      simp [outerPlace, houter _ _ hc]
    · induction i using Fin.addCases with
      | left i => simp [outerPlace, hends]
      | right j => simp [outerPlace, hinner]; exact ⟨rfl, rfl⟩
  refine ⟨?_, fun j => ?_, fun y => ?_, fun a a' h => ?_, fun c => (H.outer_sign c).trans (hsign _).symm,
    fun c => (H.inner_sign c).trans (hsign _).symm, fun i => (H.isInward_old i).trans (congrFun hin i).symm,
    H.isInward_new, H.freeCircles_outer.trans hfree.symm, H.freeCircles_inner⟩
  · have : Sum.elim (e ∘ g) (e ∘ ψ) = e ∘ Sum.elim g ψ := by funext x; rcases x with x | x <;> rfl
    exact this ▸ e.bijective.comp H.bijective
  · show (σ.sumCongr (Equiv.refl (Fin m))).permCongr L.edge (inr j) = inl (σ (z j))
    rw [Equiv.permCongr_apply, show (σ.sumCongr (Equiv.refl (Fin m))).symm (inr j) = inr j from rfl,
      H.end_edge]
    rfl
  · rw [hplace, ← hedge, hplace, H.outer_edge]
  · obtain ⟨a₀, rfl⟩ := σ.surjective a
    obtain ⟨a₁, rfl⟩ := σ.surjective a'
    have h' : L.edge (inl a₀) = inl a₁ := by
      change (σ.sumCongr (Equiv.refl (Fin m))).permCongr L.edge
        (σ.sumCongr (Equiv.refl _) (inl a₀)) = σ.sumCongr (Equiv.refl _) (inl a₁) at h
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h
      exact (σ.sumCongr (Equiv.refl _)).injective h
    have := hedge (inl (ψ a₀.1, a₀.2))
    rw [H.inner_edge a₀ a₁ h', hinner, hinner] at this
    exact this.symm

end IsOuterPart

end Canon.VirtualTangleDiagram
