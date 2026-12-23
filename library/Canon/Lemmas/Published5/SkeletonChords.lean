/-
Chord diagrams and Jacobi diagrams on a skeleton of intervals and circles.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Bijective

/-!
# Chord diagrams on a skeleton with circles

Cut every circle of a skeleton open. A chord diagram on the skeleton becomes a chord diagram on
strands, which is given up to rotations of the end points on the circles. On strands the chord
diagrams modulo the four-term relations are the Jacobi diagrams modulo the relations AS, IHX and
STU. The same holds on the skeleton, because the difference of two Jacobi diagrams that agree up to
rotations of their legs on the circles is a combination of such differences of chord diagrams: take
away one trivalent vertex after the other by STU relations.

## Main results

* `Published5.SkeletonChords.ker_chordsToJacobi`: the combinations of chord diagrams on strands that
  vanish as Jacobi diagrams on the skeleton.
* `Published5.SkeletonChords.chordsToJacobi_surjective`: the chord diagrams span the Jacobi diagrams
  on the skeleton.
-/

noncomputable section

namespace Published5.SkeletonChords

open Jacobi StrandChord FiniteTypeFoundations

variable (k : Type*) [CommRing k] {X : Type}

/-- The Jacobi diagram `D` with the legs on the components of the skeleton in the order `m`. -/
def relist (D : TangleDiagram X) (m : X → List D.L) (hm : ∀ x, (D.legs x).Perm (m x)) :
    TangleDiagram X where
  __ := D
  legs := m
  legs_nodup x := (hm x).nodup_iff.mp (D.legs_nodup x)
  legs_disjoint x y hxy _ ha hb :=
    D.legs_disjoint x y hxy ((hm x).mem_iff.mpr ha) ((hm y).mem_iff.mpr hb)
  legs_cover l := (D.legs_cover l).imp fun x h => (hm x).mem_iff.mp h

/-- Diagrams on a skeleton that differ by a reordering which does not matter are identified. -/
theorem iso_relist {κ : X → SiteKind} (D : TangleDiagram X) (m : X → List D.L)
    (hm : ∀ x, (κ x).SameLegs (D.legs x) (m x)) :
    TangleDiagram.Iso κ D (relist D m fun x => (hm x).perm) := by
  have e : ∀ y, TangleDiagram.halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) y = y := fun y => by
    rw [TangleDiagram.halfEdgeEquiv_refl]
    rfl
  exact TangleDiagram.Iso.of_pair (Equiv.refl D.V) (Equiv.refl D.L)
    (fun y => (congrArg D.graph.pair (e y)).trans (e _).symm)
    fun x => (hm x).symm.trans (SiteKind.SameLegs.of_eq _ (List.map_id _).symm)

/-- The differences of two Jacobi diagrams on strands without trivalent vertices that agree on the
skeleton on which the strands `x` with `closed x` are circles. -/
def chordDifferences (closed : X → Bool) :
    Submodule k (TangleSpace k (skeletonKinds fun _ : X => false)) :=
  Submodule.span k {y | ∃ C E : TangleDiagram X, IsEmpty C.V ∧ IsEmpty E.V ∧
    TangleDiagram.Iso (skeletonKinds closed) C E ∧
    y = TangleSpace.of k _ C - TangleSpace.of k _ E}

/-- If two lists place the legs in the same way, they still do so after each leg is replaced by a
list of legs. -/
theorem sameLegs_flatMap {α β : Type*} {c : SiteKind} (f : α → List β) {l l' : List α}
    (h : c.SameLegs l l') : c.SameLegs (l.flatMap f) (l'.flatMap f) := by
  cases c
  · exact congrArg (List.flatMap f) h
  · obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
    refine ⟨((l.take n).flatMap f).length, ?_⟩
    have e : l.flatMap f = (l.take n).flatMap f ++ (l.drop n).flatMap f := by
      rw [← List.flatMap_append, List.take_append_drop]
    rw [e, List.rotate_append_length_eq, List.rotate_eq_drop_append_take hn, List.flatMap_append]
  · exact List.Perm.flatMap_right f h
  · exact List.Perm.flatMap_right f h

/-- The difference of two Jacobi diagrams on strands that agree up to rotations of the legs on the
closed components is a combination of such differences of diagrams without trivalent vertices. -/
theorem of_sub_of_relist_mem (closed : X → Bool) (D : TangleDiagram X) (m : X → List D.L)
    (hm : ∀ x, (skeletonKinds closed x).SameLegs (D.legs x) (m x)) :
    TangleSpace.of k (skeletonKinds fun _ : X => false) D -
      TangleSpace.of k _ (relist D m fun x => (hm x).perm) ∈ chordDifferences k closed := by
  induction hn : Fintype.card D.V generalizing D with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    exact Submodule.subset_span ⟨D, relist D m fun x => (hm x).perm, this, this,
      iso_relist D m hm, rfl⟩
  | succ n ih =>
    have hκ := skeletonKinds_interval_or_circle fun _ : X => false
    -- a vertex whose slot `0` is joined to a leg is taken away by an STU relation
    have step : ∀ (D : TangleDiagram X) (m : X → List D.L)
        (hm : ∀ x, (skeletonKinds closed x).SameLegs (D.legs x) (m x)),
        Fintype.card D.V = n + 1 → ∀ (p : D.L) (w : D.V),
        D.graph.pair (Sum.inr p) = Sum.inl (w, 0) →
        TangleSpace.of k (skeletonKinds fun _ : X => false) D -
          TangleSpace.of k _ (relist D m fun x => (hm x).perm) ∈ chordDifferences k closed := by
      intro D m hm hD p w hp
      have hcard : Fintype.card {u : D.V // u ≠ w} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hD]
        rfl
      have hm' : ∀ x, (skeletonKinds closed x).SameLegs ((D.unfuse p w hp).legs x)
          ((m x).flatMap (D.unfuseLegs p)) := fun x => sameLegs_flatMap _ (hm x)
      have h₁ := ih (D.unfuse p w hp) _ hm' hcard
      have h₂ := ih ((D.unfuse p w hp).permLegs (Equiv.swap (some p) none)) _
        (fun x => (hm' x).map (Equiv.swap (some p) none)) hcard
      rw [TangleSpace.of_eq_of_unfuse_sub hκ D hp,
        TangleSpace.of_eq_of_unfuse_sub hκ (relist D m fun x => (hm x).perm) hp]
      have h := Submodule.sub_mem _ h₁ h₂
      convert h using 1
      exact sub_sub_sub_comm _ _ _ _
    have hne : Nonempty D.V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨p, w, i, hp⟩ := D.exists_leg_pair_inl hne.some
    by_cases hi : i = 0
    · subst hi
      exact step D m hm hn p w hp
    · have hsw : (D.swapSlots w 0 i).graph.pair (Sum.inr p) = Sum.inl (w, 0) := by
        change (D.graph.conj (Equiv.swap (Sum.inl (w, 0)) (Sum.inl (w, i)))).pair (Sum.inr p) = _
        rw [Diagram.map_pair, Equiv.symm_swap,
          Equiv.swap_apply_of_ne_of_ne (x := Sum.inr p) (by simp) (by simp), hp,
          Equiv.swap_apply_right]
        rfl
      have h := step (D.swapSlots w 0 i) m hm hn p w hsw
      have e : relist (D.swapSlots w 0 i) m (fun x => (hm x).perm) =
          (relist D m fun x => (hm x).perm).swapSlots w 0 i := rfl
      rw [e, TangleSpace.of_swapSlots D w (Ne.symm hi),
        TangleSpace.of_swapSlots (relist D m fun x => (hm x).perm) w (Ne.symm hi)] at h
      have h' := Submodule.neg_mem _ h
      convert h' using 1
      abel

/-- The difference of two Jacobi diagrams on strands that agree on the skeleton is a combination of
such differences of diagrams without trivalent vertices. -/
theorem of_sub_of_mem (closed : X → Bool) {D E : TangleDiagram X}
    (h : TangleDiagram.Iso (skeletonKinds closed) D E) :
    TangleSpace.of k (skeletonKinds fun _ : X => false) D - TangleSpace.of k _ E ∈
      chordDifferences k closed := by
  obtain ⟨f, g, hg, hl⟩ := h
  have hm : ∀ x, (skeletonKinds closed x).SameLegs (D.legs x) ((E.legs x).map g.symm) := fun x => by
    have := ((hl x).map g.symm).symm
    rwa [List.map_map, Equiv.symm_comp_self, List.map_id] at this
  have e : TangleDiagram.Iso (skeletonKinds fun _ : X => false)
      (relist D _ fun x => (hm x).perm) E :=
    ⟨f, g, hg, fun x => SiteKind.SameLegs.of_eq _ (by
      change E.legs x = ((E.legs x).map g.symm).map g
      rw [List.map_map, Equiv.self_comp_symm, List.map_id])⟩
  rw [TangleSpace.of_iso e]
  exact of_sub_of_relist_mem k closed D _ hm

omit k in
/-- Diagrams that agree on strands agree on every skeleton with the same components. -/
theorem iso_of_iso_strands {D E : TangleDiagram X}
    (h : TangleDiagram.Iso (skeletonKinds fun _ : X => false) D E) (κ : X → SiteKind) :
    TangleDiagram.Iso κ D E := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact ⟨f, g, hg, fun x => SiteKind.SameLegs.of_eq _ (hl x)⟩

variable [DecidableEq X]

/-- The chord diagrams span the Jacobi diagrams on a skeleton. -/
theorem chordsToJacobi_surjective (closed : X → Bool) :
    Function.Surjective (chordsToJacobi k closed) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← TangleSpace.span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  refine Submodule.span_le.mpr ?_
    (TangleSpace.of_mem_span_isEmpty (skeletonKinds_interval_or_circle closed) D)
  rintro _ ⟨E, hE, rfl⟩
  obtain ⟨C, -, hC⟩ := StrandResolution.exists_chordTangle_iso E (skeletonKinds closed)
  exact ⟨ChordAlgebra.of k X C, (chordsToJacobi_of k closed C).trans (TangleSpace.of_iso hC).symm⟩

/-- A combination of chord diagrams on strands vanishes as a Jacobi diagram on a skeleton if and
only if it is a combination of differences of two chord diagrams that agree on the skeleton. -/
theorem ker_chordsToJacobi [Fintype X] (closed : X → Bool) :
    LinearMap.ker (chordsToJacobi k closed) =
      Submodule.span k {y | ∃ D E : StrandChord.Diagram X,
        TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
        y = ChordAlgebra.of k X D - ChordAlgebra.of k X E} := by
  set N := Submodule.span k {y | ∃ D E : StrandChord.Diagram X,
    TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
    y = ChordAlgebra.of k X D - ChordAlgebra.of k X E}
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · let φ := LinearEquiv.ofBijective (chordsToJacobi k fun _ : X => false)
      (StrandResolution.chordsToJacobi_bijective k)
    have hφ : ∀ D, φ (ChordAlgebra.of k X D) = TangleSpace.of k _ (chordTangle D) :=
      chordsToJacobi_of k fun _ => false
    have hN : (chordDifferences k closed).map φ.symm.toLinearMap ≤ N := by
      rw [chordDifferences, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨C, E, hC, hE, h, rfl⟩, rfl⟩
      obtain ⟨c, -, hc⟩ := StrandResolution.exists_chordTangle_iso C (skeletonKinds fun _ => false)
      obtain ⟨e, -, he⟩ := StrandResolution.exists_chordTangle_iso E (skeletonKinds fun _ => false)
      refine Submodule.subset_span ⟨c, e,
        ((iso_of_iso_strands hc _).trans h).trans (iso_of_iso_strands he _).symm, ?_⟩
      refine φ.symm_apply_eq.mpr ?_
      rw [map_sub, hφ, hφ, TangleSpace.of_iso hc, TangleSpace.of_iso he]
    -- a Jacobi diagram as a combination of chord diagrams
    let f : TangleDiagram X → ChordAlgebra k X ⧸ N := fun D => N.mkQ (φ.symm (TangleSpace.of k _ D))
    let ψ : TangleSpace k (skeletonKinds closed) →ₗ[k] ChordAlgebra k X ⧸ N :=
      TangleSpace.lift f
        (fun D E h => by
          refine (Submodule.Quotient.eq N).mpr ?_
          have := hN (Submodule.mem_map_of_mem (Submodule.neg_mem _ (of_sub_of_mem k closed h)))
          rwa [neg_sub, LinearEquiv.coe_coe, map_sub] at this)
        (fun D v i j hij => by
          simp only [f, TangleSpace.of_swapSlots D v hij, map_neg])
        (fun D v w hD hvw => by
          simp only [f, TangleSpace.of_ihx D hD hvw, map_add])
        (fun D s l₁ l₂ p q hpq _ hl => by
          simp only [f, TangleSpace.of_stu D hpq (skeletonKinds_interval_or_circle _ s) hl,
            map_sub])
        (fun D s ℓ hs => by
          rcases skeletonKinds_interval_or_circle closed s with h | h <;> simp [h] at hs)
    have hψ : ψ ∘ₗ chordsToJacobi k closed = N.mkQ :=
      LinearMap.ext_on_range (ChordAlgebra.span_range_of k (ι := X)) fun D => by
        rw [LinearMap.comp_apply, chordsToJacobi_of]
        exact (TangleSpace.lift_of f _ _ _ _ _ _).trans
          (congrArg N.mkQ (φ.symm_apply_eq.mpr (hφ D).symm))
    intro x hx
    rw [← N.ker_mkQ, ← hψ, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hx,
      map_zero]
  · rintro _ ⟨D, E, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, chordsToJacobi_of, chordsToJacobi_of,
      TangleSpace.of_iso h, sub_self]

end Published5.SkeletonChords
