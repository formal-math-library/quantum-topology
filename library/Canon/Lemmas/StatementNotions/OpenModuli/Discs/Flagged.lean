/-
Discs with filling systems and their standard orientation.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Cycle
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Gluings
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Standard
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Isotopies
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Joined

/-!
# Oriented discs with filling systems

Discs with their standard orientation and the least filling system belong to one component of the
moduli of filling systems if their open boundaries have the same order. Composites with strips and
discs fed into discs are discs again.

## Main definitions

* `StatementNotions.OpenModuli.FlaggedFamily.IsDisc`: polygons with their standard orientation.

## Main results

* `StatementNotions.OpenModuli.FlaggedFamily.IsDisc.joined`: the uniqueness of discs.
* `StatementNotions.OpenModuli.FlaggedFamily.IsDisc.fed`: a disc fed into a disc.
-/

open ChainFactorization Set Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceFamily

variable {L : Type u} {P V W : Type} [Preorder P] {m n : ℕ}

/-- A property that isomorphisms and pullbacks respect holds for all or none of the surfaces of one
component. -/
theorem FlaggedFamily.iff_of_joined {T : OrientationTheory L} {α β : OpenBoundary L}
    {Q : ∀ {n}, FlaggedFamily T α.1 β.1 n P → Prop}
    (hQ : ∀ {n} {x y : FlaggedFamily T α.1 β.1 n P} {φ}, x.IsIso y φ → Q x → Q y)
    (hQ' : ∀ (x : FlaggedFamily T α.1 β.1 1 P) (θ : Fin (0 + 1) → Fin (1 + 1)),
      Q (x.pull θ .id) ↔ Q x) {x y : FlaggedFamily T α.1 β.1 0 P}
    (h : (flagSystem T).joined α β (.of P) x y) : Q x ↔ Q y := by
  have hiso : ∀ {n} {x y : FlaggedFamily T α.1 β.1 n P}, (∃ φ, x.IsIso y φ) → (Q x ↔ Q y) :=
    fun ⟨_, h⟩ => ⟨hQ h, hQ h.exists_symm.choose_spec⟩
  induction h with
  | rel x y h =>
    obtain ⟨z, hx, hy⟩ := h
    exact (hiso hx).trans ((hQ' z _).trans ((hiso hy).trans (hQ' z _)).symm)
  | refl x => exact .rfl
  | symm x y _ h => exact h.symm
  | trans x y z _ _ h h' => exact h.trans h'

namespace FlaggedFamily

variable {α α' β β' γ δ : OpenClosedBoundary L} {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V}
  {x : FlaggedFamily (orientationTheory L) α β n P}

/-- The surfaces are polygons with their standard orientation. -/
structure IsDisc (x : FlaggedFamily (orientationTheory L) α β n P)
    (v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V) : Prop where
  isPolygon : x.surface.IsPolygon v
  isStandard : IsStandard (X := x.surface) x.orientation

/-- Surfaces isomorphic to discs are discs. -/
theorem IsDisc.of_isIso {y : FlaggedFamily (orientationTheory L) α β n P} {φ} (hx : x.IsDisc v)
    (h : x.IsIso y φ) : y.IsDisc v := by
  obtain ⟨ψ, hψ, ho, -⟩ := h.exists_symm
  obtain ⟨h, -, -⟩ := h
  refine ⟨hx.isPolygon.of_surjective (f := id) h.isEmbeddingFamily h.surjective fun e b z => ?_,
    hx.isStandard.of_carries hψ.isPairIso ho⟩
  rcases e with k | k
  exacts [(h.incoming k b z).symm, (h.outgoing k b z).symm]

/-- A family consists of discs if its pullback does. -/
theorem isDisc_pull {Q : Type} [Preorder Q] (x : FlaggedFamily (orientationTheory L) α β n P)
    (θ : Fin (m + 1) → Fin (n + 1)) (η : Q →o P) : (x.pull θ η).IsDisc v ↔ x.IsDisc v := by
  have h1 : (x.surface.comap θ).IsPolygon v ↔ x.surface.IsPolygon v :=
    ⟨fun h => ⟨h.1, fun {e e' s s'} he => by
      have := h.side_eq he
      rwa [side_comap, side_comap] at this⟩, fun h => ⟨h.1, fun {e e' s s'} he => by
      rw [side_comap, side_comap, h.side_eq he]⟩⟩
  constructor
  · intro h
    have h2 := h1.1 h.isPolygon
    have := h2.simplyConnectedSpace
    exact ⟨h2, (isStandard_comapOrientation_iff (X := x.surface) θ).1 h.isStandard⟩
  · intro h
    have := h.isPolygon.simplyConnectedSpace
    exact ⟨h1.2 h.isPolygon, (isStandard_comapOrientation_iff (X := x.surface) θ).2 h.isStandard⟩

/-- Isomorphisms respect the least filling system. -/
theorem flag_eq_leastArcs_of_isIso {y : FlaggedFamily (orientationTheory L) α β n P} {φ}
    (h : x.IsIso y φ) {k : P} (hx : x.flag k = x.surface.leastArcs) :
    y.flag k = y.surface.leastArcs := by
  obtain ⟨h, -, hf⟩ := h
  rw [hf, hx]
  refine image_leastArcs (f := id) h.isEmbeddingFamily h.surjective surjective_id fun e b z => ?_
  rcases e with k | k
  exacts [(h.incoming k b z).symm, (h.outgoing k b z).symm]

/-- The filling systems of discs with at most three open boundaries. -/
theorem IsDisc.flag_eq_leastArcs (hx : x.IsDisc v) (h : α.numOpen + β.numOpen ≤ 3)
    [Nonempty (Fin α.numOpen ⊕ Fin β.numOpen)] (k : P) : x.flag k = x.surface.leastArcs := by
  have := hx.isPolygon.simplyConnectedSpace
  refine Subset.antisymm ?_ (x.isFilling_flag k).leastArcs_subset
  exact (subset_univ _).trans_eq (leastArcs_eq_univ h).symm

/-- **Uniqueness of discs**: discs with the least filling system and their standard orientation
belong to one component if their open boundaries have the same order. -/
theorem IsDisc.joined {α β : OpenBoundary L} {v : Fin α.1.numOpen ⊕ Fin β.1.numOpen → Bool → V}
    {w : Fin α.1.numOpen ⊕ Fin β.1.numOpen → Bool → W}
    {x y : FlaggedFamily (orientationTheory L) α.1 β.1 0 P} (hx : x.IsDisc v) (hy : y.IsDisc w)
    (h : x.surface.next = y.surface.next) (fx : ∀ k, x.flag k = x.surface.leastArcs)
    (fy : ∀ k, y.flag k = y.surface.leastArcs) [Nonempty (Fin α.1.numOpen ⊕ Fin β.1.numOpen)] :
    (flagSystem (orientationTheory L)).joined α β (.of P) x y := by
  have hT := isSmooth_orientationTheory L
  have key : ∀ {V} {v : Fin α.1.numOpen ⊕ Fin β.1.numOpen → Bool → V}
      {x : FlaggedFamily (orientationTheory L) α.1 β.1 0 P}, x.IsDisc v →
      (∀ k, x.flag k = x.surface.leastArcs) →
      ∃ x' : FlaggedFamily (orientationTheory L) α.1 β.1 0 P, x'.surface.IsThick ∧
        (flagSystem (orientationTheory L)).joined α β (.of P) x x' ∧ x'.IsDisc v ∧
          x'.surface.next = x.surface.next ∧
            ∀ k, x'.flag k = x'.surface.leastArcs := fun {_ v x} hx fx => by
    obtain ⟨x', hx', h⟩ := exists_joined_isThick hT x
    exact ⟨x', hx', h, (iff_of_joined
      (Q := fun x' => x'.IsDisc v ∧ x'.surface.next = x.surface.next ∧ ∀ k, x'.flag k = _)
      (fun h hx => ⟨hx.1.of_isIso h, h.choose.isSmoothIso.next_eq.trans hx.2.1,
        fun k => flag_eq_leastArcs_of_isIso h (hx.2.2 k)⟩)
      (fun x θ => and_congr (isDisc_pull _ _ _) (and_congr
        (by rw [show (x.pull θ .id).surface.next = _ from next_comap x.surface θ])
        (forall_congr' fun k => by
          rw [show (x.pull θ .id).surface.leastArcs = _ from leastArcs_comap (X := x.surface) θ]
          rfl))) h).1 ⟨hx, rfl, fx⟩⟩
  obtain ⟨x', tx, jx, hx, nx, fx⟩ := key hx fx
  obtain ⟨y', ty, jy, hy, ny, fy⟩ := key hy fy
  refine ((flagSystem _).joined α β (.of P)).trans jx
    (((flagSystem _).joined α β (.of P)).trans ?_ (((flagSystem _).joined α β (.of P)).symm jy))
  have := hx.isPolygon.simplyConnectedSpace
  have := hy.isPolygon.simplyConnectedSpace
  obtain ⟨φ, hφ⟩ := tx.exists_isSmoothIso ty (nx.trans (h.trans ny.symm))
  refine joined_of_isSmoothIso hT hφ (hx.isStandard.carries hy.isStandard hφ.isPairIso) fun k => ?_
  rw [fx, fy]
  refine (image_leastArcs (f := id) hφ.isEmbeddingFamily hφ.surjective surjective_id
    fun e b z => ?_).symm
  rcases e with k | k
  exacts [(hφ.incoming k b z).symm, (hφ.outgoing k b z).symm]

/-- The orientation of strips is `1`. -/
theorem IsStrip.isOne {s : FlaggedFamily (orientationTheory L) α β n P} {e : BoundaryIso α β}
    (hs : s.IsStrip e) :
    OpenModuli.Orientation.IsOne (show s.surface.Orientation from s.orientation) :=
  hs.2 ▸ hs.1.isOne_one

/-- Strips glued to the incoming boundaries of a disc renumber its sides. -/
theorem IsDisc.strip_comp {s : FlaggedFamily (orientationTheory L) α' α n P} {e : BoundaryIso α' α}
    {z : FlaggedFamily (orientationTheory L) α' β n P} (hx : x.IsDisc v) (hs : s.IsStrip e) {i j}
    (h : s.IsComposite x z i j) : z.IsDisc fun k => v (k.map e.intervals id) := by
  obtain ⟨h, ho, -⟩ := h
  have hz := h.isPolygon_right hs.1 hx.isPolygon
  have := hx.isPolygon.simplyConnectedSpace
  have := hz.simplyConnectedSpace
  exact ⟨hz, hx.isStandard.of_glues_left ho hs.isOne rfl⟩

/-- A disc with one outgoing boundary fed into a disc. -/
theorem IsDisc.fed {s : FlaggedFamily (orientationTheory L) γ γ n P}
    {u : FlaggedFamily (orientationTheory L) (γ.union α) (γ.union β) n P}
    {y : FlaggedFamily (orientationTheory L) (γ.union β) δ n P}
    {z : FlaggedFamily (orientationTheory L) (γ.union α) δ n P}
    {w : Fin (γ.union β).numOpen ⊕ Fin δ.numOpen → Bool → V} (hx : x.IsDisc v) (hy : y.IsDisc w)
    (hs : s.IsStrip (.refl γ)) {i₁ j₁ i j} (hu : s.IsUnion x u i₁ j₁) (h : u.IsComposite y z i j)
    (o : Fin β.numOpen) (ho : ∀ k, k = o)
    (hvw : ∀ e s e' s', v e s = w e' s' → ∃ t, v (.inr o) t = v e s ∧
      w (.inl (Fin.natAdd γ.numOpen o)) t = v e s) :
    z.IsDisc fun k => (fedEnds α β γ δ k).elim v w := by
  obtain ⟨hu, hu', -⟩ := hu
  obtain ⟨h, h', -⟩ := h
  have hz := hx.isPolygon.glue hy.isPolygon (hu.isGluedAt hs.1 h o ho) hvw
  have := hy.isPolygon.simplyConnectedSpace
  have := hz.simplyConnectedSpace
  exact ⟨hz, hy.isStandard.of_glues_left h' (Glues.isOne hu' (hx.isStandard.isOne o) hs.isOne) rfl⟩

end FlaggedFamily

end StatementNotions.OpenModuli
