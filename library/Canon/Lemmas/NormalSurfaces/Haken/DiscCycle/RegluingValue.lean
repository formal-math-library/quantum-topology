/-
The values on the segments of a lifted regluing given by a sheet on its points.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingDevelops
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TetrahedronHandshake
import Mathlib.SetTheory.Cardinal.Order

/-!
# The values of a sheet on the lifted segments

A sheet on the points of the layers, one element at the two ends of a chord and at the two faces
at a point, moved by the translation across a face, extends to the segments: a chord without
point gets one element, its other side the moved one.  In the lift this gives every segment a
value, equal along chords, round points and on both sides of a face, and equivariant.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.IsPairing.exists_segmentValue`: the values upstairs.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {u : τ → Fin 4 → ZMod 2} {R : N.Regluing u}

/-- Chords go to chords across the face. -/
theorem chordSetoid_sheetSeg {a b : Bool × CellFlag x × ℕ} (h : R.chordSetoid a b) :
    R.chordSetoid (sheetSeg (g := g) (hx := hx) a) (sheetSeg (g := g) (hx := hx) b) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ h.sheetFlip
  | refl a => exact Setoid.refl' _ _
  | symm a b _ ih => exact Setoid.symm' _ ih
  | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- A chord stays in one face. -/
theorem chordSetoid_face_eq {a b : Bool × CellFlag x × ℕ} (h : R.chordSetoid a b) :
    b.2.1.tetrahedron = a.2.1.tetrahedron ∧ b.2.1.face = a.2.1.face := by
  induction h with
  | rel a b h => exact h.face_eq R
  | refl a => exact ⟨rfl, rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans a b c _ _ ih ih' => exact ⟨ih'.1.trans ih.1, ih'.2.trans ih.2⟩

/-- Elements of the slots that differ by the translations. -/
private theorem exists_slotBase (hκ : ∀ f, κ f * κ (g.partner f) = 1) :
    ∃ b : τ × Fin 4 → G, ∀ f, b (g.partner f) = b f * κ f := by
  classical
  refine ⟨fun f => if WellOrderingRel f (g.partner f) then 1 else κ (g.partner f), fun f => ?_⟩
  dsimp only
  rw [g.partner_partner]
  rcases trichotomous_of WellOrderingRel f (g.partner f) with h | h | h
  · rw [if_pos h, if_neg (asymm_of WellOrderingRel h), one_mul]
  · exact absurd h.symm (g.partner_ne f)
  · rw [if_pos h, if_neg (asymm_of WellOrderingRel h)]
    have e := hκ (g.partner f)
    rw [g.partner_partner] at e
    exact e.symm

/-- A sheet on the points extends to the segments. -/
private theorem exists_sheetValue (hκ : ∀ f, κ f * κ (g.partner f) = 1) {e : Perm R.Node}
    (he : R.IsPairing e) {V : R.Node → G} (hVe : ∀ n, V (e n) = V n)
    (hsheet : ∀ n, V (R.sheetPerm n) = V n * κ (n.1.2.tetrahedron, n.1.2.face)) :
    ∃ W : Bool × CellFlag x × ℕ → G, (∀ a b, R.Link a b → W a = W b) ∧
      (∀ n, W (R.nodeSeg n) = V n) ∧
      ∀ a, W (sheetSeg (g := g) (hx := hx) a) = W a * κ (a.2.1.tetrahedron, a.2.1.face) := by
  classical
  obtain ⟨b, hb⟩ := exists_slotBase hκ
  let W : Bool × CellFlag x × ℕ → G := fun a =>
    if h : ∃ n, R.chordSetoid a (R.nodeSeg n) then V h.choose
    else b (a.2.1.tetrahedron, a.2.1.face)
  have hnode : ∀ {a n}, R.chordSetoid a (R.nodeSeg n) → W a = V n := fun {a n} hn => by
    have h : ∃ m, R.chordSetoid a (R.nodeSeg m) := ⟨n, hn⟩
    refine (dif_pos h).trans ?_
    rcases he.eq_or_eq n _ (Setoid.trans' _ (Setoid.symm' _ hn) h.choose_spec) with e' | e'
    · rw [e']
    · rw [e', hVe]
  refine ⟨W, fun a c hac => ?_, fun n => hnode (Setoid.refl' _ _), fun a => ?_⟩
  · have hac : R.chordSetoid a c := Relation.EqvGen.rel _ _ hac
    by_cases h : ∃ n, R.chordSetoid a (R.nodeSeg n)
    · obtain ⟨n, hn⟩ := h
      rw [hnode hn, hnode (Setoid.trans' _ (Setoid.symm' _ hac) hn)]
    · have h' : ¬ ∃ n, R.chordSetoid c (R.nodeSeg n) := fun ⟨n, hn⟩ =>
        h ⟨n, Setoid.trans' _ hac hn⟩
      simp only [W, dif_neg h, dif_neg h', (chordSetoid_face_eq hac).1, (chordSetoid_face_eq hac).2]
  · by_cases h : ∃ n, R.chordSetoid a (R.nodeSeg n)
    · obtain ⟨n, hn⟩ := h
      have hn' : R.chordSetoid (sheetSeg (g := g) (hx := hx) a) (R.nodeSeg (R.sheetPerm n)) := by
        rw [nodeSeg_sheetPerm]
        exact chordSetoid_sheetSeg hn
      obtain ⟨h₁, h₂⟩ := chordSetoid_face_eq hn
      rw [hnode hn', hnode hn, hsheet, ← h₁, ← h₂]
      rfl
    · have h' : ¬ ∃ n, R.chordSetoid (sheetSeg (g := g) (hx := hx) a) (R.nodeSeg n) :=
        fun ⟨n, hn⟩ => h ⟨R.sheetPerm n, by
          have hn' := chordSetoid_sheetSeg hn
          rw [← nodeSeg_sheetPerm, show sheetSeg (g := g) (hx := hx)
            (sheetSeg (g := g) (hx := hx) a) = a from
              Prod.ext rfl (Prod.ext (g.sheetFlip_sheetFlip hx a.2.1) rfl)] at hn'
          exact hn'⟩
      simp only [W, dif_neg h, dif_neg h']
      exact hb (a.2.1.tetrahedron, a.2.1.face)

/-- **A sheet on the points gives equivariant values of the lifted segments.** -/
theorem IsPairing.exists_segmentValue (hκ : ∀ f, κ f * κ (g.partner f) = 1) {e : Perm R.Node}
    (he : R.IsPairing e) {V : R.Node → G} (hVe : ∀ n, V (e n) = V n)
    (hside : ∀ n, V (R.sidePerm n) = V n)
    (hsheet : ∀ n, V (R.sheetPerm n) = V n * κ (n.1.2.tetrahedron, n.1.2.face)) :
    ∃ c : Bool × CellFlag (liftCoordinates G x) × ℕ → G, (R.lift hκ).IsSegmentValue c ∧
      ∀ k ℓ p, c (ℓ, translateRegion k p) = k * c (ℓ, p) := by
  obtain ⟨W, hlink, hnode, hflip⟩ := exists_sheetValue hκ he hVe hsheet
  let c : Bool × CellFlag (liftCoordinates G x) × ℕ → G := fun a =>
    a.2.1.tetrahedron.2 * (W (a.1, flagBelow a.2.1, a.2.2))⁻¹
  have hseg : ∀ n : (R.lift hκ).Node,
      c ((R.lift hκ).nodeSeg n) = n.1.2.tetrahedron.2 * (V (R.nodeBelow hκ n))⁻¹ := fun n => by
    rw [← hnode (R.nodeBelow hκ n)]
    exact congrArg (fun h => n.1.2.tetrahedron.2 * (W (n.1.1, flagBelow n.1.2, h))⁻¹)
      (flagHeight_comp_flagBelow N.point n.1.2)
  refine ⟨c, ⟨fun a b h => ?_, fun n => ?_, fun ℓ ψ h _ _ => ?_⟩, fun k ℓ p => mul_assoc ..⟩
  · show a.2.1.tetrahedron.2 * _ = b.2.1.tetrahedron.2 * _
    rw [(h.face_eq (R.lift hκ)).1, hlink _ _ (h.below hκ)]
  · rw [hseg, hseg]
    have e₁ : ((R.lift hκ).sidePerm n).1.2.tetrahedron = n.1.2.tetrahedron :=
      tetrahedron_flagAt n.1.2.edge _ _ _ n.1.2.index n.1.2.index_lt_edgeCount
    have e₂ : R.nodeBelow hκ ((R.lift hκ).sidePerm n) = R.sidePerm (R.nodeBelow hκ n) :=
      Subtype.ext (Prod.ext rfl (flagBelow_sideFlip n.1.2))
    rw [e₁, e₂, hside]
  · show ψ.tetrahedron.2 * κ (ψ.tetrahedron.1, ψ.face) *
      (W (sheetSeg (g := g) (hx := hx) (ℓ, flagBelow ψ, h)))⁻¹ = _
    rw [hflip, mul_inv_rev, ← mul_assoc]
    exact congrArg (· * _) (mul_inv_cancel_right _ _)

end NormalSurfaces.Haken.Naming.Regluing
