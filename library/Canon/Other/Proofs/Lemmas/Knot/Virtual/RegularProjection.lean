import Canon.Other.Proofs.Knot.Virtual.SurfaceLink
import Canon.Other.Proofs.Lemmas.Knot.GaussTransport
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CircleGap
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.DoubleParameters

/-!
# The Gauss diagram of a regular projection

The projection of a link in a thickened surface that is in general position has finitely many
double points, at each of which the heights differ. They are the arrows of a Gauss diagram of the
link, the successor of an end being the first double point met forwards along its component.

## Main result

* `Canon.SurfaceLink.IsGeneric.exists_isGaussDiagramOf`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurfaceLink

variable {S : ClosedOrientedManifold 2} (L : SurfaceLink S)

lemma shadow_eq_of_sameParam {p q : Fin L.numComponents × ℝ} (h : SameParam p q) :
    L.shadow p.1 p.2 = L.shadow q.1 q.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, L.shadow_add_int]

lemma shadowVelocity_eq_of_sameParam {p q : Fin L.numComponents × ℝ} (h : SameParam p q) :
    L.shadowVelocity p.1 p.2 = L.shadowVelocity q.1 q.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, L.shadowVelocity_add_int]

lemma sameParam_fract (p : Fin L.numComponents × ℝ) : SameParam (p.1, Int.fract p.2) p :=
  ⟨rfl, ⌊p.2⌋, (Int.fract_add_floor p.2).symm⟩

lemma eq_of_sameParam_of_mem {p q : Fin L.numComponents × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (h : SameParam p q) : p = q := by
  obtain ⟨h₁, k, hk⟩ := h
  refine Prod.ext h₁ ?_
  rw [← Int.fract_eq_self.2 hp, ← Int.fract_eq_self.2 hq, hk, Int.fract_add_intCast]

/-- Being a double point depends on the parameter modulo the period alone. -/
lemma isDoublePoint_congr {p p' : Fin L.numComponents × ℝ} (h : SameParam p p')
    (hp : L.IsDoublePoint p) : L.IsDoublePoint p' := by
  obtain ⟨q, hq, hne, hs⟩ := hp
  exact ⟨q, hq, fun hqp => hne (SameParam.trans (p := q) hqp h.symm),
    hs.trans (L.shadow_eq_of_sameParam h)⟩

/-- Two parameters over one point of the surface have different heights. -/
lemma height_ne_of_shadow_eq {p q : Fin L.numComponents × ℝ}
    (h : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hne : ¬SameParam p q) :
    L.height p.1 p.2 ≠ L.height q.1 q.2 := fun hh =>
  hne (L.isFamily.eq_imp _ _ _ _ (Prod.ext h (Subtype.ext hh)))

variable {L}

/-- A regular projection has finitely many double points. -/
theorem IsGeneric.finite_doublePoints (hL : L.IsGeneric) :
    {p : Fin L.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p}.Finite := by
  have hmem : ∀ p : Fin L.numComponents × ℝ, Int.fract p.2 ∈ Ico (0 : ℝ) 1 := fun p =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hs : ∀ p q : Fin L.numComponents × ℝ, (p.1, Int.fract p.2) = (q.1, Int.fract q.2) →
      SameParam p q := fun p q e =>
    (L.sameParam_fract p).symm.trans (e ▸ L.sameParam_fract q)
  have hsh : ∀ {p q : Fin L.numComponents × ℝ}, L.shadow p.1 p.2 = L.shadow q.1 q.2 →
      L.shadow p.1 (Int.fract p.2) = L.shadow q.1 (Int.fract q.2) := fun {p q} h =>
    (L.shadow_eq_of_sameParam (L.sameParam_fract p)).trans
      (h.trans (L.shadow_eq_of_sameParam (L.sameParam_fract q)).symm)
  let D : MarkedDiagram (𝓡 2) S.carrier :=
    { numComponents := L.numComponents
      curve := L.shadow
      IsMarked := fun _ _ => False
      finrank_eq := finrank_euclideanSpace_fin
      smooth := fun i => contMDiff_fst.comp (L.isFamily.smooth i)
      periodic := fun i t => by simpa using L.shadow_add_int i t 1
      velocity_ne_zero := hL.immersed
      isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint
      no_triple := fun p q r hpq hpr => by
        rcases hL.double (p.1, Int.fract p.2) (q.1, Int.fract q.2) (r.1, Int.fract r.2) (hmem p)
          (hmem q) (hmem r) (hsh hpq) (hsh hpr) with e | e | e
        exacts [Or.inl (hs _ _ e), Or.inr (Or.inl (hs _ _ e)), Or.inr (Or.inr (hs _ _ e))]
      transverse := fun p q hpq hne => by
        have h := hL.transverse (p.1, Int.fract p.2) (q.1, Int.fract q.2) (hmem p) (hmem q)
          (fun e => hne (hs _ _ e)) (hsh hpq)
        rwa [L.shadowVelocity_eq_of_sameParam (L.sameParam_fract p),
          L.shadowVelocity_eq_of_sameParam (L.sameParam_fract q)] at h
      marked_symm := fun _ _ => False.elim
      marked_congr := fun _ _ _ _ _ _ => False.elim
      marked_double := fun _ _ => False.elim }
  refine ((finite_univ (α := Fin L.numComponents)).biUnion fun i _ =>
    (D.finite_doubleParams i).image (Prod.mk i)).subset ?_
  rintro ⟨i, t⟩ ⟨ht, q, -, hne, hq⟩
  exact mem_iUnion₂.2 ⟨i, trivial, t, ⟨ht, q, hq.symm, fun h => hne h.symm⟩, rfl⟩

/-- A regular projection has a Gauss diagram. -/
theorem IsGeneric.exists_isGaussDiagramOf (hL : L.IsGeneric) :
    ∃ G : GaussDiagram, G.IsGaussDiagramOf L := by
  classical
  let V := {p : Fin L.numComponents × ℝ // p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p}
  have : Finite V := hL.finite_doublePoints.to_subtype
  have hV : ∀ a b : V, SameParam a.1 b.1 → a = b := fun a b h =>
    Subtype.ext (L.eq_of_sameParam_of_mem a.2.1 b.2.1 h)
  have hpart : ∀ p : V, ∃ q : V, q ≠ p ∧ L.shadow q.1.1 q.1.2 = L.shadow p.1.1 p.1.2 := by
    rintro ⟨p, hp, q, hq, hne, hs⟩
    exact ⟨⟨q, hq, p, hp, fun h => hne (SameParam.symm (p := p) h), hs.symm⟩,
      fun e => hne (by obtain rfl : q = p := congrArg Subtype.val e; exact ⟨rfl, 0, by simp⟩), hs⟩
  choose π hπne hπ using hpart
  have hππ : ∀ p, π (π p) = p := fun p => by
    rcases hL.double p.1 (π p).1 (π (π p)).1 p.2.1 (π p).2.1 (π (π p)).2.1 (hπ p).symm
      ((hπ p).symm.trans (hπ (π p)).symm) with e | e | e
    exacts [absurd (Subtype.ext e).symm (hπne p), (Subtype.ext e).symm,
      absurd (Subtype.ext e).symm (hπne (π p))]
  let z : V → ℝ := fun p => L.height p.1.1 p.1.2
  have hz : ∀ p, z (π p) ≠ z p := fun p =>
    L.height_ne_of_shadow_eq (hπ p) fun h => hπne p (hV _ _ h)
  let U := {p : V // z (π p) < z p}
  have : Finite U := Subtype.finite
  let e : Fin (Nat.card U) ≃ U := (Finite.equivFin U).symm
  let w : Fin (Nat.card U) × Bool → V := fun x => if x.2 then (e x.1).1 else π (e x.1).1
  have hw : Bijective w := by
    have hcross : ∀ a b : U, a.1 ≠ π b.1 := fun a b h => by
      have ha := a.2
      rw [h, hππ] at ha
      exact lt_asymm ha b.2
    refine ⟨?_, fun p => ?_⟩
    · rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h <;>
        simp only [w, Bool.false_eq_true, if_false, if_true] at h
      · rw [e.injective (Subtype.ext (Involutive.injective hππ h))]
      · exact absurd h.symm (hcross _ _)
      · exact absurd h (hcross _ _)
      · rw [e.injective (Subtype.ext h)]
    · rcases lt_or_gt_of_ne (hz p) with h | h
      · exact ⟨(e.symm ⟨p, h⟩, true), by simp [w]⟩
      · exact ⟨(e.symm ⟨π p, by rw [hππ]; exact h⟩, false), by simp [w, hππ]⟩
  obtain ⟨s, hs⟩ := exists_equiv_next (fun x => (w x).1) fun x y h₁ hk =>
    hw.1 (hV _ _ (SameParam.symm ⟨h₁.symm, hk⟩))
  refine ⟨⟨Nat.card U, Nat.card {i : Fin L.numComponents // ∀ x, (w x).1.1 ≠ i}, s,
      fun a => decide (IsPositiveFrame
        (S.orientation.orient (L.shadow (w (a, true)).1.1 (w (a, true)).1.2))
        (planeFrame (L.shadowVelocity (w (a, true)).1.1 (w (a, true)).1.2)
          (L.shadowVelocity (w (a, false)).1.1 (w (a, false)).1.2)))⟩,
    hL, fun x => (w x).1, fun x y h => hw.1 (Subtype.ext h), fun p => ?_, fun a => ?_,
    fun x => ⟨(hs x).1, circleGap (w x).1.2 (w (s x)).1.2, circleGap_pos _ _, circleGap_le_one _ _,
      exists_add_circleGap _ _, fun u hu hd => ?_⟩, rfl⟩
  · exact ⟨by rintro ⟨x, rfl⟩; exact (w x).2,
      fun hp => (hw.2 ⟨p, hp⟩).imp fun x hx => congrArg Subtype.val hx⟩
  · refine ⟨?_, ?_, by simp⟩
    · simpa [w] using (hπ (e a).1).symm
    · simpa [w] using (e a).2
  · obtain ⟨y, hy⟩ := hw.2 ⟨((w x).1.1, Int.fract u),
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      L.isDoublePoint_congr (L.sameParam_fract ((w x).1.1, u)).symm hd⟩
    have hy₁ : (w y).1 = ((w x).1.1, Int.fract u) := congrArg Subtype.val hy
    have hgap : circleGap (w x).1.2 (w y).1.2 = u - (w x).1.2 := by
      refine circleGap_eq (by linarith [hu.1])
        (by linarith [hu.2, circleGap_le_one (w x).1.2 (w (s x)).1.2]) ⟨⌊u⌋, ?_⟩
      rw [hy₁]
      linarith [Int.fract_add_floor u]
    have := (hs x).2 y (congrArg Prod.fst hy₁ :)
    rw [hgap] at this
    linarith [hu.2]

end Canon.SurfaceLink
