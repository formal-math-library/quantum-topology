/-
Links with arcs in the proofs agree with links of a pattern.
-/
import Canon.Lemmas.Links3.Proofs.ProperLink.Immersion

/-!
# Embedded circles and arcs, and links of a pattern

`Canon.ProperLink` is a link that may have arcs: numbered circles of period one and numbered arcs on
`[0, 1]`, properly embedded in a manifold with boundary.  The official `Clasper.Link` has circles of
period `2π` and records where the arcs end, its pattern.  The two are the same objects: a link of
the proofs is the official link with the same arcs and circles, of the pattern formed by its end
points.  The boundary has to be smooth at these points; in a manifold with boundary it is, by
`Published3.Links.isSmoothBoundaryAt_of_halfSpace`.

## Main definitions and results

* `Published3.Links.exists_link_iff`: circles and arcs form a family in the sense of
  `Canon.IsProperLinkFamily` exactly when they are the curves of an official link.
* `Published3.Links.officialLink`: a link of the proofs as an official link.
* `Published3.Links.properLinkEquiv`: official links of a pattern are the links of the proofs whose
  arcs have the ends of the pattern, up to the values of the arcs outside `[0, 1]`.
* `Published3.Links.carrier_officialLink`: the two cover the same points.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-- Circles and arcs are embedded exactly when their curve system takes the same value only on
parameters that stand for the same point. -/
theorem isProperLinkFamily_iff {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M} :
    Canon.IsProperLinkFamily J circle arc ↔ Canon.IsProperImmersionFamily J circle arc ∧
      ∀ x y, curveSystem circle arc x = curveSystem circle arc y → SameParam x y := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rintro (⟨i, t⟩ | ⟨j, s⟩) (⟨i', t'⟩ | ⟨j', s'⟩) hxy
    · obtain ⟨h1, h2⟩ := h.arc_injective i i' t t.2 t' t'.2 hxy
      exact sameParam_inl_inl.2 (Prod.ext h1 (Subtype.ext h2))
    · exact (h.disjoint j' i _ t t.2 hxy.symm).elim
    · exact (h.disjoint j i' _ t' t'.2 hxy).elim
    · obtain ⟨h1, k, hk⟩ := h.circle_injective j j' _ _ hxy
      refine sameParam_inr_inr.2 ⟨h1, -k, ?_⟩
      field_simp at hk
      push_cast
      linarith
  · rintro ⟨h, hinj⟩
    refine ⟨h, fun i j s t hst => ?_, fun i j s hs t ht hst => ?_, fun i j s t ht hst => ?_⟩
    · have h1 := hinj (Sum.inr (i, 2 * Real.pi * s)) (Sum.inr (j, 2 * Real.pi * t))
        (by simpa only [curveSystem, Sum.elim_inr, inv_mul_cancel_left₀ hπ] using hst)
      obtain ⟨h2, k, hk⟩ := sameParam_inr_inr.1 h1
      refine ⟨h2, -k, mul_left_cancel₀ hπ ?_⟩
      simp only at hk
      push_cast
      linarith
    · have h1 := sameParam_inl_inl.1 (hinj (Sum.inl (i, ⟨s, hs⟩)) (Sum.inl (j, ⟨t, ht⟩)) hst)
      exact ⟨congrArg Prod.fst h1, congrArg (fun p => (p.2 : ℝ)) h1⟩
    · refine not_sameParam_inr_inl (hinj (Sum.inr (i, 2 * Real.pi * s)) (Sum.inl (j, ⟨t, ht⟩)) ?_)
      simpa only [curveSystem, Sum.elim_inr, Sum.elim_inl, inv_mul_cancel_left₀ hπ] using hst

/-- Circles and arcs that are properly embedded, and whose arcs end at smooth boundary points, are
the curves of an official link. -/
theorem exists_link_of_isProperLinkFamily {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (h : Canon.IsProperLinkFamily J circle arc) (hP : ∀ i b, arc i (fromEnd b 0) = P (i, b))
    (hS : ∀ e, IsSmoothBoundaryAt J (P e)) :
    ∃ γ : Link J M P c, γ.curves = curveSystem circle arc := by
  obtain ⟨h1, h2⟩ := isProperLinkFamily_iff.1 h
  have h3 := isProperImmersion_curveSystem_iff.2 ⟨h1, fun i b => by rw [hP]; exact hS (i, b)⟩
  exact Link.exists_curves_eq h3.contMDiff_arc h3.contMDiff_circle h3.velocity_ne_zero h3.isProper
    (fun x y => ⟨h2 x y, h3.eq_of_sameParam x y⟩) fun i =>
      ⟨by simpa [fromEnd, curveSystem] using hP i false,
        by simpa [fromEnd, curveSystem] using hP i true⟩

/-- **Properly embedded circles and arcs are the curves of an official link**, provided that the
boundary is smooth at the end points of the arcs, and only then. -/
theorem exists_link_iff {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M} :
    (∃ (P : Fin a × Bool → M) (γ : Link J M P c), γ.curves = curveSystem circle arc) ↔
      Canon.IsProperLinkFamily J circle arc ∧
        ∀ i b, IsSmoothBoundaryAt J (arc i (fromEnd b 0)) := by
  constructor
  · rintro ⟨P, γ, hγ⟩
    have h1 : ProperLink.IsProperImmersion J (curveSystem circle arc) := hγ ▸
      { isManifold := γ.isManifold
        t2Space := γ.t2Space
        eq_of_sameParam := fun _ _ => γ.curves_eq_of_sameParam
        contMDiff_arc := γ.arc_contMDiff
        contMDiff_circle := γ.toLink.contMDiff
        velocity_ne_zero := γ.velocity_curves_ne_zero
        isProper := γ.isProper_curves }
    obtain ⟨h2, h3⟩ := isProperImmersion_curveSystem_iff.1 h1
    exact ⟨isProperLinkFamily_iff.2 ⟨h2, fun x y hxy => γ.curves_eq_iff.1 (by rwa [hγ])⟩, h3⟩
  · rintro ⟨h, hS⟩
    exact ⟨_, exists_link_of_isProperLinkFamily h (fun _ _ => rfl) fun e => hS e.1 e.2⟩

/-- A link of the proofs, as the official link of the pattern formed by the ends of its arcs. -/
def officialLink (L : Canon.ProperLink J M c a) (hP : ∀ i b, L.arc i (fromEnd b 0) = P (i, b))
    (hS : ∀ e, IsSmoothBoundaryAt J (P e)) : Link J M P c :=
  (exists_link_of_isProperLinkFamily L.isProperLinkFamily hP hS).choose

/-- The curves of the official link are those of the link of the proofs. -/
theorem curves_officialLink (L : Canon.ProperLink J M c a)
    (hP : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) (hS : ∀ e, IsSmoothBoundaryAt J (P e)) :
    (officialLink L hP hS).curves = curveSystem L.circle L.arc :=
  (exists_link_of_isProperLinkFamily L.isProperLinkFamily hP hS).choose_spec

/-- The arcs of the official link are those of the link of the proofs. -/
@[simp] theorem officialLink_arc (L : Canon.ProperLink J M c a)
    (hP : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) (hS : ∀ e, IsSmoothBoundaryAt J (P e))
    (i : Fin a) (t : Icc (0 : ℝ) 1) : (officialLink L hP hS).arc i t = L.arc i t :=
  congrFun (curves_officialLink L hP hS) (Sum.inl (i, t))

/-- The circles of the official link are those of the link of the proofs, run through in the time
`2π`. -/
@[simp] theorem officialLink_toFun (L : Canon.ProperLink J M c a)
    (hP : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) (hS : ∀ e, IsSmoothBoundaryAt J (P e))
    (j : Fin c) (s : ℝ) :
    (officialLink L hP hS).toFun j s = L.circle j ((2 * Real.pi)⁻¹ * s) :=
  congrFun (curves_officialLink L hP hS) (Sum.inr (j, s))

/-- **Official links of a pattern are the links of the proofs whose arcs have the ends of the
pattern.**  Arcs of the proofs are functions of a real number that matter on `[0, 1]` only; they are
normalised to be constant before `0` and after `1`. -/
def properLinkEquiv (hS : ∀ e, IsSmoothBoundaryAt J (P e)) :
    {L : Canon.ProperLink J M c a // (∀ i b, L.arc i (fromEnd b 0) = P (i, b)) ∧
      ∀ i t, L.arc i t = L.arc i (projIcc (0 : ℝ) 1 zero_le_one t)} ≃ Link J M P c where
  toFun L := officialLink L.1 L.2.1 hS
  invFun γ := ⟨γ.toProperLink, fun i b => by
    cases b
    · simp [fromEnd, γ.arc_zero]
    · simp [fromEnd, γ.arc_one], fun i t => by simp⟩
  left_inv := by
    rintro ⟨⟨circle, arc, h⟩, hP, hn⟩
    refine Subtype.ext ?_
    have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [Link.toProperLink, Canon.ProperLink.mk.injEq]
    refine ⟨funext fun j => funext fun t => ?_, funext fun i => funext fun t => ?_⟩
    · rw [officialLink_toFun, inv_mul_cancel_left₀ hπ]
    · rw [officialLink_arc]
      exact (hn i t).symm
  right_inv γ := by
    have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine Link.ext (fun i t => ?_) fun j s => ?_
    · rw [officialLink_arc, Link.toProperLink_arc, projIcc_val]
    · rw [officialLink_toFun, Link.toProperLink_circle, mul_inv_cancel_left₀ hπ]

/-- **The two links cover the same points.** -/
theorem carrier_officialLink (L : Canon.ProperLink J M c a)
    (hP : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) (hS : ∀ e, IsSmoothBoundaryAt J (P e)) :
    (officialLink L hP hS).carrier = L.image := by
  have h1 : ∀ i, range ((officialLink L hP hS).arc i) = L.arc i '' Icc 0 1 := fun i => by
    rw [image_eq_range]
    exact congrArg range (funext fun t => officialLink_arc L hP hS i t)
  have h2 : ∀ j, range ((officialLink L hP hS).toFun j) = range (L.circle j) := fun j => by
    rw [← (mul_left_surjective₀ (a := (2 * Real.pi)⁻¹) (by positivity)).range_comp (L.circle j)]
    exact congrArg range (funext fun s => officialLink_toFun L hP hS j s)
  simp only [Link.carrier, Knot.Link.carrier, Canon.ProperLink.image, h1, h2]
  exact union_comm _ _

end Published3.Links

end
