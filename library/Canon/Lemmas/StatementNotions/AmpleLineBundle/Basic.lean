import Canon.Lemmas.AlgebraicGeometry.PuncturedPlane
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Twist
import Canon.StatementNotions.AmpleLineBundle

/-!
# Properties of ample line bundles

Ampleness passes to isomorphic sheaves, and between a line bundle and its positive powers. On a
projective scheme the sheaves `𝒪(m)` with `m > 0` are ample; on the projective line `𝒪` and the
duals of the `𝒪(m)` are not.

## Main results

* `StatementNotions.isAmple_of_iso`, `StatementNotions.isAmple_tensorPower_iff`.
* `StatementNotions.isAmple_of_isAffine`, `StatementNotions.isAmple_twist`: examples.
* `StatementNotions.not_isAmple_structureModule`, `StatementNotions.not_isAmple_dual_twist`.
-/

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules

namespace StatementNotions

variable {X : Scheme.{u}} {L M : X.Modules}

/-- A line bundle on a quasi-compact scheme is ample if it has itself enough sections with affine
non-vanishing sets. -/
theorem isAmple_of_sections [CompactSpace X] (hL : L.IsInvertible)
    (h : ∀ x : X, ∃ s : Γ(L, ⊤), x ∈ nonvanishingLocus L s ∧ IsAffineOpen (nonvanishingLocus L s)) :
    IsAmple L :=
  ⟨hL, ‹_›, fun x => by
    obtain ⟨s, hs⟩ := h x
    exact ⟨1, powSection s 1, one_pos, by rwa [nonvanishingLocus_powSection hL s 0]⟩⟩

/-- A sheaf isomorphic to an ample one is ample. -/
theorem isAmple_of_iso (hL : IsAmple L) (e : L ≅ M) : IsAmple M := by
  obtain ⟨hinv, hX, h⟩ := hL
  refine ⟨hinv.of_iso e, hX, fun x => ?_⟩
  obtain ⟨n, s, hn, hs⟩ := h x
  obtain ⟨φ⟩ := nonempty_tensorPower_iso hinv e n
  exact ⟨n, φ.hom.app ⊤ s, hn, by rwa [nonvanishingLocus_map_iso]⟩

/-- On an affine scheme every line bundle is ample. -/
theorem isAmple_of_isAffine [IsAffine X] (hL : L.IsInvertible) : IsAmple L :=
  isAmple_of_sections hL fun x => by
    obtain ⟨s, f, hx, hs⟩ := exists_nonvanishingLocus_eq_basicOpen hL x
    exact ⟨s, hs ▸ hx, hs ▸ (isAffineOpen_top X).basicOpen f⟩

/-- A line bundle is ample exactly when one of its positive powers is. -/
theorem isAmple_tensorPower_iff (hL : L.IsInvertible) {k : ℕ} (hk : 0 < k) :
    IsAmple (tensorPower L k) ↔ IsAmple L := by
  refine ⟨fun ⟨_, hX, h⟩ => ⟨hL, hX, fun x => ?_⟩,
    fun ⟨_, hX, h⟩ => ⟨isInvertible_tensorPower hL k, hX, fun x => ?_⟩⟩
  · obtain ⟨n, s, hn, hs⟩ := h x
    obtain ⟨φ⟩ := nonempty_tensorPower_tensorPower hL k n
    exact ⟨k * n, φ.hom.app ⊤ s, Nat.mul_pos hk hn, by rwa [nonvanishingLocus_map_iso]⟩
  · obtain ⟨n, s, hn, hs⟩ := h x
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
    obtain ⟨φ⟩ := nonempty_tensorPower_tensorPower hL n (0 + k + 1)
    obtain ⟨ψ⟩ := nonempty_tensorPower_tensorPower hL (0 + k + 1) n
    rw [mul_comm] at φ
    refine ⟨n, ψ.inv.app ⊤ (φ.hom.app ⊤ (powSection s (0 + k + 1))), hn, ?_⟩
    rwa [show ψ.inv = ψ.symm.hom from rfl, nonvanishingLocus_map_iso, nonvanishingLocus_map_iso,
      nonvanishingLocus_powSection (isInvertible_tensorPower hL n)]

/-- **On a projective scheme the sheaf `𝒪(m)` is ample for `m > 0`.** -/
theorem isAmple_twist {A : Type u} [CommRing A] {t : X ⟶ Spec (.of A)}
    (D : ProjectiveChartData t) {m : ℕ} (hm : 0 < m) : IsAmple (D.twist m) := by
  have : CompactSpace X := ⟨by
    rw [← Opens.coe_top, ← D.iSup_chart, Opens.coe_iSup]
    exact isCompact_iUnion fun j => (D.isAffineOpen_chart j).isCompact⟩
  refine isAmple_of_sections (isInvertible_twist D m) fun x => ?_
  obtain ⟨j, hj⟩ := exists_mem_chart D x
  obtain ⟨s, hs⟩ := exists_nonvanishingLocus_eq_chart D m hm j
  exact ⟨s, hs ▸ hj, hs ▸ D.isAffineOpen_chart j⟩

/-- A positive power of an ample line bundle has a non-zero section. -/
theorem IsAmple.exists_ne_zero [Nonempty X] (hL : IsAmple L) :
    ∃ n > 0, ∃ s : Γ(tensorPower L n, ⊤), s ≠ 0 := by
  obtain ⟨n, s, hn, hx, -⟩ := hL.2.2 (Classical.arbitrary X)
  refine ⟨n, hn, s, ?_⟩
  rintro rfl
  obtain ⟨U, hxU, e, he⟩ := (isInvertible_tensorPower hL.1 n).exists_isGenerator
    (Classical.arbitrary X)
  have h := (mem_nonvanishingLocus_iff he (f := 0) ((map_zero _).trans (zero_smul _ e).symm)
    hxU).1 hx
  rwa [Scheme.basicOpen_zero] at h

/-- On a reduced scheme a non-zero section of a line bundle has a non-zero value. -/
theorem exists_mem_nonvanishingLocus [IsReduced X] (hL : L.IsInvertible) {s : Γ(L, ⊤)}
    (hs : s ≠ 0) : ∃ x, x ∈ nonvanishingLocus L s := by
  by_contra! h
  refine hs (TopCat.Presheaf.IsSheaf.section_ext L.isSheaf fun x hx => ?_)
  obtain ⟨U, hxU, e, he⟩ := hL.exists_isGenerator x
  obtain ⟨f, hf⟩ := (he U le_rfl).2 (L.res le_top s)
  rw [res_self] at hf
  have hf0 : f = 0 := (basicOpen_eq_bot_iff f).1 <| eq_bot_iff.2 fun y hy =>
    (h y ((mem_nonvanishingLocus_iff he hf.symm (X.basicOpen_le f hy)).2 hy)).elim
  exact ⟨U, le_top, hxU, (hf.symm.trans (hf0 ▸ zero_smul _ e)).trans (map_zero _).symm⟩

/-- If the functions of `X` form a field, `L` is ample and a section of a positive power of its dual
has a non-zero value, then `X` is affine. -/
theorem isAffine_of_mem_nonvanishingLocus (hX : IsField Γ(X, ⊤)) (hL : IsAmple L) {b : ℕ}
    (hb : 0 < b) {t : Γ(tensorPower (dual L) b, ⊤)} {x : X} (hxt : x ∈ nonvanishingLocus _ t) :
    IsAffine X := by
  obtain ⟨a, s, ha, hxs, hs⟩ := hL.2.2 x
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hb
  obtain ⟨φ⟩ := nonempty_tensorPower_tensorPower hL.1 (0 + a + 1) (0 + b + 1)
  obtain ⟨ψ⟩ := nonempty_tensorPower_tensorPower hL.1.dual (0 + b + 1) (0 + a + 1)
  rw [mul_comm] at ψ
  obtain ⟨f, hf⟩ := exists_basicOpen_eq_inf hL.1 (φ.hom.app ⊤ (powSection s (0 + b + 1)))
    (ψ.hom.app ⊤ (powSection t (0 + a + 1)))
  rw [nonvanishingLocus_map_iso, nonvanishingLocus_map_iso,
    nonvanishingLocus_powSection (isInvertible_tensorPower hL.1 _),
    nonvanishingLocus_powSection (isInvertible_tensorPower hL.1.dual _)] at hf
  have hxf : x ∈ X.basicOpen f := hf ▸ ⟨hxs, hxt⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    rwa [Scheme.basicOpen_zero] at hxf
  obtain ⟨g, hg⟩ := hX.mul_inv_cancel hf0
  have htop : nonvanishingLocus _ s = ⊤ :=
    top_le_iff.1 ((X.basicOpen_of_isUnit (IsUnit.of_mul_eq_one g hg)).ge.trans
      (hf.le.trans inf_le_left))
  have : IsAffine (⊤ : X.Opens).toScheme := htop ▸ hs
  exact IsAffine.of_isIso X.topIso.inv

/-- If the functions of `X` form a field and both `L` and its dual are ample, then `X` is
affine. -/
theorem isAffine_of_isAmple_dual [Nonempty X] (hX : IsField Γ(X, ⊤)) (hL : IsAmple L)
    (hL' : IsAmple (dual L)) : IsAffine X := by
  obtain ⟨b, t, hb, hxt, -⟩ := hL'.2.2 (Classical.arbitrary X)
  exact isAffine_of_mem_nonvanishingLocus hX hL hb hxt

section ProjectiveLine

variable (k : Type) [Field k]

/-- The functions of the projective line form a field. -/
theorem isField_projectiveLine : IsField Γ((projectiveLine k).left, ⊤) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  exact isField_of_universallyClosed k (projectiveLine k).hom

/-- **The structure sheaf of the projective line is not ample.** -/
theorem not_isAmple_structureModule : ¬ IsAmple (structureModule (projectiveLine k).left) :=
  fun h => by
    have := projectiveLine.isSmoothProjectiveCurve_hom k
    have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
    have hd : Scheme.LineClass.mk _ h.1 = Scheme.LineClass.mk _ h.1.dual := by
      rw [← Scheme.LineClass.inv_mk h.1]
      exact inv_one.symm
    obtain ⟨e⟩ := Scheme.LineClass.mk_eq_mk_iff.1 hd
    exact projectiveLine.not_isAffine k
      (isAffine_of_isAmple_dual (isField_projectiveLine k) h (isAmple_of_iso h e))

/-- **On the projective line the dual of `𝒪(m)` is not ample for `m > 0`.** -/
theorem not_isAmple_dual_twist {m : ℕ} (hm : 0 < m) :
    ¬ IsAmple (dual ((projectiveSpaceChartData 1 k).twist m)) := fun h => by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  exact projectiveLine.not_isAffine k
    (isAffine_of_isAmple_dual (isField_projectiveLine k) (isAmple_twist _ hm) h)

end ProjectiveLine

end StatementNotions
