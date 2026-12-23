/-
Chains of discs on the moduli spaces of open surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Invariants
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Sections

/-!
# Chains of discs

The determinant line of a disc with at most one outgoing boundary has a standard generator, so the
disc is a chain on the moduli space.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceChains.disc`: the chain of a disc.

## Main results

* `StatementNotions.OpenModuli.SurfaceChains.comp_disc`: gluing of discs.
* `StatementNotions.OpenModuli.SurfaceChains.disc_eq_disc_iff`: discs with the same chain are
  isomorphic.
* `StatementNotions.OpenModuli.SurfaceChains.comp_surfaceChain_self_eq_zero_iff`: the square of a
  disc without open boundaries is zero if and only if the power of the determinant lines is odd.
-/

open ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L K : Type u} [CommRing K] {d e e' e'' : ℤ} {α β γ : OpenBoundary L} {n : ℕ}

/-- The order in which surfaces without open boundaries are composed does not matter. -/
theorem OpenClosedFamily.IsComposite.symm_of_empty
    {X Y Z : OpenClosedFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n} {i j}
    (h : IsComposite X Y Z i j) : IsComposite Y X Z j i where
  left := h.right
  right := h.left
  mem_range b z := (h.mem_range b z).symm
  eq_iff b y x := by
    have h0 : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
    refine ⟨fun e => ?_, fun ⟨k, _⟩ => h0.elim k⟩
    obtain ⟨k, -⟩ := (h.eq_iff b x y).1 e.symm
    exact h0.elim k
  incoming k := (inferInstance : IsEmpty (Fin 0 ⊕ Fin 0)).elim k
  outgoing k := (inferInstance : IsEmpty (Fin 0 ⊕ Fin 0)).elim k

namespace SurfaceChains

open TwistedSimplex SurfaceFamily

theorem comp_surfaceChain_of_glues (he : e'' = e' + e) {x : TwistedSimplex (det K d α β) 0 e}
    {y : TwistedSimplex (det K d β γ) 0 e'} {z : TwistedSimplex (det K d α γ) 0 e''} {i j}
    (h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j) (H : Glues x y z i j) :
    comp K d α β γ (surfaceChain y) (surfaceChain x) = surfaceChain z := by
  subst he
  exact comp_surfaceChain ⟨i, j, h, (isGlued_composite_iff h).2 H⟩

section Discs

/-- The standard orientation of a disc with at most one outgoing boundary. -/
theorem exists_isStandard_detEquiv (X : OpenClosedFamily α.1 β.1 n) [SimplyConnectedSpace X.carrier]
    (h : β.1.numOpen ≤ 1) : ∃ o : X.toOpen.DetOrientation, IsStandard (X.toOpen.detEquiv o) :=
  (exists_isStandard (X := X.toOpen) h).imp' Orientation.toPair fun o ho => by rwa [detEquiv_toPair]

variable (K d) in
/-- The chain of a family of discs with at most one outgoing boundary. -/
def disc (X : OpenClosedFamily α.1 β.1 n) [SimplyConnectedSpace X.carrier] (h : β.1.numOpen ≤ 1) :
    SurfaceChains (det K d α β) :=
  surfaceChain (ofOriented ⟨X, (exists_isStandard_detEquiv X h).choose⟩)

theorem disc_eq {X : OpenClosedFamily α.1 β.1 n} [SimplyConnectedSpace X.carrier]
    (h : β.1.numOpen ≤ 1) {o : X.toOpen.DetOrientation} (ho : IsStandard (X.toOpen.detEquiv o)) :
    disc K d X h = surfaceChain (ofOriented ⟨X, o⟩) := by
  rw [disc, X.toOpen.detEquiv.injective ((exists_isStandard_detEquiv X h).choose_spec.unique ho)]

/-- Gluing discs. -/
theorem comp_disc {X : OpenClosedFamily α.1 β.1 0} {Y : OpenClosedFamily β.1 γ.1 0}
    {Z : OpenClosedFamily α.1 γ.1 0} [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier] [SimplyConnectedSpace Z.carrier] (hβ : β.1.numOpen = 1)
    (hγ : γ.1.numOpen ≤ 1) {i j} (h : X.IsComposite Y Z i j) :
    comp K d α β γ (disc K d Y hγ) (disc K d X hβ.le) = disc K d Z hγ := by
  obtain ⟨o, ho⟩ := exists_isStandard_detEquiv X hβ.le
  obtain ⟨o', ho'⟩ := exists_isStandard_detEquiv Y hγ
  have hp := (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPieces
  obtain ⟨o'', H⟩ := hp.exists_isGlued o o'
  have ho'' := ho'.of_glues_left (hp.isGlued_iff.1 H) (ho.isOne ⟨0, hβ ▸ one_pos⟩) rfl
  have hd : d * Z.degree = d * Y.degree + d * X.degree := by
    rw [X.degree_of_simplyConnected, Y.degree_of_simplyConnected, Z.degree_of_simplyConnected, hβ,
      Nat.cast_one, sub_self, mul_zero, add_zero]
  have hl := line_ofOriented (K := K) (d := d) (⟨Z, o''⟩ : OrientedFamily α γ 0)
  rw [disc_eq hβ.le ho, disc_eq hγ ho', disc_eq hγ ho'']
  exact comp_surfaceChain_of_glues hd h
    (glues_of_line_eq H (line_ofOriented _) (line_ofOriented _) (by rw [hl, one_mul]))

/-- The thinnest strip is a disc. -/
theorem disc_eq_strips {f : BoundaryIso α.1 β.1} {x : TwistedSimplex (det K d α β) 0 0}
    [SimplyConnectedSpace x.1.carrier] (hβ : β.1.numOpen = 1) (h : x.IsStrip f) :
    disc K d x.1 hβ.le = strips K d f := by
  obtain ⟨h', hl⟩ := h.line_eq
  have ho : IsStandard (x.1.toOpen.detEquiv h'.one.toPair) := .inr ⟨hβ, by
    rw [detEquiv_toPair]
    exact h'.isOne_one⟩
  rw [disc_eq hβ.le ho, ← surfaceChain_eq_strips h, surfaceChain_eq_smul x hl, one_smul]

/-- An invariant of surfaces as a linear map on chains with given values on discs. -/
theorem exists_invariant_disc (hβ : β.1.numOpen ≤ 1) (w : SurfaceFamily α.1 β.1 0 → K)
    (hw : ∀ {X Y φ}, SurfaceFamily.IsIso X Y φ → w X = w Y) :
    ∃ φ : SurfaceChains (det K d α β) →ₗ[K] K,
      ∀ (X : OpenClosedFamily α.1 β.1 0) [SimplyConnectedSpace X.carrier],
        φ (disc K d X hβ) = w X.toOpen := by
  let P : OrientedFamily α β 0 → Prop := fun x =>
    SimplyConnectedSpace x.1.carrier ∧ SurfaceFamily.IsStandard (x.1.toOpen.detEquiv x.2)
  have hP : ∀ x y, x.cls = y.cls → P y → P x := by
    rintro x y h ⟨_, hy⟩
    obtain ⟨φ, hφ, hc⟩ := OrientedFamily.cls_eq_cls.1 h
    let b : ExtendedSimplex 0 := (ExtendedSimplex.chart 0).symm 0
    exact ⟨((hφ.isSmoothEmbedding.isEmbeddingFamily.isOpenEmbedding b).toHomeomorphOfSurjective
      (hφ.surjective b)).toHomotopyEquiv.simplyConnectedSpace,
        hy.of_carries hφ.isPairIso (SurfaceFamily.isCarried_iff.1 hc)⟩
  have hneg : ∀ X o, P ⟨X, o⟩ → ¬ P ⟨X, -o⟩ := fun X o ⟨_, h⟩ ⟨_, h'⟩ =>
    Orientation.neg_ne (X.toOpen.detEquiv o)
      ((SurfaceFamily.detEquiv_neg o).symm.trans (h'.unique h))
  have H := exists_invariant (K := K) (d := d) (P := P) (fun x y h => ⟨hP y x h.symm, hP x y h⟩)
    hneg w hw
  obtain ⟨φ, hφ, -⟩ := H
  refine ⟨φ, fun X hX => ?_⟩
  obtain ⟨o, ho⟩ := exists_isStandard_detEquiv X hβ
  rw [disc_eq hβ ho]
  exact (hφ (ofOriented ⟨X, o⟩) o 1 (line_ofOriented _) ⟨hX, ho⟩).trans (one_mul _)

/-- Discs with the same chain are isomorphic. -/
theorem disc_eq_disc_iff [Nontrivial K] {X Y : OpenClosedFamily α.1 β.1 0}
    [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier] (hβ : β.1.numOpen ≤ 1) :
    disc K d X hβ = disc K d Y hβ ↔ ∃ φ, X.IsIso Y φ := by
  classical
  refine ⟨fun h => ?_, fun ⟨φ, h⟩ => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_invariant_disc (K := K) (d := d) hβ
      (fun Z => if ∃ φ, SurfaceFamily.IsIso X.toOpen Z φ then 1 else 0) fun {Z Z' ψ} h => by
        obtain ⟨ψ', h', -⟩ := h.exists_symm
        exact if_congr ⟨fun ⟨_, k⟩ => ⟨_, k.trans h⟩, fun ⟨_, k⟩ => ⟨_, k.trans h'⟩⟩ rfl rfl
    by_contra h2
    have h1 := hφ X
    rw [h, hφ Y, if_neg, if_pos ⟨_, .refl _⟩] at h1
    · exact zero_ne_one h1
    · exact fun ⟨φ, h⟩ => h2 ⟨φ, OpenClosedFamily.isIso_toOpen_iff.1 h⟩
  · obtain ⟨o, ho⟩ := exists_isStandard_detEquiv X hβ
    obtain ⟨o', ho'⟩ := exists_isStandard_detEquiv Y hβ
    have h := OpenClosedFamily.isIso_toOpen_iff.2 h
    rw [disc_eq hβ ho, disc_eq hβ ho']
    exact surfaceChain_ofOriented_eq (OrientedFamily.cls_eq_cls.2
      ⟨φ, h, isCarried_iff.2 (ho.carries ho' h.isPairIso)⟩)

end Discs

/-- Surfaces without open boundaries commute up to a sign. -/
theorem comp_surfaceChain_comm (hα : α = .empty L) (x : TwistedSimplex (det K d α α) 0 e)
    (y : TwistedSimplex (det K d α α) 0 e') :
    comp K d α α α (surfaceChain x) (surfaceChain y) =
      (((e * e').negOnePow : ℤ) : K) • comp K d α α α (surfaceChain y) (surfaceChain x) := by
  obtain ⟨⟨Z, u⟩, i, j, h, hz⟩ := (isCompatible_isComposite (K := K) (d := d) α α α).1 y x
  have h' : OpenClosedFamily.IsComposite y.1 x.1 Z j i := by
    subst hα
    exact h.symm_of_empty
  have hp := (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPieces
  have hp' := (OpenClosedFamily.isComposite_toOpen_iff.2 h').isPieces
  refine (comp_surfaceChain_of_glues (add_comm _ _) h' (glues_swap hp hp' hz.glues)).trans ?_
  rw [comp_surfaceChain_of_glues rfl h hz.glues, ← surfaceChain_smul, Int.cast_smul_eq_zsmul]
  rfl

/-- The square of a disc without open boundaries is zero if and only if the power of the determinant
lines is odd. -/
theorem comp_surfaceChain_self_eq_zero_iff {K : Type u} [Field K] [CharZero K]
    (hα : α = .empty L) {x : TwistedSimplex (det K d α α) 0 e} [SimplyConnectedSpace x.1.carrier]
    (hx : x.2 ≠ 0) : comp K d α α α (surfaceChain x) (surfaceChain x) = 0 ↔ Odd d := by
  have he : e = d := by
    by_contra he
    refine hx (Subtype.ext ((x.2 : x.1.detSections K d e).2 ?_))
    rwa [x.1.degree_of_simplyConnected, hα, Nat.cast_zero, sub_zero, mul_one]
  refine ⟨fun h => ?_, fun hd => ?_⟩
  · by_contra hd
    have hc := isCompatible_isComposite (K := K) (d := d) α α α
    obtain ⟨z, hz⟩ := hc.1 x x
    refine boundary_ne_surfaceChain_of_even (Int.not_odd_iff_even.1 hd) (hc.ne_zero hz hx hx) 0 ?_
    rw [map_zero, ← comp_surfaceChain hz, h]
  · have h := comp_surfaceChain_comm hα x x
    subst he
    rw [Int.negOnePow_odd _ (hd.mul hd), Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul] at h
    exact (smul_eq_zero.1 ((two_smul K _).trans (eq_neg_iff_add_eq_zero.1 h))).resolve_left
      two_ne_zero

end SurfaceChains

end StatementNotions.OpenModuli

end
