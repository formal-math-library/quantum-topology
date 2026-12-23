/-
Sections over composite surfaces are glued by the Mayer–Vietoris sequence.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.AdaptedBases
import Canon.Lemmas.RefinedNotions.DetGluing.Composite
import Canon.Lemmas.RefinedNotions.DetGluing.Union
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Products

/-!
# Gluing of sections and the Mayer–Vietoris sequence

## Main statements

* `RefinedNotions.DetGluing.existsUnique_isMayerVietoris`: the isomorphism of determinant lines that
  the Mayer–Vietoris sequence of a composite surface gives.
* `RefinedNotions.DetGluing.isGlued_iff_of_isMayerVietoris`: it glues sections over composites, after a
  rescaling of lines.
* `RefinedNotions.DetGluing.isGlued_iff_of_isDirectSum`: the same for disjoint unions.
-/

open AlgebraicTopology ChainFactorization Function Module Set StatementNotions.OpenModuli
open scoped TensorProduct

universe u

namespace RefinedNotions.DetGluing

/-- Isomorphisms that agree up to signs agree after a rescaling of elements. -/
theorem apply_smul_tmul_smul_eq_iff {K M N P : Type*} [CommRing K] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module K M] [Module K N] [Module K P] {φ ψ : M ⊗[K] N ≃ₗ[K] P} {d a b c : ℤ}
    (h : ∀ t s, φ (t ⊗ₜ s) = (d * (c + a + b)).negOnePow • ψ (t ⊗ₜ s)) (t : M) (s : N) (z : P) :
    φ (((d * a).negOnePow • t) ⊗ₜ ((d * b).negOnePow • s)) = (d * c).negOnePow • z ↔
      ψ (t ⊗ₜ s) = z := by
  rw [h, mul_add, mul_add, Int.negOnePow_add, Int.negOnePow_add]
  rcases Int.units_eq_one_or (d * a).negOnePow with ha | ha <;>
    rcases Int.units_eq_one_or (d * b).negOnePow with hb | hb <;>
      rcases Int.units_eq_one_or (d * c).negOnePow with hc | hc <;>
        simp [ha, hb, hc, Units.smul_def, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

variable {L K : Type u} [CommRing K] {d e e' e'' : ℤ} {α β γ : OpenBoundary L} {n : ℕ}

/-- The element `s` of the determinant line of a surface with the outgoing boundaries `A`, times the
sign with the exponent `lineSign A`. -/
noncomputable abbrev rescale {S : Type*} [TopologicalSpace S] {A : Set S} (s : surfaceLine K d A) :
    surfaceLine K d A :=
  (d * lineSign A).negOnePow • s

section Lines

variable {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily β.1 γ.1 n}
  {Z : OpenClosedFamily α.1 γ.1 n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier}

/-- At most one isomorphism comes from the Mayer–Vietoris sequence of a composite surface. -/
theorem unique_isMayerVietoris (h : OpenClosedFamily.IsComposite X Y Z i j)
    {φ φ' : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hφ : IsMayerVietoris (totalMap h.left.1.1) (totalMap h.right.1.1) φ)
    (hφ' : IsMayerVietoris (totalMap h.left.1.1) (totalMap h.right.1.1) φ') : φ = φ' := by
  have hX₀ := finite_total X two_pos
  have hX₁ := finite_total X one_lt_two
  have hX := finite_outgoingPart X
  have hY₀ := finite_total Y two_pos
  have hY₁ := finite_total Y one_lt_two
  have hZ₀ := finite_total Z two_pos
  have hZ₁ := finite_total Z one_lt_two
  have hZ := finite_outgoingPart Z
  obtain ⟨k, hk⟩ := exists_common h
  have h' := (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing.mapsTo_right
  exact hφ.unique hφ' (isPairGluing_composite h) hk (subsingleton_outgoingPart X) h'
    (bijective_map_restrictPair h h')

/-- The isomorphism of determinant lines with a sign. -/
theorem exists_smul_lineEquiv (h : OpenClosedFamily.IsComposite X Y Z i j) (u : ℤˣ) :
    ∃ φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart, ∀ t s, φ (t ⊗ₜ s) = u • h.lineEquiv K d (t ⊗ₜ s) :=
  ⟨h.lineEquiv K d ≪≫ₗ DistribMulAction.toLinearEquiv K _ u, fun _ _ => rfl⟩

/-- The isomorphism that the Mayer–Vietoris sequence gives is the one by which sections are glued,
after a rescaling of lines. -/
theorem isMayerVietoris_iff (h : OpenClosedFamily.IsComposite X Y Z i j)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} :
    IsMayerVietoris (totalMap h.left.1.1) (totalMap h.right.1.1) φ ↔
      ∀ t s, φ (t ⊗ₜ s) = (d * (lineSign Z.outgoingPart + lineSign Y.outgoingPart +
        lineSign X.outgoingPart)).negOnePow • h.lineEquiv K d (t ⊗ₜ s) := by
  refine ⟨fun hφ => ?_, isMayerVietoris_of_lineEquiv h⟩
  obtain ⟨ψ, hψ⟩ := exists_smul_lineEquiv h (K := K) (d := d) (d * (lineSign Z.outgoingPart +
    lineSign Y.outgoingPart + lineSign X.outgoingPart)).negOnePow
  rwa [unique_isMayerVietoris h hφ (isMayerVietoris_of_lineEquiv h hψ)]

/-- The Mayer–Vietoris sequence of a composite surface gives one isomorphism of determinant
lines. -/
theorem existsUnique_isMayerVietoris (h : OpenClosedFamily.IsComposite X Y Z i j) :
    ∃! φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart,
        IsMayerVietoris (totalMap h.left.1.1) (totalMap h.right.1.1) φ :=
  (exists_smul_lineEquiv h _).elim fun φ hφ =>
    ⟨φ, isMayerVietoris_of_lineEquiv h hφ, fun _ hψ =>
      unique_isMayerVietoris h hψ (isMayerVietoris_of_lineEquiv h hφ)⟩

end Lines

section Sections

open TwistedSimplex

variable {X : OpenClosedFamily α.1 β.1 n}

/-- Sections over a composite are glued by the isomorphism of determinant lines. -/
theorem isGlued_composite_iff_lineEquiv {Y : OpenClosedFamily β.1 γ.1 n}
    {Z : OpenClosedFamily α.1 γ.1 n} {i j} (h : OpenClosedFamily.IsComposite X Y Z i j)
    {s : X.detSections K d e} {t : Y.detSections K d e'} {r : Z.detSections K d e''} :
    IsGlued (⟨X, s⟩ : TwistedSimplex (det K d α β) n e) (⟨Y, t⟩ : TwistedSimplex (det K d β γ) n e')
      (⟨Z, r⟩ : TwistedSimplex (det K d α γ) n e'') i j ↔ h.lineEquiv K d (t.1 ⊗ₜ s.1) = r.1 := by
  refine ⟨fun H => ?_, .composite (x := ⟨X, s⟩) (y := ⟨Y, t⟩) (z := ⟨Z, r⟩) h⟩
  have hs := (exists_line_eq (⟨X, s⟩ : TwistedSimplex (det K d α β) n e)).choose_spec.choose_spec
  have ht := (exists_line_eq (⟨Y, t⟩ : TwistedSimplex (det K d β γ) n e')).choose_spec.choose_spec
  have H := (exists_line_eq_of_glues H.glues hs ht).choose_spec
  exact Z.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H.1 hs ht).trans H.2.symm)

/-- After a rescaling of lines, sections over a composite are glued by the isomorphism that the
Mayer–Vietoris sequence gives. -/
theorem isGlued_iff_of_isMayerVietoris {Y : OpenClosedFamily β.1 γ.1 n}
    {Z : OpenClosedFamily α.1 γ.1 n} {i j} (h : OpenClosedFamily.IsComposite X Y Z i j)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hφ : IsMayerVietoris (totalMap h.left.1.1) (totalMap h.right.1.1) φ)
    {s : X.detSections K d e} {t : Y.detSections K d e'} {r : Z.detSections K d e''} :
    IsGlued (⟨X, s⟩ : TwistedSimplex (det K d α β) n e) (⟨Y, t⟩ : TwistedSimplex (det K d β γ) n e')
      (⟨Z, r⟩ : TwistedSimplex (det K d α γ) n e'') i j ↔
        φ (rescale t.1 ⊗ₜ rescale s.1) = rescale r.1 :=
  (isGlued_composite_iff_lineEquiv h).trans
    (apply_smul_tmul_smul_eq_iff ((isMayerVietoris_iff h).1 hφ) _ _ _).symm

variable {α' β' : OpenBoundary L} {Y : OpenClosedFamily α'.1 β'.1 n}
  {Z : OpenClosedFamily (α'.union α).1 (β'.union β).1 n} {i j}
  (h : OpenClosedFamily.IsUnion Y X Z j i)

/-- Sections over a disjoint union are glued by the isomorphism of determinant lines. -/
theorem isGlued_union_iff_lineEquiv {s : X.detSections K d e} {t : Y.detSections K d e'}
    {r : Z.detSections K d e''} :
    IsGlued (⟨X, s⟩ : TwistedSimplex (det K d α β) n e)
      (⟨Y, t⟩ : TwistedSimplex (det K d α' β') n e')
      (⟨Z, r⟩ : TwistedSimplex (det K d (α'.union α) (β'.union β)) n e'') i j ↔
        h.lineEquiv K d (t.1 ⊗ₜ s.1) = r.1 := by
  refine ⟨fun H => ?_, .union (x := ⟨X, s⟩) (y := ⟨Y, t⟩) (z := ⟨Z, r⟩) h⟩
  have hs := (exists_line_eq (⟨X, s⟩ : TwistedSimplex (det K d α β) n e)).choose_spec.choose_spec
  have ht := (exists_line_eq (⟨Y, t⟩ : TwistedSimplex (det K d α' β') n e')).choose_spec.choose_spec
  have H := (exists_line_eq_of_glues H.glues hs ht).choose_spec
  exact Z.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H.1 hs ht).trans H.2.symm)

/-- After the same rescaling, sections over a disjoint union are glued by the isomorphism that the
cohomology of the pieces gives. -/
theorem isGlued_iff_of_isDirectSum
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hφ : IsDirectSum (totalMap h.right.1.1) (totalMap h.left.1.1) φ) {s : X.detSections K d e}
    {t : Y.detSections K d e'} {r : Z.detSections K d e''} :
    IsGlued (⟨X, s⟩ : TwistedSimplex (det K d α β) n e)
      (⟨Y, t⟩ : TwistedSimplex (det K d α' β') n e')
      (⟨Z, r⟩ : TwistedSimplex (det K d (α'.union α) (β'.union β)) n e'') i j ↔
        φ (rescale t.1 ⊗ₜ rescale s.1) = rescale r.1 :=
  (isGlued_union_iff_lineEquiv h).trans
    (apply_smul_tmul_smul_eq_iff ((isDirectSum_lineEquiv_iff h).1 hφ) _ _ _).symm

end Sections

end RefinedNotions.DetGluing
