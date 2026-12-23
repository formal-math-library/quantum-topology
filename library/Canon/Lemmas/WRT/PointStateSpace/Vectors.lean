/-
Equal vectors and operators in the spaces of surfaces with banded points, where `θ_p` has one value.
-/
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.WRT.ExtendedValueTransport
import Canon.Lemmas.WRT.PointStateSpace.Basic

/-!
# Vectors where the values of `θ_p` are unique

When every closed extended bordism with a framed link has at most one value of `θ_p`, glued values
are unique, so diffeomorphic 3-manifolds with tangles have one vector in `V_p`, and a change of
the weight multiplies a vector by a power of `κ`.  This holds where `η` vanishes, as all values
of manifolds with points are then zero; at roots of unity of order `2p` it is a theorem of
Blanchet, Habegger, Masbaum and Vogel.

## Main results

* `WRT.HasUniqueValues.of_eta_eq_zero`: uniqueness where `η` vanishes.
* `WRT.HasUniqueValues.mk_eq_mk_of_diffeomorph`, `WRT.HasUniqueValues.mk_eq_mk_of_isGluing`.
* `WRT.HasUniqueValues.mk_weight_add`: the weight and the powers of `κ`.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

/-- Every closed extended bordism with a framed link has at most one value of `θ_p`. -/
def HasUniqueValues (p : ℕ) (A : ℂˣ) : Prop :=
  ∀ (E E' : ExtendedSurface) (X : ExtendedBordismB E E')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z z' : ℂ),
    IsExtendedValue p A X L z → IsExtendedValue p A X L z' → z = z'

/-- Where `η` vanishes the values are unique: `κ ^ n` without points and zero with a point. -/
theorem HasUniqueValues.of_eta_eq_zero {p : ℕ} {A : ℂˣ} (hη : eta p A = 0) :
    HasUniqueValues p A := by
  intro E E' X L z z' hz hz'
  have key : ∀ y, IsExtendedValue p A X L y →
      (IsEmpty X.toBordismB.carrier → y = kappa p A ^ X.weight) ∧
        (Nonempty X.toBordismB.carrier → y = 0) := by
    rintro y ⟨-, -, n, U, v, hconn, -, hcover, hval, rfl⟩
    refine ⟨fun hX => ?_, fun ⟨x⟩ => ?_⟩
    · have : IsEmpty (Fin n) := ⟨fun i => hX.false (hconn i).nonempty.choose⟩
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    · obtain ⟨i, -⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
      obtain ⟨oU, Λ, -, -, hpair⟩ := hval i
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hpair.eq_zero_of_eta_eq_zero hη), mul_zero]
  rcases isEmpty_or_nonempty X.toBordismB.carrier with h | h
  · rw [(key z hz).1 h, (key z' hz').1 h]
  · rw [(key z hz).2 h, (key z' hz').2 h]

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

namespace PointFilling

/-- A glued value is one of every 3-manifold with a tangle which is diffeomorphic to the given
one, with the same weight. -/
theorem IsGluedValue.of_diffeomorph {F : PointFilling P} {X : ExtendedBordismB F.1.1 S}
    {LX : Set X.toBordismB.carrier} {hLX : P.IsTangle X.toBordismB.outCollar LX}
    (φ : F.2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier)
    (hφ : F.2.1.toBordismB.orientation.Preserves X.toBordismB.orientation φ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      φ (F.2.1.toBordismB.outCollar q) = X.toBordismB.outCollar q)
    (hw : X.weight = F.2.1.weight) (hL : LX = φ '' F.2.2.1) {E' : ExtendedSurface}
    {N : ExtendedBordismB S E'} {K : Set N.toBordismB.carrier} {z : ℂ}
    (h : F.IsGluedValue p A N K z) :
    PointFilling.IsGluedValue (⟨F.1, X, LX, hLX⟩ : PointFilling P) p A N K z := by
  obtain ⟨Y, LY, j₁, j₂, ⟨hg, β, hβ, hwY⟩, hLY, hz⟩ := h
  have : IsEmpty F.1.1.surface.carrier := F.1.2
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × F.1.1.surface.carrier, q.1.1 0 < ε →
      φ (F.2.1.toBordismB.inCollar q) = X.toBordismB.inCollar q :=
    ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩
  have hpush : F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian =
      X.toBordismB.pushLagrangian F.1.1.lagrangian :=
    CGP.IsBordismEquiv.pushLagrangian_eq ⟨hφ, hin, hout⟩ _
  refine ⟨Y, LY, j₁ ∘ φ.symm, j₂, ⟨hg.of_equiv_source φ hφ hin hout (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨1, one_pos, fun _ _ => rfl⟩, β, hβ, ?_⟩, ?_, hz⟩
  · show Y.weight = X.weight + N.weight - _
    rw [hwY, hw, hpush]
  · show _ = (j₁ ∘ φ.symm) '' LX ∪ j₂ '' K
    rw [hLY, hL, image_image]
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]

/-- The glued values move with the weight by the powers of `κ`. -/
theorem IsGluedValue.weight_add (hκ : kappa p A ≠ 0) {F : PointFilling P} (k : ℤ)
    {E' : ExtendedSurface} {N : ExtendedBordismB S E'} {K : Set N.toBordismB.carrier} {z : ℂ}
    (h : F.IsGluedValue p A N K z) :
    PointFilling.IsGluedValue (P := P)
      ⟨F.1, ⟨F.2.1.toBordismB, F.2.1.weight + k⟩, F.2.2⟩ p A N K (kappa p A ^ k * z) := by
  obtain ⟨X, LX, j₁, j₂, ⟨hB, β, hβ, hw⟩, hL, hE, hE', m, U, v, h1, h2, h3, h4, rfl⟩ := h
  refine ⟨⟨X.toBordismB, X.weight + k⟩, LX, j₁, j₂, ⟨hB, β, hβ, ?_⟩, hL, hE, hE', m, U, v, h1, h2,
    h3, h4, ?_⟩
  · change X.weight + k = F.2.1.weight + k + N.weight - _
    rw [hw]
    change F.2.1.weight + N.weight - _ + k = _
    ring
  · rw [← mul_assoc, ← zpow_add₀ hκ, add_comm]

end PointFilling

namespace HasUniqueValues

open PointStateSpace

/-- The glued value of a 3-manifold with a tangle and a test manifold is unique. -/
theorem isGluedValue_unique (hu : HasUniqueValues p A) (F : PointFilling P)
    {E' : ExtendedSurface} [IsEmpty E'.surface.carrier] {N : ExtendedBordismB S E'}
    {K : Set N.toBordismB.carrier} {z z' : ℂ}
    (h : F.IsGluedValue p A N K z) (h' : F.IsGluedValue p A N K z') : z = z' := by
  obtain ⟨X, LX, j₁, j₂, ⟨hg, β, hβ, hw⟩, hLX, hz⟩ := h
  obtain ⟨X', LX', i₁, i₂, ⟨hg', β', hβ', hw'⟩, hLX', hz'⟩ := h'
  have : IsEmpty F.1.1.surface.carrier := F.1.2
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hg'
  refine hu _ _ X' LX' z z' (hz.of_diffeomorph
    ((hg.isLocalDiffeomorph_comparison hg' hψ₁ hψ₂).diffeomorphOfBijective
      (hg.bijective_comparison hg' hψ₁ hψ₂)) (hg.preserves_comparison hg' hψ₁ hψ₂)
    (by rw [hw, hw', hβ.eq (k := 1) hβ']) ?_) hz'
  show (LX' : Set X'.toBordismB.carrier) = ψ '' (LX : Set X.toBordismB.carrier)
  rw [hLX', hLX, image_union, image_image, image_image]
  simp only [hψ₁, hψ₂]

/-- 3-manifolds with tangles which are diffeomorphic, with one weight, the diffeomorphism
respecting the collar near the boundary and the tangles, have one vector. -/
theorem mk_eq_mk_of_diffeomorph (hu : HasUniqueValues p A)
    (F : PointFilling P) {X : ExtendedBordismB F.1.1 S}
    {LX : Set X.toBordismB.carrier} {hLX : P.IsTangle X.toBordismB.outCollar LX}
    (φ : F.2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier)
    (hφ : F.2.1.toBordismB.orientation.Preserves X.toBordismB.orientation φ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      φ (F.2.1.toBordismB.outCollar q) = X.toBordismB.outCollar q)
    (hw : X.weight = F.2.1.weight) (hL : LX = φ '' F.2.2.1) :
    mk p A F = mk p A (⟨F.1, X, LX, hLX⟩ : PointFilling P) := by
  obtain ⟨ε, hε, hφc⟩ := hout
  refine mk_eq_mk_of_isGluedValue fun E' N K _ => ⟨fun z => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · exact h.of_diffeomorph φ hφ ⟨ε, hε, hφc⟩ hw hL
  · refine PointFilling.IsGluedValue.of_diffeomorph (F := ⟨F.1, X, LX, hLX⟩) (X := F.2.1)
      (LX := F.2.2.1) (hLX := F.2.2.2) φ.symm
      (hφ.of_inverse φ.apply_symm_apply (φ.mdifferentiable (by simp))
        (φ.symm.mdifferentiable (by simp)))
      ⟨ε, hε, fun q hq => ?_⟩ hw.symm ?_ h
    · show φ.symm (X.toBordismB.outCollar q) = _
      rw [← hφc q hq, φ.symm_apply_apply]
    · show F.2.2.1 = φ.symm '' LX
      rw [hL, image_image]
      simp only [Diffeomorph.symm_apply_apply, image_id']
  · intro z z'
    have := E'.2
    exact hu.isGluedValue_unique F

/-- Two gluings of a 3-manifold with a tangle and one bordism, with the tangles the unions of
the images, have one vector. -/
theorem mk_eq_mk_of_isGluing (hu : HasUniqueValues p A)
    {S₀ : ExtendedSurface} {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}}
    {W : ExtendedBordismB E.1 S₀} {L : Set W.toBordismB.carrier} {C : ExtendedBordismB S₀ S}
    {K : Set C.toBordismB.carrier} {X X' : ExtendedBordismB E.1 S}
    {LX : Set X.toBordismB.carrier} {hLX : P.IsTangle X.toBordismB.outCollar LX}
    {LX' : Set X'.toBordismB.carrier} {hLX' : P.IsTangle X'.toBordismB.outCollar LX'}
    {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : C.toBordismB.carrier → X.toBordismB.carrier}
    {i₁ : W.toBordismB.carrier → X'.toBordismB.carrier}
    {i₂ : C.toBordismB.carrier → X'.toBordismB.carrier}
    (h : W.IsGluing C X j₁ j₂) (h' : W.IsGluing C X' i₁ i₂) (hX : LX = j₁ '' L ∪ j₂ '' K)
    (hX' : LX' = i₁ '' L ∪ i₂ '' K) :
    mk p A (⟨E, X, LX, hLX⟩ : PointFilling P) = mk p A (⟨E, X', LX', hLX'⟩ : PointFilling P) := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  obtain ⟨hg', β', hβ', hw'⟩ := h'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hg'
  obtain ⟨ε, hε, hc⟩ := hg.exists_outCollar
  obtain ⟨ε', hε', hc'⟩ := hg'.exists_outCollar
  refine hu.mk_eq_mk_of_diffeomorph (⟨E, X, LX, hLX⟩ : PointFilling P)
    ((hg.isLocalDiffeomorph_comparison hg' hψ₁ hψ₂).diffeomorphOfBijective
      (hg.bijective_comparison hg' hψ₁ hψ₂)) (hg.preserves_comparison hg' hψ₁ hψ₂)
    ⟨min ε ε', lt_min hε hε', fun q hq => ?_⟩
    (by show X'.weight = X.weight; rw [hw, hw', hβ.eq (k := 1) hβ']) ?_
  · show ψ (X.toBordismB.outCollar q) = X'.toBordismB.outCollar q
    rw [← hc q (lt_of_lt_of_le hq (min_le_left _ _)), hψ₂,
      hc' q (lt_of_lt_of_le hq (min_le_right _ _))]
  · show LX' = ψ '' LX
    rw [hX, hX', image_union, image_image, image_image]
    simp only [hψ₁, hψ₂]

/-- A change of the weight by `k` multiplies the vector by `κ ^ k`. -/
theorem mk_weight_add (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0) (F : PointFilling P)
    (k : ℤ) :
    mk p A (⟨F.1, ⟨F.2.1.toBordismB, F.2.1.weight + k⟩, F.2.2⟩ : PointFilling P) =
      kappa p A ^ k • mk p A F := by
  set G : PointFilling P := ⟨F.1, ⟨F.2.1.toBordismB, F.2.1.weight + k⟩, F.2.2⟩ with hG
  show Submodule.Quotient.mk (Finsupp.single G (1 : ℂ)) =
    Submodule.Quotient.mk (kappa p A ^ k • Finsupp.single F (1 : ℂ))
  refine (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left ?_)
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, map_smul,
    Finsupp.linearCombination_single, smul_eq_mul, one_mul, sub_eq_zero]
  intro E' N K z
  have := E'.2
  rcases z.2 F with hF | ⟨hF, hF0⟩
  · rcases z.2 G with hG' | ⟨hG', -⟩
    · exact hu.isGluedValue_unique G hG' (hF.weight_add hκ k)
    · exact absurd ⟨_, hF.weight_add hκ k⟩ hG'
  · rcases z.2 G with hG' | ⟨-, hG0⟩
    · refine absurd ⟨kappa p A ^ (-k) * z.1 G, ?_⟩ hF
      have h := hG'.weight_add hκ (-k)
      have hw : G.2.1.weight + -k = F.2.1.weight := add_neg_cancel_right _ _
      rw [hw] at h
      exact h
    · rw [hF0, hG0, mul_zero]

end HasUniqueValues

end WRT
