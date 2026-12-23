import Canon.Lemmas.Soergel.BlockBimodule.RestrictionEnd
import Canon.Lemmas.Soergel.Singular.Restriction

/-!
# A retract of a restricted invertible complex is all of it

Let `U` be an invertible complex of bimodules and restrict its left action to generators of
`R^P`.  A complex onto which the restriction retracts up to homotopy, and which is not exact, is
homotopy equivalent to the restriction: the idempotent is a scalar up to homotopy, hence the
identity.

## Main results

* `Soergel.htpyEquiv_restrictLeft_of_retract`.
-/

open MvPolynomial

noncomputable section

namespace Soergel

open GradedBimoduleComplex BimoduleComplex

variable {k : Type} [Field k] {n : ℕ} {ι : Type*} {c : Fin n → ι} {ι' : Type} {wl' : ι' → ℤ}
  {U : BimoduleComplex k n} {p : ι' → MvPolynomial (Fin n) k}
  {hp : IsHomogeneousFamily (twoWeight n) wl' p}
  {X : GradedBimoduleComplex k wl' (twoWeight n)}

/-- **A homotopy retract that is not exact** of an invertible complex restricted to generators of
the polynomials symmetric in blocks is homotopy equivalent to it. -/
theorem htpyEquiv_restrictLeft_of_retract (hc : HasIntervalFibres c) (hU : IsInvertible U)
    (hgen : blockInvariants k c ≤ Algebra.adjoin k (Set.range p))
    (hmem : ∀ i, p i ∈ blockInvariants k c)
    {f : U.carrier →ₗ[k] X.carrier} {g : X.carrier →ₗ[k] U.carrier}
    (hf : GradedBimoduleComplex.IsBimodHom (U.toGraded.restrictLeft p hp) X 0 0 f)
    (hg : GradedBimoduleComplex.IsBimodHom X (U.toGraded.restrictLeft p hp) 0 0 g)
    (hfd : ∀ u, f (U.d u) = X.d (f u)) (hgd : ∀ x, g (X.d x) = U.d (g x))
    {H : X.carrier →ₗ[k] X.carrier} (hH : GradedBimoduleComplex.IsBimodHom X X 0 (-1) H)
    (hfg : ∀ x, f (g x) - x = X.d (H x) + H (X.d x)) (hX : ¬ Function.Exact X.d X.d) :
    GradedBimoduleComplex.HtpyEquiv (U.toGraded.restrictLeft p hp) X := by
  have he := (hg.comp hf).congr_deg (add_zero 0) (add_zero 0)
  have hlact : ∀ (q : MvPolynomial ι' k) (u : U.carrier),
      (U.toGraded.restrictLeft p hp).leftAct q u = lact U (aeval p q) u := fun q u =>
    (restrictLeft_leftAct U.toGraded p hp q u).trans (toGraded_leftAct U _ u)
  have hl : ∀ s ∈ blockInvariants k c, ∀ u, g (f (lact U s u)) = lact U s (g (f u)) := by
    intro s hs u
    have h1 := hgen hs
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at h1
    obtain ⟨q, rfl⟩ := h1
    rw [← hlact]
    exact (he.leftAct q u).trans (hlact q _)
  have hfg' : ∀ x, f (g x) = x + (X.d (H x) + H (X.d x)) := fun x => by rw [← hfg]; abel
  have hidem : ∀ u, (g ∘ₗ f) ((g ∘ₗ f) u) - (g ∘ₗ f) u =
      U.d ((g ∘ₗ H ∘ₗ f) u) + (g ∘ₗ H ∘ₗ f) (U.d u) := fun u => by
    simp only [LinearMap.comp_apply]
    rw [hfg', hfd, map_add, map_add, hgd]
    abel
  have hne : ¬ ∃ h : U.carrier →ₗ[k] U.carrier,
      ∀ u, (g ∘ₗ f) u = U.d (h u) + h (U.d u) := fun ⟨h, hh⟩ => hX fun x => ⟨fun hx => by
    have hgx : U.d (g x) = 0 := by rw [← hgd, hx, map_zero]
    refine ⟨f (h (g x)) - H x - f (g (H x)), ?_⟩
    have hxx := congrArg f (hh (g x))
    rw [hgx, map_zero, add_zero, LinearMap.comp_apply, hfd, hfg' x, hx, map_zero, add_zero,
      map_add, map_add, hgd, hfd, hfg' x, hx, map_zero, add_zero] at hxx
    rw [map_sub, map_sub, ← hxx, ← hfd (g (H x)), ← hgd]
    abel, fun ⟨y, hy⟩ => hy ▸ X.d_d_apply y⟩
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_htpy_id_of_blockLinear hc hU (e := g ∘ₗ f) hl
    (fun i u => he.xr i u)
    (fun a b u hu => by
      have := he.mem a b u hu
      rw [add_zero, add_zero] at this
      exact this)
    (fun u => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hfd, hgd])
    ⟨g ∘ₗ H ∘ₗ f, hidem⟩ hne
  refine ⟨⟨f, g, h, H, hf, hg, ⟨fun i u => ?_, h2, fun a b u hu => ?_⟩, hH, hfd, hgd,
    fun u => ?_, hfg⟩⟩
  · exact ((congrArg h (toGraded_leftAct U (p i) u)).trans (h1 _ (hmem i) u)).trans
      (toGraded_leftAct U (p i) (h u)).symm
  · rw [add_zero, ← sub_eq_add_neg]
    exact h3 a b u hu
  · exact h4 u

end Soergel
