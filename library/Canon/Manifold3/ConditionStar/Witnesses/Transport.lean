/-
The Thurston norm and the divisibility on kernels under homeomorphisms and changes of base point.
-/
import Canon.Manifold3.ConditionStar
import Canon.Topology.FibersOverCircle.Sanity
import Canon.TwistedAlexander.Basic.Sanity
import Canon.TwistedAlexander.Divisibility.Sanity
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Transport of the terms of the degree formula

The degree formula `|G| ‖φ‖_T + (1 + b₃(N)) div φ_α` of Friedl and Vidussi is made of terms that
are carried along homeomorphisms and along changes of the base point.

* `Manifold3.thurstonNormOfHom_comp_homeomorph`: the Thurston norm of the pull-back of a class
  along a homeomorphism is the Thurston norm of the class.
* `Manifold3.thurstonNormOfHom_comp_mulEquivOfPath`: the Thurston norm does not depend on the
  base point.
* `MonoidHom.divisibility_comp_ker_comp`: for a surjective homomorphism `e : π → π'`, the
  restriction of `φ ∘ e` to the kernel of `α ∘ e` has the divisibility of the restriction of `φ`
  to the kernel of `α`.
* `Manifold3.satisfiesConditionStar_comp_iff_of_bijective`: Condition (∗) is carried along an
  isomorphism of fundamental groups that preserves the twisted Alexander polynomials, the
  Thurston norm and the third Betti number.
* `TwistedAlexanderB.isTwistedAlexanderPolynomial_leftRegular_iff_trivial_of_unique`: for a
  homomorphism to a group with one element, the twisted Alexander polynomials for the group ring
  are the untwisted ones.
-/

namespace Manifold3

variable {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']

/-- The preimage under a homeomorphism of a surface dual to a class is dual to the pull-back of
the class. -/
theorem IsDualSurface.comp_homeomorph (h : N ≃ₜ N') {x₀ : N}
    {φ : FundamentalGroup N' (h x₀) →* Multiplicative ℤ} {S : Set N'} (hS : IsDualSurface φ S) :
    IsDualSurface (φ.comp (FundamentalGroup.map (h : C(N, N')) x₀)) (h ⁻¹' S) := by
  obtain ⟨f, p, U, e, hU, hp, hfS, he, hφ⟩ := hS
  let a : ↥((f.comp (h : C(N, N'))) ⁻¹' U) ≃ₜ ↥(f ⁻¹' U) := h.subtype fun _ => Iff.rfl
  let b : ↥(h ⁻¹' S) ≃ₜ ↥S := h.subtype fun _ => Iff.rfl
  refine ⟨f.comp (h : C(N, N')), p, U,
    a.trans (e.trans ((Homeomorph.refl ↥U).prodCongr b.symm)), hU, hp, ?_, fun x => he (a x),
    fun γ => ?_⟩
  · rw [← hfS]
    rfl
  · rw [FundamentalGroup.map_comp_apply]
    exact hφ _

/-- The image under a homeomorphism of a surface dual to the pull-back of a class is dual to the
class. -/
theorem IsDualSurface.image_homeomorph (h : N ≃ₜ N') {x₀ : N}
    {φ : FundamentalGroup N' (h x₀) →* Multiplicative ℤ} {S : Set N}
    (hS : IsDualSurface (φ.comp (FundamentalGroup.map (h : C(N, N')) x₀)) S) :
    IsDualSurface φ (h '' S) := by
  obtain ⟨f, p, U, e, hU, hp, hfS, he, hφ⟩ := hS
  have hf : (f.comp (h.symm : C(N', N))).comp (h : C(N, N')) = f := by
    ext x
    simp
  let a : ↥((f.comp (h.symm : C(N', N))) ⁻¹' U) ≃ₜ ↥(f ⁻¹' U) := h.symm.subtype fun _ => Iff.rfl
  refine ⟨f.comp (h.symm : C(N', N)), p, U,
    a.trans (e.trans ((Homeomorph.refl ↥U).prodCongr (h.image S))), hU, hp, ?_,
    fun x => he (a x), fun γ => ?_⟩
  · rw [← hfS]
    ext y
    constructor
    · intro hy
      exact ⟨h.symm y, hy, h.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change f (h.symm (h x)) ∈ ({p} : Set Circle)
      rw [h.symm_apply_apply]
      exact hx
  · obtain ⟨γ', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective h x₀).2 γ
    have key : ∀ g : C(N, Circle), g = f →
        Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ') =
          φ (FundamentalGroup.map (h : C(N, N')) x₀ γ') := by
      rintro g rfl
      exact hφ γ'
    have h2 := key _ hf
    rw [FundamentalGroup.map_comp_apply] at h2
    exact h2

/-- **The Thurston norm is invariant under homeomorphisms.**  For a homeomorphism `h : N ≃ₜ N'`
and a class `φ` of `N'` at the base point `h x₀`, the pull-back of `φ` along the homomorphism of
fundamental groups induced by `h` has the Thurston norm of `φ`. -/
theorem thurstonNormOfHom_comp_homeomorph (h : N ≃ₜ N') (x₀ : N)
    (φ : FundamentalGroup N' (h x₀) →* Multiplicative ℤ) :
    thurstonNormOfHom (φ.comp (FundamentalGroup.map (h : C(N, N')) x₀)) = thurstonNormOfHom φ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
    exact iInf_le_of_le (h ⁻¹' S) (iInf_le_of_le c (iInf_le_of_le (hS.comp_homeomorph h)
      (iInf_le _ (hc.of_homeomorph (h.subtype fun _ => Iff.rfl).symm))))
  · refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
    exact iInf_le_of_le (h '' S) (iInf_le_of_le c (iInf_le_of_le (hS.image_homeomorph h)
      (iInf_le _ (hc.of_homeomorph (h.image S)))))

/-- A surface is dual to a class at one base point exactly when it is dual to the class that
corresponds to it at another base point, along any path. -/
theorem isDualSurface_comp_mulEquivOfPath_iff {x₀ x₁ : N} (p : Path x₀ x₁)
    (φ : FundamentalGroup N x₁ →* Multiplicative ℤ) (S : Set N) :
    IsDualSurface (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) S ↔
      IsDualSurface φ S := by
  have key : ∀ (f : C(N, Circle)) (γ : FundamentalGroup N x₀),
      Circle.windingNumber (f x₁) (FundamentalGroup.map f x₁
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ)) =
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) := fun f γ => by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    exact Circle.windingNumber_mulEquivOfPath _ _
  constructor
  · rintro ⟨f, q, U, e, hU, hq, hfS, he, hφ⟩
    refine ⟨f, q, U, e, hU, hq, hfS, he, fun δ => ?_⟩
    have h := hφ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm δ)
    rw [← key] at h
    simpa using h
  · rintro ⟨f, q, U, e, hU, hq, hfS, he, hφ⟩
    refine ⟨f, q, U, e, hU, hq, hfS, he, fun γ => ?_⟩
    rw [← key]
    exact hφ _

/-- **The Thurston norm does not depend on the base point.**  A class at the base point `x₁` and
the class that corresponds to it at `x₀`, along any path from `x₀` to `x₁`, have the same
Thurston norm. -/
theorem thurstonNormOfHom_comp_mulEquivOfPath {x₀ x₁ : N} (p : Path x₀ x₁)
    (φ : FundamentalGroup N x₁ →* Multiplicative ℤ) :
    thurstonNormOfHom (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) =
      thurstonNormOfHom φ := by
  unfold thurstonNormOfHom
  simp only [isDualSurface_comp_mulEquivOfPath_iff]

end Manifold3

namespace MonoidHom

variable {π π' G : Type*} [Group π] [Group π'] [Group G]

/-- For a surjective homomorphism `e : π → π'`, a homomorphism `φ : π' → ℤ` and a homomorphism
`α` of `π'`, the restriction of `φ ∘ e` to the kernel of `α ∘ e` has the same divisibility as
the restriction of `φ` to the kernel of `α`. -/
theorem divisibility_comp_ker_comp (e : π →* π') (he : Function.Surjective e)
    (φ : π' →* Multiplicative ℤ) (α : π' →* G) :
    ((φ.comp e).comp (α.comp e).ker.subtype).divisibility =
      (φ.comp α.ker.subtype).divisibility := by
  let f : (α.comp e).ker →* α.ker :=
    (e.comp (α.comp e).ker.subtype).codRestrict α.ker fun g => g.2
  have hf : Function.Surjective f := by
    rintro ⟨g', hg'⟩
    obtain ⟨g, rfl⟩ := he g'
    exact ⟨⟨g, hg'⟩, rfl⟩
  rw [← divisibility_comp_of_surjective (φ.comp α.ker.subtype) f hf]
  rfl

end MonoidHom

namespace Manifold3

variable {N N' : Type} [TopologicalSpace N] [TopologicalSpace N'] {x₀ : N} {x₁ : N'}

/-- **Transport of Condition (∗).**  Let `e : π₁(N, x₀) → π₁(N', x₁)` be a bijective
homomorphism and `φ` a class of `N'`.  If `e` carries the twisted Alexander polynomials of
degree one of `(N', φ)`, for the homomorphisms to groups, to those of `(N, φ ∘ e)`, and if the
Thurston norms of `φ ∘ e` and `φ` and the third Betti numbers of `N` and `N'` agree, then
`(N, φ ∘ e)` satisfies Condition (∗) exactly when `(N', φ)` does. -/
theorem satisfiesConditionStar_comp_iff_of_bijective
    (e : FundamentalGroup N x₀ →* FundamentalGroup N' x₁) (he : Function.Bijective e)
    (φ : FundamentalGroup N' x₁ →* Multiplicative ℤ)
    (hΔ : ∀ (G : Type) [Group G] (α : FundamentalGroup N' x₁ →* G) (Δ : LaurentPolynomial ℤ),
      IsTwistedAlexanderPolynomial (φ.comp e)
          ((Representation.leftRegular ℤ G).comp (α.comp e)) 1 Δ ↔
        IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ)
    (hnorm : thurstonNormOfHom (φ.comp e) = thurstonNormOfHom φ)
    (hb : AlgebraicTopology.bettiNumber 3 N = AlgebraicTopology.bettiNumber 3 N') :
    SatisfiesConditionStar (φ.comp e) ↔ SatisfiesConditionStar φ := by
  have hdiv : ∀ (G : Type) [Group G] (α : FundamentalGroup N' x₁ →* G),
      ((φ.comp e).comp (α.comp e).ker.subtype).divisibility =
        (φ.comp α.ker.subtype).divisibility :=
    fun G _ α => MonoidHom.divisibility_comp_ker_comp e he.2 φ α
  constructor
  · intro h G _ _ α hα
    obtain ⟨Δ, hΔ1, hm, hbr⟩ := h G (α.comp e) (hα.comp he.2)
    refine ⟨Δ, (hΔ G α Δ).1 hΔ1, hm, ?_⟩
    rw [hbr, hnorm, hb, hdiv]
  · intro h G _ _ α hα
    let E := MulEquiv.ofBijective e he
    have hα' : (α.comp E.symm.toMonoidHom).comp e = α := by
      ext g
      exact congrArg α (E.symm_apply_apply g)
    obtain ⟨Δ, hΔ1, hm, hbr⟩ :=
      h G (α.comp E.symm.toMonoidHom) (hα.comp E.symm.surjective)
    have h1 := (hΔ G (α.comp E.symm.toMonoidHom) Δ).2 hΔ1
    have h2 := hdiv G (α.comp E.symm.toMonoidHom)
    rw [hα'] at h1 h2
    refine ⟨Δ, h1, hm, ?_⟩
    rw [hbr, hnorm, hb, h2]

end Manifold3

namespace TwistedAlexanderB

open scoped LaurentPolynomial

/-- **The trivial group.**  For a homomorphism `α` of the fundamental group to a group `G` with
one element, the group ring `ℤ[G]` is `ℤ` with the trivial action, so the twisted Alexander
polynomials of `(N, φ)` for `α` are its twisted Alexander polynomials for the trivial
representation on `ℤ`, the untwisted ones. -/
theorem isTwistedAlexanderPolynomial_leftRegular_iff_trivial_of_unique {N : Type}
    [TopologicalSpace N] {x₀ : N} (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) {G : Type}
    [Group G] [Unique G] (α : FundamentalGroup N x₀ →* G) (i : ℕ) (Δ : ℤ[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) i Δ ↔
      IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ (FundamentalGroup N x₀) ℤ) i Δ := by
  refine isTwistedAlexanderPolynomial_congr φ _
    ((MonoidAlgebra.coeffLinearEquiv ℤ).trans (Finsupp.uniqueLinearEquiv ℤ ℤ (default : G))) _
    (fun g v => ?_) i Δ
  rw [Representation.trivial_apply]
  show (((Representation.leftRegular ℤ G) (α g)) v).coeff default = v.coeff default
  rw [Representation.leftRegular, Representation.coeff_ofMulAction]
  exact congrArg v.coeff (Subsingleton.elim _ _)

end TwistedAlexanderB
