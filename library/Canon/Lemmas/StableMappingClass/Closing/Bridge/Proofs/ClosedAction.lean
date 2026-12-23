/-
Mapping classes of a closed surface acting on the surface group up to conjugation.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FurtherTheorems.FundamentalGroup.ConstantPath
import Canon.Lemmas.StableMappingClass.Closing.DiscSystem
import Canon.Surface.DehnNielsenBaer

/-!
# The action of the mapping classes of a closed surface

Let `S₀` be a closed oriented surface of genus `g` with a marking `μ` of its fundamental group by
the surface group.  A mapping class gives an automorphism of the surface group up to conjugation,
and in positive genus only the trivial class gives the trivial one.

Route: injectivity is Baer's theorem for homeomorphisms followed by the comparison of smooth and
continuous mapping classes.

## Main definitions

* `StableMappingClass.closedAction μ`: the homomorphism `Mod o ∅ →* SurfaceOut g`.

## Main results

* `StableMappingClass.closedAction_mk_eq`: its value on a class, along any path.
* `StableMappingClass.injective_closedAction`.
-/

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x : X)

/-- The outer class as a homomorphism on all self-homeomorphisms. -/
noncomputable def toOuterMulAutHom :
    (⊤ : Subgroup (X ≃ₜ X)) →* OuterMulAut (FundamentalGroup.Concat X x) :=
  MonoidHom.mk' (fun f => (f : X ≃ₜ X).toOuterMulAut x) fun f g => toOuterMulAut_mul x f g

end Homeomorph

open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace StableMappingClass

variable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀]
  [IsManifold (𝓡 2) ∞ S₀] {o₀ : Manifold.Orientation (𝓡 2) S₀} {x₀ : S₀} {g : ℕ}

/-- Loops multiplied in the order of concatenation, read in a marking. -/
def concatMarking (μ : FundamentalGroup S₀ x₀ ≃* Surface.surfaceGroup g) :
    FundamentalGroup.Concat S₀ x₀ ≃* Surface.surfaceGroup g :=
  (MulEquiv.inv' _).symm.trans μ

variable [PathConnectedSpace S₀]

/-- The mapping classes act on the loops up to conjugation. -/
def outerAction (x₀ : S₀) :
    Surface.Mod o₀ (∅ : Set S₀) →* OuterMulAut (FundamentalGroup.Concat S₀ x₀) :=
  QuotientGroup.lift _
    ((Homeomorph.toOuterMulAutHom x₀).comp (Subgroup.inclusion le_top)) fun f hf => by
      refine (Homeomorph.toOuterMulAut_of_isotopicThrough x₀ (g := 1) ?_).trans
        (map_one (Homeomorph.toOuterMulAutHom x₀))
      obtain ⟨F, h0, h1, hF⟩ :=
        Homeomorph.isotopicThrough_iff.1 (Surface.SmoothIsotopicThrough.isotopicThrough hf)
      exact Homeomorph.isotopicThrough_iff.2
        ⟨F, h0, h1, fun t => (hF t).imp fun _ hk => ⟨trivial, hk.2⟩⟩

/-- **The action of the mapping classes of a closed surface on the surface group up to
conjugation**, in a marking. -/
def closedAction (μ : FundamentalGroup S₀ x₀ ≃* Surface.surfaceGroup g) :
    Surface.Mod o₀ (∅ : Set S₀) →* Closing.SurfaceOut g :=
  (QuotientGroup.map _ _ (MulAut.congr (concatMarking μ)).toMonoidHom <| by
    rintro _ ⟨c, rfl⟩
    exact ⟨concatMarking μ c, MulEquiv.ext fun y => by
      simp [MulAut.congr, MulAut.conj_apply]⟩).comp (outerAction x₀)

/-- The value on the class of a diffeomorphism, along any path: the class of any automorphism
which reads the induced map along the path in the marking. -/
theorem closedAction_mk_eq (μ : FundamentalGroup S₀ x₀ ≃* Surface.surfaceGroup g)
    (f : Surface.diffeoGroup o₀ (∅ : Set S₀)) (γ : Path ((f : S₀ ≃ₜ S₀) x₀) x₀)
    (A : MulAut (Surface.surfaceGroup g))
    (hA : ∀ a, A (μ a) =
      μ (fundamentalGroupMulEquivOfPath γ (map ((f : S₀ ≃ₜ S₀) : C(S₀, S₀)) x₀ a))) :
    closedAction μ (QuotientGroup.mk f) = QuotientGroup.mk A := by
  rw [closedAction, MonoidHom.comp_apply,
    show outerAction x₀ (QuotientGroup.mk f) = _ from
      Homeomorph.toOuterMulAut_eq_mk x₀ (f : S₀ ≃ₜ S₀) γ, QuotientGroup.map_mk]
  refine congrArg _ (MulEquiv.ext fun y => ?_)
  obtain ⟨c, rfl⟩ := (concatMarking μ).surjective y
  obtain ⟨b, rfl⟩ := (MulEquiv.inv' _).surjective c
  change concatMarking μ ((f : S₀ ≃ₜ S₀).mulAutFundamentalGroup γ
      ((concatMarking μ).symm (concatMarking μ (MulEquiv.inv' _ b)))) = A (μ ((MulEquiv.inv' _).symm
        (MulEquiv.inv' _ b)))
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hA]
  refine congrArg μ ((MulEquiv.inv' _).symm_apply_eq.2 ?_)
  change MulOpposite.op (fundamentalGroupMulEquivOfPath γ
      (map ((f : S₀ ≃ₜ S₀) : C(S₀, S₀)) x₀ b⁻¹)) =
      MulOpposite.op _
  simp

/-- The value on a diffeomorphism fixing the base point. -/
theorem closedAction_mk_eq_of_fixed (μ : FundamentalGroup S₀ x₀ ≃* Surface.surfaceGroup g)
    (f : Surface.diffeoGroup o₀ (∅ : Set S₀)) (hf : (f : S₀ ≃ₜ S₀) x₀ = x₀)
    (A : MulAut (Surface.surfaceGroup g))
    (hA : ∀ a, A (μ a) = μ (mapOfEq ((f : S₀ ≃ₜ S₀) : C(S₀, S₀)) hf a)) :
    closedAction μ (QuotientGroup.mk f) = QuotientGroup.mk A :=
  closedAction_mk_eq μ f ((Path.refl x₀).cast hf rfl) A fun a =>
    (hA a).trans (congrArg μ
      (fundamentalGroupMulEquivOfPath_refl_map ((f : S₀ ≃ₜ S₀) : C(S₀, S₀)) hf a).symm)

/-- **The action is faithful in positive genus.** -/
theorem injective_closedAction (hS : Surface.IsOfType S₀ g 0 0) (hg : 1 ≤ g)
    (μ : FundamentalGroup S₀ x₀ ≃* Surface.surfaceGroup g) :
    Function.Injective (closedAction (o₀ := o₀) μ) := by
  have := hS.t2Space
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  let γ := PathConnectedSpace.somePath ((f : S₀ ≃ₜ S₀) x₀) x₀
  let ν := MulEquiv.ofBijective
    ((fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
      (map ((f : S₀ ≃ₜ S₀) : C(S₀, S₀)) x₀))
    ((fundamentalGroupMulEquivOfPath γ).bijective.comp
      (map_homeomorph_bijective (f : S₀ ≃ₜ S₀) x₀))
  have key := closedAction_mk_eq μ f γ (MulAut.congr μ ν) fun a => by
    change μ (ν (μ.symm (μ a))) = _
    rw [μ.symm_apply_apply]
    rfl
  rw [hx, eq_comm, QuotientGroup.eq_one_iff] at key
  obtain ⟨b, hb⟩ := key
  have h1 : Homeomorph.IsotopicThrough ⊤ (f : S₀ ≃ₜ S₀) 1 :=
    hS.isotopicThrough_one_of_conj hg _ γ (μ.symm b) fun a => by
      apply μ.injective
      change μ (ν a) = _
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv, μ.apply_symm_apply,
        ← MulAut.conj_apply, hb]
      change _ = μ (ν (μ.symm (μ a)))
      rw [μ.symm_apply_apply]
  refine ((Surface.ClosedOriented.bijective_toHomeoMod
    ⟨o₀, hS⟩ hg).injective : Function.Injective (Surface.toHomeoMod o₀)) ?_
  rw [map_one, Surface.toHomeoMod_mk, QuotientGroup.eq_one_iff, Homeomorph.mem_isotopicToOne]
  exact Surface.isotopicThrough_homeoGroup_of_top h1

end StableMappingClass
