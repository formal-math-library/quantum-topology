/-
The Whitney sum of the tangent bundle and the normal bundle of an immersion.
-/
import Canon.Lemmas.Manifold.NormalBundleRiemannian
import Canon.Lemmas.Topology.VectorBundleHomeomorph
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The Whitney sum of the tangent bundle and the normal bundle

Let `f : M → N` be an immersion of class `C¹` between manifolds of finite dimension, where `N`
has a continuous Riemannian metric.  At every point `x` the tangent space `T_{f x}N` is the
direct sum of the image of the differential and the normal space, so `(u, n) ↦ Df_x u + n` is a
linear isomorphism of `T_xM × ν_x` onto `T_{f x}N`.  These isomorphisms form a homeomorphism of
the total space of the Whitney sum `TM ⊕ ν_f` onto the total space of the pullback `f*TN`.  For
a Euclidean space `V` in place of `N`, the pullback is the trivial bundle `M × V`.

## Main results

* `Manifold.exists_linearEquiv_tangentSpace_prod_normalSpace`: the isomorphism on a fibre.
* `Manifold.exists_homeomorph_tangentSpace_prod_normalBundle_of_isContinuousRiemannianBundle`:
  the homeomorphism of `TM ⊕ ν_f` onto `f*TN`.
* `Manifold.exists_homeomorph_tangentSpace_prod_normalBundle`: the homeomorphism onto `M × V`
  for a Euclidean space `V`.
-/

open Bundle Set Module Topology
open scoped Manifold ContDiff InnerProductSpace

namespace Manifold

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [FiniteDimensional ℝ F]

/-- At a point where the differential of `f : M → N` is injective, `(u, n) ↦ Df_x u + n` is a
linear isomorphism of the sum of the tangent space of `M` and the normal space onto the tangent
space of the Riemannian manifold `N`. -/
theorem exists_linearEquiv_tangentSpace_prod_normalSpace (f : M → N) (x : M)
    (hx : Function.Injective (mfderiv I J f x)) :
    ∃ φ : (TangentSpace I x × normalSpace I J f x) ≃ₗ[ℝ] TangentSpace J (f x),
      ∀ u n, φ (u, n) = mfderiv I J f x u + n := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  let R : Submodule ℝ (TangentSpace J (f x)) := LinearMap.range
    (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x))
  have hc : IsCompl R (normalSpace I J f x) := Submodule.isCompl_orthogonal R
  let e₁ : TangentSpace I x ≃ₗ[ℝ] R := LinearEquiv.ofInjective _ hx
  let e₂ := Submodule.prodEquivOfIsCompl R (normalSpace I J f x) hc
  exact ⟨(e₁.prodCongr (LinearEquiv.refl ℝ _)).trans e₂, fun u n ↦ by
    simp only [e₁, e₂, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, Submodule.coe_prodEquivOfIsCompl']
    rfl⟩

variable [IsManifold J 1 N] [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [IsManifold I 1 M] [FiniteDimensional ℝ E]

/-- The Whitney sum of the tangent bundle and the normal bundle of an immersion `f : M → N` of
class `C¹` into a manifold with a continuous Riemannian metric is the pullback `f*TN`: the map
`(x, (u, n)) ↦ (x, Df_x u + n)` is a homeomorphism of the total space of the sum onto the total
space of the pullback of the tangent bundle of `N`. -/
theorem exists_homeomorph_tangentSpace_prod_normalBundle_of_isContinuousRiemannianBundle
    {f : M → N} (hf : ContMDiff I J 1 f) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    {k : ℕ} (hk : k + finrank ℝ E = finrank ℝ F) :
    ∃ e : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I J f x) ≃ₜ
        TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)),
      ∀ (x : M) (u : TangentSpace I x) (n : normalSpace I J f x),
        e ⟨x, (u, n)⟩ = ⟨x, (mfderiv I J f x u + n : TangentSpace J (f x))⟩ := by
  obtain ⟨fb, vb⟩ := exists_vectorBundle_normalBundle_of_isContinuousRiemannianBundle hf hinj hk
  let fc : C(M, N) := ⟨f, hf.continuous⟩
  let _ : FiberBundle F (f *ᵖ (TangentSpace J : N → Type _)) :=
    inferInstanceAs (FiberBundle F ((fc : M → N) *ᵖ (TangentSpace J : N → Type _)))
  have : VectorBundle ℝ F (f *ᵖ (TangentSpace J : N → Type _)) :=
    inferInstanceAs (VectorBundle ℝ F ((fc : M → N) *ᵖ (TangentSpace J : N → Type _)))
  choose φ hφ using fun x ↦ exists_linearEquiv_tangentSpace_prod_normalSpace f x (hinj x)
  let φ' : ∀ x, (TangentSpace I x × NormalBundle I J f x) →ₗ[ℝ]
      (f *ᵖ (TangentSpace J : N → Type _)) x := fun x ↦ (φ x).toLinearMap
  have hbij : ∀ x, Function.Bijective (φ' x) := fun x ↦ (φ x).bijective
  have hcont : Continuous fun p : TotalSpace (E × EuclideanSpace ℝ (Fin k))
      (fun x : M ↦ TangentSpace I x × NormalBundle I J f x) ↦
      (⟨p.proj, φ' p.proj p.2⟩ : TotalSpace F (f *ᵖ (TangentSpace J : N → Type _))) := by
    have hdiag := FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type _)
      (EuclideanSpace ℝ (Fin k)) (NormalBundle I J f)
    have hpr : Continuous fun p : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I J f x) ↦ p.proj :=
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp hdiag.continuous.fst
    have hT : Continuous fun p : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I J f x) ↦
        (⟨p.proj, mfderiv I J f p.proj p.2.1⟩ :
          TotalSpace F (f *ᵖ (TangentSpace J : N → Type _))) := by
      rw [(inducing_pullbackTotalSpaceEmbedding (F := F)
        (E := (TangentSpace J : N → Type _)) f).continuous_iff]
      exact hpr.prodMk ((hf.continuous_tangentMap le_rfl).comp hdiag.continuous.fst)
    let incl : TotalSpace (EuclideanSpace ℝ (Fin k)) (NormalBundle I J f) →
        TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)) := fun p ↦
      OrthogonalComplement.inclusion (E := fun y : M => TangentSpace J (f y)) p
    have hincl : IsInducing incl := ⟨rfl⟩
    have hν : Continuous fun p : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I J f x) ↦ incl ⟨p.proj, p.2.2⟩ :=
      hincl.continuous.comp hdiag.continuous.snd
    refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
    obtain ⟨s, A, ι, κ, hs, hx₀s, -, hAs, hιc, hκc⟩ :=
      exists_continuousOn_range_mfderiv_of_isContinuousRiemannianBundle hf p₀.proj
    refine ContinuousOn.continuousAt ?_ ((hs.preimage hpr).mem_nhds hx₀s)
    have h : ContinuousOn (fun p : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I J f x) ↦
        (⟨p.proj, κ p.proj (ι p.proj (mfderiv I J f p.proj p.2.1) +
          ι p.proj (incl ⟨p.proj, p.2.2⟩).2)⟩ :
          TotalSpace F (f *ᵖ (TangentSpace J : N → Type _))))
        ((fun p ↦ p.proj) ⁻¹' s) :=
      hκc.comp (hpr.continuousOn.prodMk ((hιc.comp hT.continuousOn fun p hp ↦ hp).add
        (hιc.comp hν.continuousOn fun p hp ↦ hp))) fun p hp ↦ mk_mem_prod hp (mem_univ _)
    refine h.congr fun p hp ↦ ?_
    obtain ⟨x, u, n⟩ := p
    have hx : x ∈ s := hp
    refine congrArg (TotalSpace.mk x) ?_
    have h3 : ι x (φ x (u, n)) = ι x (mfderiv I J f x u) + ι x (incl ⟨x, n⟩).2 := by
      rw [hφ x u n, map_add]
      rfl
    exact ((hAs x hx).1 _).symm.trans (congrArg (κ x) h3)
  have h := isHomeomorph_of_bijective_linear φ' hbij hcont
  exact ⟨h.homeomorph _, fun x u n ↦ congrArg (TotalSpace.mk x) (hφ x u n)⟩

end Riemannian

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [IsManifold I 1 M] [FiniteDimensional ℝ E]

/-- The Whitney sum of the tangent bundle and the normal bundle of an immersion `f` of class `C¹`
into a Euclidean space `V` is the trivial bundle `M × V`, the pullback of the tangent bundle of
`V`: the map `(x, (u, n)) ↦ (x, Df_x u + n)` is a homeomorphism of the total space of the sum
onto `M × V`. -/
theorem exists_homeomorph_tangentSpace_prod_normalBundle {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    {k : ℕ} (hk : k + finrank ℝ E = finrank ℝ V) :
    ∃ e : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I 𝓘(ℝ, V) f x) ≃ₜ M × V,
      ∀ (x : M) (u : TangentSpace I x) (n : normalSpace I 𝓘(ℝ, V) f x),
        e ⟨x, (u, n)⟩ = (x, mfderiv I 𝓘(ℝ, V) f x u + n) := by
  obtain ⟨fb, vb⟩ := exists_vectorBundle_normalBundle hf hinj hk
  choose φ hφ using fun x ↦ exists_linearEquiv_tangentSpace_prod_normalSpace f x (hinj x)
  let φ' : ∀ x, (TangentSpace I x × NormalBundle I 𝓘(ℝ, V) f x) →ₗ[ℝ] Bundle.Trivial M V x :=
    fun x ↦ (φ x).toLinearMap
  have hbij : ∀ x, Function.Bijective (φ' x) := fun x ↦ (φ x).bijective
  have hcont : Continuous fun p : TotalSpace (E × EuclideanSpace ℝ (Fin k))
      (fun x : M ↦ TangentSpace I x × NormalBundle I 𝓘(ℝ, V) f x) ↦
      (⟨p.proj, φ' p.proj p.2⟩ : TotalSpace V (Bundle.Trivial M V)) := by
    have hdiag := FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type _)
      (EuclideanSpace ℝ (Fin k)) (NormalBundle I 𝓘(ℝ, V) f)
    have hg := (isEmbedding_normalBundle_prod (I := I) (F' := EuclideanSpace ℝ (Fin k)) f
      hf.continuous).1.continuous
    have h1 : Continuous fun p : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I 𝓘(ℝ, V) f x) ↦
        (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V))
          (tangentMap I 𝓘(ℝ, V) f ⟨p.proj, p.2.1⟩)).2 : V) :=
      continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp
        ((hf.continuous_tangentMap le_rfl).comp hdiag.continuous.fst))
    have h2 : Continuous fun p : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I 𝓘(ℝ, V) f x) ↦
        ((p.proj, (OrthogonalComplement.inclusion (⟨p.proj, p.2.2⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin k)) (NormalBundle I 𝓘(ℝ, V) f))).2) : M × V) :=
      hg.comp hdiag.continuous.snd
    rw [(Bundle.Trivial.isInducing_toProd M V).continuous_iff]
    refine (h2.fst.prodMk (h1.add h2.snd)).congr fun p ↦ ?_
    obtain ⟨x, u, n⟩ := p
    exact Prod.ext rfl (hφ x u n).symm
  have h := isHomeomorph_of_bijective_linear φ' hbij hcont
  refine ⟨(h.homeomorph _).trans (Bundle.Trivial.homeomorphProd M V), fun x u n ↦ ?_⟩
  exact Prod.ext rfl (hφ x u n)

end Euclidean

end Manifold
