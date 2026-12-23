/-
The linear map on the skein module at `A = -1` defined by a trace-like function.
-/
import Canon.Lemmas.Skein.Homotopy.TraceTriple
import Canon.Lemmas.Skein.CharacterRing.Unknot
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Manifold.ModelTopology

/-!
# The linear map on the skein module at `A = -1` defined by a trace-like function

Let `M` be a connected oriented Hausdorff three-manifold with base point `x`, and let `f` be a
function on `π₁(M, x)` with values in a commutative algebra over a commutative ring `R` which is
*trace-like*: `f 1 = 2`, `f` is constant on conjugacy classes, and
`f g * f h = f (g * h) + f (g * h⁻¹)`; the traces of the representations of `π₁(M, x)` in `SL₂`
are such functions.  Then the product of the values `-f` over the core curves of a framed link
depends only on the class of the link in the Kauffman bracket skein module over `R` at `A = -1`
and extends to a linear map on this module (`Skein.exists_linearMap_traceLike`).

The product is an isotopy invariant since core curves are unique up to homotopy and reversal
(`Skein.FramedLink.exists_linkClass_prod`).  The skein relation is the trace identity of the
three states of a crossing (`Skein.Homotopy.IsCrossingCores.prod_add_prod_add_prod_eq_zero`), and
the relation of a trivial component holds because its core curve is null-homotopic
(`Skein.IsTrivialUnion.exists_hasCores`) and `-f 1 = -2`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **A trace-like function defines a linear map on the skein module at `A = -1`.**  Let `M` be
a connected oriented Hausdorff manifold and `f` a function on its fundamental group with values
in a commutative algebra over a commutative ring `R` such that `f 1 = 2`, `f` is constant on
conjugacy classes and `f g * f h = f (g * h) + f (g * h⁻¹)`.  There is a linear map on the
Kauffman bracket skein module of `M` over `R` at `A = -1` whose value on the class of a framed
link is the product of the values `-f` on elements represented by the core curves of the link,
for every family of core curves and every choice of representing elements. -/
theorem exists_linearMap_traceLike [T2Space M] [ConnectedSpace M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (x : M) {B : Type*} [CommRing B] [Algebra R B]
    (f : FundamentalGroup M x → B) (h1 : f 1 = 2) (hconj : ∀ g h, f (g * h * g⁻¹) = f h)
    (hrel : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹)) :
    ∃ T : SkeinModule o R (-1) →ₗ[R] B,
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          T (SkeinModule.mk o R (-1) L) = ∏ i, -f (γ i) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  have hinv : ∀ g, f g⁻¹ = f g := by
    intro g
    have h := hrel 1 g
    rw [h1, one_mul, one_mul] at h
    linear_combination -h
  obtain ⟨T, hT⟩ := FramedLink.exists_linkClass_prod (I := I) x (fun g => -f g)
    (fun a g => congrArg Neg.neg (hconj a g)) (fun g => congrArg Neg.neg (hinv g))
  refine ⟨SkeinModule.lift o R (-1) (fun L => T (SkeinModule.classOf L))
    (fun L L' hLL' => congrArg T (SkeinModule.classOf_eq_of_isotopic hLL')) ?_ ?_,
    fun k L c hc γ hγ => ?_⟩
  · -- the skein relation
    intro Lp L0 Li h
    obtain ⟨n, κ, φ, i₁, i₂, t₁, c₁, t₂, c₂, d, n₀, a, n₁, b, hst, hd, hLp, hL0, hLi, haV, hbV⟩ :=
      h.exists_isCrossingCores
    choose δ hδ using fun j => FundamentalGroup.exists_representsLoop x (d j)
    choose α hα using fun j => FundamentalGroup.exists_representsLoop x (a j)
    choose β hβ using fun j => FundamentalGroup.exists_representsLoop x (b j)
    have key := hst.prod_add_prod_add_prod_eq_zero hconj hinv hrel hd hδ hL0.injective
      (fun i j hij => hL0.disjoint_range hij) haV hα hLi.injective
      (fun i j hij => hLi.disjoint_range hij) hbV hβ
    have e := hT Lp n d δ hLp hδ
    have e₀ := hT L0 n₀ a α hL0 hα
    have e₁ := hT Li n₁ b β hLi hβ
    simp only [SkeinModule.classOf] at e e₀ e₁ ⊢
    rw [e, e₀, e₁]
    simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, neg_smul, one_smul]
    linear_combination key
  · -- a trivial component
    intro L L' h
    obtain ⟨k, c, hc⟩ := FramedLink.exists_hasCores L
    choose γ hγ using fun j => FundamentalGroup.exists_representsLoop x (c j)
    obtain ⟨c₀, hc₀, hc'⟩ := h.exists_hasCores hc
    have h0 : FundamentalGroup.RepresentsLoop (1 : FundamentalGroup M x) c₀ :=
      FundamentalGroup.representsLoop_one_iff.2 ⟨PathConnectedSpace.joined _ _, hc₀⟩
    have e := hT L' (k + 1) (Fin.cons c₀ c) (Fin.cons 1 γ) hc' (by
      intro i
      induction i using Fin.cases with
      | zero => simpa using h0
      | succ i => simpa using hγ i)
    have e' := hT L k c γ hc hγ
    simp only [SkeinModule.classOf] at e e' ⊢
    rw [e, e', Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, h1, Units.val_neg, Units.val_one, inv_neg, inv_one,
      mul_neg, mul_one, neg_neg]
    rw [add_smul, one_smul]
    ring
  · rw [SkeinModule.lift_mk]
    exact hT L k c γ hc hγ

end Skein
