/-
The skein algebra of the fundamental group inside an algebra under disjoint union, and the
polynomial algebra on the free homotopy classes of unoriented loops.
-/
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.UnionProduct
import Canon.Skein.UnionAlgebra
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Knots of words in an algebra under disjoint union

Let `M` be a connected oriented 3-manifold and `e` a linear isomorphism making its skein module
at `A = -1` a commutative algebra `V` under disjoint union.

* The class `[g]` of an element of a group in the skein algebra of the group depends only on the
  class of `g` under inversion and conjugation
  (`CharacterVariety.GroupSkeinAlgebra.ofClass`).
* The skein algebra of `π₁(M, x)` maps to `V` by a homomorphism of algebras which sends the
  product of the classes `-[γ i]` to the image of a framed link whose core curves are
  represented by the `γ i` (`Skein.SkeinModule.exists_algHom_groupSkeinAlgebra`).
* Hence the polynomial algebra with one indeterminate for each class of `π₁(M, x)` under
  inversion and conjugation maps to `V` by a homomorphism of algebras which sends the
  indeterminate of the class of `g` to minus the image of a framed knot whose core curve is
  represented by `g` (`Skein.SkeinModule.exists_algHom_X_eq_neg`), and a product of `k`
  indeterminates to `(-1) ^ k` times the image of a framed link
  (`Skein.SkeinModule.exists_algHom_prod_X_eq`).
-/

open scoped Manifold ContDiff

namespace CharacterVariety.GroupSkeinAlgebra

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- The class in the skein algebra of a group of a class of elements under inversion and
conjugation: the class `[g]` of any of its elements `g`. -/
noncomputable def ofClass (w : Quot fun a b : G => b = a⁻¹ ∨ IsConj a b) :
    GroupSkeinAlgebra R G :=
  Quot.lift (of R) (fun a b hab => by
    rcases hab with rfl | ⟨c, hc⟩
    · exact (of_inv a).symm
    · rw [← of_conj a (c : G), hc.eq, mul_assoc, mul_inv_cancel, mul_one]) w

/-- The class of the class of `g` is `[g]`. -/
theorem ofClass_mk (g : G) : ofClass R (Quot.mk _ g) = of R g :=
  rfl

end CharacterVariety.GroupSkeinAlgebra

namespace Skein

open CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M] {o : Manifold.Orientation I M}
  {V : Type*} [CommRing V] [Algebra ℂ V] {e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] V}

/-- **The skein algebra of the fundamental group in an algebra under disjoint union.**  Let `M`
be a connected oriented 3-manifold and `e` a linear isomorphism making its skein module at
`A = -1` an algebra `V` under disjoint union.  There is a bijective homomorphism of algebras
from the skein algebra of `π₁(M, x)` to `V` which sends the product of the classes `-[γ i]` to
the image of any framed link whose core curves are represented by the `γ i`. -/
theorem SkeinModule.exists_algHom_groupSkeinAlgebra (hE : Module.finrank ℝ E = 3)
    (he : SkeinModule.IsUnionAlgebra e) (x : M) :
    ∃ T : GroupSkeinAlgebra ℂ (FundamentalGroup M x) →ₐ[ℂ] V, Function.Bijective T ∧
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          T (∏ i, -GroupSkeinAlgebra.of ℂ (γ i)) = e (SkeinModule.mk o ℂ (-1) L) := by
  obtain ⟨e₀, he₀⟩ := exists_linearEquiv_groupSkeinAlgebra o hE x
  have hu₀ : SkeinModule.IsUnionAlgebra e₀ :=
    SkeinModule.isUnionAlgebra_of_forall_eq_prod x (fun g => -GroupSkeinAlgebra.of ℂ g) he₀
  have h1 : e₀ (SkeinModule.mk o ℂ (-1) ∅) = 1 := hu₀.1
  have he1 : e (SkeinModule.mk o ℂ (-1) ∅) = 1 := he.1
  refine ⟨AlgHom.ofLinearMap ((e : SkeinModule o ℂ (-1) →ₗ[ℂ] V) ∘ₗ
      (e₀.symm : GroupSkeinAlgebra ℂ (FundamentalGroup M x) →ₗ[ℂ] SkeinModule o ℂ (-1))) ?_ ?_,
    (e₀.symm.trans e).bijective, fun k L c hc γ hγ => ?_⟩
  · show e (e₀.symm 1) = 1
    rw [← h1, e₀.symm_apply_apply, he1]
  · intro u v
    show e (e₀.symm (u * v)) = e (e₀.symm u) * e (e₀.symm v)
    have h := SkeinModule.map_symm_mul_of_isUnionHom hE hu₀ he (e₀.symm u) (e₀.symm v)
    rwa [e₀.apply_symm_apply, e₀.apply_symm_apply] at h
  · show e (e₀.symm (∏ i, -GroupSkeinAlgebra.of ℂ (γ i))) = _
    rw [← he₀ k L c hc γ hγ, e₀.symm_apply_apply]

/-- **Monomials to links.**  Let `M` be a connected oriented 3-manifold and `e` a linear
isomorphism making its skein module at `A = -1` an algebra `V` under disjoint union.  There is
a homomorphism of algebras to `V` from the polynomial algebra with one indeterminate for each
class of elements of `π₁(M, x)` under inversion and conjugation which sends the product of the
indeterminates of the classes of `γ 0, …, γ (k - 1)` to `(-1) ^ k` times the image of any framed
link whose core curves are represented by the `γ i`. -/
theorem SkeinModule.exists_algHom_prod_X_eq (hE : Module.finrank ℝ E = 3)
    (he : SkeinModule.IsUnionAlgebra e) (x : M) :
    ∃ Ψ : MvPolynomial (Quot fun a b : FundamentalGroup M x => b = a⁻¹ ∨ IsConj a b) ℂ →ₐ[ℂ] V,
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          Ψ (∏ i, MvPolynomial.X (Quot.mk _ (γ i))) =
            (-1 : ℂ) ^ k • e (SkeinModule.mk o ℂ (-1) L) := by
  obtain ⟨T, -, hT⟩ := SkeinModule.exists_algHom_groupSkeinAlgebra hE he x
  refine ⟨T.comp (MvPolynomial.aeval (GroupSkeinAlgebra.ofClass ℂ)),
    fun k L c hc γ hγ => ?_⟩
  have h := hT k L c hc γ hγ
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, map_mul, map_pow, map_neg, map_one,
    map_prod] at h
  rw [map_prod, ← h, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, GroupSkeinAlgebra.ofClass_mk]

/-- **Indeterminates to knots.**  Let `M` be a connected oriented 3-manifold and `e` a linear
isomorphism making its skein module at `A = -1` an algebra `V` under disjoint union.  There is
a homomorphism of algebras to `V` from the polynomial algebra with one indeterminate for each
class of elements of `π₁(M, x)` under inversion and conjugation which sends the indeterminate of
the class of `g` to minus the image of any framed knot whose core curve is represented by
`g`. -/
theorem SkeinModule.exists_algHom_X_eq_neg (hE : Module.finrank ℝ E = 3)
    (he : SkeinModule.IsUnionAlgebra e) (x : M) :
    ∃ Ψ : MvPolynomial (Quot fun a b : FundamentalGroup M x => b = a⁻¹ ∨ IsConj a b) ℂ →ₐ[ℂ] V,
      ∀ (K : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
        (K.HasCores fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop g c →
          Ψ (MvPolynomial.X (Quot.mk _ g)) = -e (SkeinModule.mk o ℂ (-1) K) := by
  obtain ⟨Ψ, hΨ⟩ := SkeinModule.exists_algHom_prod_X_eq hE he x
  refine ⟨Ψ, fun K c g hK hg => ?_⟩
  have h := hΨ 1 K (fun _ => c) hK (fun _ => g) fun _ => hg
  rwa [Fin.prod_univ_one, pow_one, neg_smul, one_smul] at h

/-- In a connected 3-manifold every element of the fundamental group is represented by the core
curve of a framed knot. -/
theorem FramedLink.exists_hasCores_representsLoop (hE : Module.finrank ℝ E = 3) (x : M)
    (g : FundamentalGroup M x) :
    ∃ (K : FramedLink I M) (c : C(Circle, M)), (K.HasCores fun _ : Fin 1 => c) ∧
      FundamentalGroup.RepresentsLoop g c := by
  obtain ⟨K, c, hK, hc⟩ := Homotopy.exists_hasCores_representsLoop (I := I) hE x fun _ : Fin 1 => g
  refine ⟨K, c 0, ?_, hc 0⟩
  have h : c = fun _ : Fin 1 => c 0 := funext fun i => by rw [Fin.eq_zero i]
  rwa [h] at hK

end Skein
