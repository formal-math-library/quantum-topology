/-
Standard forms of anti-isomorphic von Neumann algebras.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule

/-!
# Standard forms and antiisomorphisms

An antiisomorphism of von Neumann algebras carries a standard form of its target back to one of its
source: the space is the same and the two actions are exchanged.

## Main definitions

* `Supplements.standardFormOfAnti`
-/

universe u

open VonNeumannAlgebra

noncomputable section

namespace Supplements

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
  {N : VonNeumannAlgebra K} (S : StandardForm N) (θ : M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra)

/-- The two actions commute. -/
theorem rep_mul_right (x y : N.toStarSubalgebra) :
    S.rep x * (S.right y).unop = (S.right y).unop * S.rep x :=
  S.toBimodule.left_right_comm x y

open Filter Topology in
/-- A normal map after a normal antihomomorphism is normal. -/
theorem isNormalMap_comp {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {f : N.toStarSubalgebra → (L →L[ℂ] L)} (hf : IsNormalMap f)
    {g : M.toStarSubalgebra → N.toStarSubalgebra} (hg : IsNormalMap fun x ↦ (g x : K →L[ℂ] K)) :
    IsNormalMap fun x ↦ f (g x) :=
  ⟨fun x ↦ (hf.1 _).trans (hg.1 x), fun x hx ↦ (hf.2 (g x) ((hg.1 x).trans hx)).comp <|
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (hg.2 x hx), tendsto_principal.2 <| mem_inf_of_right <|
      mem_principal.2 fun y hy ↦ (hg.1 y).trans hy⟩⟩

/-- The right action is faithful. -/
theorem right_injective : Function.Injective fun y ↦ (S.right y).unop := fun x y h ↦ by
  refine star_injective (S.rep_injective (ContinuousLinearMap.ext fun ξ ↦ S.J.injective ?_))
  have h' := congr($h (S.J ξ))
  simpa only [S.right_apply, S.J_J] using h'

/-- The operators of the right action. -/
theorem range_right : Set.range (fun y ↦ (S.right y).unop) = Set.centralizer (Set.range S.rep) :=
  Set.ext fun z ↦ (S.mem_commutant z).symm

/-- **The standard form carried back along an antiisomorphism**, with the two actions exchanged. -/
def standardFormOfAnti (h1 : θ 1 = 1) (hstar : ∀ x, θ (star x) = star (θ x))
    (hmul : ∀ x y, θ (x * y) = θ y * θ x) (hθ : Function.Bijective θ)
    (hn : IsNormalMap fun x ↦ (θ x : K →L[ℂ] K)) : StandardForm M where
  space := S.space
  rep :=
    { toFun x := (S.right (θ x)).unop
      map_one' := by simp [h1]
      map_mul' x y := by simp [hmul]
      map_zero' := by simp
      map_add' x y := by simp
      commutes' c := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h1, map_smul,
          map_one, MulOpposite.unop_smul, MulOpposite.unop_one]
      map_star' x := by rw [hstar, map_star, MulOpposite.unop_star] }
  rep_injective := (right_injective S).comp hθ.1
  rep_normal := isNormalMap_comp S.right_normal hn
  mem_range_rep z hz := by
    have h : Set.range (fun x ↦ (S.right (θ x)).unop) = Set.centralizer (Set.range S.rep) :=
      (hθ.2.range_comp fun y ↦ (S.right y).unop).trans (range_right S)
    change z ∈ Set.centralizer (Set.centralizer (Set.range fun x ↦ (S.right (θ x)).unop)) at hz
    change z ∈ Set.range fun x ↦ (S.right (θ x)).unop
    rwa [h, Set.centralizer_centralizer_centralizer, ← h] at hz
  J := S.J
  J_J := S.J_J
  cone := S.cone
  cone_eq := S.cone_eq
  right :=
    { toFun x := .op (S.rep (θ x))
      map_one' := by simp [h1]
      map_mul' x y := by simp [hmul]
      map_zero' := by simp
      map_add' x y := by simp
      commutes' c := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h1, map_smul,
          map_one, MulOpposite.op_smul, MulOpposite.op_one]
      map_star' x := by rw [hstar, map_star, MulOpposite.op_star] }
  right_apply y ξ := by
    change S.rep (θ y) ξ = S.J ((S.right (θ (star y))).unop (S.J ξ))
    rw [S.right_apply, hstar, star_star, S.J_J, S.J_J]
  right_normal := isNormalMap_comp S.rep_normal hn
  mem_commutant z := by
    have h : Set.range (fun x ↦ (S.right (θ x)).unop) = Set.centralizer (Set.range S.rep) :=
      (hθ.2.range_comp fun y ↦ (S.right y).unop).trans (range_right S)
    change z ∈ Set.centralizer (Set.range fun x ↦ (S.right (θ x)).unop) ↔ ∃ y, S.rep (θ y) = z
    rw [h]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := S.mem_range_rep z hz
      exact (hθ.2 y).imp fun x hx ↦ congrArg S.rep hx
    · rintro ⟨y, rfl⟩
      exact Set.subset_centralizer_centralizer ⟨θ y, rfl⟩
  right_of_mem_center c hc := by
    change S.rep (θ c) = (S.right (θ c)).unop
    refine (S.right_of_mem_center (θ c) (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg ↦ ?_)).symm
    obtain ⟨x, hx⟩ := hθ.2 ⟨g, hg⟩
    have h : c * x = x * c :=
      Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hc x x.2).symm
    have h' : θ x * θ c = θ c * θ x := by rw [← hmul, ← hmul, h]
    rw [hx] at h'
    exact congrArg Subtype.val h'
  J_of_mem_cone := S.J_of_mem_cone
  mul_right_mem_cone a ξ hξ := by
    change (S.right (θ a)).unop (S.rep (θ (star a)) ξ) ∈ S.cone
    have h := S.mul_right_mem_cone (θ (star a)) ξ hξ
    rw [hstar, star_star] at h
    rw [hstar]
    exact congr($(rep_mul_right S (star (θ a)) (θ a)) ξ) ▸ h

end Supplements

end
