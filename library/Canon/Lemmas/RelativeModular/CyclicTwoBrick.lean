/-
Representations of the group of order two over the field with two elements.
-/
import Canon.ModifiedTrace
import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

/-!
# Representations with scalar endomorphisms of the group of order two in characteristic two

Over the field with two elements every representation of the group of order two whose
endomorphisms are the scalars is the trivial one, and the regular representation is no direct
sum of such representations.

## Main results

* `RelativeModular.CyclicTwo.nonempty_iso_unit`: a representation with scalar endomorphisms is
  isomorphic to the unit object.
* `RelativeModular.CyclicTwo.not_exists_bicone_regular`: the regular representation is not a
  direct sum of representations with scalar endomorphisms.
-/

namespace RelativeModular.CyclicTwo

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

/-- The group algebra over `ℤ/2` of the group of order two. -/
abbrev Alg : Type := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))

/-- The representations of the group of order two over `ℤ/2`. -/
abbrev Rep : Type 1 := Hopf.FDRep (ZMod 2) Alg

/-- The generator of the group as an element of the group algebra. -/
abbrev gen : Alg := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The regular representation. -/
abbrev regular : Rep where
  V := Alg
  ρ := Algebra.lmul (ZMod 2) Alg

/-- The action of an element of the commutative group algebra is an endomorphism. -/
def act (M : Rep) (a : Alg) : M ⟶ M :=
  ⟨M.ρ a, fun b => by rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul,
    ← map_mul, mul_comm]⟩

/-- The generator acts by the identity on a representation with scalar endomorphisms. -/
theorem rho_gen_of_isSimple {M : Rep} (h : ModifiedTrace.IsSimple (ZMod 2) M) :
    M.ρ gen = LinearMap.id := by
  obtain ⟨c, hc⟩ := h.2 (act M gen)
  have h2 : gen * gen = (1 : Alg) := by
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.one_def]
    rfl
  have hcc : (c * c) • 𝟙 M = (1 : ZMod 2) • 𝟙 M := by
    refine Hopf.FDRep.hom_ext ?_
    have hc' : c • LinearMap.id = M.ρ gen := congrArg Subtype.val hc
    show (c * c) • LinearMap.id = (1 : ZMod 2) • (LinearMap.id : M.V →ₗ[ZMod 2] M.V)
    rw [one_smul, mul_smul, hc']
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.smul_apply, ← map_smul, show c • v = M.ρ gen v from LinearMap.congr_fun hc' v,
      ← Module.End.mul_apply, ← map_mul, h2, map_one]
    rfl
  have hone : c = 1 := (by decide : ∀ x : ZMod 2, x * x = 1 → x = 1) c (h.1 hcc)
  subst hone
  exact (congrArg Subtype.val hc).symm.trans (one_smul _ _)

/-- A representation with scalar endomorphisms is isomorphic to the trivial one. -/
theorem nonempty_iso_unit {M : Rep} (h : ModifiedTrace.IsSimple (ZMod 2) M) :
    Nonempty (M ≅ 𝟙_ Rep) := by
  have hρ : ∀ (g : Multiplicative (ZMod 2)) (r : ZMod 2),
      M.ρ (MonoidAlgebra.single g r) = r • LinearMap.id := fun g r => by
    rw [show MonoidAlgebra.single g r = r • (MonoidAlgebra.single g 1 : Alg) by simp, map_smul]
    congr 1
    rcases (by decide : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1) g with
      rfl | rfl
    · rw [← MonoidAlgebra.one_def, map_one]; rfl
    · exact rho_gen_of_isSimple h
  have hρ' : ∀ a : Alg, M.ρ a = Bialgebra.counitAlgHom (ZMod 2) Alg a • LinearMap.id := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
    | single g r => rw [hρ]; simp
  have hall : ∀ T : M.V →ₗ[ZMod 2] M.V, ∃ c : ZMod 2, c • LinearMap.id = T := fun T => by
    obtain ⟨c, hc⟩ := h.2 (⟨T, fun a => by rw [hρ' a]; simp [LinearMap.comp_smul,
      LinearMap.smul_comp]⟩ : M ⟶ M)
    exact ⟨c, congrArg Subtype.val hc⟩
  have hinj : Function.Injective fun c : ZMod 2 =>
      c • (LinearMap.id : M.V →ₗ[ZMod 2] M.V) := fun a b hab =>
    h.1 (Hopf.FDRep.hom_ext (hab : _))
  have hone : Module.finrank (ZMod 2) M.V = 1 := by
    have he := (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton (ZMod 2) (M.V →ₗ[ZMod 2] M.V) LinearMap.id)
      ⟨hinj, hall⟩).finrank_eq
    rw [Module.finrank_self, Module.finrank_linearMap] at he
    exact Nat.eq_one_of_mul_eq_one_left he.symm
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (hone.trans (Module.finrank_self (ZMod 2)).symm)
  refine ⟨Hopf.FDRep.isoOfLinearEquiv (N := 𝟙_ Rep) e fun a => LinearMap.ext fun v => ?_⟩
  rw [hρ']
  show e (Bialgebra.counitAlgHom (ZMod 2) Alg a • v) =
    Bialgebra.counitAlgHom (ZMod 2) Alg a * e v
  rw [map_smul, smul_eq_mul]

/-- The regular representation is not a direct sum of representations with scalar
endomorphisms. -/
theorem not_exists_bicone_regular :
    ¬∃ (n : ℕ) (W : Fin n → Rep) (b : Bicone W), b.pt = regular ∧ Nonempty b.IsBilimit ∧
      ∀ i, ModifiedTrace.IsSimple (ZMod 2) (W i) := by
  rintro ⟨n, W, b, hb, ⟨hl⟩, hW⟩
  -- every vector of the sum is a sum of images of fixed vectors, so it is fixed by the generator
  have hfix : ∀ v : b.pt.V, b.pt.ρ gen v = v := by
    intro v
    let S : (b.pt ⟶ b.pt) →+ b.pt.V :=
      { toFun := fun f => f.1 v, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hv : v = ∑ i, (b.ι i).1 ((b.π i).1 v) :=
      (congrArg S (IsBilimit.total hl)).symm.trans (map_sum S _ _)
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := LinearMap.congr_fun ((b.ι i).2 gen) ((b.π i).1 v)
    rw [rho_gen_of_isSimple (hW i)] at hc
    exact hc.symm
  rw [hb] at hfix
  have h1 : gen * (1 : Alg) = 1 := hfix (1 : Alg)
  rw [mul_one, MonoidAlgebra.one_def] at h1
  exact absurd (MonoidAlgebra.single_left_injective one_ne_zero h1) (by decide)

end

end RelativeModular.CyclicTwo
