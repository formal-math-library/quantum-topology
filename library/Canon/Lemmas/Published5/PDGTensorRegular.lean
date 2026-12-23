/-
The tensor product of a p-DG bimodule with the algebra.
-/
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Published5.PDGTensorBimodule

/-!
# Tensor products with the algebra

For a p-DG bimodule `X` over `A` and `B` the module `X ⊗_B B` over `A` is `X`
(`Published5.PDG.tensorRegularIso`), naturally in `X`.
-/

noncomputable section

open CategoryTheory MulOpposite

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- A map of bimodules as a map of left modules. -/
def leftMap {X Y : Bimodule A B} (μ : X ⟶ Y) : left X ⟶ left Y where
  toLinearMap :=
    { toFun := μ.toLinearMap
      map_add' := μ.toLinearMap.map_add
      map_smul' := fun a x => μ.toLinearMap.map_smul (inl A (opposite B) a) x }
  map_mem := μ.map_mem
  map_d := μ.map_d

variable (X : Bimodule A B)

/-- The morphism `X ⊗_B B → X` that takes `x ⊗ b` to `x b`. -/
def ractHom : tensor X (Mod.regular B) ⟶ left X :=
  tensorDesc ((actions X).rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap).flip
    (fun b x (c : B.carrier) => (smul_smul _ _ x).trans
      (congrArg (· • x) (map_mul (inr A (opposite B)) (op c) (op b)).symm))
    (fun a x (b : B.carrier) => (smul_smul _ _ x).trans
      ((congrArg (· • x) (inl_mul_inr (B := opposite B) a (op b)).symm).trans
        (smul_smul _ _ x).symm))
    (fun i j _ hx b hb => add_comm j i ▸
      X.smul_mem (inr_mem (show op b ∈ (opposite B).grading j from ⟨b, hb, rfl⟩)) hx)
    fun x (b : B.carrier) => (add_comm _ _).trans
      ((X.leibniz (inr A (opposite B) (op b)) x).trans
        (congrArg (· • x + _) (d_inr (B := opposite B) (op b)))).symm

/-- The morphism `X → X ⊗_B B` that takes `x` to `x ⊗ 1`. -/
def tmulOneHom : left X ⟶ tensor X (Mod.regular B) where
  toLinearMap :=
    { toFun := fun x : X.carrier => tmul X (Mod.regular B) x (1 : B.carrier)
      map_add' := fun x y : X.carrier => LinearMap.map_add₂ (tmul X (Mod.regular B)) x y _
      map_smul' := fun _ _ => rfl }
  map_mem i x hx := by
    have := tmul_mem (N := Mod.regular B) (X := X) hx B.isPDGAlgebra.graded.one_mem
    rwa [add_zero] at this
  map_d x := by
    have h : tmul X (Mod.regular B) x (B.d 1) = 0 := by
      rw [d_one]
      exact map_zero (tmul X (Mod.regular B) x)
    exact ((congrArg (tmul X (Mod.regular B) (X.d x) (1 : B.carrier) + ·) h).trans
      (add_zero _)).symm

/-- The tensor product `X ⊗_B B` is `X`. -/
def tensorRegularIso : tensor X (Mod.regular B) ≅ left X where
  hom := ractHom X
  inv := tmulOneHom X
  hom_inv_id := tensor_hom_ext fun x (b : B.carrier) =>
    (tmul_smul (N := Mod.regular B) b x (1 : B.carrier)).symm.trans
      (congrArg (tmul X (Mod.regular B) x) (mul_one b))
  inv_hom_id := Mod.hom_ext fun x : X.carrier =>
    (congrArg (· • x) (map_one (inr A (opposite B)))).trans (one_smul _ x)

variable {X} {Y : Bimodule A B}

/-- The isomorphism is natural in the bimodule. -/
theorem tensorRegularIso_naturality (μ : X ⟶ Y) :
    tensorHom μ (𝟙 (Mod.regular B)) ≫ (tensorRegularIso Y).hom =
      (tensorRegularIso X).hom ≫ leftMap μ :=
  tensor_hom_ext fun x (b : B.carrier) =>
    (μ.toLinearMap.map_smul (inr A (opposite B) (op b)) x).symm

end Published5.PDG
