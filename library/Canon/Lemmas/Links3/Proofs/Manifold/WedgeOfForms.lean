import Canon.Lemmas.Links3.Proofs.Manifold.GlobalForms
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Adjoint
import Canon.Manifold.Dolbeault

/-!
# The product of global forms

The proof of the Hodge-Riemann relations multiplies forms given by their coefficients.  This product
is the wedge product.  So the multiplication by a global form, as a map between the spaces of global
forms, is the official wedge product with this form on the glued manifold.

## Main results

* `Published3.Links.GluedAtlas.alternating_mul`: the product of two forms at a point.
* `Published3.Links.GluedAtlas.form_mulMap`: the multiplication by a global form.
-/

open HodgeRiemann Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.GluedAtlas

open CoordinateForms

/-- The value of a product of covectors is a signed sum over permutations. -/
theorem toForms_ιMulti {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W] (e : W ≃ₗ[ℝ] Module.Dual ℝ E) {p : ℕ}
    (a : Fin p → W) (v : Fin p → E) :
    ExteriorAlgebra.toForms e (ExteriorAlgebra.ιMulti ℝ p a) p v =
      Manifold.WedgeAlgebra.altSum (fun u => ∏ i, e (a i) (u i)) v := by
  rw [ExteriorAlgebra.toForms_apply, ExteriorAlgebra.formCoeff_ιMulti, Matrix.det_apply']
  rfl

/-- The product of the exterior algebra of the covectors is the wedge product. -/
theorem toForms_mul {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W] (e : W ≃ₗ[ℝ] Module.Dual ℝ E) {p q : ℕ}
    {x y : ExteriorAlgebra ℝ W} (hx : x ∈ ⋀[ℝ]^p W) (hy : y ∈ ⋀[ℝ]^q W) :
    ExteriorAlgebra.toForms e (x * y) (p + q) =
      Manifold.wedgeAt (ExteriorAlgebra.toForms e x p) (ExteriorAlgebra.toForms e y q) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx hy
  induction hx using Submodule.span_induction with
  | zero =>
    simpa using (Manifold.WedgeAlgebra.wedgeAt_smul_left (0 : ℝ) (0 : E [⋀^Fin p]→L[ℝ] ℝ)
      (ExteriorAlgebra.toForms e y q)).symm
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hx',
      Manifold.WedgeAlgebra.wedgeAt_add_left]
  | smul c x _ hx =>
    rw [smul_mul_assoc, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hx,
      Manifold.WedgeAlgebra.wedgeAt_smul_left]
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero =>
      simpa using (Manifold.WedgeAlgebra.wedgeAt_smul_right (0 : ℝ)
        (ExteriorAlgebra.toForms e (ExteriorAlgebra.ιMulti ℝ p a) p)
        (0 : E [⋀^Fin q]→L[ℝ] ℝ)).symm
    | add y y' _ _ hy hy' =>
      rw [mul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hy, hy',
        Manifold.WedgeAlgebra.wedgeAt_add_right]
    | smul c y _ hy =>
      rw [mul_smul_comm, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hy,
        Manifold.WedgeAlgebra.wedgeAt_smul_right]
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.WedgeAlgebra.wedgeAt_eq_altSum (c := 1) (d := 1)
        (fun u => (toForms_ιMulti e a u).trans (one_smul ℝ _).symm)
        (fun u => (toForms_ιMulti e b u).trans (one_smul ℝ _).symm),
        ExteriorAlgebra.ιMulti_mul_ιMulti, toForms_ιMulti]
      simp [Fin.prod_univ_add]

/-- **The product of two forms** at a point of `ℂ^d` is the wedge product of their alternating
forms. -/
theorem alternating_mul {d p q : ℕ} {f g : Form d} (hf : f ∈ Form.gr d p) (hg : g ∈ Form.gr d q) :
    alternating (p + q) (f * g) = Manifold.wedgeAt (alternating p f) (alternating q g) :=
  (congrArg (fun x => ExteriorAlgebra.toForms (covector d) x (p + q)) (Form.symm_mul f g)).trans
    (toForms_mul _ (Form.mem_gr_iff.1 hf) (Form.mem_gr_iff.1 hg))

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

/-- **The multiplication by a global form** `w` of degree `p`, from the global forms of degree `k`
to those of degree `p + k`, is the official wedge product with `w` on the glued manifold. -/
theorem form_mulMap (S : HodgeStar X) {p k : ℕ} {w : ι → (Fin d → ℂ) → Form d}
    (hw : w ∈ X.globalGr p) (a : S.Smooth k) :
    form (X := X) (S.toForm (p + k) (S.mulMap w hw rfl a)) (p + k) =
      Manifold.wedgeForms (form w p) (form (S.toForm k a) k) :=
  funext fun x => alternating_mul (hw.2 (index x) _) ((S.toForm_mem a).2 (index x) _)

end Published3.Links.GluedAtlas
