/-
The triple index of subspaces carried by a linear map whose kernel lies in the third subspace.
-/
import Canon.LinearAlgebra.WallTripleIndex
import Canon.Lemmas.Goeritz.Signature

/-!
# Wall's triple index of images

If a linear map `φ` preserves the forms and its kernel lies in `C`, the triple index of `A`, `B`,
`C` is that of their images: a solution of the images lifts to a solution, and the form does not
change.
-/

noncomputable section

open QuadraticMap

namespace FarTopology.ConformalBlocks.FrameCocycle

open LinearMap.BilinForm

variable {W W' : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [AddCommGroup W']
  [Module ℝ W']

/-- **Wall's triple index of images.** -/
theorem wallTripleIndex_eq_of_ker_le {ω : LinearMap.BilinForm ℝ W}
    {ω' : LinearMap.BilinForm ℝ W'} (φ : W →ₗ[ℝ] W') (h : ∀ x y, ω' (φ x) (φ y) = ω x y)
    {A B C : Submodule ℝ W} {A' B' C' : Submodule ℝ W'} (eA : A.map φ = A') (eB : B.map φ = B')
    (eC : C.map φ = C') (hker : LinearMap.ker φ ≤ C) (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    (hA' : ∀ x ∈ A', ∀ y ∈ A', ω' x y = 0) (hB' : ∀ x ∈ B', ∀ y ∈ B', ω' x y = 0)
    (hC' : ∀ x ∈ C', ∀ y ∈ C', ω' x y = 0) :
    wallTripleIndex ω hA hB hC = wallTripleIndex ω' hA' hB' hC' := by
  subst eA eB eC
  let g : wallSolutions A B C →ₗ[ℝ] wallSolutions (A.map φ) (B.map φ) (C.map φ) :=
    ((φ.prodMap φ).domRestrict (wallSolutions A B C)).codRestrict _ fun p => by
      obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 p.2
      refine mem_wallSolutions.2 ⟨Submodule.mem_map_of_mem ha, Submodule.mem_map_of_mem hb, ?_⟩
      show φ (p : W × W).1 + φ (p : W × W).2 ∈ C.map φ
      rw [← map_add]
      exact Submodule.mem_map_of_mem hc
  have hg : Function.Surjective (wallClass (A.map φ) (B.map φ) (C.map φ) ∘ₗ g) := by
    intro u
    obtain ⟨p, rfl⟩ := wallClass_surjective _ _ _ u
    obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩, ⟨c, hc, ec⟩⟩ := mem_wallSolutions.1 p.2
    have hab : a + b - c ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, map_add, ea, eb, ec, sub_self]
    have habC : a + b ∈ C := by simpa using C.add_mem (hker hab) hc
    refine ⟨⟨(a, b), mem_wallSolutions.2 ⟨ha, hb, habC⟩⟩, ?_⟩
    exact congrArg (wallClass _ _ _) (Subtype.ext (Prod.ext ea eb))
  have e : (wallForm ω' hA' hB' hC').toQuadraticMap.comp
      (wallClass (A.map φ) (B.map φ) (C.map φ) ∘ₗ g) =
      (wallForm ω hA hB hC).toQuadraticMap.comp (wallClass A B C) := by
    ext p
    show wallForm ω' hA' hB' hC' (wallClass _ _ _ (g p)) (wallClass _ _ _ (g p)) =
      wallForm ω hA hB hC (wallClass A B C p) (wallClass A B C p)
    rw [wallForm_wallClass, wallForm_wallClass]
    exact h _ _
  unfold wallTripleIndex
  rw [← Goeritz.sigPos_comp_of_surjective _ _ (wallClass_surjective A B C),
    ← Goeritz.sigNeg_comp_of_surjective _ _ (wallClass_surjective A B C), ← e,
    Goeritz.sigPos_comp_of_surjective _ _ hg, Goeritz.sigNeg_comp_of_surjective _ _ hg]

end FarTopology.ConformalBlocks.FrameCocycle
