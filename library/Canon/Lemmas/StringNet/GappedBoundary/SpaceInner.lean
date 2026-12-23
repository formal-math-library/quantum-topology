/-
The inner product of the space of a Levin-Wen model with boundary, by module traces.
-/
import Canon.Lemmas.StringNet.GappedBoundary.LoopAdjoint
import Canon.StringNet.GappedBoundary.Model.Space

/-!
# The inner product of the space, by module traces

For a unitary fusion category `C` and a unitary module category `M` the inner product of two spins
`ξ`, `η` at a vertex is `tr (η ≫ ξ†) / √(d_i d_j d_k)` for every module trace that gives the
labels dimensions proportional to their quantum dimensions.

* `StringNet.bulkSpinInner_inner`, `StringNet.boundarySpinInner_inner`: the inner products of the
  spins.
* `StringNet.SurfaceLattice.isAdjoint_siteMap`: adjoints site by site.
-/

universe v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open DaggerCategory
open PivotalCategoryB (scalarDim)
open scoped ComplexOrder TensorProduct

/-- The dimension of a simple object for a trace. -/
def traceDim {D : Type*} [Category D] [Preadditive D] [Linear ℂ D]
    (tr : ∀ m : D, (m ⟶ m) →ₗ[ℂ] ℂ) (i : SimpleClass D) : ℝ :=
  (tr i.out (𝟙 i.out)).re

/-- The weight of the spins with given dimensions of the three labels. -/
def spinWeight (a b c : ℝ) : ℝ :=
  (√a * √b * √c)⁻¹

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]

section Spins

/-- The trace of an endomorphism of a simple object. -/
private theorem tr_eq_endScalar {D : Type*} [Category D] [Preadditive D] [Linear ℂ D]
    [IsLocallyFinite ℂ D] (tr : ∀ m : D, (m ⟶ m) →ₗ[ℂ] ℂ) {S : D} [Simple S] (f : S ⟶ S) :
    tr S f = tr S (𝟙 S) * endScalar ℂ f := by
  conv_lhs => rw [← endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ S) f]
  rw [map_smul, smul_eq_mul, mul_comm]

variable {Λ : ModuleTrace ℂ C C}
  (hΛ : ∀ i : SimpleClass C, Λ.tr i.out (𝟙 i.out) = (‖scalarDim ℂ i.out‖ : ℂ))
  {Θ : ModuleTrace ℂ C M} (hΘ : ∃ r : ℝ, 0 < r ∧
    ∀ i : SimpleClass M, Θ.tr i.out (𝟙 i.out) = ((r * boundaryDim C i.out : ℝ) : ℂ))

include hΛ in
omit [DaggerCategory C] [IsCStarFusion C] in
/-- A trace with the quantum dimensions of the bulk labels is positive. -/
theorem bulkTrace_pos (i : SimpleClass C) : 0 < Λ.tr i.out (𝟙 i.out) := by
  rw [hΛ]
  exact Complex.zero_lt_real.2 (FurtherNotions.GappedBoundary.norm_scalarDim_pos i.out)

include hΘ in
/-- A trace with multiples of the quantum dimensions of the boundary labels is positive. -/
theorem boundaryTrace_pos (i : SimpleClass M) : 0 < Θ.tr i.out (𝟙 i.out) := by
  obtain ⟨r, hr, hΘ⟩ := hΘ
  rw [hΘ]
  exact Complex.zero_lt_real.2 (mul_pos hr (boundaryDim_pos i.out))

include hΛ in
/-- The inner product of two spins at a bulk vertex. -/
theorem bulkSpinInner_inner (split : Bool) (a b c : SimpleClass C)
    (ξ η : bulkSpin ℂ split a.out b.out c.out) :
    (bulkSpinInner split a.out b.out c.out).inner ξ η =
      (spinWeight (traceDim Λ.tr a) (traceDim Λ.tr b) (traceDim Λ.tr c) : ℂ) *
        bulkPairing Λ split ξ η := by
  have hC : IsLocallyFinite ℂ C :=
    ‹IsFusion ℂ C›.toIsMultifusion.toIsMultitensor.toIsLocallyFinite
  have hd : ∀ i : SimpleClass C, traceDim Λ.tr i = ‖scalarDim ℂ i.out‖ := fun i => by
    rw [traceDim, hΛ, Complex.ofReal_re]
  have h : ∀ f : a.out ⟶ a.out,
      ((‖scalarDim ℂ a.out‖ / √(‖scalarDim ℂ a.out‖ * ‖scalarDim ℂ b.out‖ * ‖scalarDim ℂ c.out‖) :
        ℝ) : ℂ) * endScalar ℂ f =
      (spinWeight (traceDim Λ.tr a) (traceDim Λ.tr b) (traceDim Λ.tr c) : ℂ) * Λ.tr a.out f :=
    fun f => by
      rw [tr_eq_endScalar Λ.tr, hΛ, hd, hd, hd, spinWeight, ← mul_assoc, ← Complex.ofReal_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), div_eq_inv_mul]
  cases split
  · refine (h _).trans (congrArg _ ((congrArg (fun f => Λ.tr a.out (dagger ξ ≫ f))
      (dagger_dagger (C := C) η)).trans (Λ.tr_comm (dagger ξ) η)))
  · exact h _

include hΛ hΘ in
/-- The inner product of two spins at a boundary vertex. -/
theorem boundarySpinInner_inner (split : Bool) (x : SimpleClass C) (m n : SimpleClass M)
    (ξ η : boundarySpin ℂ split x.out m.out n.out) :
    (boundarySpinInner split x.out m.out n.out).inner ξ η =
      (spinWeight (traceDim Λ.tr x) (traceDim Θ.tr m) (traceDim Θ.tr n) : ℂ) *
        boundaryPairing Θ split ξ η := by
  obtain ⟨r, hr, hΘ⟩ := hΘ
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite C
  have hd : traceDim Λ.tr x = ‖scalarDim ℂ x.out‖ := by rw [traceDim, hΛ, Complex.ofReal_re]
  have hd' : ∀ i : SimpleClass M, traceDim Θ.tr i = r * boundaryDim C i.out := fun i => by
    rw [traceDim, hΘ, Complex.ofReal_re]
  have h : ∀ (i : SimpleClass M) (f : i.out ⟶ i.out), ((boundaryDim C i.out /
        √(‖scalarDim ℂ x.out‖ * boundaryDim C m.out * boundaryDim C n.out) : ℝ) : ℂ) *
          endScalar ℂ f =
      (spinWeight (traceDim Λ.tr x) (traceDim Θ.tr m) (traceDim Θ.tr n) : ℂ) * Θ.tr i.out f :=
    fun i f => by
      have hm := boundaryDim_pos (C := C) m.out
      have hn := boundaryDim_pos (C := C) n.out
      have hx := FurtherNotions.GappedBoundary.norm_scalarDim_pos x.out
      rw [tr_eq_endScalar Θ.tr, hΘ, hd, hd', hd', spinWeight, ← mul_assoc, ← Complex.ofReal_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hr.le,
        Real.sqrt_mul hr.le]
      congr 2
      have hm' := Real.sqrt_pos.2 hm
      have hn' := Real.sqrt_pos.2 hn
      have hx' := Real.sqrt_pos.2 hx
      have hr' := Real.sqrt_pos.2 hr
      field_simp
      rw [Real.sq_sqrt hr.le]
  cases split
  · refine (h n _).trans (congrArg _ ((congrArg (fun f => Θ.tr n.out (dagger ξ ≫ f))
      (dagger_dagger (C := M) η)).trans (Θ.tr_comm (dagger ξ) η)))
  · exact h m _

end Spins

namespace SurfaceLattice

variable {V W E : Type*} (L : SurfaceLattice V W E)

/-- The adjoint of an operator made of an operator on every edge and every vertex. -/
theorem isAdjoint_siteMap [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]
    {fE gE : E → Module.End ℂ (SimpleClass C → ℂ)} {fW gW : W → Module.End ℂ (SimpleClass M → ℂ)}
    {fV gV : ∀ v, Module.End ℂ (L.BulkSite ℂ C v)}
    {fB gB : ∀ w, Module.End ℂ (L.BoundarySite ℂ C M w)}
    (hE : ∀ e, (InnerProductSpace.Core.pi fun _ : SimpleClass C => .scalar ℂ).IsAdjoint (fE e)
      (gE e))
    (hW : ∀ w, (InnerProductSpace.Core.pi fun _ : SimpleClass M => .scalar ℂ).IsAdjoint (fW w)
      (gW w))
    (hV : ∀ v, (InnerProductSpace.Core.pi fun t : Fin 3 → SimpleClass C =>
      bulkSpinInner (L.split v) (t 0).out (t 1).out (t 2).out).IsAdjoint (fV v) (gV v))
    (hB : ∀ w, (InnerProductSpace.Core.pi fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
      boundarySpinInner (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out).IsAdjoint (fB w) (gB w)) :
    (L.spaceInner (C := C) (M := M)).IsAdjoint (L.siteMap ℂ C M fE fW fV fB)
      (L.siteMap ℂ C M gE gW gV gB) := by
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite E
  have hC := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have hM := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  obtain rfl := Subsingleton.elim ‹Fintype (SimpleClass C)› (@Fintype.ofFinite _ hC)
  obtain rfl := Subsingleton.elim ‹Fintype (SimpleClass M)› (@Fintype.ofFinite _ hM)
  exact .tensor (.tensor (.piTensor hE) (.piTensor hW)) (.tensor (.piTensor hV) (.piTensor hB))

end SurfaceLattice

end StringNet
