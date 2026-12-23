/-
At `A = -1` two framed links of a 3-manifold can be moved apart without changing their classes:
the product of disjoint union is defined on all pairs of classes.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.CoreHomotopy
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.Homotopy.Invariance
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.Stack
import Canon.Skein.UnionAlgebra

/-!
# The product of disjoint union at `A = -1`

The union of two framed links is a framed link only if they are disjoint.  In an oriented
3-manifold, at `A = -1` the class of a framed link depends only on the free homotopy classes of
its core curves, and every finite family of free homotopy classes is carried by a framed link.  Hence two framed links can be replaced by disjoint framed links with the same
classes, and a linear map which respects disjoint union is multiplicative for every product on
the skein module for which the product of disjoint links is their union.

## Main statements

* `Skein.SkeinModule.exists_mk_eq_mk_disjoint`: moving two framed links apart at `A = -1`.
* `Skein.SkeinModule.map_symm_mul_of_isUnionHom`: a linear map respecting disjoint union is
  multiplicative for the product of an algebra under disjoint union.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R]

/-- **Moving two links apart at `A = -1`.**  In an oriented 3-manifold, connected or not, any
two framed links have the same classes in the skein module at `A = -1` as two disjoint framed
links. -/
theorem SkeinModule.exists_mk_eq_mk_disjoint [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (L L' : FramedLink I M) :
    ∃ L₁ L₂ L'' : FramedLink I M,
      SkeinModule.mk o R (-1) L₁ = SkeinModule.mk o R (-1) L ∧
      SkeinModule.mk o R (-1) L₂ = SkeinModule.mk o R (-1) L' ∧
      Disjoint (L₁ : Set M) (L₂ : Set M) ∧ (L'' : Set M) = (L₁ : Set M) ∪ (L₂ : Set M) := by
  obtain ⟨L₁, L₂, L'', h₁, h₂, hd, hu⟩ := FramedLink.exists_hasHomotopicCores_disjoint hE L L'
  exact ⟨L₁, L₂, L'', (h₁.mk_eq o hE R).symm, (h₂.mk_eq o hE R).symm, hd, hu⟩

/-- **The product of disjoint union is unique at `A = -1`.**  Let `M` be an oriented
3-manifold and `e` an isomorphism making its skein module at `A = -1` an algebra `V` under
disjoint union.  A linear map `T` to a commutative algebra which respects disjoint union is
multiplicative for the product of `V` carried back to the skein module: `T` of the product of
two skeins is the product of their images. -/
theorem SkeinModule.map_symm_mul_of_isUnionHom [T2Space M]
    (hE : Module.finrank ℝ E = 3) {V : Type*} [CommRing V] [Algebra R V]
    {e : SkeinModule o R (-1) ≃ₗ[R] V} (he : SkeinModule.IsUnionAlgebra e)
    {W : Type*} [CommRing W] [Algebra R W] {T : SkeinModule o R (-1) →ₗ[R] W}
    (hT : SkeinModule.IsUnionHom T) (a b : SkeinModule o R (-1)) :
    T (e.symm (e a * e b)) = T a * T b := by
  have he2 := he.2
  simp only [LinearEquiv.coe_coe] at he2
  have hmk : ∀ L L' : FramedLink I M,
      T (e.symm (e (SkeinModule.mk o R (-1) L) * e (SkeinModule.mk o R (-1) L'))) =
        T (SkeinModule.mk o R (-1) L) * T (SkeinModule.mk o R (-1) L') := by
    intro L L'
    obtain ⟨L₁, L₂, L'', h₁, h₂, hd, hu⟩ := SkeinModule.exists_mk_eq_mk_disjoint o hE R L L'
    rw [← h₁, ← h₂, ← he2 L₁ L₂ L'' hd hu, e.symm_apply_apply, hT.2 L₁ L₂ L'' hd hu]
  refine SkeinModule.induction_on o R (-1)
    (p := fun a => T (e.symm (e a * e b)) = T a * T b) a (fun L => ?_)
    (fun a a' ha ha' => by rw [map_add, add_mul, map_add, map_add, ha, ha', map_add, add_mul])
    (fun r a ha => by rw [map_smul, smul_mul_assoc, map_smul, map_smul, ha, map_smul,
      smul_mul_assoc])
  refine SkeinModule.induction_on o R (-1)
    (p := fun b => T (e.symm (e (SkeinModule.mk o R (-1) L) * e b)) =
      T (SkeinModule.mk o R (-1) L) * T b) b (hmk L)
    (fun b b' hb hb' => by rw [map_add, mul_add, map_add, map_add, hb, hb', map_add, mul_add])
    (fun r b hb => by rw [map_smul, mul_smul_comm, map_smul, map_smul, hb, map_smul,
      mul_smul_comm])

end Skein
