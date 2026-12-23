/-
Coordinates by periods from a basis of the real cohomology.
-/
import Canon.Lemmas.RelativeCohomology.RealClass
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.TorsionGluing

/-!
# Coordinates by periods from a basis of the real cohomology

An integral relative class has coordinates in a basis of the real relative cohomology.  When the
columns of cochains on the faces of a triangulation have, on every relative simplicial cycle, the
values of the basis classes, these coordinates are periods
(`TriangulationB.hasPeriodCoordinates_realClass`).  A coboundary has value zero on every relative
cycle (`TriangulationB.sum_mulVec_constCoboundary_eq_zero`), so cochains cohomologous to periods
will do.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Matrix
open Gauge.IsReidemeisterTorsion (Face constCoboundary)

noncomputable section

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)
  {F : Finset (Finset (Fin T.numVertices))} (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces)
  (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F)

include hF hup in
/-- A simplex in `F` does not lie in the union of the simplices outside `F`. -/
theorem not_forall_toMap_mem_outsideUnion {q : ℕ} (a : Face F q) :
    ¬∀ x, SingularSimplex.toMap (T.faceSimplex hF q a).toSSet x ∈ T.outsideUnion F := by
  intro h
  set t := T.faceSimplex hF q a
  have hb : T.barycentre t.1 t.2.1 ∈ T.outsideUnion F := by
    rw [← t.toSingular_barycenter]
    exact h stdSimplex.barycenter
  obtain ⟨s, hs, y, hy, hyb⟩ := Set.mem_iUnion₂.1 hb
  obtain rfl : y = T.barycentreCoord t.1 t.2.1 := T.toHomeomorph.injective hyb
  refine hs.2 (hup t.1 a.2.1 s hs.1 fun i hi => ?_)
  refine AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hy ?_
  change (if i ∈ t.1 then ((t.1.card : ℝ))⁻¹ else 0) ≠ 0
  rw [if_pos hi]
  exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, hi⟩).ne')

include hup in
/-- **A coboundary has value zero on the relative cycles.** -/
theorem sum_mulVec_constCoboundary_eq_zero {q : ℕ} (c : Face F (q - 1) × Fin 1 → ℝ)
    {a : Face F q →₀ ℤ} (ha : T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q) :
    a.sum (fun s m => (m : ℝ) * (constCoboundary F ℝ q (q - 1) *ᵥ c) (s, 0)) = 0 := by
  classical
  cases q with
  | zero =>
    rw [Gauge.IsReidemeisterTorsion.constCoboundary_eq_zero (by omega)]
    simp
  | succ p =>
    let η : singularCochain X ℝ p := fun σ =>
      if h : ∃ s : Face F p, (T.faceSimplex hF p s).toSSet = σ then c (h.choose, 0) else 0
    have hη : η ∈ relativeCochains ℝ X ℝ (T.outsideUnion F) p := by
      refine mem_relativeCochains_iff_forall.2 fun σ hσ => dif_neg ?_
      rintro ⟨s, rfl⟩
      exact T.not_forall_toMap_mem_outsideUnion hF hup s hσ
    have hres : T.restrictFaces hF ℝ p η = c := funext fun b => by
      have h : ∃ s : Face F p, (T.faceSimplex hF p s).toSSet = (T.faceSimplex hF p b.1).toSSet :=
        ⟨b.1, rfl⟩
      refine (dif_pos h).trans (congrArg c (Prod.ext ?_ (Subsingleton.elim _ _)))
      exact T.faceSimplex_injective hF p (Simplex.injective_toSSet h.choose_spec)
    have hval : Finsupp.linearCombination ℤ (singularCoboundary ℝ X ℝ p η)
        (T.faceChain hF (p + 1) a) = 0 :=
      (linearCombination_singularCoboundary_eq p η _).trans
        (linearCombination_eq_zero_of_mem_relativeCochains (n := p) hη
          (mem_relativeCycles (k := p + 1).1 ha))
    have hmv : constCoboundary F ℝ (p + 1) (p + 1 - 1) *ᵥ c =
        T.restrictFaces hF ℝ (p + 1) (singularCoboundary ℝ X ℝ p η) := by
      rw [← T.mulVec_constCoboundary_restrictFaces hF hη, hres]
      rfl
    rw [hmv]
    simp only [faceChain, toSingularChain, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.linearCombination_apply, zsmul_eq_mul] at hval
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring,
      Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring] at hval
    exact hval

/-- **The coordinates in a basis of the real cohomology are periods** for cochains whose columns
have on the relative simplicial cycles the values of the basis classes. -/
theorem hasPeriodCoordinates_realClass {k : ℕ → ℕ}
    (Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (k q)) ℝ) {ι : ℕ → Type} [∀ q, Fintype (ι q)]
    (e : ∀ q, Fin (k q) ≃ ι q)
    (b : ∀ q, Module.Basis (ι q) ℝ (relativeCohomology ℝ X ℝ (T.outsideUnion F) q))
    (hZ : ∀ q (i : Fin (k q)) (a : Face F q →₀ ℤ)
      (ha : T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q),
        a.sum (fun s m => (m : ℝ) * Z q (s, 0) i) =
          relativeCohomology.evalChain ℝ ℝ (T.faceChain hF q a) ha (b q (e q i))) :
    T.HasPeriodCoordinates hF Z e fun q =>
      (b q).equivFun.toLinearMap.toAddMonoidHom.toIntLinearMap ∘ₗ
        realClass X (T.outsideUnion F) q := by
  intro q φ a ha
  rw [← evalChain_realClass ha φ]
  conv_lhs => rw [← (b q).sum_equivFun (realClass X _ q (Submodule.Quotient.mk φ))]
  simp only [map_sum, map_smul, smul_eq_mul, Finsupp.sum, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm, ← (e q).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hZ q i a ha, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (b q).equivFun _ (e q i) * _ = _
  simp only [LinearMap.comp_apply, Function.comp_apply]
  change _ = (a s : ℝ) * (Z q (s, 0) i * (b q).equivFun _ (e q i))
  ring

end TriangulationB
