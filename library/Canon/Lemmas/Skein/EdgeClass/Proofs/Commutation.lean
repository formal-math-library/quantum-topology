/-
The classes of the edges of a triangulation commute up to the powers of the orientation matrix.
-/
import Canon.Bridge.Proofs.MullerSkein.EdgeClass
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Bridge.Proofs.MullerSkein.Model
import Canon.Bridge.Proofs.MullerSkein.Transport
import Canon.Skein.MarkedSurface

/-!
# The edges of a triangulation in the skein algebra

The skein algebra of a triangulated marked surface lies in the quantum torus of the orientation
matrix of the triangulation, the class of an edge being the generator of the edge. So the classes
of two edges commute up to a power of `q`, and the exponent is the entry of the orientation matrix
at the two edges. Where `q` is not a root of unity this determines the orientation matrix.

## Main results

* `Skein.MullerSkein.exists_algHom_quantumTorus`: the skein algebra in the quantum torus.
* `Skein.MullerSkein.IsEdgeClass.mul_eq_smul_mul_iff`: the orientation matrix is the matrix of the
  exponents with which the edges commute.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Skein.MullerSkein

open _root_.Canon.MarkedSurface
open _root_.Canon.BasedQuantumTorus (gen gen_mul_gen monomial_mul_monomial basis
  basis_repr_monomial)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
  (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} [Fintype F]
  {Δ : Surface.IdealTriangulation U F E} (hΔ : IsTriangulation MS.orientation Δ)
  {R : Type*} [CommRing R] {v : Rˣ}

include hΔ in
/-- **The skein algebra of a triangulated marked surface lies in the quantum torus of the
orientation matrix**, the class of each edge being the generator of this edge. -/
theorem exists_algHom_quantumTorus (v : Rˣ) :
    ∃ (n : ℕ) (e : Fin n ≃ E) (Λ : Matrix (Fin n) (Fin n) ℤ)
      (τ : MullerSkein MS.orientation (U : Set S)ᶜ R (v ^ 2) →ₐ[R] Canon.BasedQuantumTorus v Λ),
      (∀ i j, Λ i j = Δ.orientationMatrix (e i) (e j)) ∧ Function.Injective τ ∧
        ∀ i x, IsEdgeClass MS.orientation v Δ (e i) x → τ x = gen v Λ i := by
  classical
  have := Δ.finite_edges
  let _ := Fintype.ofFinite E
  obtain ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, -, hside₀, hface₀⟩ :=
    exists_model_triangulation MS.orientation MS.finite MS.subset_boundary Δ
  have hΔ₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside₀ hface₀).2 hΔ
  obtain ⟨o', ho', hs⟩ := hΔ₀.2.2.2.1
  obtain ⟨T₂, eE, eF, hside, hface, -⟩ := Δ₀.exists_other ho' hs
  obtain ⟨ψ, hψ, hval⟩ := T₂.exists_bijective_algHom_liftValue hM v
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  obtain ⟨hid, hid'⟩ : IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id ∧
      IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) id := by
    rw [hc, and_self_iff]
    exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  let μ := map hj R (v ^ 2)
  let χ := μ.comp ((map hid R (v ^ 2)).comp ψ)
  have hid₂ : Function.Bijective (map hid R (v ^ 2)) :=
    ⟨Function.LeftInverse.injective (map_leftInverse hid hid' (fun _ => rfl) _),
      Function.RightInverse.surjective (map_leftInverse hid' hid (fun _ => rfl) _)⟩
  have hμ : Function.Bijective μ :=
    ⟨Function.LeftInverse.injective (map_leftInverse hj hinv Φ.symm_apply_apply (v ^ 2)),
      Function.RightInverse.surjective (map_leftInverse hinv hj Φ.apply_symm_apply (v ^ 2))⟩
  have hχ : Function.Bijective χ := hμ.comp (hid₂.comp hψ)
  obtain ⟨μt, hμt, hbal, hvalt⟩ := hM.hasBalancedTraces_any v T₂
  obtain ⟨τ, hτ, hτv, -⟩ := T₂.exists_torusEmbedding hM μt hμt hbal hvalt
  let Χ := AlgEquiv.ofBijective χ hχ
  refine ⟨_, eE, T₂.gluing.orientationMatrix, τ.comp Χ.symm.toAlgHom, fun i j => ?_,
    hτ.comp Χ.symm.injective, fun i y hy => ?_⟩
  · rw [T₂.gluing.orientationMatrix_eq_of_labelling eE eF fun f k =>
      (hside f k).trans (congrFun (congrFun hside₀ _) _)]
    rfl
  · obtain ⟨x, rfl⟩ := hμ.2 y
    obtain ⟨L, hL⟩ := T₂.exists_isEdgeLink hM i
    rw [isEdgeClass_map_iff Φ hj hinv ho himg hside₀ hface₀,
      T₂.isEdgeClass_iff_of_forall_exists Δ₀ eE hM hΔ₀ ((map hid R (v ^ 2)).comp ψ)
        (fun i x hx => by
          obtain ⟨L, hL, hxL⟩ := Δ₀.exists_isEdgeLink_of_isEdgeClass hM ho' hs eE eF hside hface
            (hasLiftExchange hM v) hid (fun _ => rfl) hx
          exact ⟨L, hL, by rw [hxL, AlgHom.comp_apply, hval]⟩) hL x] at hy
    rw [hy, ← hτv i L hL]
    exact congrArg τ (Χ.symm_apply_apply (MullerAlgebra.mk R v L))

include hΔ in
/-- **The edges of a triangulation commute up to the powers of `q` in the orientation matrix**
(Muller, Proposition 6.3): for the classes `x` and `y` of the edges `i` and `j` the product `x y` is
`q ^ Λ i j` times `y x`. Here `q = v ^ 2`; where `v` is not a root of unity no other exponent has
this property. -/
theorem IsEdgeClass.mul_eq_smul_mul_iff (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {i j : E}
    {x y : MullerSkein MS.orientation (U : Set S)ᶜ R (v ^ 2)}
    (hx : IsEdgeClass MS.orientation v Δ i x) (hy : IsEdgeClass MS.orientation v Δ j y) (n : ℤ) :
    x * y = (((v ^ 2) ^ n : Rˣ) : R) • (y * x) ↔ n = Δ.orientationMatrix i j := by
  obtain ⟨m, e, Λ, τ, hΛ, hτ, hτe⟩ := exists_algHom_quantumTorus MS hΔ (R := R) v
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  have hs : Λ b a = -Λ a b := by
    rw [hΛ, hΛ, Surface.IdealTriangulation.orientationMatrix, Surface.orientationMatrix]
    simp only [Matrix.of_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp
  have hinj : ∀ c c' : R, c • (gen v Λ b * gen v Λ a) = c' • (gen v Λ b * gen v Λ a) ↔ c = c' :=
    fun c c' => ⟨fun h => by
      rw [gen, gen, monomial_mul_monomial, smul_smul, smul_smul] at h
      have h' := DFunLike.congr_fun (congrArg (basis v Λ).repr h) (Pi.single b 1 + Pi.single a 1)
      rw [map_smul, map_smul, basis_repr_monomial, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
      exact (Units.isUnit _).mul_right_cancel h', fun h => h ▸ rfl⟩
  rw [← hτ.eq_iff, map_mul, map_smul, map_mul, hτe a x hx, hτe b y hy, gen_mul_gen, hs,
    sub_neg_eq_add, ← hΛ, hinj, Units.val_inj]
  refine ⟨fun h => ?_, fun h => by rw [h, ← zpow_natCast, ← zpow_mul, ← two_mul]; rfl⟩
  have h1 : v ^ (2 * Λ a b - 2 * n) = 1 := by
    rw [zpow_sub, two_mul, h, ← zpow_natCast, ← zpow_mul]
    simp
  linarith [hv _ h1]

end Skein.MullerSkein
