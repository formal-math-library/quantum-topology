/-
Every knot bounds a filling of its zero surgery with infinite cyclic first homology.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.Proofs.Solvable
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Solvable.MirrorReverse
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique

/-!
# The cap of a zero surgery

Any Seifert surface of a knot gives, by the half solution construction without its surfaces, a
compact connected oriented topological 4-manifold bounded by the zero surgery whose first homology
is that of the zero surgery and whose second homology is free of finite rank.

Route: `Knot.HalfSolvable.exists_carrierBand` and `Knot.HalfSolvable.exists_model` for a knot of
`ℝ³`, carried to the knot of the sphere by a diffeomorphism.

## Main results

* `FarTopology.CG.exists_capFilling`: the manifold.
-/

open Set Function Metric Topology CategoryTheory AlgebraicTopology SingularHomology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

open Knot
open Surface (StandardCut.carrier)

/-- An oriented surface of a knot of `ℝ³` is the cut standard surface, with bands of meridians
immersed off the knot. -/
theorem exists_cutModel {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hor : IsSeifertMatrix.IsOrientedSurface k F ν) {g : ℕ} (hg : Surface.IsOfType F g 1 0) :
    ∃ (e : StandardCut.carrier g ≃ₜ F) (σ : Fin g → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ x : StandardCut.carrier g, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
        (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g) ∧
      ∀ i t w (hw : |w| < Surface.StandardSolid.bandWidth g),
        σ i (t, w) = e ⟨Surface.StandardSolid.meridianPoint i t w,
          Surface.StandardSolid.meridianPoint_mem i t hw.le⟩ ∧
        ContDiffAt ℝ ∞ (σ i) (t, w) ∧ Injective (fderiv ℝ (σ i) (t, w)) ∧
        σ i (t, w) ∉ k.carrier := by
  obtain ⟨-, hint, hedge, -⟩ := hor
  have : CompactSpace F := hg.compactSpace
  have : ConnectedSpace F := hg.connectedSpace
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := exists_chartedSpace_of_isSurfaceAt hint hedge
  let _ := cs
  have : IsManifold (𝓡∂ 2) ∞ F := hm
  have : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := hg.isOrientable
  obtain ⟨j, hj, hje, hjd, hjr, hjb⟩ := Surface.exists_embedding_standardCut o hg
  obtain ⟨e, σ, -, he, hσ⟩ := exists_bands_standardCut hsd hinj hbd hj hje hjd hjr hjb
  exact ⟨e, σ, he, hσ⟩

/-- **The cap.**  The surgery along any zero-framed tube of a knot of the sphere bounds a compact
connected oriented 4-manifold, bijectively on first homology, with free second homology. -/
theorem exists_capFilling {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} (hT : T.IsZeroFramed) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W)),
      CompactSpace W ∧ IsTopologicalManifold 4 W ∧ ConnectedSpace W ∧
      Nonempty (Orientation 4 W) ∧ IsEmbedding i ∧ range i = boundary 4 W ∧
      Bijective (integralH1.map i) ∧ Nonempty (integralH1 W ≃ₗ[ℤ] ℤ) ∧
      ∃ b : ℕ, Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] (Fin b → ℤ)) := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨g₀, S, F, ν, hor, -⟩ := exists_isSeifertMatrix k
  obtain ⟨⟨g, hg⟩, -⟩ := id hor
  obtain ⟨e, σ, he, hσ⟩ := exists_cutModel hor hg
  obtain ⟨T₀, δ, β, ρ, hT₀, -, hβ, hrim, htor, -, -⟩ :=
    HalfSolvable.exists_carrierBand hor e he hσ
  obtain ⟨W, _, j, j₂, -, -, -, ⟨hWc, hW, hWconn, hWor⟩, hH1, hH2, i, hi, hib, his⟩ :=
    HalfSolvable.exists_model (Surface.StandardSolid.nonempty_orientation_prodCircle g)
      β hβ ρ hrim htor
  obtain ⟨Φ, rfl⟩ := hk.symm.exists_mapDiffeo_sphere
  obtain ⟨h⟩ := Tube.nonempty_homeomorph_of_isZeroFramed hT
    ((T₀.isZeroFramed_mapDiffeo_iff Φ).2 hT₀) T.isDehnSurgery_zeroSurgerySpace
    ((Manifold3.isDehnSurgery_iff_of_homeomorph Φ.toHomeomorph (fun _ _ => rfl) _ _ _).2
      T₀.isDehnSurgery_zeroSurgerySpace)
  let hC : C(T.ZeroSurgerySpace, T₀.ZeroSurgerySpace) := ⟨h, h.continuous⟩
  let hC' : C(T₀.ZeroSurgerySpace, T.ZeroSurgerySpace) := ⟨h.symm, h.symm.continuous⟩
  let i' : C(T.ZeroSurgerySpace, W) := i.comp hC
  have hh : hC.comp hC' = ContinuousMap.id T₀.ZeroSurgerySpace :=
    ContinuousMap.ext fun x => h.apply_symm_apply x
  have hs : Surjective (integralH1.map i') := by
    rw [integralH1.map_comp, LinearMap.coe_comp]
    exact Surjective.comp (g := integralH1.map i) his
      (integralH1.surjective_map_of_comp_homotopic_id (g := hC')
        (by rw [hh]))
  exact ⟨W, inferInstance, i', hWc, hW, hWconn, hWor,
    hi.comp h.isEmbedding, by rw [← hib]; exact h.surjective.range_comp i,
    HalfSolvable.bijective_zeroSurgery_of_surjective hT i' hH1 hs, hH1, 2 * g, hH2⟩

end FarTopology.CG
