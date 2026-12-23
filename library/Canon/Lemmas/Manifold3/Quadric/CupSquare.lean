/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.Rulings
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.Manifold.SphereProductCupSquare
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Bordism.Empty

/-!
# A relative cocycle of the disc bundle with cup square `-2`

Let `W` be the disc bundle `|b| ≤ 1/8` of the quadric, as a bordism with an orientation
preserving inclusion `j` into the quadric, and let `z` be a fundamental cycle of `W`.  The two
rulings give an injective map `ψ` of the quadric into `S² × S²`, which sends the boundary of `W`
off the antidiagonal and the point `(e₃, 0)` to the pair of poles.  Near that point the quadric
is parametrised by a cube, and `ψ` carries the parametrisation to the product of two
parametrisations of the sphere near the poles; so the image of `z` under `ψ ∘ j` is homologous,
relative to the complement of the pair of poles, to minus the image of a simplex of the cube, as
the parametrisation reverses the orientation of the quadric.  This is what the computation in
`S² × S²` needs (`Manifold.exists_relativeCocycle_cochainCup_eq_of_sphere_prod`): there is a
relative cocycle of `(W, ∂W)` whose cup square on `z` is `-2`.

## Main results

* `Manifold3.Quadric.extChartAt_apply`: the extended charts of the quadric are the immersion in
  `ℝ⁴`.
* `Manifold3.Quadric.exists_relativeCocycle_cup_eq_and_value`: such a cocycle, with the value
  `0` or `-2` on the zero section.
* `Manifold3.Quadric.exists_relativeCocycle_cup_eq`: a relative cocycle of degree two of
  the disc bundle whose cup square is `-2` on a fundamental cycle.
-/

open CategoryTheory Opposite Module AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

/-- The extended chart of the quadric at any point is the immersion in `ℝ⁴`. -/
theorem extChartAt_apply (y x : Space) : extChartAt (𝓡∂ 4) y x = (chartMap x).val := by
  rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    atlas_eq _ (chart_mem_atlas (EuclideanHalfSpace 4) y)]
  rfl

variable {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
  (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
    { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
  (j : W.carrier → Space)

/-- **A relative cocycle of the disc bundle with cup square `-2`**, and with the value `0` or
`-2` on the zero section. -/
theorem exists_relativeCocycle_cup_eq_and_value (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j)
    (hr : Set.range j = {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt Space.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
      (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64)
    {z : singularChain W.carrier (2 * 1 + 2 * 1)}
    (hz : Manifold.IsFundamentalCycle W.orientation z) :
    ∃ κ : relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) (2 * 1),
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) κ.1 κ.1) z = -2 ∧
      ∀ s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W.carrier),
        (∀ x, (j (s x)).val = ((x : EuclideanSpace ℝ (Fin 3)), 0)) →
          Finsupp.linearCombination ℤ κ.1 (singularChainPush 2 s
              (Manifold.sphereTriangulationOrientation 2).singularChain) = 0 ∨
            Finsupp.linearCombination ℤ κ.1 (singularChainPush 2 s
              (Manifold.sphereTriangulationOrientation 2).singularChain) = -2 := by
  obtain ⟨ψ, hψinj, hψanti, hψfst, hψbase, g₁, g₂, gX, D, L, L₁, L₂, hD, hDsimp, hgXc, hgXbase,
    hgXuniq, hψgX, hL, hdet, hor₁, hor₂, hg₁, hg₁', hg₂, hg₂', hL₁, hL₂⟩ := exists_rulings
  let jc : C(W.carrier, Space) := ⟨j, hj.continuous⟩
  have hbase0 : basePoint.val.2 = 0 := congrArg Prod.snd (Space.val_mk _ _)
  -- the base point
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, j w₀ = basePoint := by
    have h : basePoint ∈ Set.range j := by
      rw [hr, Set.mem_ofPred_eq, hbase0]
      norm_num
    exact h
  have hw₀int : (𝓡∂ 4).IsInteriorPoint w₀ := by
    refine (hint w₀).2 ?_
    rw [hw₀, hbase0]
    norm_num
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hz4 : Manifold.IsFundamentalCycle W.orientation (n := 4) z := hz
  have hloc₀ : Manifold.IsLocalCycleAt W.orientation (n := 4) z w₀ := hz4.2.2 w₀ hw₀int
  have hloc₁ : Manifold.IsLocalCycleAt Space.orientation (singularChainPush 4 jc z) (jc w₀) :=
    Manifold.IsLocalCycleAt.push hfin jc hw₀int (isInteriorPoint _)
      ((hj w₀).mdifferentiableAt (by simp)) (ho w₀) (fun y hy => hinj hy) hloc₀
  -- the simplex of the identity permutation, read through `gX`
  obtain ⟨B, hB1, hB2⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := 4) one_pos
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) basePoint) :=
    B.map L.toLinearEquiv
  have hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) (k : Fin (4 + 1)),
      (k : ℕ) = i + 1 → b i = L (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4)) k -
        Manifold.FlatTorus.cubeVertex 1 0) := by
    intro i k hk
    have h := hB1 i k hk
    rw [one_smul] at h
    exact (Basis.map_apply B L.toLinearEquiv i).trans (congrArg L h)
  have hcor : b.orientation = -Space.orientation.toFun basePoint := by
    refine (Basis.orientation_map B L.toLinearEquiv).trans ?_
    rw [hB2]
    exact (_root_.Orientation.map_eq_neg_iff_det_neg
      ((Manifold.Orientation.euclidean 4).toFun 0) L.toLinearEquiv (Fintype.card_fin _)).2 hdet
  have hL' : HasFDerivAt (fun q => extChartAt (𝓡∂ 4) basePoint (gX q))
      (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (Manifold.FlatTorus.cubeCentre 4) := by
    simpa only [extChartAt_apply] using hL
  have hloc₂ : Manifold.IsLocalCycleAt Space.orientation
      (Finsupp.single (affineSimplexOn hgXc (Manifold.FlatTorus.cubeVertex 1) (hDsimp 1)) (-1))
      basePoint :=
    Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq hfin hgXc hD hgXbase
      (isInteriorPoint basePoint) hgXuniq L hL' (Manifold.FlatTorus.cubeVertex 1) (hDsimp 1)
      stdSimplex.barycenter (fun k => lt_of_lt_of_eq (by positivity)
        (stdSimplex.barycenter_apply (𝕜 := ℝ) (X := Fin (4 + 1)) k).symm)
      Manifold.FlatTorus.affine_cubeVertex_one_barycenter b hb (-1) (Or.inr ⟨hcor, rfl⟩)
  have hjw₀ : jc w₀ = basePoint := hw₀
  rw [hjw₀] at hloc₁
  have h₁ : HomologousRel {basePoint}ᶜ (singularChainPush 4 jc z)
      (Finsupp.single (affineSimplexOn hgXc (Manifold.FlatTorus.cubeVertex 1) (hDsimp 1)) (-1)) :=
    Manifold.IsLocalCycleAt.homologousRel hfin (isInteriorPoint basePoint) hloc₁ hloc₂
  have h₂ := HomologousRel.singularChainPush_compl (f := ψ) hψinj h₁
  -- the product parametrisation
  let gY : C(EuclideanSpace ℝ (Fin 4), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun q => (g₁ !₂[q 0, q 1], g₂ !₂[q 2, q 3]), by fun_prop⟩
  have hpush : singularChainPush 4 ψ
      (Finsupp.single (affineSimplexOn hgXc (Manifold.FlatTorus.cubeVertex 1) (hDsimp 1)) (-1)) =
      (-1 : ℤ) • affineChain gY (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) := by
    rw [singularChainPush_single, affineChain, Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1
    refine SingularSimplex.ext_toMap fun t => ?_
    exact hψgX _ (hDsimp 1 t)
  have hloc : HomologousRel {(northPole, southPole)}ᶜ (singularChainPush 4 (ψ.comp jc) z)
      ((-1 : ℤ) • affineChain gY (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4)))) := by
    rw [singularChainPush_comp, ← hpush, ← hψbase, ← Set.image_singleton]
    exact h₂
  -- the boundary goes off the antidiagonal
  have hfS : ∀ w ∈ (𝓡∂ 4).boundary W.carrier, (ψ.comp jc) w ∈ Manifold.antidiagonalCompl := by
    intro w hw hanti
    have h0 : (j w).val.2 = 0 := (hψanti (j w)).1 hanti
    have hwint : (𝓡∂ 4).IsInteriorPoint w := by
      refine (hint w).2 ?_
      rw [h0]
      norm_num
    exact Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4)
      (M := W.carrier)) hwint hw
  obtain ⟨κ, hκ, hκs⟩ := Manifold.exists_relativeCocycle_cochainCup_eq_of_sphere_prod
    (S := (𝓡∂ 4).boundary W.carrier) (ψ.comp jc) hfS hz4.2.1 (x₁ := northPole)
    (x₂ := southPole) rfl gY g₁ g₂ (fun q => rfl) (fun q => rfl) hg₁ hg₁' hg₂ hg₂' L₁ L₂
    hL₁ hL₂ hor₁ hor₂ hloc (Manifold.isFundamentalCycle_sphereTriangulation 2)
  refine ⟨κ, hκ.trans (by norm_num), fun s hs => hκs s (fun x => ?_) fun x => ?_⟩
  · have h := (hψfst (j (s x)) (congrArg Prod.snd (hs x))).trans (congrArg Prod.fst (hs x))
    exact Subtype.ext h
  · have h1 := (hψanti (j (s x))).2 (congrArg Prod.snd (hs x))
    refine h1.trans (congrArg Neg.neg ?_)
    exact (hψfst (j (s x)) (congrArg Prod.snd (hs x))).trans (congrArg Prod.fst (hs x))

/-- **A relative cocycle of the disc bundle with cup square `-2`.** -/
theorem exists_relativeCocycle_cup_eq (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j)
    (hr : Set.range j = {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt Space.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
      (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64)
    {z : singularChain W.carrier (2 * 1 + 2 * 1)}
    (hz : Manifold.IsFundamentalCycle W.orientation z) :
    ∃ κ : relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) (2 * 1),
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) κ.1 κ.1) z = -2 :=
  (exists_relativeCocycle_cup_eq_and_value W j hj hinj hr ho hint hz).imp fun _ h => h.1

end Quadric

end Manifold3
