import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Nonzero
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularSingular
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualCycleList
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The real homology of the three-sphere

The classes of a point and of a fundamental cycle form a basis of the total real homology of the
three-sphere. The real homology of a space is spanned by integral classes, and an integral class
vanishes over the reals only if a multiple of it bounds.
-/

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- An integral cycle of real class zero has a non-zero multiple that bounds. -/
lemma exists_zsmul_eq_boundary_of_isRealClassOf_zero {z : singularChains X n}
    (hz : IsRealClassOf ⟨n, z⟩ 0) :
    ∃ (m : ℤ) (w : singularChains X (n + 1)), m ≠ 0 ∧ m • z = singularBoundary X n w := by
  obtain ⟨y, hy, h⟩ := hz
  have h0 : ((singularChainsOver ℝ X).homologyπ n).hom y = 0 :=
    (DirectSum.component.lof_self ℝ (M := realHomologyIn X) n _).symm.trans
      ((congrArg (realComponent n) h.symm).trans (map_zero _))
  obtain ⟨w, hw⟩ := (ChainHomology.homologyπ_eq_zero_iff _ _ _).1 h0
  obtain ⟨r, c, a, -, -, rfl⟩ := exists_eq_sum_smul_coeffChain (A := Set.univ) (z := w)
    (by rw [chainsSupportedIn_univ]; trivial)
  obtain ⟨s, β, k, hβ, hk⟩ := exists_linearIndependent_int (Sum.elim c (fun _ : Unit => (1 : ℝ)))
  rw [hy, d_sum_smul_coeffChain] at hw
  have hl : ∀ l, (∑ j, k (.inl j) l • singularBoundary X n (a j)) - k (.inr ()) l • z = 0 := by
    refine eq_zero_of_sum_smul_coeffChain_eq_zero hβ ?_
    have e1 := sum_smul_coeffChain_sum β (fun i l => k i l)
      (Sum.elim (fun j => singularBoundary X n (a j)) fun _ : Unit => -z)
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, hk, map_neg, smul_neg, ← sub_eq_add_neg, one_smul] at e1
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (e1.trans (sub_eq_zero.2 hw))
    have key : ∀ {A : Type} [AddCommGroup A] (S : A) (m : ℤ) (x : A),
        S - m • x = S + m • -x := fun S m x => by rw [zsmul_neg, sub_eq_add_neg]
    exact congrArg (fun q => β l • coeffChain ℝ n q) (key _ _ _)
  obtain ⟨l, hlne⟩ : ∃ l, k (.inr ()) l ≠ 0 := by
    by_contra hall
    push Not at hall
    have := hk (.inr ())
    simp [hall] at this
  exact ⟨k (.inr ()) l, ∑ j, k (.inl j) l • a j, hlne,
    ((sub_eq_zero.1 (hl l)).symm).trans (by rw [map_sum]; simp [map_zsmul])⟩

/-- If every integral cycle of a degree has real class in a subspace, every class has. -/
lemma totalRealOf_mem_of_forall_cycle (S : Submodule ℝ (TotalRealHomology X))
    (hS : ∀ z : singularChains X n, IsSingularCycle z → ∀ v, IsRealClassOf ⟨n, z⟩ v → v ∈ S)
    (t : realHomologyIn X n) : totalRealOf n t ∈ S := by
  obtain ⟨y, rfl⟩ := ChainHomology.homologyπ_surjective (singularChainsOver ℝ X) n t
  obtain ⟨r, c, a, hc, -, ha⟩ := exists_eq_sum_smul_coeffChain (A := Set.univ)
    (z := ((singularChainsOver ℝ X).iCycles n).hom y) (by rw [chainsSupportedIn_univ]; trivial)
  have hcyc : ∀ j, IsSingularCycle (a j) := by
    refine eq_zero_of_sum_smul_coeffChain_eq_zero hc (Eq.trans ?_
      (ChainHomology.d_iCycles (singularChainsOver ℝ X) n y (n - 1)))
    rw [← ha]
    simp only [map_sum, map_smul, d_coeffChain_pred]
  choose v hv using fun j => exists_isRealClassOf (hcyc j)
  choose z hz hvz using hv
  have hy : y = ∑ j, c j • z j := by
    refine ChainHomology.iCycles_injective _ _ ?_
    rw [map_sum, ← ha]
    exact Finset.sum_congr rfl fun j _ => ((map_smul _ _ _).trans (congrArg (c j • ·) (hz j))).symm
  rw [hy, map_sum]
  erw [map_sum (totalRealOf n)]
  refine sum_mem fun j _ => ?_
  erw [map_smul, map_smul]
  exact S.smul_mem _ (hS _ (hcyc j) _ ⟨z j, hz j, rfl⟩)

lemma mem_top_of_forall_cycle (S : Submodule ℝ (TotalRealHomology X))
    (hS : ∀ n, ∀ z : singularChains X n, IsSingularCycle z → ∀ v, IsRealClassOf ⟨n, z⟩ v → v ∈ S) :
    S = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | of n t => exact totalRealOf_mem_of_forall_cycle S (hS n) t
  | add x y hx hy => exact S.add_mem hx hy

/-- In a path-connected space a chain of points is homologous to a multiple of a point. -/
lemma exists_boundary_add_point [PathConnectedSpace X] (p : X) (z : singularChains X 0) :
    ∃ w, z = chainAugmentation X z • Hurewicz.pointChain p + singularBoundary X 0 w := by
  let γ := fun x => PathConnectedSpace.somePath p x
  refine ⟨evalChain (fun σ => Hurewicz.chain
    (Hurewicz.pathSimplex (γ (σ (stdSimplex.vertex 0))))) z, ?_⟩
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := AddMonoidHom.id (singularChains X 0))
    (g := (zmultiplesHom _ (Hurewicz.pointChain p)).comp (chainAugmentation X) +
      (singularBoundary X 0).comp (evalChain fun σ => Hurewicz.chain
        (Hurewicz.pathSimplex (γ (σ (stdSimplex.vertex 0)))))) fun σ => ?_) z
  simp only [AddMonoidHom.id_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    chainAugmentation_toChain, evalChain_toChain, zmultiplesHom_apply, one_zsmul]
  erw [EulerChain.singularBoundary_pathSimplex]
  rw [add_sub_cancel]
  exact congrArg SingularSimplex.toChain
    (ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim t _))

section ThreeManifold

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- No non-zero multiple of a fundamental cycle bounds. -/
lemma IsFundamentalCycle.zsmul_ne_boundary [Nonempty M] {o : ManifoldOrientation (𝓡 3) M}
    {c : singularChains M 3} (hc : IsFundamentalCycle o c) {m : ℤ} (hm : m ≠ 0)
    (w : singularChains M 4) : m • c ≠ singularBoundary M 3 w := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨σ, s, β, hσ, hβ⟩ := hc.2 x BoundarylessManifold.isInteriorPoint
  refine hσ.not_isNullAway_zsmul (k := m * s) ?_ ⟨w - m • β, ?_⟩
  · obtain ⟨_, _, _, _, _, h'⟩ := hσ
    rcases h' with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h', hm]
  · rw [map_sub, map_zsmul, ← h]
    have key : ∀ {A : Type} [AddCommGroup A] (a b d : A),
        -(m • (a - s • b - d)) = (m * s) • b - (m • a - m • d) := fun a b d => by module
    have e' := neg_mem (zsmul_mem hβ m)
    rwa [key] at e' 

end ThreeManifold

/-- The classes of a point and of a fundamental cycle form a basis of the real homology of the
three-sphere. -/
theorem exists_basis_sphereThree {o : ManifoldOrientation (𝓡 3) SphereThree} (p : SphereThree)
    {c : singularChains SphereThree 3} (hc : IsFundamentalCycle o c) :
    2 = Module.finrank ℝ (TotalRealHomology SphereThree) ∧
      ∃ B : Basis (Fin 2) ℝ (TotalRealHomology SphereThree),
      IsRealClassOf ⟨0, Hurewicz.pointChain p⟩ (B 0) ∧ IsRealClassOf ⟨3, c⟩ (B 1) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1 := finrank_euclideanSpace_fin
  have : PathConnectedSpace SphereThree :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨u, hu⟩ := exists_isRealClassOf (c := Hurewicz.pointChain p) (isSingularCycle_zero _)
  obtain ⟨t, ht⟩ := exists_isRealClassOf (c := c) hc.isSingularCycle
  have hspan : Submodule.span ℝ (Set.range ![u, t]) = ⊤ := by
    refine mem_top_of_forall_cycle _ fun n z hz v hv => ?_
    rcases n with _ | n
    · obtain ⟨w, hw⟩ := exists_boundary_add_point p z
      rw [hv.unique ((hu.zsmul (chainAugmentation SphereThree z)).congr_boundary hw)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · by_cases h3 : n = 2
      · subst h3
        obtain ⟨e⟩ := nonempty_singularHomology_sphere_equiv (m := 2)
          (E := EuclideanSpace ℝ (Fin 4)) hE
        set zc : singularCycles SphereThree 2 := ⟨c, hc.isSingularCycle⟩
        set zz : singularCycles SphereThree 2 := ⟨z, hz⟩
        have hne : e (cycleClass _ 2 zc) ≠ 0 := fun h0 => by
          obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff zc).1 (e.injective (h0.trans (map_zero e).symm))
          exact hc.zsmul_ne_boundary one_ne_zero w ((one_zsmul c).trans hw.symm)
        have hrel : cycleClass _ 2 (e (cycleClass _ 2 zc) • zz - e (cycleClass _ 2 zz) • zc) = 0 :=
          e.injective (by
            rw [map_sub, map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul, map_zero,
              smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
        obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff _).1 hrel
        have hv' := hv.zsmul (e (cycleClass _ 2 zc))
        have ht' := (ht.zsmul (e (cycleClass _ 2 zz))).congr_boundary
          (c' := e (cycleClass _ 2 zc) • z) (w := w) (by
            rw [hw]
            push_cast [zz, zc]
            abel)
        rw [show v = ((e (cycleClass _ 2 zc) : ℝ)⁻¹ * (e (cycleClass _ 2 zz) : ℝ)) • t by
          rw [mul_smul, ← hv'.unique ht', inv_smul_smul₀ (Int.cast_ne_zero.2 hne)]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · have := subsingleton_singularHomology_sphere (E := EuclideanSpace ℝ (Fin 4))
          (k := n + 1) hE (by omega) (by omega)
        obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff (⟨z, hz⟩ : singularCycles SphereThree n)).1
          (Subsingleton.elim _ _)
        rw [hv.unique (by simpa only [hw] using isRealClassOf_boundary w)]
        exact Submodule.zero_mem _
  have hind : LinearIndependent ℝ ![u, t] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h0 := congrArg (realDegreePart 0) hab
    have h3 := congrArg (realDegreePart 3) hab
    rw [map_add, map_smul, map_smul, map_zero, hu.realDegreePart_eq,
      ht.realDegreePart_ne (show (0 : ℕ) ≠ 3 by omega), smul_zero, add_zero] at h0
    rw [map_add, map_smul, map_smul, map_zero, ht.realDegreePart_eq,
      hu.realDegreePart_ne (show (3 : ℕ) ≠ 0 by omega), smul_zero, zero_add] at h3
    refine ⟨(smul_eq_zero.1 h0).resolve_right fun hu0 => ?_,
      (smul_eq_zero.1 h3).resolve_right fun ht0 => ?_⟩
    · obtain ⟨m, w, hm, hw⟩ := exists_zsmul_eq_boundary_of_isRealClassOf_zero (hu0 ▸ hu)
      have := congrArg (chainAugmentation SphereThree) hw
      rw [map_zsmul, chainAugmentation_boundary] at this
      rw [show chainAugmentation SphereThree (Hurewicz.pointChain p) = 1 from
        chainAugmentation_toChain _, smul_eq_mul, mul_one] at this
      exact hm this
    · obtain ⟨m, w, hm, hw⟩ := exists_zsmul_eq_boundary_of_isRealClassOf_zero (ht0 ▸ ht)
      exact hc.zsmul_ne_boundary hm w hw
  let B := Basis.mk hind hspan.ge
  exact ⟨((Module.finrank_eq_card_basis B).trans (Fintype.card_fin 2)).symm, B,
    by simpa [B] using hu, by simpa [B] using ht⟩

end Canon

end
