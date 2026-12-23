/-
Fundamental cycles of the thickened torus have a boundary.
-/
import Canon.Lemmas.Manifold3.ThickenedTorusVolume
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Lemmas.SingularHomology.CharZeroRank
import Canon.Lemmas.SingularHomology.RationalRank
import Canon.Lemmas.TopManifold.BoundaryNotKlein

/-!
# Fundamental cycles of the thickened torus have a boundary

* `AlgebraicTopology.relativeHomology.exists_zsmul_eq_zero_of_ofChain_changeCoeff_eq_zero`: the
  kernel of the change from integral to real coefficients on relative homology is torsion.
* `Manifold3.ThickenedTorusVolume.d_ne_zero_of_fundamental`: no real fundamental cycle of
  `T² × [0, 1]` is a cycle.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial Set

namespace AlgebraicTopology.relativeHomology

open TopManifold

/-- An integral relative class that real coefficients kill is killed by a non-zero integer. -/
theorem exists_zsmul_eq_zero_of_ofChain_changeCoeff_eq_zero {X : Type} [TopologicalSpace X]
    (B : Set X) (k : ℕ) (c₀ : (singularChainComplexB ℤ (univ : Set X)).X k)
    (hc₀ : IsCycleModulo ℤ univ B (subset_univ _) k c₀)
    (hc₀' : IsCycleModulo ℝ univ B (subset_univ _) k
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) k c₀))
    (h : relativeHomology.ofChain ℝ univ B (subset_univ _) k
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) k c₀) = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • relativeHomology.ofChain ℤ univ B (subset_univ _) k c₀ = 0 := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
      (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
    exact ⟨g, by simpa using LinearMap.congr_fun hg 1⟩
  obtain ⟨e, b, heb⟩ := exists_sub_eq_d_add_inclusionChainMap ℝ k (univ : Set X) B (subset_univ _)
    _ 0 hc₀' (by rw [map_zero]; exact IsCycle.zero ℝ k)
    (h.trans (by rw [map_zero]; exact (cycleClass_zero ℝ k).symm))
  rw [sub_zero] at heb
  let Φ := singularChainComplexB.coeffMap φ (univ : Set X) k
  let q := singularChainComplexB.changeCoeff (Int.castRingHom ℚ) (univ : Set X) k c₀
  have hq : Φ (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) k c₀) = q := by
    have e1 : singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) k c₀ =
        (1 : ℝ) • singularChainComplexB.changeCoeff (algebraMap ℚ ℝ) (univ : Set X) k q := by
      apply (singularChainLinearEquivFinsupp ℝ (univ : Set X) k).injective
      rw [one_smul]
      simp [q, singularChainComplexB.changeCoeff]
    rw [e1, singularChainComplexB.coeffMap_smul_changeCoeff, hφ, one_smul]
  -- the part in `B` keeps its support
  have hbB : ((toRelativeChainComplex ℚ (univ : Set X) B (subset_univ _)).f k).hom
      (Φ (((inclusionChainMap ℝ (univ : Set X) B (subset_univ _)).f k).hom b)) = 0 := by
    rw [linearMap_singularChain_eq_sum ℚ k]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    beta_reduce
    have hσ' : σ ∈ (singularChainLinearEquivFinsupp ℝ (univ : Set X) k
        (((inclusionChainMap ℝ (univ : Set X) B (subset_univ _)).f k).hom b)).support := by
      simp only [Φ, singularChainComplexB.coeffMap, AddMonoidHom.comp_apply] at hσ
      erw [LinearEquiv.apply_symm_apply] at hσ
      exact (Finsupp.support_mapRange (hf := map_zero φ.toAddMonoidHom)) hσ
    have hmem : singularChainComplexB.ofSimplex ℚ k
        (TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋k⦌) σ) ∈
          LinearMap.ker ((toRelativeChainComplex ℚ (univ : Set X) B (subset_univ _)).f k).hom := by
      rw [← range_inclusionChainMap_f]
      let τ : C(stdSimplex ℝ (Fin (k + 1)), B) :=
        ⟨fun t => ⟨((TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋k⦌) σ t :
              (univ : Set X)) : X),
          forall_mem_of_mem_support_inclusionChainMap ℝ k (univ : Set X) B _ b σ hσ' t⟩,
          by fun_prop⟩
      exact ⟨singularChainComplexB.ofSimplex ℚ k τ, singularChainComplexB.map_ofSimplex ℚ _ _⟩
    rw [LinearMap.mem_ker.1 hmem, smul_zero]
  obtain ⟨m, hm, x, hx⟩ := singularChainComplexB.exists_changeCoeff_eq_zsmul
    (singularChainComplexB.coeffMap φ (univ : Set X) (k + 1) e)
  refine ⟨m, hm, ?_⟩
  have hd : ((toRelativeChainComplex ℤ (univ : Set X) B (subset_univ _)).f k).hom
        (((singularChainComplexB ℤ (univ : Set X)).d (k + 1) k).hom x) =
      ((toRelativeChainComplex ℤ (univ : Set X) B (subset_univ _)).f k).hom (m • c₀) := by
    apply relativeChainComplex.changeCoeff_injective (Int.castRingHom ℚ) (subset_univ B)
      (RingHom.injective_int _)
    rw [relativeChainComplex.changeCoeff_toRelativeChainComplex,
      relativeChainComplex.changeCoeff_toRelativeChainComplex, map_zsmul,
      singularChainComplexB.changeCoeff_d, hx, map_zsmul, map_zsmul, map_zsmul]
    have h2 := congrArg
      (fun y => ((toRelativeChainComplex ℚ (univ : Set X) B (subset_univ _)).f k).hom (Φ y)) heb
    simp only [map_add, hbB, add_zero] at h2
    rw [hq, singularChainComplexB.coeffMap_d] at h2
    rw [← h2]
  have hcomm : ((toRelativeChainComplex ℤ (univ : Set X) B (subset_univ _)).f k).hom
        (((singularChainComplexB ℤ (univ : Set X)).d (k + 1) k).hom x) =
      ((relativeChainComplex ℤ (univ : Set X) B (subset_univ _)).d (k + 1) k).hom
        (((toRelativeChainComplex ℤ (univ : Set X) B (subset_univ _)).f (k + 1)).hom x) :=
    congrArg (fun f => f.hom x)
      ((toRelativeChainComplex ℤ (univ : Set X) B (subset_univ _)).comm (k + 1) k).symm
  have h0 := cycleClass_d ℤ (K := relativeChainComplex ℤ (univ : Set X) B (subset_univ _)) k
    (((toRelativeChainComplex ℤ (univ : Set X) B (subset_univ _)).f (k + 1)).hom x)
  rw [← hcomm, hd, map_zsmul] at h0
  unfold relativeHomology.ofChain
  have h1 := cycleClass_smul ℤ k m _ hc₀
  exact (int_smul_eq_zsmul _ m _).symm.trans (h1.symm.trans
    ((congrArg (cycleClass ℤ _ k) (int_smul_eq_zsmul _ m _)).trans h0))

end AlgebraicTopology.relativeHomology

namespace Manifold3.ThickenedTorusVolume

open TopManifold

/-- No real fundamental cycle of `T² × [0, 1]` has boundary zero: a cycle slides into one end, so
that its class modulo the boundary is zero. -/
theorem d_ne_zero_of_fundamental
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) Thickened)ᶜ)
    (c : (singularChainComplexB ℝ (univ : Set Thickened)).X (2 + 1))
    (c₀ : (singularChainComplexB ℤ (univ : Set Thickened)).X (2 + 1))
    (hc₀ : IsCycleModulo ℤ univ (manifoldBoundary (2 + 1) Thickened) (subset_univ _) (2 + 1) c₀)
    (hz : IsRelativeFundamentalClass μ (relativeHomology.ofChain ℤ univ
      (manifoldBoundary (2 + 1) Thickened) (subset_univ _) (2 + 1) c₀))
    (hcc₀ : relativeHomology.ofChain ℝ univ (manifoldBoundary (2 + 1) Thickened) (subset_univ _)
        (2 + 1) c =
      relativeHomology.ofChain ℝ univ (manifoldBoundary (2 + 1) Thickened) (subset_univ _) (2 + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set Thickened) (2 + 1) c₀)) :
    ((singularChainComplexB ℝ (univ : Set Thickened)).d (2 + 1) 2).hom c ≠ 0 := by
  intro hd
  have hM : IsTopologicalManifold 3 Thickened :=
    isTopologicalManifold_torus.prod_one isTopologicalManifold_unitInterval
  let B : Set Thickened := manifoldBoundary (2 + 1) Thickened
  have hB : B = {p | p.2 = 0 ∨ p.2 = 1} := boundary_torus_prod_unitInterval
  -- the absolute class slides into the end `T² × {0}`
  let r : C(Thickened, Thickened) := ⟨fun p => (p.1, 0), by fun_prop⟩
  let H : C(Thickened × unitInterval, Thickened) :=
    ⟨fun q => (q.1.1, unitInterval.symm q.2 * q.1.2), by fun_prop⟩
  have hr : MapsTo r univ B := fun p _ => by rw [hB]; exact Or.inl rfl
  have hhom := relativeHomology.map_eq_of_homotopy ℝ (f := ContinuousMap.id Thickened) (g := r)
    (B := ∅) (B' := B) (mapsTo_empty _ _) (mapsTo_empty _ _) H
    (fun x => by simp [H]) (fun x => by simp [H, r]) (fun x hx => hx.elim) 3
  have hr0 : relativeHomology.map ℝ r (subset_univ (∅ : Set Thickened)) (subset_univ B)
      (mapsTo_univ _ _) (mapsTo_empty _ _) 3 = 0 := by
    rw [← relativeHomology.map_congr ℝ (f := (ContinuousMap.id Thickened).comp r)
      (ContinuousMap.id_comp r) _ _ (mapsTo_univ _ _) (mapsTo_empty _ _) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 3,
      relativeHomology.map_comp ℝ r (ContinuousMap.id Thickened) (subset_univ (∅ : Set Thickened))
        (subset_refl B) (subset_univ B) hr (mapsTo_empty _ _) (mapsTo_univ _ _) (mapsTo_id B) 3]
    rw [(relativeHomology.isZero_of_subset ℝ (subset_refl B) (subset_refl B) 3).eq_of_tgt
      (relativeHomology.map ℝ r _ _ hr (mapsTo_empty _ _) 3) 0, Limits.zero_comp]
  have hempty : IsCycle ℝ (relativeChainComplex ℝ (univ : Set Thickened) ∅ (subset_univ _)) 3
      (((toRelativeChainComplex ℝ univ ∅ (subset_univ _)).f 3).hom c) := by
    rw [isCycle_succ_iff]
    have := congrArg (fun φ => φ.hom c)
      ((toRelativeChainComplex ℝ (univ : Set Thickened) ∅ (subset_univ _)).comm 3 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hd, map_zero]
  have hc0 : relativeHomology.ofChain ℝ univ B (subset_univ _) 3 c = 0 := by
    have h1 := homologyMap_cycleClass ℝ (relativeChainMap ℝ (ContinuousMap.id Thickened)
      (subset_univ (∅ : Set Thickened)) (subset_univ B) (mapsTo_univ _ _) (mapsTo_empty _ _)) 3 _
      hempty
    have h2 : ((relativeChainMap ℝ (ContinuousMap.id Thickened) (subset_univ (∅ : Set Thickened))
        (subset_univ B) (mapsTo_univ _ _) (mapsTo_empty _ _)).f 3).hom
        (((toRelativeChainComplex ℝ univ ∅ (subset_univ _)).f 3).hom c) =
        ((toRelativeChainComplex ℝ univ B (subset_univ _)).f 3).hom c := by
      have := congrArg (fun φ => (φ.f 3).hom c) (toRelativeChainComplex_relativeChainMap ℝ
        (ContinuousMap.id Thickened) (subset_univ (∅ : Set Thickened)) (subset_univ B)
        (mapsTo_univ _ _) (mapsTo_empty _ _))
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at this
      rw [this, restrictPair_id, singularChainMap_id]
      rfl
    rw [h2] at h1
    rw [relativeHomology.ofChain, ← h1]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hhom.trans hr0)) _
  obtain ⟨m, hm, hmz⟩ :=
    relativeHomology.exists_zsmul_eq_zero_of_ofChain_changeCoeff_eq_zero B 3 c₀ hc₀
    (by
      have h := hc₀.map_addMonoidHom
        (fun n => relativeChainComplex.changeCoeff (Int.castRingHom ℝ) univ B (subset_univ _) n)
        (fun _ x => relativeChainComplex.changeCoeff_d _ (subset_univ _) x)
      rwa [relativeChainComplex.changeCoeff_toRelativeChainComplex] at h)
    (hcc₀.symm.trans hc0)
  -- an orientation has no torsion at an interior point
  let p : Thickened := ((1, 1), ⟨1 / 2, by norm_num, by norm_num⟩)
  have hp : p ∈ Bᶜ := by
    rw [hB]
    rintro (h | h) <;> have := congrArg Subtype.val h <;> norm_num [p] at this
  have hBc : IsClosed B := isClosed_boundary_of_forall_exists_chart fun x =>
    hM.exists_halfSpace_chart x
  rcases hM.exists_chart p with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ⟩
  swap
  · exact hp ⟨Φ, hΦ⟩
  let γ := (relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, Thickened))
    (subset_univ ({⟨p, hp⟩}ᶜ : Set ↥Bᶜ)) (subset_univ ({p}ᶜ : Set Thickened)) (mapsTo_univ _ _)
    (mapsTo_val_compl_singleton ⟨p, hp⟩) 3).hom (μ.toFun ⟨p, hp⟩).val
  have hγ : m • γ = 0 := by
    have h1 := congrArg (relativeHomology.map ℤ (ContinuousMap.id Thickened) (subset_univ B)
      (subset_univ ({p}ᶜ : Set Thickened)) (mapsTo_univ _ _)
      (fun _ hy hyx => hp (mem_singleton_iff.1 hyx ▸ hy)) 3).hom hmz
    rw [map_zsmul, map_zero] at h1
    rwa [hz ⟨p, hp⟩] at h1
  have hγ0 : γ ≠ 0 := map_val_rOrientation_ne_zero hBc μ ⟨p, hp⟩ Φ hΦ
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    Φ hΦ finrank_euclideanSpace_fin
  obtain ⟨a, ha⟩ := h₀.2 γ
  replace ha := (int_smul_eq_zsmul _ a μ₀).symm.trans ha
  have h2 : m * a = 0 := by
    refine h₀.1 ((int_smul_eq_zsmul _ (m * a) μ₀).trans
      (Eq.trans ?_ (int_smul_eq_zsmul _ 0 μ₀).symm))
    rw [mul_zsmul, ha, zero_zsmul]
    exact hγ
  rcases mul_eq_zero.1 h2 with h | h
  · exact hm h
  · exact hγ0 (by rw [← ha, h, zero_zsmul])

end Manifold3.ThickenedTorusVolume
