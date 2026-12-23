import Canon.Lemmas.Tangle.Higher.BoxEuclidean
import Canon.Lemmas.Tangle.Higher.TangInSimplex
import Canon.Lemmas.Tangle.Higher.TangSimplex

/-!
# Framed tangles in a Euclidean space framed by itself

For `V = ℝ^r` with the framing by itself the simplices `HigherTangle.TangInSimplex` are those of
`HigherTangle.TangSimplex r 0 k`: the charts are the identity and `V × ℝ^d` is the Euclidean
space `ℝ^(r+d)`.

## Main definitions

* `HigherTangle.TangInSimplex.euclideanEquiv`: the bijection.
-/

open scoped Manifold ContDiff

open HigherBord

namespace HigherTangle

variable {r d l k : ℕ} {q : Fin (0 + k) → ℕ}

/-- A simplex of tangles in the self-framed space `ℝ^r` as a simplex of `Tang r 0 k`. -/
noncomputable def TangInSimplex.toEuclidean
    (σ : TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin r))) k q l) :
    TangSimplex r 0 k q l where
  I := σ.I
  M := totalOfEuclidean σ.M
  subset_box _ hx := σ.subset_box _ hx
  isBounded := by
    have h := (σ.isBounded.image
      (PiLp.continuous_ofLp 2 fun _ : Fin r => ℝ)).isBounded
    refine h.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨WithLp.toLp 2 x.1, subset_closure ⟨_, hx, rfl⟩, rfl⟩
  isClosed x hx hbox := by
    have h := map_mem_closure (totalHomeomorph r (0 + k) l).symm.continuous hx
      (t := σ.M) fun y hy => hy
    exact σ.isClosed _ h hbox
  proper K hK hKc := by
    convert (σ.proper K hK hKc).image (totalHomeomorph r (0 + k) l).continuous using 1
    exact ((totalHomeomorph r (0 + k) l).image_eq_preimage_symm (σ.M ∩ Prod.snd ⁻¹' K)).symm
  submersion x hx := by
    have h := σ.submersion _ hx
    rw [familyInChart_euclidean, coordinatesAt_euclidean] at h
    exact h
  cut_submersive i j x hx h1 h2 := by
    have h := σ.cut_submersive i j _ hx h1 h2
    rw [familyInChart_euclidean, coordinatesAt_euclidean] at h
    exact h
  framing s := Framing.ofEuclidean
    (isSubmanifold := fun v hv => by
      obtain ⟨F, hF⟩ := (σ.framing s).isSubmanifold ((euclideanPair r (0 + k)).symm v) hv
      refine ⟨F ∘ (euclideanPair r (0 + k)).symm, ?_⟩
      have h := (isLocalEquation_preimage_equiv_iff (euclideanPair r (0 + k))
        (N := fibre (totalOfEuclidean σ.M) s) (x := (euclideanPair r (0 + k)).symm v)
        (G := F ∘ (euclideanPair r (0 + k)).symm)).1 (by
          convert isLocalEquationAt_euclideanProd_iff.1 hF using 1
          · exact (member_euclidean σ.M s).symm
          · ext z
            simp)
      simpa using h)
    (toFun := fun x t => (σ.framing s).toFun ⟨(euclideanPair r (0 + k)).symm x.1, x.2⟩ t)
    (continuous_toFun := (σ.framing s).continuous_toFun.comp
      ((((euclideanPair r (0 + k)).symm.continuous.comp
        (continuous_subtype_val.comp continuous_fst)).subtype_mk fun p => p.1.2).prodMk
          continuous_snd))
    (map_zero := fun x =>
      ((σ.framing s).map_zero _).trans ((gaussPlane_boxFraming_self
        (fibre (totalOfEuclidean σ.M) s) ((euclideanPair r (0 + k)).symm x.1)).trans (by
          rw [ContinuousLinearEquiv.apply_symm_apply, StableFraming.gaussPlane_self])))
    (map_one := fun x => (σ.framing s).map_one _)
  continuous_framing := σ.continuous_framing.comp
    (((((euclideanPair r (0 + k)).symm.continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk
          fun p => p.1.2).prodMk continuous_snd)

/-- A simplex of `Tang r 0 k` as a simplex of tangles in the self-framed space `ℝ^r`. -/
noncomputable def TangInSimplex.ofEuclidean (σ : TangSimplex r 0 k q l) :
    TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin r))) k q l where
  I := σ.I
  M := euclideanOfTotal σ.M
  subset_box _ hx := σ.subset_box _ hx
  isBounded := by
    have h := σ.isBounded.isCompact_closure.image
      (PiLp.continuous_toLp 2 fun _ : Fin r => ℝ)
    refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨WithLp.ofLp x.1, subset_closure ⟨_, hx, rfl⟩, rfl⟩
  isClosed x hx hbox := by
    have h := map_mem_closure (totalHomeomorph r (0 + k) l).continuous hx
      (t := σ.M) fun y hy => hy
    exact σ.isClosed _ h hbox
  proper K hK hKc := by
    convert (σ.proper K hK hKc).image (totalHomeomorph r (0 + k) l).symm.continuous using 1
    exact ((totalHomeomorph r (0 + k) l).symm.image_eq_preimage_symm
      (σ.M ∩ Prod.snd ⁻¹' K)).symm
  submersion x hx := by
    rw [familyInChart_euclidean, coordinatesAt_euclidean]
    exact σ.submersion _ hx
  cut_submersive i j x hx h1 h2 := by
    rw [familyInChart_euclidean, coordinatesAt_euclidean]
    exact σ.cut_submersive i j _ hx h1 h2
  framing s :=
    { isSubmanifold := fun v hv => by
        obtain ⟨G, hG⟩ := (σ.framing s).exists_isLocalEquation (euclideanPair r (0 + k) v) hv
        exact ⟨_, isLocalEquationAt_euclideanProd_iff.2
          ((isLocalEquation_preimage_equiv_iff (euclideanPair r (0 + k))).2 hG)⟩
      toFun := fun x t => (σ.framing s).toFun ⟨euclideanPair r (0 + k) x.1, x.2⟩ t
      continuous_toFun := (σ.framing s).continuous_toFun.comp
        ((((euclideanPair r (0 + k)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).subtype_mk fun p => p.1.2).prodMk
            continuous_snd)
      map_zero := fun x => ((σ.framing s).map_zero _).trans
        (gaussPlane_boxFraming_self (fibre σ.M s) x.1).symm
      map_one := fun x => (σ.framing s).map_one _ }
  continuous_framing := σ.continuous_framing.comp
    (((((euclideanPair r (0 + k)).continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk
          fun p => p.1.2).prodMk continuous_snd)

/-- The simplices of tangles in the self-framed space `ℝ^r` are those of `Tang r 0 k`. -/
noncomputable def TangInSimplex.euclideanEquiv :
    TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin r))) k q l ≃
      TangSimplex r 0 k q l where
  toFun := TangInSimplex.toEuclidean
  invFun := TangInSimplex.ofEuclidean
  left_inv _ := TangInSimplex.ext_framing rfl rfl fun _ _ _ _ _ => rfl
  right_inv σ := TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun s v _ _ t =>
    σ.framing_congr_point s ((euclideanPair r (0 + k)).apply_symm_apply v) _ _ t

end HigherTangle
