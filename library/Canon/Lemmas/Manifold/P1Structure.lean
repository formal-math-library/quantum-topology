/-
Constructions and first properties of p₁-structures.
-/
import Canon.Manifold.P1Lift
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix

/-!
# Lemmas on p₁-structures

* `Manifold.continuous_mvfderiv_bundle`: the differential of a `C¹` map to a normed space is
  continuous on the tangent bundle.
* `Manifold.P1Lift.twist`: a p₁-structure turned by a map to the complex matrices of positive
  real determinant.
* `Manifold.P1Lift.det_sign_of_basis`: the determinant condition from one basis.
* `Manifold.P1Lift.homotopic_equivalence`: homotopy relative to the boundary is an equivalence
  relation.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The differential of a `C¹` map to a normed space is continuous on the tangent bundle. -/
theorem continuous_mvfderiv_bundle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) :
    Continuous fun u : TangentBundle I M => mvfderiv I f u.proj u.2 :=
  continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
    (hf.continuous_tangentMap le_rfl))

omit [IsManifold I 1 M] in
/-- A change of basis changes the determinant of the images of a stabilized frame by the
determinant of the change. -/
theorem det_stabilizedFrame {k : ℕ} (h : k + finrank ℝ E = 3) {x : M}
    (L : (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ))
    (b b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    (Matrix.of fun i j => L (stabilizedFrame h b' j) i).det =
      (b.det b' : ℂ) * (Matrix.of fun i j => L (stabilizedFrame h b j) i).det := by
  classical
  let e : Fin k ⊕ Fin (finrank ℝ E) ≃ Fin 3 := finSumFinEquiv.trans (finCongr h)
  have hel : ∀ c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), ∀ i,
      stabilizedFrame h c (e (Sum.inl i)) = (Pi.single i 1, 0) := fun c i => by
    simp [e, stabilizedFrame]
  have her : ∀ c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), ∀ i,
      stabilizedFrame h c (e (Sum.inr i)) = (0, c i) := fun c i => by
    simp [e, stabilizedFrame]
  let Q : Matrix (Fin k ⊕ Fin (finrank ℝ E)) (Fin k ⊕ Fin (finrank ℝ E)) ℝ :=
    Matrix.fromBlocks 1 0 0 (b.toMatrix b')
  have hm : (Matrix.of fun i j => L (stabilizedFrame h b' j) i) =
      (Matrix.of fun i j => L (stabilizedFrame h b j) i) *
        (Matrix.reindex e e (Q.map Complex.ofRealHom)) := by
    ext i j
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
    rcases j with a | a
    · simp [Q, hel, her, Matrix.one_apply]
    · simp [Q, hel, her]
      have hb : ((0 : Fin k → ℝ), b' a) =
          ∑ l, b.toMatrix b' l a • ((0 : Fin k → ℝ), b l) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_sum, Prod.smul_snd]
          exact (b.sum_toMatrix_smul_self b' a).symm
      rw [hb, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, Pi.smul_apply, Complex.real_smul, mul_comm]
  rw [hm, Matrix.det_mul, Matrix.det_reindex_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, ← Basis.det_apply, mul_comm]
  rfl

namespace P1Lift

variable [FiniteDimensional ℝ E] {o : Orientation I M} {k : ℕ}

/-- Two p₁-structures with the same values are equal. -/
theorem ext_toFun {φ ψ : P1Lift o k} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ; cases ψ; simp_all

omit [FiniteDimensional ℝ E] in
/-- The determinant condition of a p₁-structure follows for every basis from one basis. -/
theorem det_sign_of_basis (h : k + finrank ℝ E = 3) {x : M}
    (L : (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ))
    (b₀ : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) {r₀ : ℝ} (hr : r₀ ≠ 0)
    (hiff : 0 < r₀ ↔ b₀.orientation = o.toFun x)
    (hdet : (Matrix.of fun i j => L (stabilizedFrame h b₀ j) i).det = (r₀ : ℂ))
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    ∃ r : ℝ, r ≠ 0 ∧ (0 < r ↔ b.orientation = o.toFun x) ∧
      (Matrix.of fun i j => L (stabilizedFrame h b j) i).det = (r : ℂ) := by
  have hu : b₀.det b ≠ 0 := (b₀.isUnit_det b).ne_zero
  refine ⟨b₀.det b * r₀, mul_ne_zero hu hr, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hu with hd | hd
    · have hne : b.orientation ≠ b₀.orientation := fun e =>
        not_lt.2 hd.le ((Basis.orientation_eq_iff_det_pos b₀ b).1 e.symm)
      rw [mul_pos_iff, and_iff_right_of_imp fun _ => hd]
      constructor
      · rintro (⟨h1, -⟩ | h1)
        · exact absurd h1 (not_lt.2 hd.le)
        · have h2 : b₀.orientation ≠ o.toFun x := fun e => not_lt.2 h1.le (hiff.2 e)
          rcases Basis.orientation_eq_or_eq_neg b (o.toFun x) with h3 | h3
          · exact h3.symm
          · exfalso
            rcases Basis.orientation_eq_or_eq_neg b (b₀.orientation) with h4 | h4
            · exact hne h4.symm
            · rw [h4] at h2
              exact h2 h3.symm
      · intro h1
        refine Or.inr ((lt_or_gt_of_ne hr).resolve_right fun h2 => hne ?_)
        rw [h1, hiff.1 h2]
    · have he : b.orientation = b₀.orientation :=
        ((Basis.orientation_eq_iff_det_pos b₀ b).2 hd).symm
      rw [he, mul_pos_iff_of_pos_left hd, hiff]
  · rw [det_stabilizedFrame h L b₀ b, hdet, Complex.ofReal_mul]

/-- The complex matrices of positive real determinant. -/
def HasPosDet (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ A.det = (r : ℂ)

/-- A p₁-structure turned by a continuous family of complex matrices of positive real
determinant. -/
def twist (φ : P1Lift o k) (g : M → Matrix (Fin 3) (Fin 3) ℂ) (hg : Continuous g)
    (hdet : ∀ x, HasPosDet (g x)) : P1Lift o k where
  toFun x := ((g x).mulVecLin.restrictScalars ℝ) ∘ₗ φ.toFun x
  continuous_toFun :=
    (hg.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd)).matrix_mulVec
      φ.continuous_toFun
  add_finrank := φ.add_finrank
  det_sign x b := by
    obtain ⟨r, hr, hiff, h⟩ := φ.det_sign x b
    obtain ⟨t, ht, h'⟩ := hdet x
    refine ⟨t * r, mul_ne_zero ht.ne' hr, ?_, ?_⟩
    · rw [← hiff, mul_pos_iff_of_pos_left ht]
    · rw [Complex.ofReal_mul, ← h, ← h', ← Matrix.det_mul]
      rfl

/-- The values of a twisted p₁-structure. -/
theorem twist_toFun (φ : P1Lift o k) (g : M → Matrix (Fin 3) (Fin 3) ℂ) (hg : Continuous g)
    (hdet : ∀ x, HasPosDet (g x)) (x : M) (p : (Fin k → ℝ) × TangentSpace I x) :
    (φ.twist g hg hdet).toFun x p = (g x).mulVec (φ.toFun x p) := rfl

/-- Homotopy relative to the boundary is an equivalence relation. -/
theorem homotopic_equivalence : Equivalence (Homotopic (o := o) (k := k)) where
  refl φ := ⟨fun _ => φ, rfl, rfl, φ.continuous_toFun.comp continuous_snd, fun _ _ _ => rfl⟩
  symm := by
    rintro φ _ ⟨F, h0, rfl, hc, hb⟩
    refine ⟨F ∘ unitInterval.symm, by simp, by simp [h0], ?_, fun t x hx => ?_⟩
    · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    · exact (hb _ x hx).trans (hb 1 x hx).symm
  trans := by
    rintro φ ψ χ ⟨F, hF0, hF1, hF, hFb⟩ ⟨G, hG0, hG1, hG, hGb⟩
    let F' : ℝ → P1Lift o k := Set.IccExtend zero_le_one F
    let G' : ℝ → P1Lift o k := Set.IccExtend zero_le_one G
    have hext : ∀ {K : unitInterval → P1Lift o k},
        (Continuous fun q : unitInterval × (Fin k → ℝ) × TangentBundle I M =>
          (K q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) →
        Continuous fun q : ℝ × (Fin k → ℝ) × TangentBundle I M =>
          (Set.IccExtend zero_le_one K q.1).toFun q.2.2.proj (q.2.1, q.2.2.2) :=
      fun hK => hK.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
        continuous_snd)
    refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then F' (2 * t) else G' (2 * t - 1), ?_, ?_, ?_, ?_⟩
    · simp [F', hF0]
    · norm_num [G', Set.IccExtend_apply, hG1]
    · refine (Continuous.if_le
        ((hext hF).comp (show Continuous fun q : unitInterval × (Fin k → ℝ) × TangentBundle I M =>
          ((2 * (q.1 : ℝ)), q.2) by fun_prop))
        ((hext hG).comp (show Continuous fun q : unitInterval × (Fin k → ℝ) × TangentBundle I M =>
          ((2 * (q.1 : ℝ) - 1), q.2) by fun_prop))
        (continuous_subtype_val.comp continuous_fst) (continuous_const (y := (1 / 2 : ℝ)))
        fun q hq => ?_).congr fun q => ?_
      · simp_all
      · simp only [F', G', Function.comp_apply]
        split_ifs <;> rfl
    · intro t x hx
      simp only [F', G', Set.IccExtend_apply]
      split_ifs
      · exact hFb _ x hx
      · exact (hGb _ x hx).trans (hF1 ▸ hFb 1 x hx)

end P1Lift

end Manifold
