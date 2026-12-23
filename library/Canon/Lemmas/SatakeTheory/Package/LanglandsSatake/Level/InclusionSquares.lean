import Canon.Lemmas.LanglandsSatake.Exact.AmbientBaseChange
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.InclusionNatural

/-!
# The action and the projection over the inclusion of the next level

The projection from the ambient over an algebra is cartesian over the inclusion of one level in
the next, and so is the map of a family of matrices which keeps the new top slots, this being an
automorphism followed by the projection.  The jets of order `2 * (N + 1)` act by such a family,
and on the slots of level `N` through the jets of order `2 * N`.

## Main results

* `LanglandsSatake.isPullback_ambientInclusion_projection`
* `LanglandsSatake.isPullback_ambientInclusion_familyAction`
* `LanglandsSatake.exists_truncation`, `LanglandsSatake.slotMatrix_mul_jetMatrix`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

section Family

variable (K : Type u) [CommRing K] [Algebra k K]

/-- The projection is cartesian over the inclusion. -/
theorem isPullback_ambientInclusion_projection :
    IsPullback (ρ.ambientProjection N K).left (ρ.ambientInclusion N K).left
      (ρ.ambientInclusion N k).left (ρ.ambientProjection (N + 1) K).left := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_ambientProjection ρ (N + 1) K)
  · rw [Over.w, Over.w]
    exact isPullback_ambientProjection ρ N K
  · rw [MatrixRealisation.ambientProjection_left_eq_ambientMap,
      MatrixRealisation.ambientProjection_left_eq_ambientMap]
    exact (ambientInclusion_ambientMap ρ N (algebraMap k K) _ _ _ _ fun j =>
      ⟨0, 1, by simp, by simp⟩).symm

variable {K}

/-- A map of a family is an automorphism followed by the projection. -/
theorem ambientMap_id_comp_projection (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K)
    (hC : ∀ j, ∃ D, C j * D = 1) :
    ρ.ambientMap N (RingHom.id K) C hC ≫ (ρ.ambientProjection N K).left =
      (ρ.familyAction N C hC).left := by
  have e : ∀ j, C j * (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (RingHom.id K) = C j :=
    fun j => by rw [RingHom.coe_id, Matrix.map_id, mul_one]
  rw [MatrixRealisation.ambientProjection_left_eq_ambientMap,
    ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨(hC j).choose, by rw [e j, (hC j).choose_spec]⟩]
  exact ρ.ambientMap_congr N (RingHom.id_comp _) (funext e) _ _

omit [Algebra k K] in
/-- A family of invertible matrices over the scalars gives an automorphism. -/
theorem isIso_ambientMap_id (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K)
    (hC : ∀ j, ∃ D, C j * D = 1) : IsIso (ρ.ambientMap N (RingHom.id K) C hC) := by
  choose D hD using id hC
  have hD' : ∀ j, D j * C j = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hθ : ∀ (A B : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K) (hA : ∀ j, ∃ E, A j * E = 1)
      (hB : ∀ j, ∃ E, B j * E = 1), (∀ j, A j * B j = 1) →
      ρ.ambientMap N (RingHom.id K) A hA ≫ ρ.ambientMap N (RingHom.id K) B hB = 𝟙 _ := by
    intro A B hA hB h
    have e : ∀ j, A j * (B j).map (RingHom.id K) = 1 := fun j => by
      rw [RingHom.coe_id, Matrix.map_id, h j]
    rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨1, by rw [e j, mul_one]⟩]
    exact (ρ.ambientMap_congr N rfl (funext e) _ fun j => ⟨1, mul_one 1⟩).trans
      (ρ.ambientMap_one N fun j => ⟨1, mul_one 1⟩)
  exact ⟨ρ.ambientMap N (RingHom.id K) D fun j => ⟨C j, hD' j⟩,
    hθ C D hC _ hD, hθ D C _ hC hD'⟩

/-- A family that keeps the new top slots is cartesian over the inclusion. -/
theorem isPullback_ambientInclusion_familyAction
    (C₀ : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K) (hC₀ : ∀ j, ∃ E, C₀ j * E = 1)
    (C : ∀ j, Matrix (ρ.Slots j (N + 1)) (ρ.Slots j (N + 1)) K) (hC : ∀ j, ∃ E, C j * E = 1)
    (h : ∀ j, ∃ (F : Matrix (ρ.Slots j N) (Fin (ρ.size j)) K)
      (D : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K), IsUnit D.det ∧
        ρ.slotMatrix j N K * C j = Matrix.fromBlocks (C₀ j) F 0 D * ρ.slotMatrix j N K) :
    IsPullback (ρ.familyAction N C₀ hC₀).left (ρ.ambientInclusion N K).left
      (ρ.ambientInclusion N k).left (ρ.familyAction (N + 1) C hC).left := by
  have := isIso_ambientMap_id ρ N C₀ hC₀
  have := isIso_ambientMap_id ρ (N + 1) C hC
  rw [← ambientMap_id_comp_projection ρ N C₀ hC₀, ← ambientMap_id_comp_projection ρ (N + 1) C hC]
  exact (IsPullback.of_horiz_isIso
    ⟨(ambientInclusion_ambientMap ρ N (RingHom.id K) C₀ hC₀ C hC h).symm⟩).paste_horiz
      (isPullback_ambientInclusion_projection ρ N K)

end Family

/-- Forgetting the top coefficients is a map from the jets of order `2 * N`. -/
theorem exists_truncation :
    ∃ π : JetAlgebra k H (2 * N) →ₐ[k] JetAlgebra k H (2 * (N + 1)), ∀ (a : H) (n : ℕ),
      n < 2 * N → π (JetAlgebra.coordinate a n) = JetAlgebra.coordinate a n := by
  obtain ⟨π, hπ⟩ := JetAlgebra.exists_of_truncated (k := k) (m := 2 * N)
    (C := JetAlgebra k H (2 * (N + 1))) (fun a => PowerSeries.mk (JetAlgebra.coordinate a))
    (fun a b n _ => by simp [JetAlgebra.coordinate_add])
    (fun c a n _ => by simp [JetAlgebra.coordinate_smul])
    (fun n hn => by
      simp [JetAlgebra.coordinate_one (show n < 2 * (N + 1) by omega), PowerSeries.coeff_one])
    (fun a b n hn => by
      simp [JetAlgebra.coordinate_mul a b (show n < 2 * (N + 1) by omega), PowerSeries.coeff_mul])
  exact ⟨π, fun a n hn => by rw [hπ a n hn, PowerSeries.coeff_mk]⟩

/-- The leading matrix of the universal jet is invertible. -/
theorem isUnit_det_coordinate_zero (j : Fin ρ.count) {m : ℕ} (hm : 0 < m) :
    IsUnit (Matrix.of fun b a : Fin (ρ.size j) =>
      JetAlgebra.coordinate (k := k) (m := m) (ρ.coeff j a b) 0).det := by
  classical
  let f : H →+* JetAlgebra k H m :=
    { toFun := fun h => JetAlgebra.coordinate h 0
      map_one' := by rw [JetAlgebra.coordinate_one hm, if_pos rfl]
      map_mul' := fun a b => by simp [JetAlgebra.coordinate_mul a b hm]
      map_zero' := by simpa using JetAlgebra.coordinate_smul (k := k) (m := m) 0 (0 : H) 0
      map_add' := fun a b => JetAlgebra.coordinate_add a b 0 }
  refine Matrix.isUnit_det_of_right_inverse
    (B := Matrix.of fun a c => f (HopfAlgebra.antipode k (ρ.coeff j c a))) ?_
  ext b c
  have hanti := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H))
    (ρ.coeff j c b)
  simp only [LinearMap.comp_apply, (ρ.isComatrix j).1, map_sum, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, Algebra.linearMap_apply, (ρ.isComatrix j).2] at hanti
  calc _ = f (∑ a, HopfAlgebra.antipode k (ρ.coeff j c a) * ρ.coeff j a b) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    _ = _ := by
        rw [hanti, apply_ite (algebraMap k H), map_one, map_zero, apply_ite f, map_one, map_zero,
          Matrix.one_apply]
        exact if_congr eq_comm rfl rfl

/-- The jets keep the new top slots and act on the old ones through the lower jets. -/
theorem slotMatrix_mul_jetMatrix (j : Fin ρ.count)
    (π : JetAlgebra k H (2 * N) →ₐ[k] JetAlgebra k H (2 * (N + 1)))
    (hπ : ∀ (a : H) (n : ℕ), n < 2 * N →
      π (JetAlgebra.coordinate a n) = JetAlgebra.coordinate a n) :
    ∃ (F : Matrix (ρ.Slots j N) (Fin (ρ.size j)) (JetAlgebra k H (2 * (N + 1))))
      (D : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (JetAlgebra k H (2 * (N + 1)))),
      IsUnit D.det ∧ ρ.slotMatrix j N _ * ρ.jetMatrix j (N + 1) =
        Matrix.fromBlocks ((ρ.jetMatrix j N).map π) F 0 D * ρ.slotMatrix j N _ := by
  let C := ρ.jetMatrix j (N + 1)
  refine ⟨Matrix.of fun p a => C (ρ.slotInclusion j N (.inl p)) (ρ.slotInclusion j N (.inr a)),
    Matrix.of fun b a => C (ρ.slotInclusion j N (.inr b)) (ρ.slotInclusion j N (.inr a)), ?_, ?_⟩
  · convert isUnit_det_coordinate_zero ρ j (m := 2 * (N + 1)) (by omega) using 3
    ext b a
    simp [C, MatrixRealisation.jetMatrix, MatrixRealisation.slotInclusion]
  · ext x y
    have hl : (ρ.slotMatrix j N (JetAlgebra k H (2 * (N + 1))) * C) x y =
        C (ρ.slotInclusion j N x) y := by
      simp [MatrixRealisation.slotMatrix, Matrix.mul_apply]
    rw [hl]
    obtain ⟨a, s, hs⟩ := y
    rcases Nat.eq_zero_or_pos s with rfl | h1
    · refine Eq.trans ?_ (ρ.mul_slotMatrix_bottom N _ j _ x a).symm
      obtain ⟨b, s'⟩ | b := x <;>
        simp [C, MatrixRealisation.jetMatrix, MatrixRealisation.slotInclusion]
    obtain ⟨z, hz⟩ : ∃ z, ρ.slotInclusion j N z = ⟨a, ⟨s, hs⟩⟩ := by
      rcases Nat.lt_or_ge s (2 * N + 1) with h2 | h2
      · exact ⟨Sum.inl ⟨a, ⟨s - 1, by omega⟩⟩, by simp [MatrixRealisation.slotInclusion]; omega⟩
      · exact ⟨Sum.inr a, by simp [MatrixRealisation.slotInclusion]; omega⟩
    rw [← hz, MatrixRealisation.mul_slotMatrix_slotInclusion]
    obtain ⟨b, s'⟩ | b := x <;> obtain ⟨c, t⟩ | c := z
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, C, MatrixRealisation.jetMatrix,
        Matrix.of_apply, MatrixRealisation.slotInclusion, Sum.elim_inl, Fin.le_def]
      by_cases hle : s'.1 ≤ t.1
      · rw [if_pos hle, if_pos (by omega), Nat.add_sub_add_right, hπ _ _ (by omega)]
      · rw [if_neg hle, if_neg (by omega), map_zero]
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₁, C, MatrixRealisation.jetMatrix, Matrix.of_apply,
        MatrixRealisation.slotInclusion, Sum.elim_inl, Sum.elim_inr, Fin.le_def]
      rw [if_neg (by omega), Matrix.zero_apply]
    · rfl

end SatakePackage.LanglandsSatake

end
