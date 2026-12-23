/-
The adjoint of a resolution of an edge with a loop resolves the edge with the dual loop.
-/
import Canon.Lemmas.StringNet.GappedBoundary.LoopColour
import Canon.Lemmas.TensorCat.CStar.HomCore

/-!
# The adjoint of a resolution

* `StringNet.sum_adjoint_resolution`: daggers of the resolutions of a family of objects towards one
  simple object resolve one object into the simple objects.
-/

universe v u

noncomputable section

namespace StringNet

open CategoryTheory TensorCat DaggerCategory
open scoped ComplexOrder

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D]

omit [DaggerCategory D] in
/-- An endomorphism that fixes all morphisms from simple objects is the identity. -/
theorem eq_id_of_forall_comp {T : D} (Φ : T ⟶ T)
    (h : ∀ (z : SimpleClass D) (f : z.out ⟶ T), f ≫ Φ = f) : Φ = 𝟙 T := by
  obtain ⟨d⟩ := nonempty_decomposition_out ℂ T
  rw [← Category.id_comp Φ, ← d.total, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun t _ => by rw [Category.assoc, h]

variable [Fintype (SimpleClass D)] (tr : ∀ m : D, (m ⟶ m) →ₗ[ℂ] ℂ)
  (hcomm : ∀ {m n : D} (f : m ⟶ n) (g : n ⟶ m), tr m (f ≫ g) = tr n (g ≫ f))
  (hpos : ∀ i : SimpleClass D, 0 < tr i.out (𝟙 i.out))

include hcomm hpos

/-- **The adjoint of a resolution.** Let the morphisms `T y ⟶ y'` and `y' ⟶ T y` turn into
morphisms `y ⟶ T'` and `T' ⟶ y`, all of the former kind, with the same traces of products. Then the
daggers of the resolutions of the objects `T y` towards `y'` turn, with the ratios of the
dimensions as weights, into a resolution of `T'`. -/
theorem sum_adjoint_resolution (y' : SimpleClass D) (T' : D) (T : SimpleClass D → D)
    (rin : ∀ y, (T y ⟶ y'.out) →ₗ[ℂ] (y.out ⟶ T')) (hsurj : ∀ y, Function.Surjective (rin y))
    (rout : ∀ y, (y'.out ⟶ T y) → (T' ⟶ y.out))
    (htr : ∀ y g h, tr y.out (rin y g ≫ rout y h) = tr (T y) (g ≫ h)) :
    ∑ y, ∑ i : Fin (resolution ℂ (T y) y'.out).length,
      (tr y.out (𝟙 _) / tr y'.out (𝟙 _)) • (rout y (dagger ((resolution ℂ (T y) y'.out).get i).2) ≫
        rin y (dagger ((resolution ℂ (T y) y'.out).get i).1)) = 𝟙 T' := by
  classical
  have : Limits.HasKernels D := IsLocallyFinite.hasKernels ℂ D
  choose n b P hL hP using fun y => resolution_spec ℂ (T y) y'
  have key : ∀ y, ∑ i : Fin (resolution ℂ (T y) y'.out).length,
      (tr y.out (𝟙 _) / tr y'.out (𝟙 _)) • (rout y (dagger ((resolution ℂ (T y) y'.out).get i).2) ≫
        rin y (dagger ((resolution ℂ (T y) y'.out).get i).1)) =
      ∑ i, (tr y.out (𝟙 _) / tr y'.out (𝟙 _)) •
        (rout y (dagger (P y i)) ≫ rin y (dagger (b y i))) := fun y => by
    have hlen : (resolution ℂ (T y) y'.out).length = n y := by rw [hL y, List.length_ofFn]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun r => ?_
    simp [List.getElem_of_eq (hL y)]
    rfl
  simp only [key]
  have hdual : ∀ z i j, rin z (dagger (b z j)) ≫ rout z (dagger (P z i)) =
      if j = i then (tr y'.out (𝟙 _) / tr z.out (𝟙 _)) • 𝟙 z.out else 0 := fun z i j => by
    obtain ⟨c, hc⟩ := (IsLocallyFinite.bijective_algebraMap_end ℂ z.out).2
      (rin z (dagger (b z j)) ≫ rout z (dagger (P z i)))
    have hc' := hc.symm.trans (Algebra.algebraMap_eq_smul_one c)
    have h1 := (htr z (dagger (b z j)) (dagger (P z i))).trans (hcomm _ _)
    rw [← dagger_comp, hP z i j, hc'] at h1
    rw [hc']
    change tr z.out (c • 𝟙 z.out) = _ at h1
    rw [map_smul, smul_eq_mul] at h1
    have hz : tr z.out (𝟙 z.out) ≠ 0 := (hpos z).ne'
    split_ifs at h1 ⊢ with hij
    · rw [dagger_id] at h1
      rw [← h1, mul_div_cancel_right₀ _ hz]
      rfl
    · rw [map_zero, map_zero] at h1
      rw [(mul_eq_zero.1 h1).resolve_right hz, zero_smul]
  refine eq_id_of_forall_comp _ fun z f => ?_
  obtain ⟨g, rfl⟩ := hsurj z f
  have hg : g = ∑ i, starRingEnd ℂ ((b z).repr (dagger g) i) • dagger (b z i) := by
    conv_lhs => rw [← dagger_dagger g, ← (b z).sum_repr (dagger g), map_sum]
    exact Finset.sum_congr rfl fun i _ => dagger_smul _ _
  rw [Preadditive.comp_sum, Finset.sum_eq_single z]
  · rw [Preadditive.comp_sum]
    conv_rhs => rw [hg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : rin z g ≫ rout z (dagger (P z i)) =
        starRingEnd ℂ ((b z).repr (dagger g) i) •
          (tr y'.out (𝟙 _) / tr z.out (𝟙 _)) • 𝟙 z.out := by
      conv_lhs => rw [hg, map_sum, Preadditive.sum_comp]
      rw [Finset.sum_eq_single i]
      · rw [map_smul, Linear.smul_comp, hdual, if_pos rfl]
      · intro j _ hj
        rw [map_smul, Linear.smul_comp, hdual, if_neg hj, smul_zero]
      · simp
    rw [Linear.comp_smul, ← Category.assoc, h1, Linear.smul_comp, Linear.smul_comp,
      Category.id_comp, map_smul, smul_smul, smul_smul]
    congr 1
    have hz : tr z.out (𝟙 z.out) ≠ 0 := (hpos z).ne'
    have hy : tr y'.out (𝟙 y'.out) ≠ 0 := (hpos y').ne'
    field_simp
  · intro y _ hy
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Linear.comp_smul, ← Category.assoc,
      SimpleClass.homOrthogonal_out.eq_zero (Ne.symm hy) (rin z g ≫ rout y (dagger (P y i))),
      Limits.zero_comp, smul_zero]
  · simp

end StringNet
