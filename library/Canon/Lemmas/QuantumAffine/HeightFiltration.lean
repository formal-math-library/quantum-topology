import Canon.Lemmas.QuantumAffine.HighestEigenvector
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.QuantumAffine.TensorCongruence
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.QuantumGroup.QuantumAffineModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation

/-!
# The filtration by height

A grading of a space by rational heights filters its maps by how much they raise. On a type 1
module the sum of the weight spaces of one height, for a linear height taking the value one on
each simple root, is such a grading, and the currents move it by `±1`.

## Main statements

* `QuantumAffine.isFiltration_raisingMaps`, `QuantumAffine.eq_zero_of_mem_raisingMaps`.
* `QuantumGroup.QuantumAffine.exists_height`, `QuantumGroup.QuantumAffine.lsmul_x_mem_raisingMaps`.
-/

open Module

namespace QuantumAffine

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (G : ℚ → Submodule K V)

/-- The maps that raise the height by at least `n`. -/
def raisingMaps (n : ℤ) : Submodule K (End K V) where
  carrier := {a | ∀ h, ∀ v ∈ G h, a v ∈ ⨆ h' ∈ Set.Ici (h + n), G h'}
  add_mem' ha hb h v hv := add_mem (ha h v hv) (hb h v hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ ha h v hv := Submodule.smul_mem _ c (ha h v hv)

variable {G}

/-- A map that shifts the height by `n` raises by `n`. -/
theorem mem_raisingMaps_of_shift {n : ℤ} {a : End K V} (h : ∀ h, ∀ v ∈ G h, a v ∈ G (h + n)) :
    a ∈ raisingMaps G n := fun h₀ v hv =>
  Submodule.mem_iSup_of_mem (h₀ + n)
    (Submodule.mem_iSup_of_mem (Set.mem_Ici.2 le_rfl) (h h₀ v hv))

/-- The heights above a larger bound lie among those above a smaller one. -/
theorem biSup_Ici_mono {h h' : ℚ} (hh : h ≤ h') :
    (⨆ x ∈ Set.Ici h', G x) ≤ ⨆ x ∈ Set.Ici h, G x :=
  biSup_mono fun _ hx => le_trans hh hx

/-- The maps that raise form a filtration. -/
theorem isFiltration_raisingMaps : IsFiltration (raisingMaps G) where
  anti m n hmn a ha h v hv :=
    biSup_Ici_mono (add_le_add le_rfl (Int.cast_le.2 hmn)) (ha h v hv)
  mul_mem {m n a b} ha hb h v hv := by
    refine (iSup₂_le fun h' hh' w hw => ?_ : (⨆ h' ∈ Set.Ici (h + n), G h') ≤
      (⨆ h' ∈ Set.Ici (h + ((m + n : ℤ) : ℚ)), G h').comap a) (hb h v hv)
    refine biSup_Ici_mono ?_ (ha h' w hw)
    rw [Int.cast_add, add_comm (m : ℚ), ← add_assoc]
    exact add_le_add hh' le_rfl
  one_mem := mem_raisingMaps_of_shift fun h v hv => by simpa using hv

/-- A map that raises strictly and preserves the height is zero. -/
theorem eq_zero_of_mem_raisingMaps (hG : iSupIndep G) (htop : ⨆ h, G h = ⊤) {n : ℤ} (hn : 0 < n)
    {a : End K V} (ha : a ∈ raisingMaps G n) (hdiag : ∀ h, ∀ v ∈ G h, a v ∈ G h) : a = 0 := by
  refine LinearMap.ker_eq_top.1 (eq_top_iff.2 (htop ▸ iSup_le fun h v hv => ?_))
  have hle : (⨆ h' ∈ Set.Ici (h + (n : ℚ)), G h') ≤ ⨆ h' ≠ h, G h' := biSup_mono fun h' hh' => ?_
  · exact Submodule.disjoint_def.1 (hG h) _ (hdiag h v hv) (hle (ha h v hv))
  exact fun he => absurd (Set.mem_Ici.1 hh') (by rw [he, not_le]; simpa using hn)

end QuantumAffine

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable (C q V) in
/-- The vectors of height `h`: the sum of the weight spaces of the weights of that height. -/
noncomputable def heightSpace (c : I → ℚ) (h : ℚ) : Submodule ℂ V :=
  ⨆ y ∈ {y : I → ℤ | ∑ i, c i * (y i : ℚ) = h}, weightSpace C q V y

/-- There is a height with value one on each simple root. -/
theorem exists_height [DecidableEq I] (hC : C.IsFiniteType) :
    ∃ c : I → ℚ, ∀ j, ∑ i, c i * (C.cartan i j : ℚ) = 1 :=
  exists_functional_one_on_columns (a := Matrix.of C.cartan) hC.det_cartan_pos.ne'

variable {c : I → ℚ}

/-- The heights are independent. -/
theorem iSupIndep_heightSpace (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    iSupIndep (heightSpace C q V c) := fun h => by
  refine ((iSupIndep_weightSpace hq).disjoint_biSup_biSup
    (s := {y : I → ℤ | ∑ i, c i * (y i : ℚ) = h})
    (t := {y : I → ℤ | ∑ i, c i * (y i : ℚ) ≠ h}) ?_).mono le_rfl ?_
  · exact Set.disjoint_left.2 fun y h1 h2 => h2 h1
  · exact iSup₂_le fun h' hne => iSup₂_le fun y hy =>
      le_biSup (weightSpace C q V) (show y ∈ {y : I → ℤ | ∑ i, c i * (y i : ℚ) ≠ h} from
        fun he => hne (hy.symm.trans he))

/-- The heights of a type 1 module span it. -/
theorem iSup_heightSpace (h1 : IsTypeOne C q V) : ⨆ h, heightSpace C q V c h = ⊤ :=
  eq_top_iff.2 <| h1.2 ▸ iSup_le fun y => le_iSup_of_le (∑ i, c i * (y i : ℚ))
    (le_biSup (weightSpace C q V) (show y ∈ {_z : I → ℤ | _ = _} from rfl))

/-- An element of weight zero preserves the heights. -/
theorem smul_mem_heightSpace {u : QuantumAffine C q} (hu : ∀ i, Commute (k C q 1 i) u) (h : ℚ) :
    ∀ v ∈ heightSpace C q V c h, u • v ∈ heightSpace C q V c h := by
  show heightSpace C q V c h ≤ (heightSpace C q V c h).comap (Algebra.lsmul ℂ ℂ V u)
  refine iSup₂_le fun y hy v hv => ?_
  refine Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy fun i => ?_)
  rw [Algebra.lsmul_apply, ← mul_smul, (hu i).eq, mul_smul, hv i, smul_comm]

/-- A current moves the height by its sign. -/
theorem x_smul_mem_heightSpace (hc : ∀ j, ∑ i, c i * (C.cartan i j : ℚ) = 1) (s : ℤˣ) (j : I)
    (r : ℤ) (h : ℚ) :
    ∀ v ∈ heightSpace C q V c h, x C q s j r • v ∈ heightSpace C q V c (h + ((s : ℤ) : ℚ)) := by
  show heightSpace C q V c h ≤ (heightSpace C q V c _).comap (Algebra.lsmul ℂ ℂ V (x C q s j r))
  refine iSup₂_le fun y hy v hv => ?_
  refine Submodule.mem_iSup_of_mem (fun i => y i + (s : ℤ) * C.cartan i j)
    (Submodule.mem_iSup_of_mem ?_ fun i => ?_)
  · show ∑ i, c i * (((y i + (s : ℤ) * C.cartan i j : ℤ)) : ℚ) = h + ((s : ℤ) : ℚ)
    simp only [Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm (c _), ← Finset.mul_sum, hc, mul_one]
    rw [show ∑ i, c i * (y i : ℚ) = h from hy]
  · rw [Algebra.lsmul_apply, ← mul_smul, k_mul_x, smul_assoc, mul_smul, hv i,
      smul_comm (x C q s j r), smul_smul, ← Units.val_mul, ← zpow_add, add_comm]

/-- A current raises by its sign. -/
theorem lsmul_x_mem_raisingMaps (hc : ∀ j, ∑ i, c i * (C.cartan i j : ℚ) = 1) (s : ℤˣ) (j : I)
    (r : ℤ) : Algebra.lsmul ℂ ℂ V (x C q s j r) ∈ raisingMaps (heightSpace C q V c) (s : ℤ) :=
  mem_raisingMaps_of_shift fun h v hv => by
    simpa using! x_smul_mem_heightSpace hc s j r h v hv

/-- An element of weight zero raises by zero. -/
theorem lsmul_mem_raisingMaps_zero {u : QuantumAffine C q} (hu : ∀ i, Commute (k C q 1 i) u) :
    Algebra.lsmul ℂ ℂ V u ∈ raisingMaps (heightSpace C q V c) 0 :=
  mem_raisingMaps_of_shift fun h v hv => by simpa using smul_mem_heightSpace hu h v hv

/-- A map that scales with the `k_i` as an element of a weight moves the heights by the height of
that weight. -/
theorem mem_raisingMaps_of_k_mul {a : End ℂ V} {n : I → ℤ} {N : ℤ}
    (hN : ∑ i, c i * (n i : ℚ) = N)
    (ha : ∀ i, Algebra.lsmul ℂ ℂ V (k C q 1 i) * a =
      ((qPow C q i ^ n i : ℂˣ) : ℂ) • (a * Algebra.lsmul ℂ ℂ V (k C q 1 i))) :
    a ∈ raisingMaps (heightSpace C q V c) N := by
  refine mem_raisingMaps_of_shift fun h => ?_
  show heightSpace C q V c h ≤ (heightSpace C q V c _).comap a
  refine iSup₂_le fun y hy v hv => ?_
  refine Submodule.mem_iSup_of_mem (y + n) (Submodule.mem_iSup_of_mem ?_ fun i => ?_)
  · show ∑ i, c i * ((y i + n i : ℤ) : ℚ) = h + N
    simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, hN]
    rw [show ∑ i, c i * (y i : ℚ) = h from hy]
  · have := LinearMap.congr_fun (ha i) v
    simp only [Module.End.mul_apply, Algebra.lsmul_apply, LinearMap.smul_apply, hv i, map_smul,
      smul_smul, ← Units.val_mul, ← zpow_add] at this
    rw [this, add_comm, Pi.add_apply]

end QuantumGroup.QuantumAffine
