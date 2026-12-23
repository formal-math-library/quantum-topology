import Canon.Other.Proofs.LinkHomology.Subcomplex
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

/-!
# The splitting behind invariance under the third Reidemeister move

A complex is cut into five blocks `A`, `B`, `C`, `E`, `L`; in the application these are the
resolutions `000`, `010`, `100`, `110` of three crossings and all those that resolve the last one
by `1`. The map `α : E → B` adds a circle labelled `1`. Under the stated identities the complex is
the direct sum of three subcomplexes, two of them acyclic and the third a copy of `C ⊕ L`.
-/

namespace Canon.LinkHomology

open LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The five projections and the map `α` of a triangle in a complex with differential `d`. -/
structure TriangleBlocks (d : M →ₗ[R] M) where
  /-- The five projections, in the order `A`, `B`, `C`, `E`, `L`. -/
  proj : Fin 5 → M →ₗ[R] M
  /-- The map from the fourth block to the second that adds a circle with label `1`. -/
  unit : M →ₗ[R] M
  sum_proj : ∀ x, proj 0 x + proj 1 x + proj 2 x + proj 3 x + proj 4 x = x
  proj_proj : ∀ i j x, proj i (proj j x) = if i = j then proj j x else 0
  d_d : ∀ x, d (d x) = 0
  d_A : ∀ x, proj 3 (d (proj 0 x)) = 0
  d_B : ∀ x, proj 0 (d (proj 1 x)) = 0 ∧ proj 2 (d (proj 1 x)) = 0
  d_C : ∀ x, proj 0 (d (proj 2 x)) = 0 ∧ proj 1 (d (proj 2 x)) = 0
  d_E : ∀ x, proj 0 (d (proj 3 x)) = 0 ∧ proj 1 (d (proj 3 x)) = 0 ∧ proj 2 (d (proj 3 x)) = 0
  d_L : ∀ x i, i ≠ 4 → proj i (d (proj 4 x)) = 0
  proj_unit : ∀ x, proj 1 (unit x) = unit x
  unit_proj : ∀ x, unit (proj 3 x) = unit x
  d_unit : ∀ x, proj 3 (d (unit x)) = -proj 3 x
  unit_stable : ∀ x, ∃ y, proj 1 (d (unit x)) = unit y
  split_injective : ∀ w x, proj 1 (d (proj 0 w)) + unit x = 0 → proj 0 w = 0
  split_surjective : ∀ b, ∃ w x, proj 1 b = proj 1 (d (proj 0 w)) + unit x

namespace TriangleBlocks

variable {d : M →ₗ[R] M} (T : TriangleBlocks d)

/-- The map `β`: the unit after the differential from `C` to `E`. -/
def correction : M →ₗ[R] M := T.unit ∘ₗ d ∘ₗ T.proj 2

/-- The first summand: `x + β x + y` with `x` in `C` and `y` in `L`. -/
def essential : Submodule R M := range (T.proj 2 + T.correction) ⊔ range (T.proj 4)

/-- The second summand: `z + d w` with `z`, `w` in `A`. -/
def bottom : Submodule R M := range (T.proj 0) ⊔ (range (T.proj 0)).map d

/-- The third summand: `α z + d (α w)` with `z`, `w` in `E`. -/
def circle : Submodule R M := range T.unit ⊔ (range T.unit).map d

theorem proj_self (i : Fin 5) (x : M) : T.proj i (T.proj i x) = T.proj i x := by
  simp [T.proj_proj]

theorem proj_ne {i j : Fin 5} (h : i ≠ j) (x : M) : T.proj i (T.proj j x) = 0 := by
  simp [T.proj_proj, h]

theorem proj_unit_of_ne {i : Fin 5} (h : i ≠ 1) (x : M) : T.proj i (T.unit x) = 0 := by
  rw [← T.proj_unit, T.proj_ne h]

theorem proj_d_unit_of_bottom (x : M) :
    T.proj 0 (d (T.unit x)) = 0 ∧ T.proj 2 (d (T.unit x)) = 0 := by
  rw [← T.proj_unit]
  exact T.d_B _

/-- The components of an element of the first summand determine it. -/
theorem eq_of_mem_essential {v : M} (h : v ∈ T.essential) :
    v = T.proj 2 v + T.correction v + T.proj 4 v ∧ T.proj 3 v = 0 := by
  obtain ⟨a, ⟨x, rfl⟩, b, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  simp [correction, T.proj_proj, T.proj_unit_of_ne]

theorem mem_essential (x y : M) : T.proj 2 x + T.correction x + T.proj 4 y ∈ T.essential :=
  Submodule.add_mem_sup ⟨x, rfl⟩ ⟨y, rfl⟩

theorem correction_proj (x : M) : T.correction (T.proj 2 x) = T.correction x := by
  simp [correction, T.proj_self]

theorem map_essential_le : T.essential.map d ≤ T.essential := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hv, hv3⟩ := T.eq_of_mem_essential hv
  set u := d v with hu
  have h0 : T.proj 0 u = 0 := by
    rw [hu, hv]
    simp [correction, (T.d_C v).1, (T.proj_d_unit_of_bottom _).1, T.d_L v 0 (by decide)]
  have h1 : ∃ y, T.proj 1 u = T.unit y := by
    obtain ⟨y, hy⟩ := T.unit_stable (d (T.proj 2 v))
    refine ⟨y, ?_⟩
    rw [hu, hv]
    simp [correction, (T.d_C v).2, hy, T.d_L v 1 (by decide)]
  have h3 : T.proj 3 u = 0 := by
    rw [hu, hv]
    simp [correction, T.d_unit, T.d_L v 3 (by decide)]
  obtain ⟨y, hy⟩ := h1
  have hu' : u = T.proj 2 u + T.unit y + T.proj 4 u := by
    conv_lhs => rw [← T.sum_proj u, h0, hy, h3]
    abel
  have hE : T.proj 3 (d (T.proj 2 u)) = T.proj 3 y := by
    have h := congrArg (fun w => T.proj 3 (d w)) hu'
    rw [hu, T.d_d] at h
    simp only [map_zero, map_add, T.d_unit, T.d_L _ 3 (by decide), add_zero] at h
    rw [← hu] at h
    exact (add_neg_eq_zero.1 h.symm)
  have hcorr : T.correction u = T.unit y := by
    rw [← T.unit_proj y, ← hE, T.unit_proj]
    rfl
  rw [hu', ← hcorr]
  exact T.mem_essential _ _

include T in
theorem map_sup_map_le (S : Submodule R M) : (S ⊔ S.map d).map d ≤ S ⊔ S.map d := by
  have h : (S.map d).map d = ⊥ := by
    refine le_bot_iff.1 ?_
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact T.d_d x
  rw [Submodule.map_sup, h, sup_bot_eq]
  exact le_sup_right

theorem map_bottom_le : T.bottom.map d ≤ T.bottom := T.map_sup_map_le _

theorem map_circle_le : T.circle.map d ≤ T.circle := T.map_sup_map_le _

theorem isAcyclic_bottom : IsAcyclicSubcomplex d T.bottom := by
  refine le_antisymm ?_ (le_inf T.map_bottom_le ?_)
  · rintro v ⟨hv, hd⟩
    obtain ⟨_, ⟨z, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    have hz : T.proj 0 z = 0 := by
      refine T.split_injective z 0 ?_
      have : d (T.proj 0 z) = 0 := by simpa [T.d_d] using hd
      simp [this]
    rw [hz, zero_add]
    exact Submodule.mem_map_of_mem (Submodule.mem_sup_left hw)
  · rintro _ ⟨x, -, rfl⟩
    exact T.d_d x

theorem isAcyclic_circle : IsAcyclicSubcomplex d T.circle := by
  refine le_antisymm ?_ (le_inf T.map_circle_le ?_)
  · rintro v ⟨hv, hd⟩
    obtain ⟨_, ⟨z, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    have hz : d (T.unit z) = 0 := by simpa [T.d_d] using hd
    have h3 := T.d_unit z
    rw [hz, map_zero] at h3
    rw [← T.unit_proj, neg_eq_zero.1 h3.symm, map_zero, zero_add]
    exact Submodule.mem_map_of_mem (Submodule.mem_sup_left hw)
  · rintro _ ⟨x, -, rfl⟩
    exact T.d_d x

/-- Decomposing an element of a submodule that is stable under `d`, the projections and the map
`α` and in which the second block splits gives an essential component in the submodule. -/
theorem exists_decomposition_mem {S : Submodule R M} (hd : ∀ x ∈ S, d x ∈ S)
    (hproj : ∀ i, ∀ x ∈ S, T.proj i x ∈ S) (hunit : ∀ x ∈ S, T.unit x ∈ S)
    (hsplit : ∀ b ∈ S, ∃ w ∈ S, ∃ x, T.proj 1 b = T.proj 1 (d (T.proj 0 w)) + T.unit x)
    {m : M} (hm : m ∈ S) :
    ∃ u ∈ T.essential, ∃ v ∈ T.bottom, ∃ w ∈ T.circle, m = u + v + w ∧ u ∈ S := by
  -- fix the fourth block, then the second, the third, the first and the last
  set c : M := d (T.unit (-T.proj 3 m)) with hc
  have hcS : c ∈ S := hd _ (hunit _ (S.neg_mem (hproj 3 m hm)))
  have hc3 : T.proj 3 c = T.proj 3 m := by rw [hc, T.d_unit, map_neg, neg_neg, T.proj_self]
  set m₁ := m - c with hm₁
  have hm₁3 : T.proj 3 m₁ = 0 := by rw [hm₁, map_sub, hc3, sub_self]
  obtain ⟨w, hwS, x, hwx⟩ := hsplit m₁ (S.sub_mem hm hcS)
  have hdw : d (T.proj 0 w) ∈ S := hd _ (hproj 0 w hwS)
  have hxS : T.unit x ∈ S := by
    rw [eq_sub_of_add_eq' hwx.symm]
    exact S.sub_mem (hproj 1 _ (S.sub_mem hm hcS)) (hproj 1 _ hdw)
  set m₂ := m₁ - d (T.proj 0 w) - T.unit x with hm₂
  have hm₂S : m₂ ∈ S := S.sub_mem (S.sub_mem (S.sub_mem hm hcS) hdw) hxS
  have hm₂3 : T.proj 3 m₂ = 0 := by
    simp [hm₂, hm₁3, T.d_A, T.proj_unit_of_ne]
  have hm₂1 : T.proj 1 m₂ = 0 := by
    rw [hm₂, map_sub, map_sub, T.proj_unit, hwx]
    abel
  refine ⟨T.proj 2 m₂ + T.correction m₂ + T.proj 4 m₂, T.mem_essential _ _,
    T.proj 0 m₂ + d (T.proj 0 w), Submodule.add_mem_sup ⟨m₂, rfl⟩
      (Submodule.mem_map_of_mem ⟨w, rfl⟩),
    (T.unit x - T.correction m₂) + c, Submodule.add_mem_sup
      (Submodule.sub_mem _ ⟨x, rfl⟩ ⟨d (T.proj 2 m₂), rfl⟩)
      (Submodule.mem_map_of_mem ⟨_, rfl⟩), ?_,
    S.add_mem (S.add_mem (hproj 2 _ hm₂S) (hunit _ (hd _ (hproj 2 _ hm₂S)))) (hproj 4 _ hm₂S)⟩
  have h := T.sum_proj m₂
  rw [hm₂1, hm₂3] at h
  have hm : m = m₂ + d (T.proj 0 w) + T.unit x + c := by rw [hm₂, hm₁]; abel
  rw [hm]
  conv_lhs => rw [← h]
  abel

/-- Every element is the sum of one element of each summand. -/
theorem exists_decomposition (m : M) :
    ∃ u ∈ T.essential, ∃ v ∈ T.bottom, ∃ w ∈ T.circle, m = u + v + w := by
  obtain ⟨u, hu, v, hv, w, hw, h, -⟩ := T.exists_decomposition_mem (S := ⊤) (fun _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun b _ => (T.split_surjective b).imp fun _ h => ⟨trivial, h⟩) (m := m) trivial
  exact ⟨u, hu, v, hv, w, hw, h⟩

/-- An element of each summand with sum zero are all zero. -/
theorem eq_zero_of_add_eq_zero {u v w : M} (hu : u ∈ T.essential) (hv : v ∈ T.bottom)
    (hw : w ∈ T.circle) (h : u + v + w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  obtain ⟨hu, hu3⟩ := T.eq_of_mem_essential hu
  obtain ⟨_, ⟨z, rfl⟩, _, ⟨_, ⟨w₀, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨_, ⟨z', rfl⟩, _, ⟨_, ⟨w₁, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  have h3 : T.proj 3 w₁ = 0 := by
    simpa [hu3, T.proj_ne, T.d_A, T.proj_unit_of_ne, T.d_unit] using congrArg (T.proj 3) h
  have hw₁ : T.unit w₁ = 0 := by rw [← T.unit_proj, h3, map_zero]
  rw [hw₁, map_zero, add_zero] at h ⊢
  have h1 : T.proj 1 (d (T.proj 0 w₀)) + T.unit (d (T.proj 2 u) + z') = 0 := by
    have := congrArg (T.proj 1) h
    rw [hu] at this
    simp only [map_add, map_zero, T.proj_ne (show (1 : Fin 5) ≠ 2 by decide),
      T.proj_ne (show (1 : Fin 5) ≠ 4 by decide), T.proj_ne (show (1 : Fin 5) ≠ 0 by decide),
      T.proj_unit, correction, LinearMap.comp_apply, zero_add, add_zero] at this
    rw [map_add, ← this]
    abel
  have hw₀ : T.proj 0 w₀ = 0 := T.split_injective _ _ h1
  rw [hw₀, map_zero, add_zero] at h ⊢
  have hz : T.proj 0 z = 0 := by
    have := congrArg (T.proj 0) h
    rw [hu] at this
    simpa [T.proj_ne, T.proj_self, T.proj_unit_of_ne, correction] using this
  rw [hz] at h ⊢
  rw [add_zero] at h
  have h2 : T.proj 2 u = 0 := by
    simpa [T.proj_unit_of_ne] using congrArg (T.proj 2) h
  have h4 : T.proj 4 u = 0 := by
    simpa [T.proj_unit_of_ne] using congrArg (T.proj 4) h
  have hu0 : u = 0 := by
    rw [hu, ← T.correction_proj, h2, h4]
    simp
  rw [hu0, zero_add] at h
  exact ⟨hu0, rfl, h⟩

theorem isInternal : DirectSum.IsInternal ![T.essential, T.bottom, T.circle] := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · have two : ∀ (i : Fin 3) (A B : Submodule R M),
        (∀ j, j ≠ i → ![T.essential, T.bottom, T.circle] j ≤ A ⊔ B) →
        (∀ x ∈ ![T.essential, T.bottom, T.circle] i, x ∈ A ⊔ B → x = 0) →
        Disjoint (![T.essential, T.bottom, T.circle] i)
          (⨆ j, ⨆ _ : j ≠ i, ![T.essential, T.bottom, T.circle] j) :=
      fun i A B hle h0 => Submodule.disjoint_def.2 fun x hx hx' => h0 x hx (iSup₂_le hle hx')
    rw [iSupIndep_def]
    intro i
    match i with
    | 0 =>
      refine two 0 T.bottom T.circle ?_ fun x hx hx' => ?_
      · intro j hj
        match j with
        | 0 => exact absurd rfl hj
        | 1 => exact le_sup_left
        | 2 => exact le_sup_right
      · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx'
        exact neg_eq_zero.1
          (T.eq_zero_of_add_eq_zero (T.essential.neg_mem hx) ha hb (by abel)).1
    | 1 =>
      refine two 1 T.essential T.circle ?_ fun x hx hx' => ?_
      · intro j hj
        match j with
        | 0 => exact le_sup_left
        | 1 => exact absurd rfl hj
        | 2 => exact le_sup_right
      · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx'
        exact neg_eq_zero.1
          (T.eq_zero_of_add_eq_zero ha (T.bottom.neg_mem hx) hb (by abel)).2.1
    | 2 =>
      refine two 2 T.essential T.bottom ?_ fun x hx hx' => ?_
      · intro j hj
        match j with
        | 0 => exact le_sup_left
        | 1 => exact le_sup_right
        | 2 => exact absurd rfl hj
      · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx'
        exact neg_eq_zero.1
          (T.eq_zero_of_add_eq_zero ha hb (T.circle.neg_mem hx) (by abel)).2.2
  · rw [eq_top_iff]
    rintro m -
    obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := T.exists_decomposition m
    exact add_mem (add_mem (Submodule.mem_iSup_of_mem 0 hu) (Submodule.mem_iSup_of_mem 1 hv))
      (Submodule.mem_iSup_of_mem 2 hw)

end TriangleBlocks

end Canon.LinkHomology
