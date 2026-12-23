/-
What an embedding of half-open cylinders on manifolds leaves is a manifold.
-/
import Canon.Lemmas.Topology.EndProduct.Remainder
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# What an embedding of half-open cylinders on manifolds leaves

An open embedding of the open cylinder `Y × (0, 2)` in `X × (0, 1]` has a collar on both sides of
the image of `Y × {1}`.  For manifolds `X` and `Y` with boundary the part between the top and this
image is then a manifold, and its boundary is made of the top, of this image and of a side over
the boundary of `X`.

## Main results

* `EndProduct.isTopologicalManifold_rest`: the manifold and its boundary.
* `EndProduct.fst_mem_boundary_or_iff`: the embedding keeps the sides.
-/

open Set Topology TopManifold
open scoped unitInterval

namespace EndProduct

/-- The half-open interval below the top is a manifold with the top as its boundary. -/
theorem isTopologicalManifold_Ioc : IsTopologicalManifold 1 (Ioc (0 : ℝ) 1) ∧
    ∀ t : Ioc (0 : ℝ) 1, t ∈ TopManifold.boundary 1 (Ioc (0 : ℝ) 1) ↔ (t : ℝ) = 1 := by
  have h : IsOpenEmbedding fun t : Ioc (0 : ℝ) 1 => (⟨t, t.2.1.le, t.2.2⟩ : I) := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val .subtypeVal, ?_⟩
    convert isOpen_lt continuous_const continuous_subtype_val (f := fun _ : I => (0 : ℝ)) using 1
    ext s
    exact ⟨by rintro ⟨t, rfl⟩; exact t.2.1, fun hs => ⟨⟨s, hs, s.2.2⟩, rfl⟩⟩
  refine ⟨isTopologicalManifold_unitInterval.of_isOpenEmbedding h, fun t => ?_⟩
  rw [← mem_boundary_iff_of_isOpenEmbedding h, boundary_unitInterval]
  exact ⟨fun h => h.elim (fun h => absurd (congrArg Subtype.val h) t.2.1.ne')
    fun h => congrArg Subtype.val h, fun h => Or.inr (Subtype.ext h)⟩

/-- The half-open interval above the bottom is a manifold with the bottom in its boundary. -/
theorem isTopologicalManifold_Ico : IsTopologicalManifold 1 (Ico (1 : ℝ) 2) ∧
    (⟨1, le_rfl, one_lt_two⟩ : Ico (1 : ℝ) 2) ∈ TopManifold.boundary 1 (Ico (1 : ℝ) 2) := by
  have h : IsOpenEmbedding fun t : Ico (1 : ℝ) 2 =>
      (⟨t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩ : I) := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.subRight (1 : ℝ)).isEmbedding.comp .subtypeVal), ?_⟩
    convert isOpen_lt continuous_subtype_val continuous_const (g := fun _ : I => (1 : ℝ)) using 1
    ext s
    refine ⟨by rintro ⟨t, rfl⟩; show (t : ℝ) - 1 < 1; linarith [t.2.2], fun hs =>
      ⟨⟨s + 1, by linarith [s.2.1], by linarith [show (s : ℝ) < 1 from hs]⟩, ?_⟩⟩
    exact Subtype.ext (add_sub_cancel_right _ _)
  refine ⟨isTopologicalManifold_unitInterval.of_isOpenEmbedding h, ?_⟩
  rw [← mem_boundary_iff_of_isOpenEmbedding h, boundary_unitInterval]
  simp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} [NeZero n]
  {k : Y × Ioo (0 : ℝ) 2 → X × Ioc (0 : ℝ) 1}

/-- The collar of the image of the top in what is left. -/
theorem exists_isOpenEmbedding_rest (hk : IsOpenEmbedding k) :
    ∃ f : Y × Ico (1 : ℝ) 2 → rest (k ∘ inclusion), IsOpenEmbedding f ∧
      ∀ q, (f q : X × Ioc (0 : ℝ) 1) = k (q.1, ⟨q.2, one_pos.trans_le q.2.2.1, q.2.2.2⟩) := by
  have hm : ∀ q : Y × Ico (1 : ℝ) 2,
      k (q.1, ⟨q.2, one_pos.trans_le q.2.2.1, q.2.2.2⟩) ∈ rest (k ∘ inclusion) := by
    rintro q ⟨q', hq', e⟩
    have h := congrArg (fun q => (q.2 : ℝ)) (hk.injective e)
    exact not_lt.2 q.2.2.1 (h ▸ hq')
  have he' : IsEmbedding fun t : Ico (1 : ℝ) 2 =>
      (⟨t, one_pos.trans_le t.2.1, t.2.2⟩ : Ioo (0 : ℝ) 2) :=
    .of_comp (by fun_prop) continuous_subtype_val .subtypeVal
  have he : IsEmbedding fun q : Y × Ico (1 : ℝ) 2 =>
      (q.1, (⟨q.2, one_pos.trans_le q.2.2.1, q.2.2.2⟩ : Ioo (0 : ℝ) 2)) :=
    IsEmbedding.id.prodMap he'
  refine ⟨fun q => ⟨_, hm q⟩, ⟨.of_comp (by have := hk.continuous; fun_prop) continuous_subtype_val
    (hk.isEmbedding.comp he), ?_⟩, fun _ => rfl⟩
  convert hk.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ rest (k ∘ inclusion))))
    using 1
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨q, e⟩
    exact ⟨_, congrArg Subtype.val e⟩
  · rintro ⟨⟨y, s⟩, rfl⟩
    refine ⟨(y, ⟨s, not_lt.1 fun hs => hx ⟨(y, ⟨s, s.2.1, hs.le⟩), hs, rfl⟩, s.2.2⟩), rfl⟩

/-- **What is left is a manifold**, and its boundary is made of the top, of the image of the top and
of the side over the boundary of the larger manifold. -/
theorem isTopologicalManifold_rest (hX : IsTopologicalManifold n X) (hY : IsTopologicalManifold n Y)
    (hk : IsOpenEmbedding k) (hj : IsEndEmbedding (k ∘ inclusion)) :
    IsTopologicalManifold (n + 1) (rest (k ∘ inclusion)) ∧
      ∀ p : rest (k ∘ inclusion), p ∈ TopManifold.boundary (n + 1) (rest (k ∘ inclusion)) ↔
        p.1.1 ∈ TopManifold.boundary n X ∨ (p.1.2 : ℝ) = 1 ∨ p.1 ∈ range (k ∘ inclusion) := by
  have hT := hX.prod_one isTopologicalManifold_Ioc.1
  have := hT.secondCountableTopology
  have := hT.t2Space
  obtain ⟨f, hf, hf'⟩ := exists_isOpenEmbedding_rest hk
  have hfe : ∀ p : rest (k ∘ inclusion), p.1 ∈ range (k ∘ inclusion) →
      ∃ y, f (y, ⟨1, le_rfl, one_lt_two⟩) = p := fun p hp => by
    obtain ⟨y, hy⟩ := exists_apply_one_eq p.2 hp
    exact ⟨y, Subtype.ext ((hf' _).trans hy)⟩
  let U := (range (k ∘ inclusion))ᶜ
  have hU : IsOpen U := hj.isClosedEmbedding.isClosed_range.isOpen_compl
  have hg := hj.isOpenEmbedding_compl_range
  refine ⟨isTopologicalManifold_of_forall_exists_chart fun p => ?_, fun p => ?_⟩
  · by_cases hp : p.1 ∈ range (k ∘ inclusion)
    · obtain ⟨y, rfl⟩ := hfe p hp
      exact (hY.prod_one isTopologicalManifold_Ico.1).exists_halfSpace_chart_apply hf _
    · exact (hT.of_isOpen hU).exists_halfSpace_chart_apply hg ⟨p.1, hp⟩
  · by_cases hp : p.1 ∈ range (k ∘ inclusion)
    · obtain ⟨y, rfl⟩ := hfe p hp
      refine iff_of_true ?_ (.inr (.inr hp))
      rw [mem_boundary_iff_of_isOpenEmbedding hf, mem_boundary_prod_iff_of_halfSpace_charts
        (hY.exists_halfSpace_chart _) (isTopologicalManifold_Ico.1.exists_halfSpace_chart _)]
      exact .inr isTopologicalManifold_Ico.2
    · have h := (mem_boundary_iff_of_isOpenEmbedding (n := n + 1) hg ⟨p.1, hp⟩).trans
        (mem_boundary_iff_of_isOpenEmbedding (n := n + 1) hU.isOpenEmbedding_subtypeVal _).symm
      exact h.trans ((mem_boundary_prod_iff_of_halfSpace_charts (hX.exists_halfSpace_chart _)
        (isTopologicalManifold_Ioc.1.exists_halfSpace_chart _)).trans
          (or_congr .rfl ((isTopologicalManifold_Ioc.2 _).trans (or_iff_left hp).symm)))

/-- The embedding carries the sides of the smaller cylinder, and no other points, to the sides and
to the top of the larger one. -/
theorem fst_mem_boundary_or_iff (hX : IsTopologicalManifold n X) (hY : IsTopologicalManifold n Y)
    (hk : IsOpenEmbedding k) (q : Y × Ioo (0 : ℝ) 2) :
    (k q).1 ∈ TopManifold.boundary n X ∨ ((k q).2 : ℝ) = 1 ↔ q.1 ∈ TopManifold.boundary n Y := by
  have h := (mem_boundary_prod_iff_of_halfSpace_charts (hX.exists_halfSpace_chart (k q).1)
    (isTopologicalManifold_Ioc.1.exists_halfSpace_chart (k q).2)).symm.trans
      (mem_boundary_iff_of_isOpenEmbedding (n := n + 1) hk q)
  rw [isTopologicalManifold_Ioc.2] at h
  have he : IsOpenEmbedding (((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm ∘ Subtype.val : Ioo (0 : ℝ) 2 → _) :=
    (Homeomorph.isOpenEmbedding _).comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  have : Nonempty (Ioo (0 : ℝ) 2) := ⟨q.2⟩
  exact h.trans (mem_boundary_prod_iff (m := 1) (hY.exists_halfSpace_chart _)
    ⟨he.toOpenPartialHomeomorph _, mem_univ _⟩)

end EndProduct
