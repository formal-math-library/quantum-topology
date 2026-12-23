import Canon.Tangle.Higher.Point
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.HigherCat.CellBoundary

/-!
# The boundary of the framed point

The framed point of `ℝ^r × ℝ^e` is an `e`-morphism of the multi-simplicial space of framed
tangles all of whose faces in the first `e` directions are empty tangles: the point has box
coordinate `0` in these directions, which lies in neither of the boxes spanned by a single one of
the two intervals `[-3, -1]` and `[1, 3]`.  In terms of cells: the classifying map of the framed
point restricts on the boundary of the `e`-cell to a map through the empty tangles.
-/

open CategoryTheory Simplicial Opposite

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The space of directions of the extended `l`-simplex has dimension `l`. -/
theorem finrank_simplexDirection (l : ℕ) : Module.finrank ℝ (simplexDirection l) = l := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (∑ i : Fin (l + 1), (LinearMap.proj i : (Fin (l + 1) → ℝ) →ₗ[ℝ] ℝ))
  have hs : LinearMap.range
      (∑ i : Fin (l + 1), (LinearMap.proj i : (Fin (l + 1) → ℝ) →ₗ[ℝ] ℝ)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single 0 c, ?_⟩
    simp [Pi.single_apply]
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  change 1 + Module.finrank ℝ (simplexDirection l) = l + 1 at h
  omega

/-- A manifold of dimension `n` cannot be cut transversally in a direction `i` with more than `n`
box directions from `i` on: no point of the manifold of an embedded bordism has its `i`-th box
coordinate in one of the intervals of such a direction. -/
theorem PBordSimplex.not_mem_interval (σ : PBordSimplex r n d k l) (i : Fin d)
    (hi : n + (i : ℕ) < d) (j : Fin (k i + 1)) {x : Total r d l} (hx : x ∈ σ.M) :
    ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, c, F, hc, hF, -, hT⟩ := σ.cut_submersive i j x hx h1 h2
  have hker := IsLocalEquation.finrank_ker_add hF
  rw [finrank_ambient] at hc hker
  let ψ : ({j : Fin d // i ≤ j} → ℝ) × simplexDirection l →ₗ[ℝ]
      ({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) :=
    LinearMap.prodMap LinearMap.id (simplexDirection l).subtype
  have hψ : Function.Injective ψ := by
    rintro ⟨u, h⟩ ⟨u', h'⟩ huh
    have h3 := congrArg Prod.fst huh
    have h4 := congrArg Prod.snd huh
    exact Prod.ext h3 (Subtype.ext h4)
  have hle : LinearMap.range ψ ≤
      (LinearMap.ker (fderiv ℝ F x.toAmbient : Ambient r d l →ₗ[ℝ] Fin c → ℝ)).map
        (cutProj r d l i) := by
    rintro _ ⟨⟨u, h⟩, rfl⟩
    obtain ⟨e, he, hpe⟩ := hT (u, h.1) (Submodule.mem_prod.2 ⟨Submodule.mem_top, h.2⟩)
    exact ⟨e, he, hpe⟩
  have h5 := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  rw [LinearMap.finrank_range_of_inj hψ, Module.finrank_prod, finrank_simplexDirection,
    Module.finrank_fintype_fun_eq_card] at h5
  have h6 : Fintype.card {j : Fin d // i ≤ j} = d - i := by
    rw [Fintype.card_subtype, Finset.filter_le_eq_Ici, Fin.card_Ici]
  omega

/-- A level of the space of `n`-dimensional embedded bordisms with a single interval in a
direction `i` that has more than `n` box directions from `i` on contains only empty bordisms. -/
theorem PBordSimplex.M_eq_empty (σ : PBordSimplex r n d k l) (i : Fin d)
    (hi : n + (i : ℕ) < d) (hk : k i = 0) : σ.M = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have hl : Fin.last (k i) = 0 := Fin.ext (by simp [hk])
  have hb := σ.subset_box x hx i
  rw [hl] at hb
  exact σ.not_mem_interval i hi 0 hx ⟨hb.1.le, hb.2.le⟩

end HigherBord

namespace HigherTangle

open HigherBord

variable {r e n l m : ℕ} {k k' : Fin (e + n) → ℕ}

/-- Pulling back an empty tangle along a map of extended simplices gives the empty tangle with
the pulled back intervals. -/
theorem TangSimplex.spatial_empty (f : Fin (m + 1) → Fin (l + 1))
    (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    (TangSimplex.empty r I).spatial f = TangSimplex.empty r fun i => (I i).spatial f :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ hv => hv.elim

/-- The left end point of the first standard interval. -/
theorem standardIntervals_a_zero (k l : ℕ) (s : ExtSimplex l) :
    (standardIntervals k l).a 0 s = -3 := by
  simp [standardIntervals]

/-- The right end point of the last standard interval. -/
theorem standardIntervals_b_last (k l : ℕ) (s : ExtSimplex l) :
    (standardIntervals k l).b (Fin.last k) s = 4 * (k : ℝ) - 1 := by
  simp [standardIntervals]

/-- The points of the fibres of the constant family of framed points: the vectors of the plane
`0 × 0 × ℝ^n` whose box coordinates lie in the box spanned by the standard intervals. -/
theorem TangSimplex.mem_fibre_point_iff (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :
    v ∈ fibre (TangSimplex.point r e n k l).M s ↔
      (∀ i, v (Sum.inl i) = 0) ∧ (∀ b : Fin e, v (Sum.inr (Fin.castAdd n b)) = 0) ∧
        ∀ i : Fin (e + n), -3 < v (Sum.inr i) ∧ v (Sum.inr i) < 4 * (k i : ℝ) - 1 := by
  change ((fun i => v (Sum.inl i)) = 0 ∧ (∀ b : Fin e, v (Sum.inr (Fin.castAdd n b)) = 0) ∧
    ∀ i : Fin (e + n), (standardIntervals (k i) l).a 0 s < v (Sum.inr i) ∧
      v (Sum.inr i) < (standardIntervals (k i) l).b (Fin.last (k i)) s) ↔ _
  simp only [standardIntervals_a_zero, standardIntervals_b_last, funext_iff, Pi.zero_apply]

/-- The points of the manifold of the constant family of framed points. -/
theorem TangSimplex.mem_point_M_iff (x : Total r (e + n) l) :
    x ∈ (TangSimplex.point r e n k l).M ↔
      x.1 = 0 ∧ (∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0) ∧
        ∀ i : Fin (e + n), -3 < x.2.1 i ∧ x.2.1 i < 4 * (k i : ℝ) - 1 := by
  change (x.1 = 0 ∧ (∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0) ∧
    ∀ i : Fin (e + n), (standardIntervals (k i) l).a 0 x.2.2 < x.2.1 i ∧
      x.2.1 i < (standardIntervals (k i) l).b (Fin.last (k i)) x.2.2) ↔ _
  simp only [standardIntervals_a_zero, standardIntervals_b_last]

/-- If, in one of the first `e` directions in which the level has two intervals, the selected
intervals are not all of them, then cutting the framed point down to the box of the selected
intervals leaves the empty manifold. -/
theorem TangSimplex.point_reindex_M (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1))
    (i : Fin (e + n)) (hi : (i : ℕ) < e) (hk : k i = 1) (hg : ¬ Function.Surjective (g i)) :
    ((TangSimplex.point r e n k l).reindex g).M = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨-, h2, -⟩, h4⟩
  have hci : Fin.castAdd n ⟨i, hi⟩ = i := Fin.ext rfl
  have hx0 : x.2.1 i = 0 := hci ▸ h2 ⟨i, hi⟩
  obtain ⟨ha, hb⟩ := h4 i
  rw [hx0] at ha hb
  replace ha : 4 * (((g i 0 : Fin (k i + 1)) : ℕ) : ℝ) - 3 < 0 := ha
  replace hb : (0 : ℝ) < 4 * (((g i (Fin.last (k' i)) : Fin (k i + 1)) : ℕ) : ℝ) - 1 := hb
  apply hg
  have h0 : ((g i 0 : Fin (k i + 1)) : ℕ) = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ (((g i 0 : Fin (k i + 1)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  have h1 : ((g i (Fin.last (k' i)) : Fin (k i + 1)) : ℕ) ≠ 0 := by
    intro h
    rw [h] at hb
    norm_num at hb
  intro y
  by_cases hy : (y : ℕ) = 0
  · exact ⟨0, Fin.ext (h0.trans hy.symm)⟩
  · refine ⟨Fin.last (k' i), Fin.ext ?_⟩
    have := y.2
    have := (g i (Fin.last (k' i))).2
    omega

/-- If, in one of the first `e` directions in which the level has two intervals, the selected
intervals are not all of them, then the structure map sends the framed point to the empty tangle
over the selected intervals. -/
theorem TangSimplex.point_reindex (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1))
    (i : Fin (e + n)) (hi : (i : ℕ) < e) (hk : k i = 1) (hg : ¬ Function.Surjective (g i)) :
    (TangSimplex.point r e n k l).reindex g =
      TangSimplex.empty r fun i => (standardIntervals (k i) l).reindex (g i) :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl (TangSimplex.point_reindex_M g i hi hk hg))
    fun _ _ _ hv => hv.elim

/-- The classifying map of the framed point restricts on the boundary of the `e`-cell to the
classifying map of its intervals followed by the inclusion of the empty tangles. -/
theorem Tang.cellBoundary_point (r e n : ℕ) :
    HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
        HigherCat.representable.desc (Tang.point r e n) =
      (HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
          HigherCat.representable.desc (Tang.pointIntervals e n)) ≫
        Tang.empty r e n := by
  ext m L f
  obtain ⟨f, hf'⟩ := f
  obtain ⟨i, hi, hf⟩ := (HigherCat.mem_cubeBoundary_iff f).1 hf'
  change TangSimplex.spatial (L.unop.const ⦋0⦌ 0).toOrderHom
      (TangSimplex.reindex (fun i => (f.down i).toOrderHom)
        (TangSimplex.point r e n (fun i => (HigherCat.cellIndex (e + n) e i).len) 0)) =
    TangSimplex.empty r fun i =>
      ((standardIntervals (HigherCat.cellIndex (e + n) e i).len 0).reindex
        (f.down i).toOrderHom).spatial (L.unop.const ⦋0⦌ 0).toOrderHom
  rw [TangSimplex.point_reindex _ i hi (by simp [HigherCat.cellIndex, hi]) hf,
    TangSimplex.spatial_empty]

/-- No point of a framed tangle has one of its first `e` box coordinates in an interval: these
directions only separate tangles. -/
theorem TangSimplex.not_mem_interval (σ : TangSimplex r e n k l) (i : Fin (e + n))
    (hi : (i : ℕ) < e) (j : Fin (k i + 1)) {x : Total r (e + n) l} (hx : x ∈ σ.M) :
    ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) :=
  σ.toPBordSimplex.not_mem_interval i (by omega) j hx

/-- A level with a single interval in one of the first `e` directions contains only empty
tangles. -/
theorem TangSimplex.M_eq_empty (σ : TangSimplex r e n k l) (i : Fin (e + n)) (hi : (i : ℕ) < e)
    (hk : k i = 0) : σ.M = ∅ :=
  σ.toPBordSimplex.M_eq_empty i (by omega) hk

/-- A simplex of framed tangles with the empty manifold is the empty tangle on its intervals. -/
theorem TangSimplex.eq_empty_of_M_eq_empty (σ : TangSimplex r e n k l) (h : σ.M = ∅) :
    σ = TangSimplex.empty r σ.I :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl h) fun _ _ _ hv => hv.elim

/-- The manifold of the constant family of framed points is not empty at a level with at least
two intervals in each of the first `e` directions. -/
theorem TangSimplex.point_M_nonempty (r : ℕ) (l : ℕ)
    (hk : ∀ i : Fin (e + n), (i : ℕ) < e → 1 ≤ k i) :
    (TangSimplex.point r e n k l).M.Nonempty := by
  refine ⟨(0, fun i => if (i : ℕ) < e then 0 else -2, ExtSimplex.vertex 0), rfl, fun b => ?_,
    fun i => ?_⟩
  · exact if_pos (by simp)
  · change (standardIntervals (k i) l).a 0 _ < _ ∧
      _ < (standardIntervals (k i) l).b (Fin.last (k i)) _
    rw [standardIntervals_a_zero, standardIntervals_b_last]
    by_cases hi : (i : ℕ) < e
    · have h1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk i hi
      simp only [if_pos hi]
      constructor <;> linarith
    · have h0 : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
      simp only [if_neg hi]
      constructor <;> linarith

/-- The manifold of the framed point is not empty. -/
theorem Tang.point_M_nonempty (r e n : ℕ) : (Tang.point r e n).M.Nonempty :=
  TangSimplex.point_M_nonempty r 0 fun i hi => by simp [HigherCat.cellIndex, hi]

end HigherTangle
