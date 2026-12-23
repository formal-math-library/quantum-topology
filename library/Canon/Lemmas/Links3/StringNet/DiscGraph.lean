import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.Links3.CombinatorialMap.CyclicAngle
import Canon.Published3.StringNet.DiscGraph
import Mathlib.Analysis.Complex.Arg

/-!
# The cyclic orders of a planar graph in a disc

The edges at a vertex leave it in different directions, and the legs end at different points of the
boundary, so both have a counterclockwise order.
-/

open Filter Topology Set
open scoped Manifold unitInterval Real

namespace Published3.DiscGraph

/-- Finitely many nonzero complex numbers with different arguments have a counterclockwise order. -/
theorem exists_triplewise_arg {ι : Type*} [Finite ι] (p : ι → Prop) (g : ι → ℂ)
    (hg : ∀ a b, p a → p b → (g a).arg = (g b).arg → a = b) :
    ∃ l : List ι, l.Nodup ∧ (∀ a, a ∈ l ↔ p a) ∧
      (l.map fun a => ((g a).arg : Real.Angle)).Triplewise sbtw := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset ι := {a | p a}
  let r : ι → ι → Prop := fun a b => (g a).arg ≤ (g b).arg
  have : IsTrans ι r := ⟨fun a b c h h' => le_trans h h'⟩
  have : Std.Total r := ⟨fun a b => le_total _ _⟩
  let l := s.toList.insertionSort r
  have hm (a : ι) : a ∈ l ↔ p a := by
    simp [l, s]
  have hn : l.Nodup := (List.perm_insertionSort r _).nodup_iff.2 s.nodup_toList
  refine ⟨l, hn, hm, ?_⟩
  have h1 : l.Pairwise r := List.pairwise_insertionSort r _
  rw [List.triplewise_iff_getElem]
  intro i j k hij hjk hk
  rw [List.length_map] at hk
  have h2 {i j : ℕ} (hij : i < j) (hj : j < l.length) : (g l[i]).arg < (g l[j]).arg := by
    refine lt_of_le_of_ne (List.pairwise_iff_getElem.1 h1 i j _ hj hij) fun h => hij.ne ?_
    exact hn.getElem_inj_iff.1 (hg _ _ ((hm _).1 (List.getElem_mem _))
      ((hm _).1 (List.getElem_mem _)) h)
  simp only [List.getElem_map]
  refine sbtw_coe_angle (h2 hij _) (h2 hjk hk) ?_
  linarith [Complex.arg_le_pi (g l[k]), Complex.neg_pi_lt_arg (g l[i])]

variable {V E : Type*} [Finite V] [Finite E] (Γ : DiscGraph V E)

/-- The legs of a graph have a counterclockwise order. -/
theorem exists_isLegOrder : ∃ l, Γ.IsLegOrder l := by
  refine exists_triplewise_arg _ (fun a => orientedPath Γ.edge a 1) fun a b ha hb h => ?_
  have h1 : orientedPath Γ.edge a 1 = orientedPath Γ.edge b 1 :=
    Complex.ext_norm_arg (ha.trans hb.symm) h
  rcases Γ.edge_end b with ⟨v, hv⟩ | ⟨-, h2⟩
  · exact absurd (hv ▸ hb) (Γ.norm_vertex_lt_one v).ne
  · exact h2 a h1

/-- An edge does not meet itself, in either orientation. -/
theorem orientedPath_simple (a : E × Bool) {s t : I} (hst : s < t)
    (h : orientedPath Γ.edge a s = orientedPath Γ.edge a t) : s = 0 ∧ t = 1 := by
  obtain ⟨e, _ | _⟩ := a
  · obtain ⟨h1, h2⟩ := Γ.isSimplePath_edge e (σ t) (σ s) (unitInterval.symm_lt_symm.2 hst)
      (by simpa [orientedPath] using h.symm)
    exact ⟨by simpa using congrArg σ h2, by simpa using congrArg σ h1⟩
  · exact Γ.isSimplePath_edge e s t hst (by simpa [orientedPath] using h)

/-- An edge leaves each of its ends along a straight segment. -/
theorem exists_segment (a : E × Bool) : ∃ δ > (0 : ℝ), ∃ u : ℂ, u ≠ 0 ∧ ∀ t : I, (t : ℝ) ≤ δ →
    orientedPath Γ.edge a t = orientedPath Γ.edge a 0 + (t : ℝ) • u := by
  let γ : ℝ → ℂ := fun t => Γ.edge a.1 (projIcc 0 1 zero_le_one t)
  have hγ : BordismPresentation.StringNet.IsPLPath γ := by
    have h : (Icc (0 : ℝ) 1).domRestrict γ = Γ.edge a.1 := by
      ext t
      simp [γ]
    rw [BordismPresentation.StringNet.IsPLPath, h]
    exact Γ.isPLMap_edge a.1
  let γ' : ℝ → ℂ := fun t => if a.2 then γ t else γ (1 - t)
  have hγ' : BordismPresentation.StringNet.IsPLPath γ' := by
    by_cases h : a.2
    · simpa [γ', h] using hγ
    · simpa [γ', h] using BordismPresentation.StringNets.isPLPath_reverse hγ
  have he (t : I) : orientedPath Γ.edge a t = γ' t := by
    by_cases h : a.2
    · simp [orientedPath, γ', γ, h]
    · have h1 : projIcc (0 : ℝ) 1 zero_le_one (1 - t) = σ t := projIcc_of_mem _ (σ t).2
      simp [orientedPath, γ', γ, h, h1]
  obtain ⟨δ, hδ, h1, u, hu⟩ := BordismPresentation.StringNets.exists_segment_germ hγ'
    (PL.plGroupoid 𝓘(ℝ, ℂ)).id_mem_maximalAtlas (t := 0) ⟨le_rfl, one_pos⟩ (by simp)
  have h2 (t : I) (ht : (t : ℝ) ≤ δ) :
      orientedPath Γ.edge a t = orientedPath Γ.edge a 0 + (t : ℝ) • u := by
    have h3 := (hu t ⟨t.2.1, ht⟩).2
    rw [he, he]
    simpa using h3
  refine ⟨δ, hδ, u, ?_, h2⟩
  rintro rfl
  have h3 : 0 < min δ 1 := lt_min hδ one_pos
  let t : I := ⟨min δ 1 / 2, by positivity, by linarith [min_le_right δ 1]⟩
  have h4 : (0 : I) < t := Subtype.mk_lt_mk.2 (half_pos h3)
  have h5 := (Γ.orientedPath_simple a h4 (by
    rw [h2 t (by simp only [t]; linarith [min_le_left δ 1]), smul_zero, add_zero])).2
  have h6 : min δ 1 / 2 = 1 := congrArg Subtype.val h5
  linarith [min_le_right δ 1]

/-- The edges at a vertex have a counterclockwise order. -/
theorem exists_isEdgeOrder (v : V) : ∃ l, Γ.IsEdgeOrder v l := by
  choose δ hδ u hu0 hu using Γ.exists_segment
  obtain ⟨l, hl, hm, h⟩ := exists_triplewise_arg
    (fun a => orientedPath Γ.edge a 0 = Γ.vertex v) u fun a b ha hb h => by
      by_contra hab
      set c : ℝ := ‖u b‖ / ‖u a‖
      have hc : 0 < c := div_pos (norm_pos_iff.2 (hu0 b)) (norm_pos_iff.2 (hu0 a))
      have hcu : u b = c • u a := by
        rw [← (Complex.arg_eq_arg_iff (hu0 a) (hu0 b)).1 h, Complex.real_smul]
        simp [c]
      obtain ⟨r, hr0, hr⟩ : ∃ r > 0, r ≤ δ b ∧ c * r ≤ δ a ∧ r < 1 / 2 ∧ c * r < 1 / 2 := by
        have h1 : 0 < min (δ a) (1 / 4) := lt_min (hδ a) (by norm_num)
        have h2 : 0 < min (δ b) (1 / 4) := lt_min (hδ b) (by norm_num)
        refine ⟨min (min (δ b) (1 / 4)) (min (δ a) (1 / 4) / c), lt_min h2 (div_pos h1 hc), ?_⟩
        have h3 : c * min (min (δ b) (1 / 4)) (min (δ a) (1 / 4) / c) ≤ min (δ a) (1 / 4) := by
          calc _ ≤ c * (min (δ a) (1 / 4) / c) := by gcongr; exact min_le_right _ _
            _ = _ := mul_div_cancel₀ _ hc.ne'
        have h4 := min_le_left (min (δ b) (1 / 4)) (min (δ a) (1 / 4) / c)
        refine ⟨h4.trans (min_le_left _ _), h3.trans (min_le_left _ _), ?_, ?_⟩
        · linarith [min_le_right (δ b) (1 / 4)]
        · linarith [min_le_right (δ a) (1 / 4)]
      let t : I := ⟨r, hr0.le, by linarith⟩
      let s : I := ⟨c * r, by positivity, by linarith⟩
      have hst : orientedPath Γ.edge b t = orientedPath Γ.edge a s := by
        rw [hu b t hr.1, hu a s hr.2.1, ha, hb, hcu, smul_smul, mul_comm]
      by_cases he : a.1 = b.1
      · have h1 : orientedPath Γ.edge b t = orientedPath Γ.edge a (σ t) := by
          have h2 : b.2 = !a.2 := Bool.eq_not.2 fun h => hab (Prod.ext he h.symm)
          rw [orientedPath, orientedPath, h2, ← he]
          cases a.2 <;> simp
        have h2 : s < σ t := Subtype.mk_lt_mk.2 (by
          show c * r < 1 - r
          linarith)
        have h3 := (Γ.orientedPath_simple a h2 (hst.symm.trans h1)).1
        exact (mul_pos hc hr0).ne' (congrArg Subtype.val h3)
      · have h0 : t ≠ 0 := fun h => hr0.ne' (congrArg Subtype.val h)
        have h1 : t ≠ 1 := fun h => by
          have h2 : r = 1 := congrArg Subtype.val h
          linarith
        refine Γ.edge_ne_edge b.1 (if b.2 then t else σ t) ?_ ?_ a.1 he _ hst
        · split_ifs
          · exact h0
          · simpa [unitInterval.symm_eq_zero] using h1
        · split_ifs
          · exact h1
          · simpa [unitInterval.symm_eq_one] using h0
  refine ⟨l, hl, hm, ?_⟩
  have h1 : ∀ᶠ t : I in 𝓝[>] 0, ∀ a, (t : ℝ) ≤ δ a :=
    Filter.eventually_all.2 fun a => mem_nhdsWithin_of_mem_nhds
      ((continuous_subtype_val.tendsto (0 : I)).eventually_le_const (hδ a))
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  convert h using 1
  refine List.map_congr_left fun a ha => ?_
  rw [hu a t (ht a), (hm a).1 ha, add_sub_cancel_left, Complex.real_smul,
    Complex.arg_real_mul _ (show (0 : ℝ) < t from ht0)]

end Published3.DiscGraph
