/-
A collar running into the centre of a disc leaves an annulus.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.Topology.UnitInterval

/-!
# A collar running into the centre of a disc

Let circles `q (·, t)`, `0 < t ≤ 1`, fill an open punctured neighbourhood of the centre of the
closed unit disc, shrinking to the centre as `t → 0`.  The outermost circle is then a Jordan
curve round the centre, so what is left of the disc is an annulus.

## Main results

* `StableMappingClass.Moduli.inside_collar_end`: the inside of the outermost circle.
* `StableMappingClass.Moduli.exists_cylinder_collar_end`: the annulus left.
-/

open Set Function Metric
open scoped unitInterval

noncomputable section

namespace StableMappingClass.Moduli

/-- A map of a compact region onto `Circle × [0, 1]`, continuous and injective there, is inverted
by a cylinder. -/
theorem exists_cylinder_of_annulus_map {R : Set ℂ} (hR : IsCompact R) {G : ℂ → Circle × ℝ}
    (hG : ContinuousOn G R) (hGi : InjOn G R) (hGim : G '' R = univ ×ˢ Icc 0 1) :
    ∃ e : C(Circle × I, ℂ), Injective e ∧ range e = R ∧
      ∀ t : I, e '' {w | w.2 = t} = {w ∈ R | (G w).2 = t} := by
  have := isCompact_iff_compactSpace.1 hR
  let f : R → Circle × I := fun w =>
    ((G w).1, ⟨(G w).2, (hGim.subset (mem_image_of_mem G w.2)).2⟩)
  have hd : Continuous (R.domRestrict G) := continuousOn_iff_continuous_domRestrict.1 hG
  have hf : Continuous f := (continuous_fst.comp hd).prodMk
    ((continuous_snd.comp hd).subtype_mk _)
  have hb : Bijective f := by
    refine ⟨fun v w h => Subtype.ext (hGi v.2 w.2 ?_), fun ⟨u, t⟩ => ?_⟩
    · simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext h.1 h.2
    · obtain ⟨w, hw, he⟩ : ((u, (t : ℝ)) : Circle × ℝ) ∈ G '' R :=
        hGim.symm.subset ⟨trivial, t.2⟩
      exact ⟨⟨w, hw⟩, by simp [f, he]⟩
  let E := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
  refine ⟨⟨fun w => (E.symm w : ℂ), continuous_subtype_val.comp E.symm.continuous⟩,
    Subtype.val_injective.comp E.symm.injective, ?_, fun t => ?_⟩
  · exact (E.symm.surjective.range_comp (Subtype.val : R → ℂ)).trans Subtype.range_coe
  · ext y
    refine ⟨?_, fun ⟨hy, ht⟩ => ⟨E ⟨y, hy⟩, Subtype.ext ht, ?_⟩⟩
    · rintro ⟨w, rfl, rfl⟩
      refine ⟨(E.symm w).2, ?_⟩
      conv_rhs => rw [← E.apply_symm_apply w]
      rfl
    · exact congrArg Subtype.val (E.symm_apply_apply _)

variable {q : Circle × ℝ → ℂ}

/-- **The inside of the outermost circle of a collar running into the centre** is the centre
with the circles before it. -/
theorem inside_collar_end (hc : ContinuousOn q (univ ×ˢ Icc 0 1)) (h0 : ∀ u, q (u, 0) = 0)
    (hne : ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1, q (u, t) ≠ 0) (hinj : InjOn q (univ ×ˢ Ioc 0 1))
    (hopen : IsOpen (q '' (univ ×ˢ Ioo 0 1))) :
    Jordan.inside (range fun u => q (u, 1)) = insert 0 (q '' (univ ×ˢ Ioo 0 1)) := by
  set γ : Circle → ℂ := fun u => q (u, 1)
  set J := q '' (univ ×ˢ Ioo 0 1)
  have hγ : Continuous γ := hc.comp_continuous (by fun_prop) fun u => ⟨trivial, by simp⟩
  have hK := isCompact_range hγ
  have hJ0 : q '' (univ ×ˢ Ico 0 1) = insert 0 J := by
    refine Subset.antisymm ?_ (insert_subset ⟨(1, 0), ⟨trivial, le_rfl, one_pos⟩, h0 1⟩
      (image_mono (prod_mono subset_rfl Ioo_subset_Ico_self)))
    rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    obtain h | h := ht.1.eq_or_lt
    · simp only at h
      subst h
      exact .inl (h0 u)
    · exact .inr ⟨(u, t), ⟨trivial, h, ht.2⟩, rfl⟩
  have hoff : insert 0 J ⊆ (range γ)ᶜ := by
    rintro y (rfl | ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩) ⟨v, hv⟩
    · exact hne v 1 ⟨one_pos, le_rfl⟩ hv
    · exact ht.2.ne (congrArg Prod.snd (hinj ⟨trivial, ⟨one_pos, le_rfl⟩⟩
        ⟨trivial, Ioo_subset_Ioc_self ht⟩ hv)).symm
  have hcon : IsPreconnected (insert 0 J) := hJ0 ▸
    ((isPreconnected_univ (α := Circle)).prod isPreconnected_Ico).image q
      (hc.mono (prod_mono subset_rfl Ico_subset_Icc_self))
  have hJne : J.Nonempty := ⟨_, (1, 1 / 2), ⟨trivial, by norm_num⟩, rfl⟩
  have hJ : (0 : ℂ) ∉ J := by
    rintro ⟨⟨u, t⟩, ⟨-, ht⟩, h⟩
    exact hne u t (Ioo_subset_Ioc_self ht) h
  have hcomp := hcon.subset_connectedComponentIn (mem_insert 0 J) hoff
  -- the side of the centre is exhausted by the circles
  have key : ∀ A : Set ℂ, IsOpen A → IsPreconnected A →
      connectedComponentIn (range γ)ᶜ 0 ⊆ A → A ⊆ (range γ)ᶜ → A = insert 0 J := by
    intro A hA hAc hcA hAγ
    have hsub := hcomp.trans hcA
    refine Subset.antisymm (fun y hy => ?_) hsub
    by_cases hy0 : y = 0
    · exact .inl hy0
    refine .inr ((SurfaceHomogeneous.isPreconnected_diff_singleton hA hAc 0
      ).subset_of_closure_inter_subset hopen
      ⟨hJne.some, ⟨hsub (.inr hJne.some_mem), fun h => hJ (h ▸ hJne.some_mem)⟩, hJne.some_mem⟩
      ?_ ⟨hy, hy0⟩)
    have hcl : closure J ⊆ q '' (univ ×ˢ Icc 0 1) :=
      closure_minimal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
        ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn hc).isClosed
    rintro x ⟨hx, hxA, hx0⟩
    obtain ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ := hcl hx
    refine ⟨(u, t), ⟨trivial, ht.1.lt_of_ne fun h => hx0 (by subst h; exact h0 u),
      ht.2.lt_of_ne fun h => hAγ hxA ⟨u, by subst h; rfl⟩⟩, rfl⟩
  obtain hin | hout := Jordan.mem_inside_or_mem_outside (hoff (mem_insert 0 J))
  · have hinj' : Injective γ := fun u v h => congrArg Prod.fst
      (hinj (x₁ := (u, 1)) (x₂ := (v, 1)) ⟨trivial, one_pos, le_rfl⟩ ⟨trivial, one_pos, le_rfl⟩ h)
    exact key _ (Jordan.isOpen_inside hK.isClosed)
      (Jordan.isConnected_inside_range hγ hinj').isPreconnected
      (Jordan.connectedComponentIn_subset_inside hin) Jordan.inside_subset_compl
  · refine absurd ?_ (Jordan.not_isBounded_outside hK)
    rw [key _ (Jordan.isOpen_outside hK.isClosed) (Jordan.isPreconnected_outside hK)
      (Jordan.connectedComponentIn_subset_outside hout) Jordan.outside_subset_compl, ← hJ0]
    exact ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn hc).isBounded.subset
      (image_mono (prod_mono subset_rfl Ico_subset_Icc_self))

/-- **The annulus left by a collar running into the centre** of the closed unit disc. -/
theorem exists_cylinder_collar_end (hc : ContinuousOn q (univ ×ˢ Icc 0 1))
    (h0 : ∀ u, q (u, 0) = 0) (hne : ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1, q (u, t) ≠ 0)
    (hlt : ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1, ‖q (u, t)‖ < 1) (hinj : InjOn q (univ ×ˢ Ioc 0 1))
    (hopen : IsOpen (q '' (univ ×ˢ Ioo 0 1))) :
    ∃ e : C(Circle × I, ℂ), Injective e ∧
      range e = closedBall 0 1 \ insert 0 (q '' (univ ×ˢ Ioo 0 1)) ∧
      e '' {w | w.2 = 0} = range (fun u => q (u, 1)) ∧ e '' {w | w.2 = 1} = sphere 0 1 := by
  have hin := inside_collar_end hc h0 hne hinj hopen
  set γ : Circle → ℂ := fun u => q (u, 1)
  have hγ : Continuous γ := hc.comp_continuous (by fun_prop) fun u => ⟨trivial, by simp⟩
  have hγi : Injective γ := fun u v h => congrArg Prod.fst
    (hinj (x₁ := (u, 1)) (x₂ := (v, 1)) ⟨trivial, one_pos, le_rfl⟩ ⟨trivial, one_pos, le_rfl⟩ h)
  have hb : range γ ⊆ ball 0 1 := by
    rintro _ ⟨u, rfl⟩
    exact mem_ball_zero_iff.2 (hlt u 1 ⟨one_pos, le_rfl⟩)
  have hsph : Jordan.inside (range γ) ⊆ ball 0 1 := by
    rw [hin]
    rintro y (rfl | ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩)
    · exact mem_ball_self one_pos
    · exact mem_ball_zero_iff.2 (hlt u t (Ioo_subset_Ioc_self ht))
  have hio : IsOpen (Jordan.inside (range γ)) :=
    Jordan.isOpen_inside (isCompact_range hγ).isClosed
  obtain ⟨a, ha, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (hio.mem_nhds (hin.symm.subset (mem_insert 0 _)))
  obtain ⟨G, hG, hGi, hGim, hGγ, hGs⟩ := Jordan.exists_annulus_map_outer hγ hγi ha hball hb
  obtain ⟨e, he, her, het⟩ := exists_cylinder_of_annulus_map
    ((isCompact_closedBall (0 : ℂ) 1).inter_right hio.isClosed_compl) hG hGi hGim
  refine ⟨e, he, by rw [her, ← hin, sdiff_eq], ?_, ?_⟩
  · rw [het]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hy0⟩
      refine ⟨(G y).1, hGi ⟨ball_subset_closedBall (hb (mem_range_self _)),
        fun h => (Jordan.disjoint_inside _).le_bot ⟨h, mem_range_self _⟩⟩ hy ?_⟩
      rw [hGγ]
      exact Prod.ext rfl (by simpa using hy0.symm)
    · rintro _ ⟨u, rfl⟩
      refine ⟨⟨ball_subset_closedBall (hb (mem_range_self _)),
        fun h => (Jordan.disjoint_inside _).le_bot ⟨h, mem_range_self _⟩⟩, ?_⟩
      rw [hGγ]
      simp
  · rw [het]
    refine Subset.antisymm ?_ fun y hy => ⟨⟨sphere_subset_closedBall hy, fun h => ?_⟩, ?_⟩
    · rintro y ⟨hy, hy1⟩
      obtain ⟨x, hx, hxy⟩ : G y ∈ G '' sphere 0 1 := by
        rw [hGs]
        exact ⟨trivial, by simpa using hy1⟩
      exact hGi ⟨sphere_subset_closedBall hx, fun h =>
        Set.disjoint_left.1 sphere_disjoint_ball hx (hsph h)⟩ hy hxy ▸ hx
    · exact Set.disjoint_left.1 sphere_disjoint_ball hy (hsph h)
    · simpa using (hGs.subset (mem_image_of_mem G hy)).2

end StableMappingClass.Moduli
