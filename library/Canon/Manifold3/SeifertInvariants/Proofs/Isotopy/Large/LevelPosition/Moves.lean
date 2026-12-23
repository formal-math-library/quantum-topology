import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.LevelPosition.Interior
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Bounded
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CircleLevels

/-!
# Essential circles of a frame moved to levels

Disjoint circles in the frame of a torus system, off the tube and essential in the frame, are
carried to levels of the bands by an isotopy of the manifold that is still on the tube and keeps
the frame: in each band they are moved along the middle by an isotopy supported between the rims.

## Main results

* `Manifold3.SeifertIsotopy.TorusSystem.band_mem_frame_iff`
* `Manifold3.SeifertIsotopy.TorusSystem.exists_level_move`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : SeifertFibration M} {T : S.FibredTube}

namespace TorusSystem

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point of a band is on the frame when it is on the middle. -/
theorem band_mem_frame_iff (A : TorusSystem S T) (i : Fin A.annuli) (q : (Circle × I) × ℝ) :
    (A.band i q : M) ∈ A.frame ↔ q.2 = 0 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, q.1, ?_⟩⟩
  · obtain ⟨l, a, ha⟩ := mem_iUnion.1 h
    obtain rfl : l = i := by
      by_contra hli
      exact disjoint_left.1 (A.disjoint_band hli) (mem_range_self (a, (0 : ℝ)))
        ⟨q, (Subtype.ext ha).symm⟩
    exact (congrArg Prod.snd ((A.isBand_band l).isOpenEmbedding.injective (Subtype.ext ha))).symm
  · simp only [← h, Prod.mk.eta]

/-- A circle of the frame off the tube lies on the middle of one band. -/
theorem exists_pullback (A : TorusSystem S T) (γ : C(Circle, M))
    (hsub : range γ ⊆ A.frame \ range T.toFun) :
    ∃ (i : Fin A.annuli) (J : C(Circle, Circle × ℝ)), ∀ u,
      openBand (A.band i) (J u, 0) = γ u := by
  have := S.t2Space
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub (mem_range_self 1)).1
  have hcl : ∀ l, IsClosed (range fun a : Circle × I => (A.band l (a, 0) : M)) := fun l =>
    (isCompact_range (continuous_subtype_val.comp ((A.isBand_band l).isOpenEmbedding.continuous.comp
      (by fun_prop)))).isClosed
  have hdis : ∀ l, l ≠ i → Disjoint (range fun a => (A.band l (a, 0) : M))
      (range fun a => (A.band i (a, 0) : M)) := fun l hl => disjoint_left.2 <| by
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact disjoint_left.1 (A.disjoint_band hl) (mem_range_self (a, (0 : ℝ)))
      ⟨(b, 0), Subtype.ext hb⟩
  have hone : range γ ⊆ range fun a => (A.band i (a, 0) : M) := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range γ.continuous) _
      (⋃ l ∈ ({i}ᶜ : Set (Fin A.annuli)), range fun a => (A.band l (a, 0) : M)) (hcl i)
      ((toFinite _).isClosed_biUnion fun l _ => hcl l) (fun y hy => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub hy).1
        by_cases hli : l = i
        · exact Or.inl (hli ▸ hl)
        · exact Or.inr (mem_biUnion hli hl)) (eq_empty_of_forall_notMem fun y ⟨_, h₁, h₂⟩ => by
        obtain ⟨l, hl, h₃⟩ := mem_iUnion₂.1 h₂
        exact disjoint_left.1 (hdis l hl) h₃ h₁) with h | h
    · exact h
    · obtain ⟨l, hl, h₃⟩ := mem_iUnion₂.1 (h (mem_range_self 1))
      exact absurd hi (disjoint_left.1 (hdis l hl) h₃)
  have hsheet : IsEmbedding fun x : Circle × ℝ => openBand (A.band i) (x, 0) :=
    (isOpenEmbedding_openBand T (A.isBand_band i)).1.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hmem : ∀ u, γ u ∈ range fun x : Circle × ℝ => openBand (A.band i) (x, 0) := fun u => by
    obtain ⟨⟨z, t⟩, hz⟩ := hone (mem_range_self u)
    obtain ⟨a, ha⟩ : t ∈ range openUnit := range_openUnit.ge
      ((band_notMem_range_iff T (A.isBand_band i) ((z, t), 0)).1
        fun h => (hsub (mem_range_self u)).2 (hz ▸ h))
    refine ⟨(z, a), ?_⟩
    show (A.band i ((z, openUnit a), 0) : M) = γ u
    rw [ha]
    exact hz
  exact ⟨i, ⟨fun u => hsheet.toHomeomorph.symm ⟨γ u, hmem u⟩, by fun_prop⟩, fun u =>
    congrArg Subtype.val (hsheet.toHomeomorph.apply_symm_apply ⟨γ u, hmem u⟩)⟩

/-- **Essential circles of the frame go to levels** by an isotopy that is still on the tube and
keeps the frame. -/
theorem exists_level_move (A : TorusSystem S T) {m : ℕ} (γ : Fin m → C(Circle, M))
    (hinj : ∀ k, Injective (γ k)) (hsub : ∀ k, range (γ k) ⊆ A.frame \ range T.toFun)
    (hdis : Pairwise fun k l => Disjoint (range (γ k)) (range (γ l)))
    (hn : ∀ k (c : C(Circle, A.frame)), (∀ u, (c u : M) = γ k u) → ¬ c.Nullhomotopic) :
    ∃ g : M ≃ₜ M, Canon.IsIsotopicToIdRel (range T.toFun) g ∧ g '' A.frame = A.frame ∧
      ∀ k, ∃ i t, t ≠ 0 ∧ t ≠ 1 ∧ g '' range (γ k) = A.level i t := by
  classical
  have := S.t2Space
  choose band J hJ using fun k => A.exists_pullback (γ k) (hsub k)
  let e : Fin A.annuli → (Circle × ℝ) × ℝ → M := fun i => openBand (A.band i)
  have he : ∀ i, IsOpenEmbedding (e i) ∧ ∀ q, e i q ∉ range T.toFun := fun i =>
    isOpenEmbedding_openBand T (A.isBand_band i)
  have hframe : ∀ i q, e i q ∈ A.frame ↔ q.2 = 0 := fun i q => A.band_mem_frame_iff i _
  -- the move in one band
  have hband : ∀ i, ∃ g : M ≃ₜ M, Canon.IsIsotopicToIdRel (range (e i))ᶜ g ∧
      (∀ x r, ∃ x', g (e i (x, r)) = e i (x', r)) ∧ ∀ k, band k = i →
        ∃ t, t ≠ 0 ∧ t ≠ 1 ∧ g '' range (γ k) = A.level i t := fun i => by
    set s := Finset.univ.filter fun k => band k = i
    obtain ⟨R, hR⟩ := (s.finite_toSet.isCompact_biUnion fun k _ =>
      isCompact_range (f := fun u => (J k u).2) (by fun_prop)).isBounded.subset_closedBall 0
    have hlev : ∀ k ∈ s, ∀ u, (J k u).2 ∈ Ioo (-(|R| + 1)) (|R| + 1) := fun k hk u => by
      have h := hR (mem_biUnion (t := fun l => range fun u => (J l u).2) hk (mem_range_self u))
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h
      constructor <;> linarith [le_abs_self R]
    have hk' : ∀ k ∈ s, ∀ u, e i (J k u, 0) = γ k u := fun k hk u =>
      (Finset.mem_filter.1 hk).2 ▸ hJ k u
    obtain ⟨g, hg, hgr, c, hc⟩ := exists_collar_annulus_levels
      (lo := -(|R| + 1)) (hi := |R| + 1) (by linarith [abs_nonneg R]) s J
      (fun k hk u v h => hinj k (by rw [← hk' k hk, ← hk' k hk, h])) hlev
      (fun k hk h => hn k ⟨fun u => ⟨γ k u, (hsub k (mem_range_self u)).1⟩, by fun_prop⟩
        (fun _ => rfl) (by
        have := h.comp_right (⟨fun x => ⟨e i (x, 0), (hframe i _).2 rfl⟩,
          ((he i).1.continuous.comp (by fun_prop)).subtype_mk _⟩ : C(Circle × ℝ, A.frame))
        convert this using 1
        exact ContinuousMap.ext fun u => Subtype.ext (hk' k hk u).symm))
      (fun k hk l hl hkl => disjoint_left.2 (by
        rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
        exact disjoint_left.1 (hdis hkl) (mem_range_self u)
          ⟨v, by rw [← hk' k hk, ← hk' l hl, hv]⟩)) (he i).1
    refine ⟨g, hg.mono (compl_subset_compl.2 (image_subset_range _ _)), hgr, fun k hk =>
      ⟨openUnit (c k), (range_openUnit.le (mem_range_self (c k))).1,
        (range_openUnit.le (mem_range_self (c k))).2, ?_⟩⟩
    have hks : k ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
    have h1 : range (γ k) = e i '' (range (J k) ×ˢ {0}) := by
      rw [prod_singleton, image_image, ← range_comp]
      exact congrArg range (funext fun u => (hk' k hks u).symm)
    rw [h1, (hc k hks).2, prod_singleton, image_image, TorusSystem.level, prod_singleton,
      image_univ, ← range_comp]
    rfl
  choose g hg hgr hgl using hband
  have hedis : Pairwise fun i l => Disjoint (range (e i)) (range (e l)) := fun i l hil =>
    disjoint_left.2 <| by
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact disjoint_left.1 (A.disjoint_band hil)
        (mem_range_self ((p.1.1, openUnit p.1.2), p.2)) ⟨_, Subtype.ext hq⟩
  obtain ⟨G, hG, hGeq⟩ := exists_isIsotopicToIdRel_forall_eqOn Finset.univ
    (fun i => range (e i)) (fun i => range (e i)) g (fun i => Subset.rfl) hedis fun i _ => hg i
  have hGfr : ∀ y, G y ∈ A.frame ↔ y ∈ A.frame := fun y => by
    by_cases hy : ∃ i, y ∈ range (e i)
    · obtain ⟨i, q, rfl⟩ := hy
      obtain ⟨x', hx'⟩ := hgr i q.1 q.2
      rw [hGeq i (Finset.mem_univ i) (mem_range_self q), hx', hframe, hframe]
    · rw [apply_of_isIsotopicToIdRel hG fun h => ?_]
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
      exact hy ⟨i, hi⟩
  refine ⟨G, hG.mono fun y hy h => ?_, ?_, fun k => ?_⟩
  · obtain ⟨i, -, q, rfl⟩ := mem_iUnion₂.1 h
    exact (he i).2 q hy
  · ext y
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ (hGfr x).2 hx, fun hy => ⟨G.symm y,
      (hGfr _).1 (by rwa [G.apply_symm_apply]), G.apply_symm_apply y⟩⟩
  · obtain ⟨t, ht0, ht1, ht⟩ := hgl _ k rfl
    refine ⟨band k, t, ht0, ht1, (image_congr fun y hy => ?_).trans ht⟩
    obtain ⟨u, rfl⟩ := hy
    exact hGeq _ (Finset.mem_univ _) ⟨(J k u, 0), hJ k u⟩

end TorusSystem

end Manifold3.SeifertIsotopy
