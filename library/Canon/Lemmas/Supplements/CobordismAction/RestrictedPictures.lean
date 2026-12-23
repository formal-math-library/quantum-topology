import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Canon.Lemmas.Supplements.CobordismAction.PictureFunctor

/-!
# Pictures to a restricted cell

A picture on framed bordisms to a cell that is restricted along an operator on its parameters is a
picture to the cell itself, over the composite operator.  So a picture to a cell that is constant in
its parameters does not depend on the operator.

## Main results

* `Supplements.isPicture_restrictParam_iff`
-/

open scoped Topology
open CategoryTheory Filter HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l m : ℕ} {k : Fin 3 → ℕ}

/-- The point of the restricted cell under a point of a picture goes to that of the cell. -/
theorem target_comp {d : ℕ} (α : Fin (m + 1) →o Fin (d + 1)) (θ : Fin (l + 1) →o Fin (m + 1))
    (z : PicturePoint l) :
    z.target (α.comp θ) = ((z.target θ).1, ExtSimplex.map α (z.target θ).2) :=
  Prod.ext rfl (ExtSimplex.map_comp θ α z.1.2.2)

/-- **The pictures to a cell that is restricted along an operator are those to the cell over the
composite operator.** -/
theorem isPicture_restrictParam_iff {J : Cell} {α : Fin (m + 1) →o Fin (J.dim + 1)}
    {θ : Fin (l + 1) →o Fin (m + 1)} {I : ∀ i : Fin 3, IntSimplex (k i) l}
    {G : Set (FramedGraph l)} {P : Set (PicturePoint l)} :
    IsPicture (J.restrictParam α) θ I G P ↔ IsPicture J (α.comp θ) I G P := by
  constructor
  · intro h
    refine ⟨h.support, h.smooth, fun z hz => ?_, h.det_pos, h.path_one, h.submersion,
      fun z hz h0 => ?_, h.avoids, fun z hz hc => ?_, fun x hx hoff O hO hslab => ?_⟩
    · rw [target_comp]
      exact h.mapsTo z hz
    · rw [target_comp]
      exact h.singular z hz h0
    · rw [target_comp]
      exact h.cut z hz hc
    · have hc : Continuous fun y : SpacePoint m => ((y.1, ExtSimplex.map α y.2) :
          SpacePoint J.dim) :=
        continuous_fst.prodMk ((ExtSimplex.continuous_map α).comp continuous_snd)
      filter_upwards [h.collapse x hx hoff _ (hO.preimage hc) fun y hy hy' => hslab _ hy hy']
        with x' hx' z hz hzx
      rw [target_comp]
      exact hx' z hz hzx
  · intro h
    refine ⟨h.support, h.smooth, fun z hz => ?_, h.det_pos, h.path_one, h.submersion,
      fun z hz h0 => ?_, h.avoids, fun z hz hc => ?_, fun x hx hoff O hO hslab => ?_⟩
    · have := h.mapsTo z hz
      rwa [target_comp] at this
    · have := h.singular z hz h0
      rwa [target_comp] at this
    · have := h.cut z hz hc
      rwa [target_comp] at this
    · by_contra hcon
      obtain ⟨xs, hxs, hp⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
      push Not at hp
      choose z hz hzx hzO using hp
      have hs : Tendsto (fun n => ((z n).target θ).2) atTop (𝓝 (ExtSimplex.map θ x.2.2)) := by
        have hc : Continuous fun x : TotalInf 3 l => ExtSimplex.map θ x.2.2 :=
          (ExtSimplex.continuous_map θ).comp (continuous_snd.comp continuous_snd)
        refine ((hc.tendsto x).comp hxs).congr fun n => ?_
        rw [Function.comp_apply, ← hzx n]
        rfl
      obtain ⟨y, hyJ, hys, hyS⟩ : ∃ y ∈ boxFamily J.I, (J.InSlab 0 y ∨ J.InSlab 1 y) ∧
          y ∈ closure (Set.range fun n => (z n).target (α.comp θ)) := by
        by_contra! hy
        obtain ⟨n, hn⟩ := (hxs.eventually
          (h.collapse x hx hoff _ isClosed_closure.isOpen_compl hy)).exists
        exact hn (z n) (hz n) (hzx n) (subset_closure ⟨n, rfl⟩)
      have hclu : MapClusterPt y atTop fun n => (z n).target (α.comp θ) := by
        refine mapClusterPt_iff_frequently.2 fun N hN => frequently_atTop.2 fun n₀ => ?_
        have hfin : (⋃ n < n₀, {(z n).target (α.comp θ)}).Finite :=
          (Set.finite_lt_nat n₀).biUnion fun _ _ => Set.finite_singleton _
        have hy : y ∈ (⋃ n < n₀, {(z n).target (α.comp θ)})ᶜ := fun hy => by
          obtain ⟨n, -, rfl⟩ := Set.mem_iUnion₂.1 hy
          have := h.mapsTo _ (hz n)
          exact hys.elim this.2.1 this.2.2
        obtain ⟨_, ⟨hN', hlt⟩, n, rfl⟩ := mem_closure_iff_nhds.1 hyS _
          (inter_mem hN (hfin.isClosed.isOpen_compl.mem_nhds hy))
        exact ⟨n, not_lt.1 fun hn => hlt (Set.mem_iUnion₂.2 ⟨n, hn, rfl⟩), hN'⟩
      obtain ⟨φ, hφ, hlim⟩ := hclu.tendsto_subseq
      have h₁ : Tendsto (fun n => ((z (φ n)).target θ).1) atTop (𝓝 y.1) :=
        (continuous_fst.tendsto y).comp hlim
      have h₂ := hs.comp hφ.tendsto_atTop
      have h₃ : y.2 = ExtSimplex.map α (ExtSimplex.map θ x.2.2) := by
        refine tendsto_nhds_unique ((continuous_snd.tendsto y).comp hlim)
          ((((ExtSimplex.continuous_map α).tendsto _).comp h₂).congr fun n => ?_)
        exact (congrArg Prod.snd (target_comp α θ (z (φ n)))).symm
      have hyO : (y.1, ExtSimplex.map θ x.2.2) ∈ O := by
        have e : y = (y.1, ExtSimplex.map α (ExtSimplex.map θ x.2.2)) := Prod.ext rfl h₃
        rw [e] at hyJ hys
        exact hslab _ hyJ hys
      obtain ⟨n, hn⟩ := ((h₁.prodMk_nhds h₂).eventually (hO.mem_nhds hyO)).exists
      exact hzO _ hn

end Supplements
