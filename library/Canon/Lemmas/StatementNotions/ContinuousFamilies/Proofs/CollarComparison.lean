import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.CollarEmbedding
import Canon.Lemmas.StatementNotions.PLFields.CollarIntervals
import Canon.Lemmas.StatementNotions.PLFields.PLPart

/-!
# Collaring homeomorphisms and full collars

A collaring homeomorphism `M ∪ (Y × I) → M` embeds `M` in itself with an outer collar over `Y`.  So
a homeomorphism of `M` makes the collapse of its collar invisible for every collar of the whole
boundary.

## Main results

* `PLBlob.CollaringHomeo.exists_collarEmbedding`: the outer collar.
* `PLTopology.exists_homeo_of_collaringHomeo`: comparison with full collars.
-/

open Set Topology PLBlob PLTopology unitInterval
open scoped Manifold

noncomputable section

namespace PLBlob.CollaringHomeo

variable {k : ℕ} {M : Manifold (k + 1)} (C : CollaringHomeo M)

/-- The part `Y` of the boundary of `M` is also a part of the boundary of the collar. -/
theorem exists_section : ∃ s : C.glue.seam → C.collar, IsPL s ∧ (∀ y, C.proj (s y) = y) ∧
    ∀ y, C.inr (s y) = C.sum.incl (C.glue.snd y) := by
  choose s hs hs' using C.exists_inr_eq
  refine ⟨s, isPL_of_comp_injective C.isSum.isPL_right C.isSum.injective_right ?_, hs', hs⟩
  rw [show C.inr ∘ s = C.sum.incl ∘ C.glue.snd from funext hs]
  exact C.sum.isPL_incl.comp C.glue.isPL_snd

theorem inl_ne_inr (m : M) (e : C.collar) : C.inl m ≠ C.inr e := fun h ↦
  disjoint_left.1 C.isSum.isCompl_range.disjoint ⟨m, rfl⟩ ⟨e, h.symm⟩

/-- The collar is embedded in `M`. -/
theorem isClosedEmbedding_proj_inr : IsClosedEmbedding fun e ↦ C.glue.proj (C.inr e) := by
  refine (C.glue.isPL_proj.continuous.comp C.isSum.isPL_right.continuous).isClosedEmbedding
    fun e e' h ↦ ?_
  rcases (C.glue.proj_eq_iff _ _).1 h with h | ⟨y, ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact C.isSum.injective_right h
  all_goals exact (C.inl_ne_inr _ _ ((C.inl_base y).trans h.symm)).elim

variable {C} {s : C.glue.seam → C.collar} (hs : ∀ y, C.inr (s y) = C.sum.incl (C.glue.snd y))

include hs in
theorem proj_inr_section (y : C.glue.seam) :
    C.glue.proj (C.inr (s y)) = C.glue.proj (C.inl (M.incl (C.base y))) := by
  rw [hs, C.inl_base]
  exact (C.glue.proj_eq_iff _ _).2 (.inr ⟨y, .inr ⟨rfl, rfl⟩⟩)

include hs in
/-- The fibre of the collar over a point of `Y` is an arc from this point to the boundary of `M`,
along which the distance from its beginning increases. -/
theorem exists_arc {h : C.collar → ℝ} (hh : Continuous h)
    (hhi : ∀ y, InjOn h (C.proj ⁻¹' {y})) (y : C.glue.seam) : ∃ ε : I → C.collar, Continuous ε ∧
      range ε = C.proj ⁻¹' {y} ∧ ε 0 = s y ∧ C.glue.proj (C.inr (ε 1)) = M.incl (C.base y) ∧
        Monotone (fun t ↦ |h (ε t) - h (s y)|) ∧
          ∀ t t', |h (ε t) - h (s y)| = |h (ε t') - h (s y)| → ε t = ε t' := by
  obtain ⟨γ, hγ, hγi⟩ := C.exists_path y
  have hb := C.isClosedEmbedding_proj_inr
  choose ε hε hεγ using fun t ↦ hγ.subset (mem_range_self t)
  have h0 : ε 0 = s y := hb.injective <| by
    refine (hεγ 0).trans (γ.source.trans (proj_inr_section hs y).symm)
  have hεc : Continuous ε := by
    refine hb.continuous_iff.2 ?_
    rw [show (fun e ↦ C.glue.proj (C.inr e)) ∘ ε = γ from funext hεγ]
    exact γ.continuous
  refine ⟨ε, hεc, subset_antisymm (range_subset_iff.2 hε) fun e he ↦ ?_, h0,
    (hεγ 1).trans γ.target, ?_⟩
  · obtain ⟨t, ht⟩ := hγ.superset (mem_image_of_mem _ he)
    exact ⟨t, hb.injective ((hεγ t).trans ht)⟩
  by_cases hy : y ∈ C.glue.seam.rim
  · have h1 (t t') : ε t = ε t' := C.subsingleton_proj y hy (hε t) (hε t')
    exact ⟨fun t t' _ ↦ (congrArg (fun e ↦ |h e - h (s y)|) (h1 t t')).le, fun t t' _ ↦ h1 t t'⟩
  · have hi : Function.Injective (h ∘ ε) := fun t t' htt' ↦ hγi.2 hy <| by
      rw [← hεγ, ← hεγ, hhi y (hε t) (hε t') htt']
    have hm : StrictMono fun t ↦ |h (ε t) - h (s y)| := by
      rw [← h0]
      rcases (hh.comp hεc).strictMono_of_inj hi with h1 | h1
      · intro t t' htt'
        have h2 (t) : |h (ε t) - h (ε 0)| = h (ε t) - h (ε 0) :=
          abs_of_nonneg (sub_nonneg.2 (h1.monotone t.2.1))
        show |_| < |_|
        rw [h2, h2]
        exact sub_lt_sub_right (h1 htt') _
      · intro t t' htt'
        have h2 (t) : |h (ε t) - h (ε 0)| = h (ε 0) - h (ε t) := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.2 (h1.antitone t.2.1))
        show |_| < |_|
        rw [h2, h2]
        exact sub_lt_sub_left (h1 htt') _
    exact ⟨hm.monotone, fun t t' h2 ↦ congrArg ε (hm.injective h2)⟩

variable (C) in
/-- **A collaring homeomorphism embeds `M` in itself with an outer collar** over `Y`. -/
theorem exists_collarEmbedding : ∃ o : CollarEmbedding M M, (∀ b, o.top b = b) ∧
    (∀ m, o.proj (C.glue.proj (C.inl m)) = m) ∧
      ∀ c, o.proj (C.glue.proj (C.inr c)) = M.incl (C.base (C.proj c)) := by
  obtain ⟨s, hsPL, hs, hs'⟩ := C.exists_section
  obtain ⟨h, hh, hhi⟩ := C.exists_height
  obtain ⟨ρ, hl, hr⟩ := C.exists_collapse
  have hπ : IsPL C.proj := C.isProduct_proj.isPL
  -- the height
  have hhc : Continuous h := hh.1
  have hd : PL.IsPLMap 𝓘(ℝ, ℝ) fun e ↦ |h e - h (s (C.proj e))| := by
    exact isPLMap_comp_isPLOn (g := fun x : ℝ ↦ max x (-x))
      (isPLMap_map₂ .sub hh (isPLMap_comp hh (hsPL.comp hπ)))
      (.max (isPLOn_of_isLinearMap LinearMap.id.isLinear _)
        (isPLOn_of_isLinearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).isLinear _))
  obtain ⟨ℓ', hℓl', hℓr'⟩ := C.isSum.exists_continuousMap (0 : C(M, ℝ)) ⟨_, hd.1⟩
  obtain ⟨ℓ, hℓ⟩ := C.glue.exists_continuousMap ℓ' fun y ↦ by
    rw [← C.inl_base, hℓl', ← hs', hℓr']
    simp [hs]
  have hℓl (m) : ℓ (C.glue.proj (C.inl m)) = 0 := (hℓ _).trans (hℓl' m)
  have hℓr (e) : ℓ (C.glue.proj (C.inr e)) = |h e - h (s (C.proj e))| := (hℓ _).trans (hℓr' e)
  choose ε hε hεr hε0 hε1 hεm hεi using exists_arc hs' hhc hhi
  have hεy (y t) : C.proj (ε y t) = y := (hεr y).subset (mem_range_self t)
  have hεe (e) : ∃ t, ε (C.proj e) t = e := (hεr _).superset rfl
  have htop (y) : ℓ (M.incl (C.base y)) = |h (ε y 1) - h (s y)| := by rw [← hε1, hℓr, hεy]
  refine ⟨{ incl := fun m ↦ C.glue.proj (C.inl m)
            proj := ρ
            level := ℓ
            top := id
            isPL_incl := C.glue.isPL_proj.comp C.isSum.isPL_left
            isPL_proj := C.glue.isPL_of_comp_proj (IsSum.isPL_of_comp C.isSum ?_ ?_)
            isPL_level := C.glue.isPL_of_comp_proj (Q := univ) (f := fun m ↦ ⟨ℓ m, trivial⟩)
              (IsSum.isPL_of_comp C.isSum ?_ ?_)
            isPL_top := isPL_id
            proj_incl := hl
            level_incl := hℓl
            proj_top := collapse_incl hl hr
            top_surjective := Function.surjective_id
            ext := ?_
            level_nonneg := fun m ↦ ?_
            exists_incl_eq := fun m hm ↦ ?_
            exists_eq := fun b t ht ↦ ?_ }, fun _ ↦ rfl, hl, hr⟩
  · exact (funext hl : ρ ∘ C.glue.proj ∘ C.inl = id) ▸ isPL_id
  · exact (funext hr : ρ ∘ C.glue.proj ∘ C.inr = M.incl ∘ C.base ∘ C.proj) ▸
      M.isPL_incl.comp (C.isPL_base.comp hπ)
  · exact (isPL_iff_val (g := fun _ ↦ (⟨0, trivial⟩ : (univ : Set ℝ))) hℓl).2
      (isPL_of_affine continuous_const (.const ℝ _ 0) fun _ ↦ rfl)
  · exact (isPL_iff_val (g := fun e ↦ (⟨|h e - h (s (C.proj e))|, trivial⟩ : (univ : Set ℝ)))
      hℓr).2 hd
  · have key (m : M) (e : C.collar) (h1 : m = M.incl (C.base (C.proj e)))
        (h2 : 0 = |h e - h (s (C.proj e))|) : C.glue.proj (C.inl m) = C.glue.proj (C.inr e) := by
      have h3 : e = s (C.proj e) :=
        hhi (C.proj e) rfl (hs _) (sub_eq_zero.1 (abs_eq_zero.1 h2.symm))
      rw [h1, ← proj_inr_section hs', ← h3]
    intro v w h1 h2
    rcases C.proj_cases v with ⟨m, rfl⟩ | ⟨e, rfl⟩ <;>
      rcases C.proj_cases w with ⟨m', rfl⟩ | ⟨e', rfl⟩
    · rw [hl, hl] at h1
      rw [h1]
    · rw [hl, hr] at h1
      rw [hℓl, hℓr] at h2
      exact key m e' h1 h2
    · rw [hl, hr] at h1
      rw [hℓl, hℓr] at h2
      exact (key m' e h1.symm h2.symm).symm
    · rw [hr, hr] at h1
      have h3 := C.base_injective (M.incl_injective h1)
      rw [hℓr, hℓr, ← h3] at h2
      obtain ⟨t, ht⟩ := hεe e
      obtain ⟨t', ht'⟩ := hεe e'
      rw [← h3] at ht'
      have h4 := hεi (C.proj e) t t'
      rw [ht, ht'] at h4
      rw [h4 h2]
  · rcases C.proj_cases m with ⟨m, rfl⟩ | ⟨e, rfl⟩
    exacts [(hℓl m).ge, (hℓr e).ge.trans' (abs_nonneg _)]
  · rcases C.proj_cases m with ⟨m, rfl⟩ | ⟨e, rfl⟩
    · exact absurd (hℓl m) hm
    · refine ⟨C.base (C.proj e), (hr e).symm, ?_⟩
      obtain ⟨t, ht⟩ := hεe e
      refine (hℓr e).trans_le (((hεm (C.proj e)) t.2.2).trans_eq' ?_ |>.trans_eq (htop _).symm)
      simp only [ht]
  · by_cases hb : b ∈ range C.base
    · obtain ⟨y, rfl⟩ := hb
      obtain ⟨t', ht'⟩ := intermediate_value_univ (f := fun t ↦ |h (ε y t) - h (s y)|) 0 1
        ((hhc.comp (hε y)).sub continuous_const).abs
          (show t ∈ Icc |h (ε y 0) - h (s y)| |h (ε y 1) - h (s y)| by
            rwa [hε0, sub_self, abs_zero, ← htop])
      exact ⟨C.glue.proj (C.inr (ε y t')), by rw [hr, hεy], by rw [hℓr, hεy]; exact ht'⟩
    · have h0 : ℓ (M.incl b) = 0 := by
        conv_lhs => rw [← C.glue_boundary b hb]
        exact hℓl _
      exact ⟨M.incl b, collapse_incl hl hr b, h0.trans (ht.1.antisymm (ht.2.trans_eq h0))⟩

end PLBlob.CollaringHomeo

namespace PLTopology

variable {k : ℕ} {M : Manifold (k + 1)}

/-- **The collar of a collaring homeomorphism is invisible for full collars**: up to a homeomorphism
that fixes the boundary, its collapse does not change the projection along a full collar. -/
theorem exists_homeo_of_collaringHomeo (C : CollaringHomeo M) {o : CollarEmbedding M M}
    (ho : o.IsFull) (ho' : ∀ b, o.top b = b) :
    ∃ e : M.Homeo M, (∀ b, e (M.incl b) = M.incl b) ∧
      (∀ m, o.proj (e (C.glue.proj (C.inl m))) = o.proj m) ∧
        ∀ c, o.proj (e (C.glue.proj (C.inr c))) = o.proj (M.incl (C.base (C.proj c))) := by
  obtain ⟨o₁, ht, hl, hr⟩ := C.exists_collarEmbedding
  have h1 (b) : o₁.proj (M.incl b) = M.incl b := by
    conv_lhs => rw [← ht b]
    exact o₁.proj_top b
  have h2 (b) : o.proj (M.incl b) = M.incl b := by
    conv_lhs => rw [← ho' b]
    exact o.proj_top b
  obtain ⟨e, -, he⟩ := CollarEmbedding.IsFull.exists_homeo (o := o.trans o₁) (fun b ↦ by
    show 0 < o.level (o₁.proj (M.incl (o₁.top (o.top b)))) + o₁.level _
    rw [o₁.proj_top]
    exact add_pos_of_pos_of_nonneg (ho b) (o₁.level_nonneg _)) ho
  refine ⟨e, fun b ↦ ?_, fun m ↦ (he _).trans (congrArg o.proj (hl m)),
    fun c ↦ (he _).trans (congrArg o.proj (hr c))⟩
  obtain ⟨b', hb'⟩ := (mem_rim_homeo_iff e).2 ⟨b, rfl⟩
  rw [← hb', ← h2 b', hb', he]
  exact (congrArg o.proj (h1 b)).trans (h2 b)

end PLTopology

end
