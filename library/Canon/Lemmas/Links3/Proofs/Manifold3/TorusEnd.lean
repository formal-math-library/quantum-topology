import Canon.Bridge.Proofs.Hyperbolic.TorusEnd
import Canon.Published3.Manifold3.TorusEnd

/-!
# Torus ends with and without boundary

The proofs parametrise a torus end by `T² × ℝ`, the official notion by `T² × [0, ∞)`.

## Main results

* `Published3.Links.TorusEnd.isTorusEnd_iff`: a map of `T² × ℝ` is a torus end of the proofs exactly
  when its parts `T² × [s, ∞)` are official torus ends.
* `Published3.Links.TorusEnd.isTorusEnd_exp`: without its boundary, every official torus end is one
  of the proofs.
-/

open Set Topology

open scoped NNReal

namespace Published3.Links.TorusEnd

variable {X : Type*} [TopologicalSpace X]

/-- The part of `T² × ℝ` above a level. -/
theorem isClosedEmbedding_add (s : ℝ) :
    IsClosedEmbedding fun p : (Circle × Circle) × ℝ≥0 => (p.1, s + (p.2 : ℝ)) :=
  IsClosedEmbedding.id.prodMap ((Homeomorph.addLeft s).isClosedEmbedding.comp
    isClosed_Ici.isClosedEmbedding_subtypeVal)

/-- **Torus ends.** A map of `T² × ℝ` is a torus end of the proofs exactly when all its parts
`T² × [s, ∞)` are official torus ends. -/
theorem isTorusEnd_iff {e : (Circle × Circle) × ℝ → X} :
    _root_.Manifold3.IsTorusEnd e ↔
      ∀ s : ℝ, Manifold3.IsTorusEnd fun p : (Circle × Circle) × ℝ≥0 => e (p.1, s + p.2) := by
  have hs : ∀ (s : ℝ) (q : (Circle × Circle) × ℝ) (h : s ≤ q.2),
      e (q.1, s + ((⟨q.2 - s, sub_nonneg.2 h⟩ : ℝ≥0) : ℝ)) = e q := fun s q h =>
    congrArg e (Prod.ext rfl (add_sub_cancel s q.2))
  have hIci : ∀ s : ℝ, (range fun p : (Circle × Circle) × ℝ≥0 => e (p.1, s + p.2)) =
      e '' {q | s ≤ q.2} := fun s => by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, le_add_of_nonneg_right p.2.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, ⟨q.2 - s, sub_nonneg.2 hq⟩), hs s q hq⟩
  have hIoi : ∀ s : ℝ, (fun p : (Circle × Circle) × ℝ≥0 => e (p.1, s + p.2)) '' {p | 0 < p.2} =
      e '' {q | s < q.2} := fun s => by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, lt_add_of_pos_right s hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, ⟨q.2 - s, _⟩), NNReal.coe_pos.1 (sub_pos.2 hq), hs s q (le_of_lt hq)⟩
  constructor
  · refine fun he s => ⟨⟨he.isOpenEmbedding.isEmbedding.comp
      (isClosedEmbedding_add s).isEmbedding, ?_⟩, ?_⟩
    · rw [hIci]
      exact he.isClosed_image_Ici s
    · rw [hIoi]
      exact he.isOpen_image_Ioi s
  · intro h
    have hn : ∀ q, (𝓝 q).map e = 𝓝 (e q) := fun q => by
      let ι : (Circle × Circle) × ℝ≥0 → (Circle × Circle) × ℝ := fun p => (p.1, q.2 - 1 + p.2)
      have hq : ι (q.1, 1) = q := by simp [ι]
      have h₁ : (𝓝 (q.1, (1 : ℝ≥0))).map ι = 𝓝 q := by
        refine ((isClosedEmbedding_add (q.2 - 1)).isEmbedding.map_nhds_of_mem _ ?_).trans
          (congrArg 𝓝 hq)
        rw [show (q.1, q.2 - 1 + ((1 : ℝ≥0) : ℝ)) = q from hq]
        refine Filter.mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (sub_one_lt q.2)) fun q' hq' => ?_
        exact ⟨(q'.1, ⟨q'.2 - (q.2 - 1), (sub_pos.2 hq').le⟩),
          Prod.ext rfl (add_sub_cancel (q.2 - 1) q'.2)⟩
      have h₂ : (𝓝 (q.1, (1 : ℝ≥0))).map (e ∘ ι) = 𝓝 (e q) := by
        refine ((h (q.2 - 1)).1.isEmbedding.map_nhds_of_mem _ ?_).trans
          (congrArg (fun q => 𝓝 (e q)) hq)
        exact Filter.mem_of_superset ((h (q.2 - 1)).2.mem_nhds
          ⟨_, (one_pos : (0 : ℝ≥0) < 1), rfl⟩)
          (image_subset_range _ _)
      rw [← h₁, Filter.map_map, h₂]
    refine ⟨.of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun q => (hn q).le)
      (fun q q' hq => ?_) (isOpenMap_iff_nhds_le.2 fun q => (hn q).ge), fun s => ?_⟩
    · have h' := Prod.ext_iff.1 (@(h (min q.2 q'.2)).1.injective (q.1, ⟨q.2 - _, _⟩)
        (q'.1, ⟨q'.2 - _, _⟩) ((hs _ q (min_le_left _ _)).trans
          (hq.trans (hs _ q' (min_le_right _ _)).symm)))
      exact Prod.ext h'.1 (sub_left_injective (congrArg NNReal.toReal h'.2))
    · rw [← hIci]
      exact (h s).1.isClosed_range

/-- Without its boundary, every official torus end is a torus end of the proofs, in the coordinate
`exp s` of the ray. -/
theorem isTorusEnd_exp {e : (Circle × Circle) × ℝ≥0 → X} (he : Manifold3.IsTorusEnd e) :
    _root_.Manifold3.IsTorusEnd fun q : (Circle × Circle) × ℝ =>
      e (q.1, ⟨Real.exp q.2, (Real.exp_pos _).le⟩) := by
  have hexp : IsEmbedding fun t : ℝ => (⟨Real.exp t, (Real.exp_pos t).le⟩ : ℝ≥0) :=
    .of_comp (Real.continuous_exp.subtype_mk _) continuous_subtype_val
      Real.isOpenEmbedding_exp.isEmbedding
  have hlog : ∀ (p : (Circle × Circle) × ℝ≥0) (hp : 0 < (p.2 : ℝ)),
      e (p.1, ⟨Real.exp (Real.log p.2), (Real.exp_pos _).le⟩) = e p := fun p hp =>
    congrArg e (Prod.ext rfl (NNReal.eq (Real.exp_log hp)))
  refine ⟨⟨he.1.isEmbedding.comp (IsEmbedding.id.prodMap hexp), ?_⟩, fun t => ?_⟩
  · convert he.2 using 1
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, Real.exp_pos q.2, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, Real.log p.2), hlog p hp⟩
  · have hc : IsClosed {p : (Circle × Circle) × ℝ≥0 | Real.exp t ≤ p.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    convert he.1.isClosedMap _ hc using 1
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, Real.exp_le_exp.2 hq, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have h0 := (Real.exp_pos t).trans_le hp
      exact ⟨(p.1, Real.log p.2), (Real.le_log_iff_exp_le h0).2 hp, hlog p h0⟩

end Published3.Links.TorusEnd
