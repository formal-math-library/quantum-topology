import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Pushing a manifold with boundary or corners into its interior

In a chart a small multiple of a bump times the difference to an interior point of the model
pushes a neighbourhood into the interior, as the range of the model is convex. Finitely many such
pushes move a compact set into the interior by a smooth family of injective immersions that
starts at the identity. What such a push leaves free is joined to the boundary outside its image,
as a point off the image lies beyond it on a segment from the interior point to the frontier of
the model.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A smooth family of injective immersions that starts at the identity and leaves each point
where it is or sends it to the interior, and off the images of which every point is joined to the
boundary. -/
structure IsInwardFamily (g : ℝ → M → M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => g p.1 p.2
  map_zero : ∀ x, g 0 x = x
  injective : ∀ s, Injective (g s)
  immersed : ∀ s x, Injective (mfderiv I I (g s) x)
  eq_or_isInteriorPoint : ∀ s x, g s x = x ∨ I.IsInteriorPoint (g s x)
  /-- A point off the image of a member, or the image of a boundary point, lies in a connected set
  that reaches the boundary and has no other point in the image. -/
  exists_isPreconnected : ∀ s x, (x ∉ range (g s) ∨ ∃ b, I.IsBoundaryPoint b ∧ g s b = x) →
    ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∃ b ∈ C, I.IsBoundaryPoint b) ∧
      C ∩ range (g s) ⊆ {x}
  /-- Each member moves only the points of a compact set. -/
  exists_isCompact : ∀ s, ∃ S : Set M, IsCompact S ∧ ∀ x ∉ S, g s x = x

namespace IsInwardFamily

/-- The constant family at the identity is inward. -/
lemma refl : IsInwardFamily I (fun _ x => x : ℝ → M → M) where
  contMDiff := contMDiff_snd
  map_zero _ := rfl
  injective _ := injective_id
  immersed _ x := by
    rw [show (fun y : M => y) = id from rfl, mfderiv_id]
    exact injective_id
  eq_or_isInteriorPoint _ _ := .inl rfl
  exists_isPreconnected _ x h := by
    rcases h with h | ⟨b, hb, rfl⟩
    · exact absurd ⟨x, rfl⟩ h
    · exact ⟨{b}, isPreconnected_singleton, rfl, ⟨b, rfl, hb⟩, inter_subset_left⟩
  exists_isCompact _ := ⟨∅, isCompact_empty, fun _ _ => rfl⟩

/-- Each member of an inward family is smooth. -/
lemma contMDiff_apply {g : ℝ → M → M} (hg : IsInwardFamily I g) (s : ℝ) :
    ContMDiff I I ∞ (g s) :=
  hg.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- An inward family keeps interior points in the interior. -/
lemma isInteriorPoint {g : ℝ → M → M} (hg : IsInwardFamily I g) (s : ℝ) {x : M}
    (hx : I.IsInteriorPoint x) : I.IsInteriorPoint (g s x) :=
  (hg.eq_or_isInteriorPoint s x).elim (fun h => by rwa [h]) id

/-- Inward families may be composed time by time. -/
lemma comp {g f : ℝ → M → M} (hg : IsInwardFamily I g) (hf : IsInwardFamily I f) :
    IsInwardFamily I fun s x => g s (f s x) where
  contMDiff := hg.contMDiff.comp (contMDiff_fst.prodMk hf.contMDiff)
  map_zero x := by simp only [hf.map_zero, hg.map_zero]
  injective s := (hg.injective s).comp (hf.injective s)
  immersed s x := by
    show Injective (mfderiv I I (g s ∘ f s) x)
    rw [mfderiv_comp x ((hg.contMDiff_apply s).mdifferentiableAt (by simp))
      ((hf.contMDiff_apply s).mdifferentiableAt (by simp))]
    exact (hg.immersed s (f s x)).comp (hf.immersed s x)
  eq_or_isInteriorPoint s x := by
    rcases hf.eq_or_isInteriorPoint s x with h | h
    · simp only [h]; exact hg.eq_or_isInteriorPoint s x
    · exact .inr (hg.isInteriorPoint s h)
  exists_isPreconnected s x hx := by
    have hrange : range (fun y => g s (f s y)) ⊆ range (g s) :=
      range_subset_iff.2 fun y => ⟨f s y, rfl⟩
    have hmid : (x ∉ range (g s) ∨ ∃ b, I.IsBoundaryPoint b ∧ g s b = x) ∨
        ∃ z, g s z = x ∧ (z ∉ range (f s) ∨ ∃ b, I.IsBoundaryPoint b ∧ f s b = z) := by
      rcases hx with hx | ⟨b, hb, e⟩
      · by_cases hg' : x ∈ range (g s)
        · obtain ⟨z, rfl⟩ := hg'
          exact .inr ⟨z, rfl, .inl fun ⟨y, hy⟩ => hx ⟨y, congrArg (g s) hy⟩⟩
        · exact .inl (.inl hg')
      · exact .inr ⟨f s b, e, .inr ⟨b, hb, rfl⟩⟩
    rcases hmid with h | ⟨z, rfl, hz⟩
    · obtain ⟨C, hC, hxC, hb, hCg⟩ := hg.exists_isPreconnected s x h
      exact ⟨C, hC, hxC, hb, fun y hy => hCg ⟨hy.1, hrange hy.2⟩⟩
    obtain ⟨C, hC, hzC, ⟨b, hbC, hb⟩, hCf⟩ := hf.exists_isPreconnected s z hz
    obtain ⟨C', hC', hbC', hb', hC'g⟩ :=
      hg.exists_isPreconnected s (g s b) (.inr ⟨b, hb, rfl⟩)
    refine ⟨g s '' C ∪ C', IsPreconnected.union _ ⟨b, hbC, rfl⟩ hbC'
      (hC.image _ (hg.contMDiff_apply s).continuous.continuousOn) hC', .inl ⟨z, hzC, rfl⟩,
      hb'.imp fun y hy => ⟨.inr hy.1, hy.2⟩, ?_⟩
    rintro y ⟨hy, w, rfl⟩
    refine congrArg (g s) (?_ : f s w = z)
    rcases hy with ⟨c, hc, e⟩ | hy
    · exact hCf ⟨hg.injective s e ▸ hc, w, rfl⟩
    · exact hCf ⟨(hg.injective s (hC'g ⟨hy, f s w, rfl⟩)).symm ▸ hbC, w, rfl⟩
  exists_isCompact s := by
    obtain ⟨S, hS, hgS⟩ := hg.exists_isCompact s
    obtain ⟨T, hT, hfT⟩ := hf.exists_isCompact s
    refine ⟨S ∪ T, hS.union hT, fun x hx => ?_⟩
    rw [hfT x fun h => hx (.inr h), hgS x fun h => hx (.inl h)]

end IsInwardFamily

/-- A push of a closed convex set towards an interior point `c` moves the points of each ray from
`c` monotonically. A point that is off the image of the part `T`, or is the image of a point of `T`
on the frontier, is therefore joined to the frontier within `T` by a segment of its ray which has no
other point in the image. -/
lemma exists_segment_of_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C T B : Set E}
    {c : E} {φ : E → ℝ} {f : E → E} (hC : IsClosed C) (hconv : Convex ℝ C) (hc : c ∈ interior C)
    (hφ : Continuous φ) (hφ01 : ∀ y, φ y ∈ Icc (0 : ℝ) (1 / 2))
    (hf : ∀ y, f y = y + φ y • (c - y)) (hfi : Injective f) (hT : T ⊆ C) (hB : Convex ℝ B)
    (hBT : B ∩ C ⊆ T) (hmove : ∀ y ∈ C, φ y ≠ 0 → y ∈ B ∧ f y ∈ B) {y : E} (hy : y ∈ T)
    (hor : y ∉ f '' T ∨ ∃ z ∈ T, z ∉ interior C ∧ f z = y) :
    ∃ P : Set E, IsPreconnected P ∧ y ∈ P ∧ P ⊆ T ∧ (∃ z ∈ P, z ∉ interior C) ∧
      ∀ w ∈ T, f w ∈ P → f w = y := by
  let ψ : E → ℝ → ℝ := fun v t => t * (1 - φ (c + t • v))
  have hψf : ∀ v t, f (c + t • v) = c + ψ v t • v := fun v t => by
    rw [hf]; simp only [ψ]; module
  have hψc : ∀ v, Continuous (ψ v) := fun v =>
    continuous_id.mul (continuous_const.sub (hφ.comp (by fun_prop)))
  have hψm : ∀ v ≠ 0, StrictMono (ψ v) := fun v hv => by
    have hinj : Injective (ψ v) := fun a b hab => smul_left_injective ℝ hv
      (add_left_cancel (hfi (a₁ := c + a • v) (a₂ := c + b • v) (by rw [hψf, hψf, hab])))
    refine ((hψc v).strictMono_of_inj hinj).resolve_right fun h => ?_
    have h1 := h zero_lt_one
    simp only [ψ, one_smul, zero_mul, one_mul] at h1
    linarith [(hφ01 (c + v)).2]
  -- the segment from the point to a point on the frontier
  obtain ⟨z, hzT, hzi, μ, hμ, hμ1, hyz⟩ : ∃ z ∈ T, z ∉ interior C ∧
      ∃ μ : ℝ, 1 - φ z ≤ μ ∧ μ ≤ 1 ∧ y = c + μ • (z - c) := by
    rcases hor with hno | ⟨z, hz, hzi, rfl⟩
    swap
    · exact ⟨z, hz, hzi, 1 - φ z, le_rfl, by linarith [(hφ01 z).1], by rw [hf]; module⟩
    have hv : y - c ≠ 0 := fun h => hno ⟨y, hy, by
      rw [hf, ← sub_eq_zero.1 h, sub_self, smul_zero, add_zero]⟩
    set v := y - c
    have hy1 : c + (1 : ℝ) • v = y := by simp [v]
    obtain ⟨t₀, ⟨-, -⟩, ht₀⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num)
      (hψc v).continuousOn (show (1 : ℝ) ∈ Icc (ψ v 0) (ψ v 2) from ⟨by simp [ψ], by
        simp only [ψ]; linarith [(hφ01 (c + (2 : ℝ) • v)).2]⟩)
    have hw₀ : f (c + t₀ • v) = y := by rw [hψf, ht₀, hy1]
    have hw₀C : c + t₀ • v ∉ C := fun h => by
      by_cases h0 : φ (c + t₀ • v) = 0
      · refine hno ⟨y, hy, ?_⟩
        have : c + t₀ • v = y := by rwa [hf, h0, zero_smul, add_zero] at hw₀
        rwa [this] at hw₀
      · exact hno ⟨_, hBT ⟨(hmove _ h h0).1, h⟩, hw₀⟩
    have ht₀1 : 1 ≤ t₀ := by
      by_contra hlt
      have h2 : ψ v t₀ ≤ t₀ := by
        have h0 : 0 ≤ t₀ := by
          by_contra hneg
          have := hψm v hv (not_le.1 hneg)
          rw [ht₀, show ψ v 0 = 0 by simp [ψ]] at this
          linarith
        simp only [ψ]
        exact mul_le_of_le_one_right h0 (by linarith [(hφ01 (c + t₀ • v)).1])
      linarith
    set S : Set ℝ := Icc 1 t₀ ∩ (fun t : ℝ => c + t • v) ⁻¹' C
    have hSc : IsClosed S := isClosed_Icc.inter (hC.preimage (by fun_prop))
    have hSne : S.Nonempty := ⟨1, ⟨le_rfl, ht₀1⟩, by
      show c + (1 : ℝ) • v ∈ C; rw [hy1]; exact hT hy⟩
    have hSb : BddAbove S := ⟨t₀, fun t ht => ht.1.2⟩
    obtain ⟨⟨h1, h2⟩, hzC⟩ : sSup S ∈ S := hSc.csSup_mem hSne hSb
    set t₁ := sSup S with ht₁
    have hlt : t₁ < t₀ := lt_of_le_of_ne h2 fun h => hw₀C (h ▸ hzC)
    have hzi : c + t₁ • v ∉ interior C := fun hi => by
      have hn : ∀ᶠ t in 𝓝[>] t₁, c + t • v ∈ C ∧ t < t₀ :=
        ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
          ((by fun_prop : Continuous fun t : ℝ => c + t • v).continuousAt.preimage_mem_nhds
            (mem_interior_iff_mem_nhds.1 hi) : ∀ᶠ t in 𝓝 t₁, c + t • v ∈ C))).and
          ((eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds)
      obtain ⟨t, ⟨htC, ht⟩, htgt⟩ := (hn.and self_mem_nhdsWithin).exists
      exact (le_csSup hSb (show t ∈ S from ⟨⟨h1.trans (le_of_lt htgt), ht.le⟩, htC⟩)).not_gt htgt
    have hμlt : t₁ * (1 - φ (c + t₁ • v)) < 1 := lt_of_lt_of_eq (hψm v hv hlt) ht₀
    have hφz : φ (c + t₁ • v) ≠ 0 := fun h => by rw [h] at hμlt; linarith
    refine ⟨c + t₁ • v, hBT ⟨(hmove _ hzC hφz).1, hzC⟩, hzi, t₁⁻¹, ?_,
      inv_le_one_of_one_le₀ h1, ?_⟩
    · rw [← one_div, le_div_iff₀ (by linarith)]; linarith [mul_comm t₁ (1 - φ (c + t₁ • v))]
    · rw [add_sub_cancel_left, inv_smul_smul₀ (by linarith : t₁ ≠ 0), add_sub_cancel]
  set v := z - c
  have hv : v ≠ 0 := fun h => hzi (by rw [sub_eq_zero.1 h]; exact hc)
  have hz1 : c + (1 : ℝ) • v = z := by simp [v]
  have hμpos : 0 < μ := by linarith [(hφ01 z).2]
  refine ⟨(fun t : ℝ => c + t • v) '' Icc μ 1, isPreconnected_Icc.image _ (by fun_prop),
    ⟨μ, ⟨le_rfl, hμ1⟩, hyz.symm⟩, ?_, ⟨z, ⟨1, ⟨hμ1, le_rfl⟩, hz1⟩, hzi⟩, ?_⟩
  · rintro _ ⟨t, ⟨ht, ht1⟩, rfl⟩
    rcases ht1.lt_or_eq with hlt | rfl
    swap
    · show c + (1 : ℝ) • v ∈ T
      rwa [hz1]
    have hφz : φ z ≠ 0 := fun h => by linarith
    refine hBT ⟨?_, ?_⟩
    · obtain ⟨hzB, hfB⟩ := hmove z (hT hzT) hφz
      set a := (1 - t) / φ z
      have hφpos : 0 < φ z := lt_of_le_of_ne (hφ01 z).1 (Ne.symm hφz)
      have hkey : c + t • v = (1 - a) • z + a • f z := by
        have : a * φ z = 1 - t := div_mul_cancel₀ _ hφz
        rw [hf, show t = 1 - a * φ z by linarith]
        simp only [v]; module
      show c + t • v ∈ B
      rw [hkey]
      refine hB hzB hfB (sub_nonneg.2 ?_) (div_nonneg (by linarith) hφpos.le) (by ring)
      rw [div_le_one hφpos]; linarith
    · show c + t • v ∈ C
      rw [show c + t • v = (1 - t) • c + t • z by simp only [v]; module]
      exact hconv (interior_subset hc) (hT hzT) (by linarith) (by linarith) (by ring)
  · rintro w hw ⟨t, ⟨ht, ht1⟩, e⟩
    change c + t • v = f w at e
    have hne : (1 : ℝ) - φ w ≠ 0 := by linarith [(hφ01 w).2]
    have hwv : w = c + (t / (1 - φ w)) • v := by
      have h3 : (1 - φ w) • (w - c) = t • v := by
        rw [eq_comm, ← sub_eq_zero]; rw [hf] at e
        linear_combination (norm := module) e
      rw [div_eq_inv_mul, ← smul_smul, ← h3, inv_smul_smul₀ hne, add_sub_cancel]
    set l := t / (1 - φ w)
    have hl0 : 0 < l := div_pos (by linarith) (lt_of_le_of_ne (by linarith [(hφ01 w).2]) hne.symm)
    have hl1 : l ≤ 1 := by
      by_contra hgt
      refine hzi ?_
      rw [show z = (1 - 1 / l) • c + (1 / l) • w by
        rw [hwv, smul_add, smul_smul, one_div_mul_cancel hl0.ne']; simp only [v]; module]
      exact hconv.combo_interior_self_mem_interior hc (hT hw)
        (sub_pos.2 (by rw [div_lt_one hl0]; exact not_le.1 hgt)) (by positivity) (by ring)
    have hψ1 : ψ v l ≤ 1 - φ z := by
      have := (hψm v hv).monotone hl1
      refine this.trans_eq ?_
      show (1 : ℝ) * (1 - φ (c + (1 : ℝ) • v)) = 1 - φ z
      rw [hz1, one_mul]
    have htl : t = ψ v l := smul_left_injective ℝ hv (add_left_cancel (a := c) (by
      rw [e, hwv, hψf]))
    rw [← e, hyz]
    rw [show t = μ by linarith]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]

/-- Near any point an inward family which moves only the points of a given neighbourhood pushes
everything into the interior at all non-zero times. -/
lemma exists_inward_family_nhds (x₀ : M) {W : Set M} (hW : W ∈ 𝓝 x₀) :
    ∃ g : ℝ → M → M, IsInwardFamily I g ∧ (∀ s, ∀ x ∉ W, g s x = x) ∧
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ s ≠ 0, ∀ x ∈ U, I.IsInteriorPoint (g s x) := by
  set e := extChartAt I x₀ with he
  set y₀ := e x₀
  obtain ⟨R, hR, hballW⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem
    (extChartAt_target_mem_nhdsWithin (I := I) x₀) (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm (I := I) x₀).preimage_mem_nhds
        (by rwa [extChartAt_to_inv]))))
  have hball := hballW.trans inter_subset_left
  obtain ⟨c, hc⟩ : (interior (range I)).Nonempty := by
    by_contra h
    have := I.range_subset_closure_interior
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀))
    simp [Set.not_nonempty_iff_eq_empty.1 h] at this
  set r := R / 6
  have hr : 0 < r := by positivity
  let ρ : ContDiffBump y₀ := ⟨r, 2 * r, hr, by linarith⟩
  set h : E → E := fun y => ρ y • (c - y)
  have hh : ContDiff ℝ ∞ h := ρ.contDiff.smul (contDiff_const.sub contDiff_id)
  have hsupp : HasCompactSupport h := ρ.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L h :=
    (hh.of_le (by simp) : ContDiff ℝ 1 h).lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  set C : ℝ := ‖c - y₀‖ + 2 * r + 1
  have hC : 0 < C := by positivity
  set ε : ℝ := min (1 / 2) (min (1 / (2 * ((L : ℝ) + 1))) (R / (3 * C)))
  have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεL : ε * L < 1 := by
    have : ε ≤ 1 / (2 * ((L : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [L.coe_nonneg]
  have hεC : 3 * (ε * C) ≤ R := by
    have : ε ≤ R / (3 * C) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let δ : ℝ → ℝ := fun s => ε * (s ^ 2 / (1 + s ^ 2))
  have hδ : ContDiff ℝ ∞ δ :=
    contDiff_const.mul ((contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2))
      fun s => by positivity)
  have hδ01 : ∀ s, 0 ≤ δ s ∧ δ s ≤ ε := fun s => ⟨by positivity, by
    refine mul_le_of_le_one_right hε.le ?_
    rw [div_le_one (by positivity)]; linarith⟩
  have hδpos : ∀ s ≠ 0, 0 < δ s := fun s hs => by
    have : 0 < s ^ 2 := by positivity
    positivity
  let f : ℝ → E → E := fun s y => y + δ s • h y
  have hf : ContDiff ℝ ∞ fun p : ℝ × E => f p.1 p.2 :=
    contDiff_snd.add ((hδ.comp contDiff_fst).smul (hh.comp contDiff_snd))
  have hf_inj : ∀ s, Injective (f s) := fun s a b hab => by
    have e1 : a - b = δ s • (h b - h a) := by
      rw [smul_sub]; change a + δ s • h a = b + δ s • h b at hab; linear_combination
        (norm := module) hab
    have := congrArg norm e1
    rw [norm_smul, Real.norm_of_nonneg (hδ01 s).1] at this
    have hle : ‖h b - h a‖ ≤ L * ‖a - b‖ := by
      simpa [dist_eq_norm, norm_sub_rev a b] using hL.dist_le_mul b a
    by_contra hne
    have hp : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith [mul_le_mul (hδ01 s).2 hle (norm_nonneg _) hε.le]
  have hf_imm : ∀ s y, Injective (fderiv ℝ (f s) y) := fun s y => by
    have hd : HasFDerivAt (f s) (ContinuousLinearMap.id ℝ E + δ s • fderiv ℝ h y) y :=
      (hasFDerivAt_id y).add ((hh.differentiable (by simp) y).hasFDerivAt.const_smul (δ s))
    rw [hd.fderiv, injective_iff_map_eq_zero]
    intro v hv
    have e1 : v = -(δ s • fderiv ℝ h y v) := eq_neg_of_add_eq_zero_left (by simpa using hv)
    have := congrArg norm e1
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (hδ01 s).1] at this
    have hle := ((fderiv ℝ h y).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hL) v)
    by_contra hne
    have hp : 0 < ‖v‖ := norm_pos_iff.2 hne
    nlinarith [mul_le_mul (hδ01 s).2 hle (norm_nonneg _) hε.le]
  -- in the range of the model the push stays in the target and points inwards
  have hkey : ∀ s, ∀ y ∈ e.target, f s y ∈ e.target ∧
      (f s y = y ∨ f s y ∈ interior (range I)) ∧
      (s ≠ 0 → y ∈ Metric.ball y₀ r → f s y ∈ interior (range I)) := by
    intro s y hy
    have hμ0 : 0 ≤ δ s * ρ y := mul_nonneg (hδ01 s).1 ρ.nonneg
    have hμ1 : δ s * ρ y ≤ 1 / 2 :=
      (mul_le_of_le_one_right (hδ01 s).1 ρ.le_one).trans ((hδ01 s).2.trans hε2)
    have hcombo : f s y = (1 - δ s * ρ y) • y + (δ s * ρ y) • c := by
      simp only [f, h]; module
    have hyr : y ∈ range I := extChartAt_target_subset_range x₀ hy
    have hint : 0 < δ s * ρ y → f s y ∈ interior (range I) := fun hpos => hcombo ▸
      I.convex_range.combo_self_interior_mem_interior hyr hc (by linarith) hpos (by ring)
    refine ⟨?_, ?_, fun hs hyb => hint ?_⟩
    · by_cases hy2 : dist y y₀ < 2 * r
      · refine hball ⟨?_, hcombo ▸ I.convex_range hyr (interior_subset hc) (by linarith) hμ0
          (by ring)⟩
        have hy' : ‖y - y₀‖ < 2 * r := by rwa [← dist_eq_norm]
        have hcy : ‖c - y‖ ≤ C := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub c y₀ y
          rw [norm_sub_rev y₀ y] at h1
          simp only [C]; linarith
        have h2 : ‖δ s • h y‖ ≤ ε * C := by
          simp only [h, smul_smul, norm_smul, Real.norm_of_nonneg hμ0]
          exact mul_le_mul ((mul_le_of_le_one_right (hδ01 s).1 ρ.le_one).trans (hδ01 s).2) hcy
            (norm_nonneg _) hε.le
        rw [Metric.mem_ball, dist_eq_norm, show f s y - y₀ = (y - y₀) + δ s • h y by
          simp only [f]; module]
        have := norm_add_le (y - y₀) (δ s • h y)
        simp only [r] at hy'
        linarith
      · simpa [f, h, ρ.zero_of_le_dist (not_lt.1 hy2)] using hy
    · rcases hμ0.lt_or_eq with hpos | hzero
      · exact .inr (hint hpos)
      · exact .inl (by simp [hcombo, ← hzero])
    · rw [ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb), mul_one]
      exact hδpos s hs
  classical
  let g : ℝ → M → M := fun s x => if x ∈ e.source then e.symm (f s (e x)) else x
  have hgs : ∀ s, ∀ x ∈ e.source, g s x ∈ e.source ∧ e (g s x) = f s (e x) := fun s x hx => by
    have ht := (hkey s (e x) (e.map_source hx)).1
    simp only [g, if_pos hx]
    exact ⟨e.map_target ht, e.right_inv ht⟩
  set S : Set E := Metric.closedBall y₀ (2 * r) ∩ range I
  have hS : S ⊆ e.target := fun y hy => hball
    ⟨Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy.1).trans_lt (by simp only [r]; linarith)), hy.2⟩
  have hK : IsClosed (e.symm '' S) :=
    (((isCompact_closedBall y₀ (2 * r)).inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hS)).isClosed
  have hout : ∀ x ∉ e.symm '' S, ∀ s, g s x = x := fun x hx s => by
    by_cases hxs : x ∈ e.source
    · simp only [g, if_pos hxs]
      have : ρ (e x) = 0 := ρ.zero_of_le_dist (by
        by_contra hn
        exact hx ⟨e x, ⟨Metric.mem_closedBall.2 (not_le.1 hn).le,
          extChartAt_target_subset_range x₀ (e.map_source hxs)⟩, e.left_inv hxs⟩)
      simpa [f, h, this] using e.left_inv hxs
    · simp [g, hxs]
  have hsm : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => g p.1 p.2 := by
    intro p
    by_cases hp : p.2 ∈ e.source
    · have hopen : IsOpen ((univ : Set ℝ) ×ˢ e.source) :=
        isOpen_univ.prod (isOpen_extChartAt_source x₀)
      have h1 : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, E) ∞ (fun q : ℝ × M => f q.1 (e q.2))
          (univ ×ˢ e.source) :=
        (contMDiff_iff_contDiff.2 hf).comp_contMDiffOn (contMDiffOn_fst.prodMk_space
          ((contMDiffOn_extChartAt (x := x₀)).comp contMDiffOn_snd fun q hq => by
            simpa [he, extChartAt_source] using hq.2))
      refine (((contMDiffOn_extChartAt_symm x₀).comp h1 fun q hq =>
        (hkey q.1 (e q.2) (e.map_source hq.2)).1).contMDiffAt
          (hopen.mem_nhds ⟨trivial, hp⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨trivial, hp⟩] with q hq
      exact if_pos hq.2
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      have hp' : p.2 ∉ e.symm '' S := fun ⟨y, hy, hyx⟩ => hp (hyx ▸ e.map_target (hS hy))
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds hp'] with q hq
      exact hout q.2 hq q.1
  refine ⟨g, ⟨hsm, fun x => ?_, fun s a b hab => ?_, fun s x => ?_, fun s x => ?_,
    fun s x hx => ?_, fun s => ⟨_, ((isCompact_closedBall y₀ (2 * r)).inter_right
      I.isClosed_range).image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hS),
        fun x hx => hout x hx s⟩⟩,
    fun s x hx => hout x (fun ⟨y, hy, hyx⟩ => hx (hyx ▸ (hballW ⟨Metric.mem_ball.2
      ((Metric.mem_closedBall.1 hy.1).trans_lt (by simp only [r]; linarith)), hy.2⟩).2)) s,
    e.source ∩ e ⁻¹' Metric.ball y₀ r,
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball,
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr⟩, fun s hs x hx => ?_⟩
  · by_cases hx : x ∈ e.source
    · simp [g, hx, f, δ]
    · simp [g, hx]
  · by_cases ha : a ∈ e.source <;> by_cases hb : b ∈ e.source
    · refine e.injOn ha hb (hf_inj s ?_)
      rw [← (hgs s a ha).2, ← (hgs s b hb).2, hab]
    · exact absurd (hab ▸ (hgs s a ha).1 : g s b ∈ e.source) (by simp [g, hb])
    · exact absurd (hab.symm ▸ (hgs s b hb).1 : g s a ∈ e.source) (by simp [g, ha])
    · simpa [g, ha, hb] using hab
  · have hga : MDifferentiableAt I I (g s) x :=
      ((hsm.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff I I ∞ (g s)) x).mdifferentiableAt
        (by simp)
    by_cases hx : x ∈ e.source
    · have hef : MDifferentiableAt I 𝓘(ℝ, E) e x :=
        (contMDiffAt_extChartAt' (n := ∞) (by simpa [he, extChartAt_source] using hx)
          ).mdifferentiableAt (by simp)
      have heg : MDifferentiableAt I 𝓘(ℝ, E) e (g s x) :=
        (contMDiffAt_extChartAt' (n := ∞) (by simpa [he, extChartAt_source] using (hgs s x hx).1)
          ).mdifferentiableAt (by simp)
      have hfs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (f s) (e x) :=
        mdifferentiableAt_iff_differentiableAt.2
          ((differentiable_id.add ((hh.differentiable (by simp)).const_smul (δ s))) _)
      have heq : e ∘ g s =ᶠ[𝓝 x] f s ∘ e := by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with z hz using (hgs s z hz).2
      have hd := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, E))
      rw [mfderiv_comp x heg hga, mfderiv_comp x hfs hef, mfderiv_eq_fderiv] at hd
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h2 := congrArg (fun T => T v) hd
      simp only [ContinuousLinearMap.comp_apply] at h2
      refine Skein.injective_mfderiv_extChartAt hx ?_
      exact ((injective_iff_map_eq_zero _).1 (hf_imm s (e x)) _
        (h2.symm.trans ((congrArg _ hv).trans (map_zero _)))).trans (map_zero _).symm
    · have hx' : x ∉ e.symm '' S := fun ⟨y, hy, hyx⟩ => hx (hyx ▸ e.map_target (hS hy))
      rw [(show g s =ᶠ[𝓝 x] id by
        filter_upwards [hK.isOpen_compl.mem_nhds hx'] with z hz using hout z hz s).mfderiv_eq,
        mfderiv_id]
      exact injective_id
  · by_cases hx : x ∈ e.source
    · rcases (hkey s (e x) (e.map_source hx)).2.1 with h1 | h1
      · exact .inl (e.injOn (hgs s x hx).1 hx ((hgs s x hx).2.trans h1))
      · exact .inr ((Skein.isInteriorPoint_iff_extChartAt (hgs s x hx).1).2
          ((hgs s x hx).2 ▸ h1))
    · simp [g, hx]
  · by_cases hxs : x ∈ e.source
    swap
    · rcases hx with hx | ⟨b, hb, rfl⟩
      · exact absurd ⟨x, by simp [g, hxs]⟩ hx
      · have hbs : b ∉ e.source := fun h => hxs (hgs s b h).1
        refine ⟨{g s b}, isPreconnected_singleton, rfl, ⟨g s b, rfl, ?_⟩, inter_subset_left⟩
        rwa [show g s b = b by simp [g, hbs]]
    have hor : e x ∉ f s '' e.target ∨
        ∃ z ∈ e.target, z ∉ interior (range I) ∧ f s z = e x := by
      rcases hx with hx | ⟨b, hb, rfl⟩
      · refine .inl fun ⟨w, hw, hwe⟩ => hx ⟨e.symm w, ?_⟩
        have h' := hgs s (e.symm w) (e.map_target hw)
        rw [e.right_inv hw, hwe] at h'
        exact e.injOn h'.1 hxs h'.2
      · have hbs : b ∈ e.source := by
          by_contra h
          simp [g, h] at hxs
        refine .inr ⟨e b, e.map_source hbs, fun hi => ?_, (hgs s b hbs).2.symm⟩
        exact (I.isBoundaryPoint_iff_not_isInteriorPoint b).1 hb
          ((Skein.isInteriorPoint_iff_extChartAt hbs).2 hi)
    have hball' : ∀ y ∈ range I, δ s * ρ y ≠ 0 →
        y ∈ Metric.ball y₀ R ∧ f s y ∈ Metric.ball y₀ R := fun y hy hne => by
      have hy2 : dist y y₀ < 2 * r := not_le.1 fun hn =>
        hne (by rw [ρ.zero_of_le_dist hn, mul_zero])
      refine ⟨Metric.mem_ball.2 (hy2.trans_le (by simp only [r]; linarith)), ?_⟩
      have hcy : ‖c - y‖ ≤ C := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub c y₀ y
        rw [norm_sub_rev y₀ y, ← dist_eq_norm y y₀] at h1
        simp only [C]; linarith
      have h2 : ‖δ s • h y‖ ≤ ε * C := by
        simp only [h, smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (hδ01 s).1 ρ.nonneg)]
        exact mul_le_mul ((mul_le_of_le_one_right (hδ01 s).1 ρ.le_one).trans (hδ01 s).2) hcy
          (norm_nonneg _) hε.le
      rw [Metric.mem_ball, dist_eq_norm, show f s y - y₀ = (y - y₀) + δ s • h y by
        simp only [f]; module]
      have := norm_add_le (y - y₀) (δ s • h y)
      rw [← dist_eq_norm y y₀] at this
      simp only [r] at hy2
      linarith
    obtain ⟨P, hP, hxP, hPT, ⟨z, hzP, hzi⟩, hPim⟩ := exists_segment_of_push (f := f s)
      (φ := fun y => δ s * ρ y) I.isClosed_range I.convex_range hc
      (continuous_const.mul ρ.continuous)
      (fun y => ⟨mul_nonneg (hδ01 s).1 ρ.nonneg,
        (mul_le_of_le_one_right (hδ01 s).1 ρ.le_one).trans ((hδ01 s).2.trans hε2)⟩)
      (fun y => by simp only [f, h]; module) (hf_inj s) (extChartAt_target_subset_range x₀)
      (convex_ball y₀ R) hball hball' (e.map_source hxs) hor
    refine ⟨e.symm '' P, hP.image _ ((continuousOn_extChartAt_symm x₀).mono hPT),
      ⟨e x, hxP, e.left_inv hxs⟩, ⟨e.symm z, ⟨z, hzP, rfl⟩, ?_⟩, ?_⟩
    · refine (I.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => hzi ?_
      have := (Skein.isInteriorPoint_iff_extChartAt (e.map_target (hPT hzP))).1 hi
      rwa [e.right_inv (hPT hzP)] at this
    · rintro _ ⟨⟨p, hp, rfl⟩, w, hw⟩
      have hws : w ∈ e.source := by
        by_contra h
        simp only [g, if_neg h] at hw
        exact h (hw ▸ e.map_target (hPT hp))
      have he' : f s (e w) = p := by rw [← (hgs s w hws).2, hw, e.right_inv (hPT hp)]
      show e.symm p = x
      rw [← he', hPim (e w) (e.map_source hws) (he'.symm ▸ hp)]
      exact e.left_inv hxs
  · exact (Skein.isInteriorPoint_iff_extChartAt (hgs s x hx.1).1).2
      ((hgs s x hx.1).2 ▸ (hkey s (e x) (e.map_source hx.1)).2.2 hs hx.2)

/-- An inward family pushes a given compact set into the interior at all non-zero times. -/
theorem exists_inward_family {K : Set M} (hK : IsCompact K) :
    ∃ g : ℝ → M → M, IsInwardFamily I g ∧ ∀ s ≠ 0, ∀ x ∈ K, I.IsInteriorPoint (g s x) := by
  refine hK.induction_on ⟨_, .refl, fun _ _ _ h => absurd h (Set.notMem_empty _)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨g, hg, hgK⟩
    exact ⟨g, hg, fun u hu x hx => hgK u hu x (hst hx)⟩
  · rintro s t ⟨g, hg, hgs⟩ ⟨f, hf, hft⟩
    refine ⟨_, hf.comp hg, fun u hu x hx => ?_⟩
    rcases hx with hx | hx
    · exact hf.isInteriorPoint u (hgs u hu x hx)
    · rcases hg.eq_or_isInteriorPoint u x with h | h
      · simp only [h]; exact hft u hu x hx
      · exact hf.isInteriorPoint u h
  · intro x _
    obtain ⟨g, hg, -, U, hU, hxU, hgU⟩ :=
      exists_inward_family_nhds (I := I) x Filter.univ_mem
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), g, hg, hgU⟩

end Canon
