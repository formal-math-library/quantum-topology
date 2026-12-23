/-
The circles of one annulus squeezed above the suture.
-/
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.Sutured.Decomposition.FibreShift
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.CircleChain
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Reaching
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Squeeze
import Canon.Lemmas.Sutured.Decomposition.MoveDecomposition

/-!
# Squeezing circles above the suture

A preserving isotopy carries the bad curves of a surface to those of the moved surface, and the
reaching paths along with them.  In an annulus with a bad circle all of the trace consists of such
circles, so a change of height there moves all of it above the suture and is still allowed.

## Main results

* `Sutured.GoodSurface.badCurves_moved`: the bad curves of a moved surface.
* `Sutured.GoodSurface.hasReachingCurves_moved`: the reaching property is moved along.
* `Sutured.GoodSurface.exists_squeezed`: the surface with the circles above the suture.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ) {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}
  (hG : γ.IsPreservingIsotopy G) (hTube : IsDecomposingTube γ fun p => G 1 (S.tube p))

theorem carrier_pushed : (S.withTube _ hTube).carrier = G 1 '' S.carrier :=
  (image_image (G 1) S.tube _).symm

theorem curve_moved (x : (𝓡∂ 2).boundary S.Surface) :
    curve (S.withTube _ hTube) x = G 1 '' curve S x :=
  (image_image (G 1) (curvePoint S) _).symm

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
theorem image_inter_nonempty_iff {P : Set M} (hP : ∀ x, G 1 x ∈ P ↔ x ∈ P) (C : Set M) :
    (G 1 '' C ∩ P).Nonempty ↔ (C ∩ P).Nonempty :=
  ⟨fun ⟨_, ⟨q, hq, e⟩, hp⟩ => ⟨q, hq, (hP q).1 (e ▸ hp)⟩,
    fun ⟨q, hq, hp⟩ => ⟨G 1 q, mem_image_of_mem _ hq, (hP q).2 hp⟩⟩

include hG in
/-- A preserving isotopy carries bad curves to bad curves. -/
theorem badCurves_moved :
    badCurves (S.withTube _ hTube) = (G 1 '' ·) '' badCurves S := by
  ext C
  constructor
  · rintro ⟨x, rfl, hb⟩
    erw [curve_moved S hTube x, image_inter_nonempty_iff (hG.mem_rPlus_iff 1),
      image_inter_nonempty_iff (hG.mem_rMinus_iff 1)] at hb
    exact ⟨_, ⟨x, rfl, hb⟩, (curve_moved S hTube x).symm⟩
  · rintro ⟨_, ⟨x, rfl, hb⟩, rfl⟩
    refine ⟨x, curve_moved S hTube x, ?_⟩
    rwa [image_inter_nonempty_iff (hG.mem_rPlus_iff 1),
      image_inter_nonempty_iff (hG.mem_rMinus_iff 1)]

include hG in
/-- The reaching property is carried along. -/
theorem hasReachingCurves_moved (hR : HasReachingCurves S) :
    HasReachingCurves (S.withTube _ hTube) := by
  have hpart : ∀ σ x, (G 1 x ∈ signedPart γ σ ↔ x ∈ signedPart γ σ) := fun σ x => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp [hG.mem_rPlus_iff 1, hG.mem_rMinus_iff 1]
  intro σ F hF hne
  set F₀ : Set (Set M) := {C ∈ badCurves S | G 1 '' C ∈ F}
  have hsub : ∀ C ∈ F, ∃ C₀ ∈ F₀, G 1 '' C₀ = C := fun C hC => by
    obtain ⟨C₀, hC₀, rfl⟩ := (badCurves_moved S hG hTube).subset (hF hC).1
    exact ⟨C₀, ⟨hC₀, hC⟩, rfl⟩
  have hF₀ : F₀ ⊆ {C ∈ badCurves S | C ⊆ signedPart γ σ \ γ.annuli} := fun C hC =>
    ⟨hC.1, fun q hq => by
      have h := (hF hC.2).2 (mem_image_of_mem (G 1) hq)
      exact ⟨(hpart σ q).1 h.1, fun ha => h.2 ((hG.mem_annuli_iff 1 q).2 ha)⟩⟩
  obtain ⟨C₁, hC₁⟩ := hne
  obtain ⟨C₀, hC₀, -⟩ := hsub C₁ hC₁
  obtain ⟨C, hC, x, hx, hev⟩ := hR σ F₀ hF₀ ⟨C₀, hC₀⟩
  refine ⟨_, hC.2, x, mem_image_of_mem (G 1) hx, hev.mono fun t ⟨e, he, hj⟩ => ?_⟩
  refine ⟨G 1 e, ⟨(hpart σ e).2 he.1, (hG.mem_annuli_iff 1 e).2 he.2⟩,
    (hj.map (G 1).continuous).mono ?_⟩
  rintro _ ⟨q, ⟨hq, hqF⟩, rfl⟩
  refine ⟨(hpart σ q).2 hq, fun ⟨D, hD, hqD⟩ => hqF ?_⟩
  obtain ⟨D₀, hD₀, rfl⟩ := hsub D hD
  exact ⟨D₀, hD₀, (G 1).injective.mem_set_image.1 hqD⟩

omit hTube in
/-- **The squeeze.**  With a bad curve in the open annulus `i`, a preserving isotopy gives a surface
with as many bad curves, the same decompositions and outer structures, a bad curve in that annulus
and all of its trace there strictly between the suture and the upper edge. -/
theorem exists_squeezed (hT : γ.tori = ∅) (i : Fin γ.numAnnuli)
    (hne : ∃ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})
    (hR : HasReachingCurves S) :
    ∃ (T : S.Surface × ℝ → M) (hTube : IsDecomposingTube γ T),
      (badCurves (S.withTube T hTube)).ncard = (badCurves S).ncard ∧
      HasReachingCurves (S.withTube T hTube) ∧
      (∀ {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
        {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'},
        (S.withTube T hTube).IsDecomposition γ' ↔ S.IsDecomposition γ') ∧
      (∀ s, (S.withTube T hTube).IsOuter s ↔ S.IsOuter s) ∧
      (∃ C ∈ badCurves (S.withTube T hTube), C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) ∧
      ∀ p : Circle × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → γ.collar i p ∈ (S.withTube T hTube).carrier →
        p.2 ∈ Ioo (0 : ℝ) 1 := by
  have hinj := (γ.collar_isEmbedding i).injective
  have htrace : ∀ p : Circle × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → γ.collar i p ∈ S.carrier →
      p.2 ∈ Ioo (-1 : ℝ) 1 := fun p hp hpS => by
    obtain ⟨C, -, hC, hqC⟩ := exists_badCurve_of_mem_carrier S i hne ⟨hpS, p, hp, rfl⟩
    exact hinj.mem_set_image.1 (hC hqC)
  -- a bound on the heights
  obtain ⟨b, hb0, hb1, hb⟩ : ∃ b, 0 < b ∧ b < 1 ∧ ∀ p : Circle × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 →
      γ.collar i p ∈ S.carrier → |p.2| < b := by
    set P : Set (Circle × ℝ) := (univ ×ˢ Icc (-1 : ℝ) 1) ∩ γ.collar i ⁻¹' S.carrier
    have hcl : IsClosed S.carrier := by
      have : ({p | p.2 = 0} : Set (S.Surface × ℝ)) = univ ×ˢ {0} := by ext p; simp
      exact ((this ▸ isCompact_univ.prod isCompact_singleton).image
        S.isDecomposingTube.1.continuous).isClosed
    have hP : IsCompact P := (isCompact_univ.prod isCompact_Icc).inter_right
      (hcl.preimage (γ.collar i).contMDiff.continuous)
    rcases P.eq_empty_or_nonempty with he | hn
    · exact ⟨1 / 2, by norm_num, by norm_num, fun p hp hpS =>
        absurd (show p ∈ P from ⟨⟨mem_univ _, hp⟩, hpS⟩) (he ▸ notMem_empty p)⟩
    · obtain ⟨p₀, hp₀, hmax⟩ := hP.exists_isMaxOn hn continuous_snd.abs.continuousOn
      have h1 : |p₀.2| < 1 := abs_lt.2 (htrace p₀ hp₀.1.2 hp₀.2)
      refine ⟨(|p₀.2| + 1) / 2, by positivity, by linarith, fun p hp hpS => ?_⟩
      have h2 : |p.2| ≤ |p₀.2| := hmax (a := p) ⟨⟨mem_univ _, hp⟩, hpS⟩
      linarith
  have hm : StrictMono ![-1, -b, b, 1] := Fin.strictMono_iff_lt_succ.2 fun k => by
    fin_cases k <;> simp <;> linarith
  obtain ⟨φ, hφ, hφd, hφl, hφr, hφp⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq hm
    (q := ![-1, 1 / 3, 2 / 3, 1])
    (Fin.strictMono_iff_lt_succ.2 fun k => by fin_cases k <;> simp <;> norm_num)
    (a := -2) (b := 2)
    (fun k => by fin_cases k <;> simp <;> linarith) (fun k => by fin_cases k <;> simp <;> linarith)
    (fun k => by fin_cases k <;> norm_num) (fun k => by fin_cases k <;> norm_num)
  have hm1 : φ (-1) = -1 := hφp 0
  have hlo : φ (-b) = 1 / 3 := hφp 1
  have hhi : φ b = 2 / 3 := hφp 2
  have h1 : φ 1 = 1 := hφp 3
  have hmono := strictMono_of_deriv_pos hφd
  obtain ⟨G, hG, -, hcol, hoff⟩ := exists_squeeze γ i hφ hφd h1 hm1 (R := 2) fun t ht => by
    rcases le_abs.1 ht with h | h
    · exact hφr t h
    · exact hφl t (by linarith)
  -- points of the annulus come from the annulus
  have hback : ∀ q, ∀ p : Circle × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → G 1 q = γ.collar i p →
      ∃ t ∈ Icc (-1 : ℝ) 1, q = γ.collar i (p.1, t) ∧ φ t = p.2 := fun q p hp he => by
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      hφ.continuous.continuousOn (show p.2 ∈ Icc (φ (-1)) (φ 1) by rwa [hm1, h1])
    exact ⟨t, ht, (G 1).injective (he.trans ((hcol p.1 t).trans (by rw [hte])).symm), hte⟩
  have hTube : IsDecomposingTube γ fun p => G 1 (S.tube p) := by
    refine S.isDecomposingTube_comp_of_crossing hG hT fun j p hp z hcross hz => ?_
    by_cases hji : j = i
    · subst hji
      obtain ⟨⟨h, w, -, h0, -⟩, -⟩ := hcross
      obtain ⟨hc, hA⟩ := connectedComponentIn_subset _ _ (h 0).2
      rw [h0] at hc
      exact absurd (htrace (w, -1) (by simp) hc).1 (lt_irrefl _)
    · have hfix : G 1 (γ.suture j z) = γ.suture j z :=
        hoff 1 _ (γ.collar_subset j (mem_range_self _)) fun ⟨a, ha⟩ =>
          disjoint_left.1 (γ.collar_disjoint hji) (mem_range_self _) ⟨a, ha⟩
      rcases hz with rfl | hz
      · exact hfix
      · rw [(G 1).injective (hz.trans hfix.symm)]
        exact hfix
  refine ⟨_, hTube, ?_, hasReachingCurves_moved S hG hTube hR,
    S.isDecomposition_withTube_iff hG hT hTube fun _ => rfl,
    fun s => S.isOuter_withTube_iff hG hT hTube fun _ => rfl, ?_, fun p hp hpS => ?_⟩
  · rw [badCurves_moved S hG hTube]
    exact ncard_image_of_injective _ (image_injective.2 (G 1).injective)
  · obtain ⟨C, hC, hCi⟩ := hne
    refine ⟨_, (badCurves_moved S hG hTube).superset (mem_image_of_mem _ hC), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨w, t⟩, ht, rfl⟩ := hCi hq
    refine ⟨(w, φ t), ⟨?_, ?_⟩, (hcol w t).symm⟩
    · rw [← hm1]; exact hmono ht.1
    · rw [← h1]; exact hmono ht.2
  · obtain ⟨q, hq, he⟩ := (carrier_pushed S hTube).subset hpS
    obtain ⟨t, ht, rfl, hte⟩ := hback q p hp he
    obtain ⟨hl, hr⟩ := abs_lt.1 (hb (p.1, t) ht hq)
    rw [← hte]
    constructor
    · linarith [hmono hl]
    · linarith [hmono hr]

end Sutured.GoodSurface
