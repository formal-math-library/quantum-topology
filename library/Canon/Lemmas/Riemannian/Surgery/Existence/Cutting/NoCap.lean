/-
No caps in horns.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.TwoCaps
import Canon.Lemmas.Riemannian.Surgery.Necks.Enclosure

/-!
# No caps in horns

Let `x` be a point with `R ≤ c` between a connected set that contains every connected subset of
`{R < c}` it meets and reaches small curvature, and a disjoint one that reaches large curvature.
With canonical neighbourhoods where `R` is large, no cap point is joined to `x` by a connected set
on which `R` stays well inside the bounds.  So every point near `x` in that sense is the centre of
a neck, which is where the necks of surgery come from.

* `Riemannian.Surgery.exists_false_of_region_between`: no bounded region.
* `Riemannian.Surgery.exists_not_isCapPoint_of_between`: no cap.
* `Riemannian.Surgery.exists_isNeckCentre_of_between`: only necks.

Route: necks at all heights up to `4` form a system of necks (`exists_neckChart_graphs`,
`exists_scal_near_neck`), so `NecksCaps.false_of_enclosure_between` applies.
-/

open Set Metric Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 4

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)

universe u

/-- The slice at height `s` of a neck is the middle slice of the neck shifted by `-s`. -/
theorem neckChart_height {M : Type*} (ε : ℝ) (φ : Space 3 → M)
    (v : sphere (0 : Space 3) 1) (s : ℝ) :
    neckChart ε 0 φ (v, s) = neckChart ε (-s) φ (v, 0) := by
  simp [neckChart, neckHeight]

/-- **No bounded region in a horn.** For small `ε`: if every point with `R > a` is the centre of an
`ε`-neck, in a cap or in a positive component, and `x` is in the closures of two disjoint connected
sets, `A` in `{R < c}`, containing each connected subset of `{R < c}` that it meets and reaching
`R ≤ a`, and `B` reaching `b ≤ R`, then no compact connected region with `a < R < b`, bounded by
the middle sphere of an `ε`-neck, is joined to `x` by a connected set on which `R` stays between
`l` and `m`, with `a ≪ l` and `m ≪ b`. -/
theorem exists_false_of_region_between :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)} {ε C a b c l m : ℝ},
      ε ≤ ε₀ → 1 ≤ C → 0 < a → 16 * C ^ 2 * a < c → 4 * C ^ 2 * c < b → 4 * C ^ 2 * a < l →
      4 * C ^ 2 * m < b →
      (∀ y, a < scal g y →
        IsNeckCentre g ε y ∨ IsCapPoint g ε C y ∨ IsPositiveComponentPoint g C y) →
      ∀ {x z : M} {A B : Set M}, IsPreconnected A → A ⊆ {y | scal g y < c} →
      (∀ T : Set M, IsPreconnected T → T ⊆ {y | scal g y < c} → (T ∩ A).Nonempty → T ⊆ A) →
      x ∈ closure A → z ∈ A → scal g z ≤ a → IsPreconnected B → Disjoint A B → x ∈ closure B →
      (∃ w ∈ B, b ≤ scal g w) →
      ∀ {U : Set M}, IsPreconnected U → x ∈ U → (∀ y ∈ U, l ≤ scal g y ∧ scal g y ≤ m) →
      ∀ {Q : ℝ} {φ : Space 3 → M} {D : Set M}, IsNeck g ε Q φ → IsCompact D → IsPreconnected D →
      (U ∩ interior D).Nonempty → (∀ y ∈ D, a < scal g y ∧ scal g y < b) →
      frontier D ⊆ φ '' sphere 0 1 → False := by
  obtain ⟨ε₁, hε₁, hov⟩ := exists_neckChart_graphs.{u} (show (0 : ℝ) ≤ 8 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ε₂, hε₂, hsc⟩ := exists_scal_near_neck.{u} (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min 1 (min ε₁ ε₂), by positivity, ?_⟩
  intro M _ _ _ _ g ε C a b c l m hε hC ha hac hcb hl hm hcover x z A B hA hAc hmax hxA hzA hza hB
    hAB hxB hBb U hU hxU hUb Q φ D hφ hDk hDc ⟨y, hyU, hyD⟩ hDb hDfr
  have hε2 : ε < 2 := by linarith [hε.trans (min_le_left _ _)]
  have hεε₁ : ε ≤ ε₁ := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεε₂ : ε ≤ ε₂ := (hε.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Space 3) M
  let J := {p : (ℝ × (Space 3 → M)) × ℝ // IsNeck g ε p.1.1 p.1.2 ∧ |p.2| ≤ 4}
  let ch : J → sphere (0 : Space 3) 1 × ℝ → M := fun j => neckChart ε j.1.2 j.1.1.2
  have hsys : NecksCaps.IsNeckSystem ch (scal g) fun j => j.1.1.1 := by
    refine ⟨fun j => j.2.1.isOpenEmbedding_neckChart hε2 _, fun j p => ?_, fun j k p hp hpk => ?_⟩
    · have h := abs_le.1 (hsc g j.2.1 hεε₂ _
        (exp_neckHeight_smul_mem_shell j.2.1.quality_pos j.1.2 p.2 p.1))
      show j.1.1.1 / 2 ≤ scal g (j.1.1.2 _) ∧ scal g (j.1.1.2 _) ≤ 2 * j.1.1.1
      have hQ : (0 : ℝ) < j.1.1.1 := j.2.1.scale_pos
      constructor <;> linarith [h.1, h.2]
    obtain ⟨v, hv⟩ := hpk
    obtain ⟨-, hgr⟩ := hov g ε j.1.1.1 k.1.1.1 j.1.1.2 k.1.1.2 j.1.2 k.1.2 hεε₁ j.2.1 k.2.1
      (by linarith [j.2.2]) (by linarith [k.2.2]) p (v, 0) (by linarith) (by norm_num) hv.symm
    obtain ⟨u, hu, hosc, hS⟩ := hgr 0 (by norm_num)
    refine ⟨u, hu, fun w => ?_, hS⟩
    obtain ⟨d, hd⟩ := hS.subset (mem_range_self v)
    obtain ⟨rfl, hd'⟩ := Prod.mk.inj
      ((j.2.1.isOpenEmbedding_neckChart hε2 j.1.2).injective (hd.trans hv))
    rw [← hd']
    linarith [hosc w p.1]
  have hcentre : ∀ {Q : ℝ} {φ : Space 3 → M} (h : IsNeck g ε Q φ),
      NecksCaps.IsCentral ch ⟨((Q, φ), 0), h, by norm_num⟩ := fun {Q φ} h s hs =>
    ⟨⟨((Q, φ), -s), h, by rw [abs_neg, hs]⟩, congrArg range
      (funext fun v => neckChart_height ε φ v s)⟩
  have hslice : ∀ {Q : ℝ} {φ : Space 3 → M} (h : IsNeck g ε Q φ),
      (range fun v => ch ⟨((Q, φ), 0), h, by norm_num⟩ (v, 0)) = φ '' sphere 0 1 := fun h => by
    ext w
    simp [ch, neckChart, neckHeight]
  let I := {p : Set M × {q : ℝ × (Space 3 → M) // IsNeck g ε q.1 q.2} //
    (NecksCaps.IsBallWith (Space 3) p.1 (p.2.1.2 '' sphere 0 1) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) p.1 (p.2.1.2 '' sphere 0 1)) ∧
    p.2.1.2 '' {v ∈ shell 3 ε⁻¹ | ‖v‖ ≤ 1} ⊆ p.1 ∧
    ∀ w ∈ p.1, p.2.1.1 ≤ C * scal g w ∧ scal g w ≤ C * p.2.1.1}
  refine NecksCaps.false_of_enclosure_between (Global.contMDiff_scal g).continuous hsys hC
    (body := fun i : I => i.1.1) (rim := fun i : I => ⟨(i.1.2.1, 0), i.1.2.2, by norm_num⟩)
    (fun i => ?_) (fun w hw => ?_) ha hac hcb hA hAc hmax hxA hzA hza hB hAB hxB hBb hU hxU
    hyU (D₀ := D) ⟨hDk, hDc, hyD, hDb, ⟨((Q, φ), 0), hφ, by norm_num⟩, (hslice hφ).symm ▸ hDfr⟩
    hl hm hUb
  · obtain ⟨h1, h2, h3⟩ := isCap_topology i.1.2.2 i.2.1 i.2.2.1
    refine ⟨h1, h2, hcentre i.1.2.2, (hslice i.1.2.2).symm ▸ h3, fun w hw => ⟨?_, (i.2.2.2 w hw).2⟩⟩
    rw [div_le_iff₀ (by linarith)]
    linarith [(i.2.2.2 w hw).1]
  · rcases hcover w hw with ⟨Q', φ', hφ', v, hv, hvw⟩ |
      ⟨K', Q', φ', hφ', hwK, htop', hin', -, hK'⟩ | h
    · exact Or.inl ⟨_, hcentre hφ', (hslice hφ').symm.subset
        ⟨v, mem_sphere_zero_iff_norm.2 hv, hvw⟩⟩
    · exact Or.inr (Or.inl ⟨⟨(K', ⟨(Q', φ'), hφ'⟩), htop', hin',
        fun v hv => ⟨(hK' v hv).1, (hK' v hv).2.1⟩⟩, hwK⟩)
    · exact Or.inr (Or.inr fun v hv => ⟨(h v hv).2.1, (h v hv).2.2.1⟩)


/-- **No cap in a horn.** In the situation of `exists_false_of_region_between` no cap point is
joined to `x` by such a set. -/
theorem exists_not_isCapPoint_of_between :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)} {ε C a b c l m : ℝ},
      ε ≤ ε₀ → 1 ≤ C → 0 < a → 16 * C ^ 2 * a < c → 4 * C ^ 2 * c < b → 4 * C ^ 2 * a < l →
      4 * C ^ 2 * m < b →
      (∀ y, a < scal g y →
        IsNeckCentre g ε y ∨ IsCapPoint g ε C y ∨ IsPositiveComponentPoint g C y) →
      ∀ {x z : M} {A B : Set M}, IsPreconnected A → A ⊆ {y | scal g y < c} →
      (∀ T : Set M, IsPreconnected T → T ⊆ {y | scal g y < c} → (T ∩ A).Nonempty → T ⊆ A) →
      x ∈ closure A → z ∈ A → scal g z ≤ a → IsPreconnected B → Disjoint A B → x ∈ closure B →
      (∃ w ∈ B, b ≤ scal g w) →
      ∀ {U : Set M}, IsPreconnected U → x ∈ U → (∀ y ∈ U, l ≤ scal g y ∧ scal g y ≤ m) →
      ∀ y ∈ U, ¬IsCapPoint g ε C y := by
  obtain ⟨ε₀, hε₀, hno⟩ := exists_false_of_region_between.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro M _ _ _ _ g ε C a b c l m hε hC ha hac hcb hl hm hcover x z A B hA hAc hmax hxA hzA hza hB
    hAB hxB hBb U hU hxU hUb y hyU ⟨K, Q, φ, hφ, hyK, htop, hin, _, hK⟩
  obtain ⟨hKk, hKc, hKfr⟩ := isCap_topology hφ htop hin
  obtain ⟨hy1, hy2, -⟩ := hK y (interior_subset hyK)
  obtain ⟨hyl, hym⟩ := hUb y hyU
  refine hno hε hC ha hac hcb hl hm hcover hA hAc hmax hxA hzA hza hB hAB hxB hBb hU hxU hUb hφ
    hKk hKc ⟨y, hyU, hyK⟩ (fun w hw => ?_) hKfr
  obtain ⟨hw1, hw2, -⟩ := hK w hw
  have hC2 : 0 < C ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle hC2.le,
      mul_le_mul_of_nonneg_left hw1 (zero_le_one.trans hC)]
  · nlinarith [mul_le_mul_of_nonneg_left hym hC2.le,
      mul_le_mul_of_nonneg_left hy1 (zero_le_one.trans hC)]

/-- **Only necks in a horn.** In the situation of `exists_not_isCapPoint_of_between` every point
joined to `x` by such a set is the centre of an `ε`-neck. -/
theorem exists_isNeckCentre_of_between :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)} {ε C a b c l m : ℝ},
      ε ≤ ε₀ → 1 ≤ C → 0 < a → 16 * C ^ 2 * a < c → 4 * C ^ 2 * c < b → 4 * C ^ 2 * a < l →
      4 * C ^ 2 * m < b →
      (∀ y, a < scal g y →
        IsNeckCentre g ε y ∨ IsCapPoint g ε C y ∨ IsPositiveComponentPoint g C y) →
      ∀ {x z : M} {A B : Set M}, IsPreconnected A → A ⊆ {y | scal g y < c} →
      (∀ T : Set M, IsPreconnected T → T ⊆ {y | scal g y < c} → (T ∩ A).Nonempty → T ⊆ A) →
      x ∈ closure A → z ∈ A → scal g z ≤ a → IsPreconnected B → Disjoint A B → x ∈ closure B →
      (∃ w ∈ B, b ≤ scal g w) →
      ∀ {U : Set M}, IsPreconnected U → x ∈ U → (∀ y ∈ U, l ≤ scal g y ∧ scal g y ≤ m) →
      ∀ y ∈ U, IsNeckCentre g ε y := by
  obtain ⟨ε₀, hε₀, hno⟩ := exists_not_isCapPoint_of_between.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro M _ _ _ _ g ε C a b c l m hε hC ha hac hcb hl hm hcover x z A B hA hAc hmax hxA hzA hza hB
    hAB hxB hBb U hU hxU hUb y hyU
  obtain ⟨hyl, -⟩ := hUb y hyU
  have hC2 : C ≤ 4 * C ^ 2 := by nlinarith
  have hCa : C * a < scal g y := (mul_le_mul_of_nonneg_right hC2 ha.le).trans_lt (hl.trans_le hyl)
  rcases hcover y (by nlinarith) with h | h | h
  · exact h
  · exact absurd h (hno hε hC ha hac hcb hl hm hcover hA hAc hmax hxA hzA hza hB hAB hxB hBb hU
      hxU hUb y hyU)
  · -- a positive component has no small curvature
    have hzx : z ∈ connectedComponent x :=
      (hA.subset_closure (subset_insert x A) (insert_subset_iff.2 ⟨hxA, subset_closure⟩))
        |>.subset_connectedComponent (mem_insert x A) (mem_insert_of_mem x hzA)
    have hyx : x ∈ connectedComponent y := hU.subset_connectedComponent hyU hxU
    obtain ⟨-, h1, -, -⟩ := h z (connectedComponent_eq hyx ▸ hzx)
    nlinarith

end Riemannian.Surgery

end
