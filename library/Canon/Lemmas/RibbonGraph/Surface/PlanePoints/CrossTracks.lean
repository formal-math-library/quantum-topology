/-
Two points of the plane exchange their places, one passing in front of the other.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.RowTracks

/-!
# Cross tracks

Two points framed to the right, the first never behind the second in the first coordinate, trace
the same track as soon as they have the same ends: the positions of the second relative to the
first lie in a half plane without its origin.

## Main definitions

* `RibbonGraphB.IsCrossPath`: the property of a motion of two points.

## Main statements

* `RibbonGraphB.SkeinCat.frameTrack_eq_of_isCrossPath`: uniqueness.
* `RibbonGraphB.SkeinCat.frameTrack_reindex`: points numbered differently.
-/

open CategoryTheory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {n : ℕ}

/-- Two points framed to the right, the first never behind the second. -/
structure IsCrossPath (x : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  isFramePath : IsFramePath x
  right : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (x i t).2.1
  le : ∀ t ∈ Icc (0 : ℝ) 1, (x 1 t).1.1 ≤ (x 0 t).1.1

theorem IsCrossPath.trans {x y : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsCrossPath x)
    (hy : IsCrossPath y) (h : ∀ i, x i 1 = y i 0) : IsCrossPath (framePathTrans x y) where
  isFramePath := hx.isFramePath.trans hy.isFramePath h
  right := framePathTrans_forall (p := fun u => ∀ i, 0 < (u i).2.1) hx.right hy.right
  le := framePathTrans_forall (p := fun u => (u 1).1.1 ≤ (u 0).1.1) hx.le hy.le

/-- Points in a row, in either order, are two such points. -/
theorem IsRowPath.isCrossPath {x : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsRowPath x)
    (e : Equiv.Perm (Fin 2)) : IsCrossPath fun i => x (e i) where
  isFramePath :=
    { contDiff := fun i => hx.isFramePath.contDiff _
      snd_ne_zero := fun t ht i => hx.isFramePath.snd_ne_zero t ht _
      injective := fun t ht => (hx.isFramePath.injective t ht).comp e.injective
      bottom := fun i => hx.isFramePath.bottom _
      top := fun i => hx.isFramePath.top _ }
  right t ht i := (hx.right t ht _).2
  le t ht := by rw [hx.fst_eq t ht, hx.fst_eq t ht]

/-- Points numbered differently. -/
theorem framedPoints_comp_equiv {C : Type u} (e : Equiv.Perm (Fin n))
    (x : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (a : Fin n → C) :
    framedPoints (x ∘ e) (a ∘ e) = framedPoints x a :=
  e.surjective.range_comp fun i =>
    ((⟨(x i).1, (x i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a i, true)

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C} {a b : Fin n → C}
  {x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}

/-- Points numbered differently trace the same track. -/
theorem frameTrack_reindex (e : Equiv.Perm (Fin n)) (hx : IsFramePath x)
    (hA : A.pts = framedPoints (x · 0) a) (hB : B.pts = framedPoints (x · 1) a)
    (hy : IsFramePath y) (hA' : A.pts = framedPoints (y · 0) b)
    (hB' : B.pts = framedPoints (y · 1) b) (h : ∀ i, y i = x (e i) ∧ b i = a (e i)) :
    frameTrack k θ hx hA hB = frameTrack k θ hy hA' hB' :=
  homMk_eq_frameTrack k θ hy hA' hB' ((hx.exists_diagram hA hB).choose_spec.trans
    ((e.iSup_comp (g := fun i => frameStrand (x i) (a i))).symm.trans
      (iSup_congr fun i => by rw [(h i).1, (h i).2])))

variable {u : Fin 2 → C}

/-- A motion has the track of the motion delayed to the times between `4 / 9` and `5 / 9`. -/
theorem frameTrack_delay {x : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFramePath x)
    (hA : A.pts = framedPoints (x · 0) u) (hB : B.pts = framedPoints (x · 1) u) :
    ∃ (hy : IsFramePath fun i t => x i (smoothStep (4 / 9) (5 / 9) t))
      (hA' : A.pts = framedPoints (fun i => x i (smoothStep (4 / 9) (5 / 9) 0)) u)
      (hB' : B.pts = framedPoints (fun i => x i (smoothStep (4 / 9) (5 / 9) 1)) u),
      frameTrack k θ hx hA hB = frameTrack k θ hy hA' hB' := by
  let e : ℝ → ℝ := smoothStep (4 / 9) (5 / 9)
  let W : ℝ → Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun σ i t => x i ((1 - σ) * t + σ * e t)
  have he0 : ∀ t ≤ 4 / 9, e t = 0 := fun t ht => smoothStep_of_le (by norm_num) ht
  have he1 : ∀ t, 5 / 9 ≤ t → e t = 1 := fun t ht => smoothStep_of_ge (by norm_num) ht
  have hI : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - σ) * t + σ * e t ∈ Icc (0 : ℝ) 1 := fun σ hσ t ht =>
    convex_Icc (0 : ℝ) 1 ht ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
      (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel _ _)
  have hlow : ∀ i, ∀ᶠ t in 𝓝 0, ∀ σ ∈ Icc (0 : ℝ) 1, W σ i t = x i 0 := fun i => by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hx.bottom i)
    refine Metric.eventually_nhds_iff.2 ⟨min ε (4 / 9), lt_min hε (by norm_num), fun {t} ht σ hσ
        => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    refine h ?_
    rw [he0 t ((le_abs_self t).trans (ht.le.trans (min_le_right _ _))), mul_zero, add_zero,
      Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sub_nonneg.2 hσ.2)]
    exact (mul_le_of_le_one_left (abs_nonneg t) (by linarith [hσ.1])).trans_lt
      (ht.trans_le (min_le_left _ _))
  have hhigh : ∀ i, ∀ᶠ t in 𝓝 1, ∀ σ ∈ Icc (0 : ℝ) 1, W σ i t = x i 1 := fun i => by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hx.top i)
    refine Metric.eventually_nhds_iff.2 ⟨min ε (4 / 9), lt_min hε (by norm_num), fun {t} ht σ hσ
        => ?_⟩
    rw [Real.dist_eq] at ht
    refine h ?_
    rw [he1 t (by linarith [(abs_lt.1 (ht.trans_le (min_le_right _ _))).1]), Real.dist_eq,
      show (1 - σ) * t + σ * 1 - 1 = (1 - σ) * (t - 1) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hσ.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hσ.1])).trans_lt
      (ht.trans_le (min_le_left _ _))
  have hW0 : W 0 = x := by funext i t; simp [W]
  have hW1 : W 1 = fun i t => x i (e t) := by funext i t; simp [W]
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => W q.1 i q.2 := fun i =>
    (hx.contDiff i).comp (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((contDiff_smoothStep _ _).comp contDiff_snd)))
  have hWp : ∀ σ ∈ Icc (0 : ℝ) 1, IsFramePath (W σ) := fun σ hσ =>
    { contDiff := fun i => (hc i).comp ((contDiff_const (c := σ)).prodMk contDiff_id)
      snd_ne_zero := fun t ht i => hx.snd_ne_zero _ (hI σ hσ t ht) i
      injective := fun t ht => hx.injective _ (hI σ hσ t ht)
      bottom := fun i => (hlow i).mono fun t h => (h σ hσ).trans ((hlow i).self_of_nhds σ hσ).symm
      top := fun i => (hhigh i).mono fun t h => (h σ hσ).trans ((hhigh i).self_of_nhds σ hσ).symm }
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hA' : A.pts = framedPoints (fun i => x i (e 0)) u := by rwa [he0 0 (by norm_num)]
  have hB' : B.pts = framedPoints (fun i => x i (e 1)) u := by rwa [he1 1 (by norm_num)]
  refine ⟨hW1 ▸ hWp 1 h1, hA', hB', ?_⟩
  refine ((frameTrack_congr k θ hx hA hB (hWp 0 h0) (by rwa [hW0]) (by rwa [hW0])
    fun i t _ => by rw [hW0]).trans (frameTrack_eq_of_homotopy k θ W hc hWp
      (fun i => (hlow i).mono fun t h σ hσ => (h σ hσ).trans (h 0 h0).symm)
      (fun i => (hhigh i).mono fun t h σ hσ => (h σ hσ).trans (h 0 h0).symm)
      (by rwa [hW0]) (by rwa [hW0]) (by rwa [hW1]) (by rwa [hW1]))).trans
    (frameTrack_congr k θ _ _ _ _ _ _ fun i t _ => by rw [hW1])

/-- **Cross tracks with the same ends are equal.** -/
theorem frameTrack_eq_of_isCrossPath {x y : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsCrossPath x)
    (hy : IsCrossPath y) (hA : A.pts = framedPoints (x · 0) u)
    (hB : B.pts = framedPoints (x · 1) u) (hA' : A.pts = framedPoints (y · 0) u)
    (hB' : B.pts = framedPoints (y · 1) u) (h0 : ∀ i, x i 0 = y i 0) (h1 : ∀ i, x i 1 = y i 1) :
    frameTrack k θ hx.isFramePath hA hB = frameTrack k θ hy.isFramePath hA' hB' := by
  let e : ℝ → ℝ := smoothStep (4 / 9) (5 / 9)
  let β : ℝ → ℝ := fun t => smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t
  let δ : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) := ![((1, 0), (0, 0)), 0]
  let K : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun i t =>
    (1 - e t) • x i 0 + e t • x i 1 + β t • δ i
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hβ : ∀ t, 0 ≤ β t ∧ (t ∈ Icc (4 / 9 : ℝ) (5 / 9) → β t = 1) := fun t => by
    simp only [β]
    refine ⟨?_, fun ht => ?_⟩
    · rcases le_or_gt t (7 / 9) with h | h
      · rw [smoothStep_of_le (by norm_num) h, sub_zero]
        exact smoothStep_nonneg _ _ _
      · rw [smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith)]
        exact sub_nonneg.2 (smoothStep_le_one _ _ _)
    · rw [smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith [ht.1]),
        smoothStep_of_le (a := 7 / 9) (by norm_num) (by linarith [ht.2]), sub_zero]
  have hK0 : ∀ i, ∀ t ≤ 1 / 9, K i t = x i 0 := fun i t ht => by
    simp only [K, β, e]
    rw [smoothStep_of_le (a := 4 / 9) (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) ht,
      smoothStep_of_le (a := 7 / 9) (by norm_num) (by linarith)]
    simp
  have hK1 : ∀ i, ∀ t, 8 / 9 ≤ t → K i t = x i 1 := fun i t ht => by
    simp only [K, β, e]
    rw [smoothStep_of_ge (b := 5 / 9) (by norm_num) (by linarith),
      smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) ht]
    simp
  -- a straight segment from a delayed motion to `K` is a motion
  have hdel : ∀ (z : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)), IsCrossPath z → (∀ i, z i 0 = x i 0) →
      (∀ i, z i 1 = x i 1) → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i, ((1 - σ) • z i (e t) + σ • K i t).2 ≠ 0) ∧
          Injective fun i => ((1 - σ) • z i (e t) + σ • K i t).1 := by
    intro z hz' z0 z1 σ hσ t ht
    have het : e t ∈ Icc (0 : ℝ) 1 := ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    refine ⟨fun i h => ?_, ?_⟩
    · have h' : (1 - σ) * (z i (e t)).2.1 +
          σ * ((1 - e t) * (x i 0).2.1 + e t * (x i 1).2.1 + β t * (δ i).2.1) = 0 :=
        congrArg Prod.fst h
      have hd : (δ i).2.1 = 0 := by fin_cases i <;> simp [δ]
      rw [hd, mul_zero, add_zero] at h'
      exact (convex_Ioi (0 : ℝ) (hz'.right _ het i) (convex_Ioi (0 : ℝ) (hx.right 0 hz i)
        (hx.right 1 ho i) (sub_nonneg.2 het.2) het.1 (sub_add_cancel _ _))
          (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel _ _)).ne' h'
    · have key : ((1 - σ) • z 0 (e t) + σ • K 0 t).1 ≠ ((1 - σ) • z 1 (e t) + σ • K 1 t).1 := by
        intro h
        have hx' : (1 - σ) * (z 0 (e t)).1.1 +
              σ * ((1 - e t) * (x 0 0).1.1 + e t * (x 0 1).1.1 + β t) =
            (1 - σ) * (z 1 (e t)).1.1 + σ * ((1 - e t) * (x 1 0).1.1 + e t * (x 1 1).1.1) := by
          have := congrArg Prod.fst h
          simp [K, δ] at this
          linarith
        have a1 := mul_le_mul_of_nonneg_left (hz'.le _ het) (sub_nonneg.2 hσ.2)
        have a2 := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hx.le 0 hz) (sub_nonneg.2 het.2))
            (mul_le_mul_of_nonneg_left (hx.le 1 ho) het.1)) hσ.1
        have hb : σ * β t = 0 := le_antisymm (by linarith) (mul_nonneg hσ.1 (hβ t).1)
        rcases eq_or_ne σ 0 with rfl | hσ0
        · exact zero_ne_one (hz'.isFramePath.injective _ het (by simpa using h))
        · have hb' : β t = 0 := (mul_eq_zero.1 hb).resolve_left hσ0
          rcases le_or_gt t (4 / 9) with h4 | h4
          · have he : e t = 0 := smoothStep_of_le (by norm_num) h4
            refine zero_ne_one (hx.isFramePath.injective 0 hz ?_)
            simpa [K, he, hb', z0, ← add_smul] using h
          rcases le_or_gt (5 / 9) t with h5 | h5
          · have he : e t = 1 := smoothStep_of_ge (by norm_num) h5
            refine zero_ne_one (hx.isFramePath.injective 1 ho ?_)
            simpa [K, he, hb', z1, ← add_smul] using h
          exact one_ne_zero (((hβ t).2 ⟨h4.le, h5.le⟩).symm.trans hb')
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (key hij).elim | exact (key hij.symm).elim
  have hKp : IsFramePath K :=
    { contDiff := fun i => (((contDiff_const.sub (contDiff_smoothStep _ _)).smul contDiff_const).add
        ((contDiff_smoothStep _ _).smul contDiff_const)).add
        (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).smul contDiff_const)
      snd_ne_zero := fun t ht i => by
        simpa using (hdel x hx (fun _ => rfl) (fun _ => rfl) 1 ho t ht).1 i
      injective := fun t ht => by
        simpa using (hdel x hx (fun _ => rfl) (fun _ => rfl) 1 ho t ht).2
      bottom := fun i => (eventually_le_nhds (show (0 : ℝ) < 1 / 9 by norm_num)).mono fun t h => by
        rw [hK0 i t h, hK0 i 0 (by norm_num)]
      top := fun i => (eventually_ge_nhds (show (8 / 9 : ℝ) < 1 by norm_num)).mono fun t h => by
        rw [hK1 i t h, hK1 i 1 (by norm_num)] }
  have hKA : A.pts = framedPoints (K · 0) u := by
    simpa only [fun i => hK0 i 0 (by norm_num)] using hA
  have hKB : B.pts = framedPoints (K · 1) u := by
    simpa only [fun i => hK1 i 1 (by norm_num)] using hB
  have key : ∀ (z : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (hz' : IsCrossPath z)
      (hA'' : A.pts = framedPoints (z · 0) u) (hB'' : B.pts = framedPoints (z · 1) u),
      (∀ i, z i 0 = x i 0) → (∀ i, z i 1 = x i 1) →
        frameTrack k θ hz'.isFramePath hA'' hB'' = frameTrack k θ hKp hKA hKB := by
    intro z hz' hA'' hB'' z0 z1
    obtain ⟨hd, hdA, hdB, e'⟩ := frameTrack_delay k θ hz'.isFramePath hA'' hB''
    rw [e']
    refine frameTrack_eq_of_segment k θ hd hKp hdA hdB hKA hKB (fun i => ?_) (fun i => ?_)
      (fun σ hσ t ht => (hdel z hz' z0 z1 σ hσ t ht).1)
      fun σ hσ t ht => (hdel z hz' z0 z1 σ hσ t ht).2
    · rw [smoothStep_of_le (by norm_num) (by norm_num), hK0 i 0 (by norm_num), z0]
    · rw [smoothStep_of_ge (by norm_num) (by norm_num), hK1 i 1 (by norm_num), z1]
  exact (key x hx hA hB (fun _ => rfl) fun _ => rfl).trans
    (key y hy hA' hB' (fun i => (h0 i).symm) fun i => (h1 i).symm).symm

end SkeinCat

end RibbonGraphB

end
