import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleMatching
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Side
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcCrossing

/-!
# Disjoint arcs across a triangle are paired by their ends

Disjoint arcs across a triangle, each between two different sides, are determined up to the
direction and the points inside by their set of ends: two systems with the same ends join the
same pairs.

## Main declarations

* `Canon.rimPath`: the rim of the triangle, run once.
* `Canon.exists_equiv_discArcs_ends`
-/

noncomputable section

open Set Metric Function Filter
open scoped Real Topology

namespace Canon

/-- An arc across the disc meets every path in the disc that joins the two parts into which its
ends divide the circle. -/
theorem exists_mem_discArc_of_parts {u : ℝ → ℂ} (hu : IsDiscArc u) {K₁ K₂ : Set ℂ}
    (h₁ : IsPreconnected K₁) (h₂ : IsPreconnected K₂)
    (hcov : K₁ ∪ K₂ = sphere (0 : ℂ) 1 \ {u 0, u 1}) {v : ℝ → ℂ}
    (hv : ContinuousOn v (Icc 0 1)) (hvm : MapsTo v (Icc 0 1) (closedBall 0 1))
    (hv0 : v 0 ∈ K₁) (hv1 : v 1 ∈ K₂) : ∃ s ∈ Icc (0 : ℝ) 1, v s ∈ u '' Icc 0 1 := by
  set e : ℝ → ℂ := fun θ => (Circle.exp θ : ℂ)
  have hec : Continuous e := continuous_subtype_val.comp Circle.exp.continuous
  obtain ⟨α, hα⟩ := Circle.exp_surjective ⟨u 0, mem_sphere_zero_iff_norm.2 hu.norm_zero⟩
  have hα' : e α = u 0 := congrArg Subtype.val hα
  have hsurj : ∀ z ∈ sphere (0 : ℂ) 1, ∃ θ ∈ Ico α (α + 2 * π), e θ = z := fun z hz => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨z, hz⟩
    refine ⟨toIcoMod Real.two_pi_pos α θ, toIcoMod_mem_Ico _ _ _, ?_⟩
    show (Circle.exp _ : ℂ) = z
    rw [toIcoMod, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, hθ]
  have hinj : ∀ θ ∈ Ico α (α + 2 * π), ∀ θ' ∈ Ico α (α + 2 * π), e θ = e θ' → θ = θ' :=
    fun θ hθ θ' hθ' h => Circle.exp_injOn_Ico (by linarith) hθ hθ' (Subtype.ext h)
  obtain ⟨β, hβ, hβ'⟩ := hsurj (u 1) (mem_sphere_zero_iff_norm.2 hu.norm_one)
  have hαI : α ∈ Ico α (α + 2 * π) := ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
  have hαβ : α < β := hβ.1.lt_of_ne fun h => zero_ne_one (α := ℝ)
    (hu.injOn (by simp) (by simp) (by rw [← hα', ← hβ', h]))
  have hper : e (α + 2 * π) = e α := congrArg Subtype.val (Circle.periodic_exp α)
  -- the closed arcs on the two sides
  have hsplit : ∀ K : Set ℂ, IsPreconnected K → K ⊆ sphere (0 : ℂ) 1 \ {u 0, u 1} →
      K ⊆ e '' Ioo α β ∨ K ⊆ e '' Ioo β (α + 2 * π) := by
    intro K hK hsub
    have hcl : ∀ a b, IsClosed (e '' Icc a b) := fun a b =>
      (isCompact_Icc.image hec).isClosed
    have hout : ∀ z ∈ K, ∀ θ, e θ = z → θ ≠ α ∧ θ ≠ β ∧ θ ≠ α + 2 * π := fun z hz θ hθ => by
      have hn := (hsub hz).2
      simp only [mem_insert_iff, mem_singleton_iff, not_or, ← hθ, ← hα', ← hβ'] at hn
      exact ⟨fun h => hn.1 (h ▸ rfl), fun h => hn.2 (h ▸ rfl), fun h => hn.1 (h ▸ hper)⟩
    have hK' : K ⊆ e '' Icc α β ∪ e '' Icc β (α + 2 * π) := fun z hz => by
      obtain ⟨θ, hθ, rfl⟩ := hsurj z (hsub hz).1
      rcases le_total θ β with h | h
      · exact .inl ⟨θ, ⟨hθ.1, h⟩, rfl⟩
      · exact .inr ⟨θ, ⟨h, hθ.2.le⟩, rfl⟩
    have hdis : K ∩ (e '' Icc α β ∩ e '' Icc β (α + 2 * π)) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨hz, ⟨θ, hθ, rfl⟩, θ', hθ', he⟩
      obtain ⟨h1, h2, -⟩ := hout _ hz θ rfl
      obtain ⟨h4, h5, h6⟩ := hout _ hz θ' he
      have := hinj θ' ⟨hαβ.le.trans hθ'.1, hθ'.2.lt_of_ne h6⟩ θ
        ⟨hθ.1, hθ.2.trans_lt hβ.2⟩ he
      exact h2 (le_antisymm hθ.2 (this ▸ hθ'.1))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (hcl _ _) (hcl _ _) hK' hdis
      with h | h
    · refine .inl fun z hz => ?_
      obtain ⟨θ, hθ, rfl⟩ := h hz
      obtain ⟨h1, h2, -⟩ := hout _ hz θ rfl
      exact ⟨θ, ⟨hθ.1.lt_of_ne' h1, hθ.2.lt_of_ne h2⟩, rfl⟩
    · refine .inr fun z hz => ?_
      obtain ⟨θ, hθ, rfl⟩ := h hz
      obtain ⟨-, h2, h3⟩ := hout _ hz θ rfl
      exact ⟨θ, ⟨hθ.1.lt_of_ne' h2, hθ.2.lt_of_ne h3⟩, rfl⟩
  -- the two parts are on different sides
  have hmem : ∀ θ ∈ Ioo α (α + 2 * π), θ ≠ β → e θ ∈ K₁ ∪ K₂ := fun θ hθ hne => by
    rw [hcov, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, ← hα', ← hβ']
    exact ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe _),
      fun h => hθ.1.ne' (hinj θ (Ioo_subset_Ico_self hθ) α hαI h),
      fun h => hne (hinj θ (Ioo_subset_Ico_self hθ) β hβ h)⟩
  have hK₁ := hsplit K₁ h₁ (hcov ▸ subset_union_left)
  have hK₂ := hsplit K₂ h₂ (hcov ▸ subset_union_right)
  have hnot : ∀ θ ∈ Ioo α β, e θ ∉ e '' Ioo β (α + 2 * π) := by
    rintro θ hθ ⟨θ', hθ', he⟩
    have := hinj θ' ⟨by linarith [hθ'.1], hθ'.2⟩ θ ⟨hθ.1.le, by linarith [hθ.2, hβ.2]⟩ he
    linarith [hθ.2, hθ'.1]
  have hboth : ∀ a b, α ≤ a → b ≤ α + 2 * π → a < b → (β ≤ a ∨ b ≤ β) →
      ∃ θ ∈ Ioo a b, e θ ∈ K₁ ∪ K₂ := fun a b ha hb hab hab' => by
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
      hmem _ ⟨by linarith, by linarith⟩ fun h => ?_⟩
    rcases hab' with h' | h' <;> linarith
  have hsep : K₁ ⊆ e '' Ioo α β ∧ K₂ ⊆ e '' Ioo β (α + 2 * π) ∨
      K₁ ⊆ e '' Ioo β (α + 2 * π) ∧ K₂ ⊆ e '' Ioo α β := by
    rcases hK₁ with a | a <;> rcases hK₂ with b | b
    · obtain ⟨θ, hθ, h⟩ := hboth β (α + 2 * π) hαβ.le le_rfl hβ.2 (.inl le_rfl)
      obtain ⟨θ', hθ', he⟩ : e θ ∈ e '' Ioo α β := h.elim (fun h => a h) fun h => b h
      exact absurd ⟨θ, hθ, he.symm⟩ (hnot θ' hθ')
    · exact .inl ⟨a, b⟩
    · exact .inr ⟨a, b⟩
    · obtain ⟨θ, hθ, h | h⟩ := hboth α β le_rfl hβ.2.le hαβ (.inr le_rfl)
      exacts [absurd (a h) (hnot θ hθ), absurd (b h) (hnot θ hθ)]
  rcases hsep with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨γ, hγ, hγ'⟩ := a hv0
    obtain ⟨δ, hδ, hδ'⟩ := b hv1
    exact exists_mem_discArc_of_separated hu hα' hβ' hγ hδ hv hvm hγ'.symm hδ'.symm
  · obtain ⟨δ, hδ, hδ'⟩ := a hv0
    obtain ⟨γ, hγ, hγ'⟩ := b hv1
    have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
    obtain ⟨s, hs, h⟩ := exists_mem_discArc_of_separated hu hα' hβ' hγ hδ
      (hv.comp (by fun_prop) hm) (hvm.comp hm)
      (show v (1 - 0) = _ by rw [sub_zero]; exact hγ'.symm)
      (show v (1 - 1) = _ by rw [sub_self]; exact hδ'.symm)
    exact ⟨1 - s, hm hs, h⟩

/-- The rim of the standard triangle, run once anticlockwise on `[0, 3]`. -/
def rimPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then sidePath 0 t else if t ≤ 2 then sidePath 1 (t - 1) else sidePath 2 (t - 2)

/-- The side of a point of the rim other than a corner. -/
def rimSide (t : ℝ) : Fin 3 := if t < 1 then 0 else if t < 2 then 1 else 2

/-- The sides follow one another. -/
lemma monotone_rimSide : Monotone rimSide := fun s t h => by
  unfold rimSide
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> first | (simp; done) | linarith

/-- The rim is continuous. -/
lemma continuous_rimPath : Continuous rimPath := by
  refine Continuous.if_le (continuous_sidePath 0) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le ((continuous_sidePath 1).comp (continuous_id.sub continuous_const))
      ((continuous_sidePath 2).comp (continuous_id.sub continuous_const)) continuous_id
      continuous_const fun t ht => ?_
    rw [show t = (2 : ℝ) from ht]
    ext i
    fin_cases i <;> norm_num [sidePath, stdTriangleVertex, Fin.add_def] <;> rfl
  · intro t ht
    rw [show t = (1 : ℝ) from ht, if_pos (by norm_num)]
    ext i
    fin_cases i <;> norm_num [sidePath, stdTriangleVertex, Fin.add_def]

/-- The rim is closed. -/
lemma rimPath_three : rimPath 3 = rimPath 0 := by
  rw [rimPath, rimPath, if_pos zero_le_one, if_neg (by norm_num), if_neg (by norm_num)]
  ext i
  fin_cases i <;> norm_num [sidePath, stdTriangleVertex, Fin.add_def]

/-- The rim passes each of its points once. -/
lemma injOn_rimPath : InjOn rimPath (Ico 0 3) := by
  intro s hs t ht h
  unfold rimPath at h
  have e₀ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
  have e₁ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
  obtain ⟨hs0, hs3⟩ := hs
  obtain ⟨ht0, ht3⟩ := ht
  split_ifs at e₀ e₁ with h₁ h₂ h₃ h₄ h₅ h₆ <;>
    simp [sidePath, stdTriangleVertex] at e₀ e₁ <;> linarith

/-- The side of `k` is the part of the rim over `(k, k + 1)`. -/
lemma exists_rimPath_eq {k : Fin 3} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangleSide k) :
    ∃ t ∈ Ioo (0 : ℝ) 3, rimPath t = z ∧ rimSide t = k := by
  obtain ⟨s, ⟨h₀, h₁⟩, rfl⟩ := (sidePath_image k).superset hz
  refine ⟨(k : ℕ) + s, ?_, ?_⟩
  · fin_cases k <;> constructor <;> simp <;> linarith
  · unfold rimPath rimSide
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at * <;>
      split_ifs <;> first | (exfalso; linarith) | constructor <;> first | rfl | simp

/-- The rim is the boundary of the triangle. -/
lemma range_rimPath : rimPath '' Icc 0 3 = stdTriangle \ stdTriangleInterior := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨t, ⟨h₀, h₃⟩, rfl⟩
    have key : ∀ (k : Fin 3) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        sidePath k s ∈ stdTriangle \ stdTriangleInterior := fun k s hs => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
      · simpa [sidePath] using stdTriangleVertex_mem_boundary k
      · simpa [sidePath] using stdTriangleVertex_mem_boundary (k + 1)
      · exact stdTriangleSide_subset_boundary k ((sidePath_image k).subset ⟨s, h, rfl⟩)
    unfold rimPath
    split_ifs with h₁ h₂ <;> exact key _ _ ⟨by linarith, by linarith⟩
  · by_cases hv : ∃ j, z = stdTriangleVertex j
    · obtain ⟨j, rfl⟩ := hv
      refine ⟨(j : ℕ), ⟨by positivity, ?_⟩, ?_⟩
      · fin_cases j <;> norm_num
      · fin_cases j <;> norm_num [rimPath, sidePath, Fin.add_def]
    · obtain ⟨k, hk⟩ := exists_mem_stdTriangleSide hz fun j h => hv ⟨j, h⟩
      obtain ⟨t, ht, rfl, -⟩ := exists_rimPath_eq hk
      exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)

/-- Two systems of disjoint arcs across the disc, carried onto the triangle so that each arc
joins two different sides, join the same pairs if they have the same ends. -/
theorem exists_equiv_discArcs_ends {F : ℂ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (closedBall 0 1))
    (him : F '' ball 0 1 = stdTriangleInterior) (hcl : F '' closedBall 0 1 = stdTriangle)
    {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → ℝ → ℂ} {v : κ → ℝ → ℂ}
    (hu : ∀ i, IsDiscArc (u i)) (hv : ∀ j, IsDiscArc (v j))
    (hdu : Pairwise (Disjoint on fun i => u i '' Icc 0 1))
    (hdv : Pairwise (Disjoint on fun j => v j '' Icc 0 1))
    (hus : ∀ i, ∃ k l, k ≠ l ∧ F (u i 0) ∈ stdTriangleSide k ∧ F (u i 1) ∈ stdTriangleSide l)
    (hvs : ∀ j, ∃ k l, k ≠ l ∧ F (v j 0) ∈ stdTriangleSide k ∧ F (v j 1) ∈ stdTriangleSide l)
    (hends : (⋃ i, {u i 0, u i 1}) = ⋃ j, {v j 0, v j 1}) :
    ∃ e : ι ≃ κ, ∀ i, (v (e i) 0 = u i 0 ∧ v (e i) 1 = u i 1) ∨
      (v (e i) 0 = u i 1 ∧ v (e i) 1 = u i 0) := by
  classical
  -- the rim as a path of the circle
  set ζ : ℝ → ℂ := fun t => invFunOn (fun z => planeToComplex (F z)) (closedBall 0 1)
    (planeToComplex (rimPath t))
  have hFi : InjOn (fun z => planeToComplex (F z)) (closedBall 0 1) :=
    planeToComplex.injective.comp_injOn hi
  have hex : ∀ t ∈ Icc (0 : ℝ) 3,
      ∃ z ∈ closedBall (0 : ℂ) 1, planeToComplex (F z) = planeToComplex (rimPath t) :=
    fun t ht => by
      obtain ⟨z, hz, h⟩ := hcl.superset (range_rimPath.subset (mem_image_of_mem _ ht)).1
      exact ⟨z, hz, by rw [h]⟩
  have hFζ : ∀ t ∈ Icc (0 : ℝ) 3, F (ζ t) = rimPath t := fun t ht =>
    planeToComplex.injective (invFunOn_eq (hex t ht) :)
  have hζc : ContinuousOn ζ (Icc 0 3) := by
    refine (continuousOn_invFunOn_of_isCompact (isCompact_closedBall _ _)
      (planeToComplex.continuous.comp_continuousOn hc) hFi).comp
      (planeToComplex.continuous.comp continuous_rimPath).continuousOn fun t ht => ?_
    obtain ⟨z, hz, h⟩ := hex t ht
    exact ⟨z, hz, h⟩
  have hζ1 : ∀ t ∈ Icc (0 : ℝ) 3, ζ t ∈ sphere (0 : ℂ) 1 := fun t ht => by
    have hm : ζ t ∈ closedBall (0 : ℂ) 1 := invFunOn_mem (hex t ht)
    refine mem_sphere.2 ((mem_closedBall.1 hm).eq_of_not_lt fun hlt => ?_)
    exact (range_rimPath.subset (mem_image_of_mem _ ht)).2
      (hFζ t ht ▸ him.subset (mem_image_of_mem F (mem_ball.2 hlt)))
  have hζ3 : ζ 3 = ζ 0 := by simp only [ζ, rimPath_three]
  have hζinj : InjOn ζ (Ico 0 3) := fun s hs t ht h => injOn_rimPath hs ht (by
    rw [← hFζ s (Ico_subset_Icc_self hs), h, hFζ t (Ico_subset_Icc_self ht)])
  have hζsurj : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t ∈ Ico (0 : ℝ) 3, ζ t = z := fun z hz => by
    have hzc := sphere_subset_closedBall hz
    have hnb : F z ∉ stdTriangleInterior := fun h => by
      obtain ⟨w, hw, he⟩ := him.superset h
      rw [hi (ball_subset_closedBall hw) hzc he] at hw
      simp only [mem_ball, mem_sphere.1 hz, lt_irrefl] at hw
    obtain ⟨t, ht, he⟩ := range_rimPath.superset ⟨hcl.subset (mem_image_of_mem F hzc), hnb⟩
    obtain ⟨t, ht, he⟩ : ∃ t ∈ Ico (0 : ℝ) 3, rimPath t = F z := by
      rcases ht.2.lt_or_eq with h | rfl
      · exact ⟨t, ⟨ht.1, h⟩, he⟩
      · exact ⟨0, by norm_num, rimPath_three.symm.trans he⟩
    refine ⟨t, ht, hi (sphere_subset_closedBall (hζ1 t (Ico_subset_Icc_self ht))) hzc ?_⟩
    rw [hFζ t (Ico_subset_Icc_self ht), he]
  -- ends as places on the rim
  set P : Finset ℂ := (Finset.univ.image fun i => u i 0) ∪ Finset.univ.image fun i => u i 1
  have hP : ∀ z, z ∈ P ↔ ∃ i, z = u i 0 ∨ z = u i 1 := fun z => by
    simp [P, exists_or, eq_comm]
  have hP' : ∀ z, z ∈ P ↔ ∃ j, z = v j 0 ∨ z = v j 1 := fun z => by
    simpa [hP] using Set.ext_iff.1 hends z
  have hpos : ∀ z ∈ P, ∃ t ∈ Ioo (0 : ℝ) 3, ζ t = z ∧ F z ∈ stdTriangleSide (rimSide t) := by
    intro z hz
    obtain ⟨i, hz⟩ := (hP z).1 hz
    obtain ⟨k, l, -, h0, h1⟩ := hus i
    obtain ⟨m, hm⟩ : ∃ m, F z ∈ stdTriangleSide m := by
      rcases hz with rfl | rfl
      exacts [⟨k, h0⟩, ⟨l, h1⟩]
    obtain ⟨t, ht, he, hs⟩ := exists_rimPath_eq hm
    refine ⟨t, ht, hi (sphere_subset_closedBall (hζ1 t (Ioo_subset_Icc_self ht))) ?_
      (by rw [hFζ t (Ioo_subset_Icc_self ht), he]), hs.symm ▸ hm⟩
    rcases hz with rfl | rfl <;>
      simp [(hu i).norm_zero, (hu i).norm_one]
  choose! pos hpos hζpos hFpos using hpos
  let σ : P → Fin 3 := fun x => rimSide (pos x)
  have hposinj : Injective fun x : P => pos x := fun x y h =>
    Subtype.ext (by rw [← hζpos x x.2, ← hζpos y y.2]; exact congrArg ζ h)
  let : LinearOrder P := LinearOrder.lift' _ hposinj
  have hσm : Monotone σ := fun x y h => monotone_rimSide h
  -- a system with these ends pairs them without crossings
  suffices hM : ∀ {τ : Type} [Fintype τ] (w : τ → ℝ → ℂ), (∀ i, IsDiscArc (w i)) →
      Pairwise (Disjoint on fun i => w i '' Icc 0 1) →
      (∀ i, ∃ k l, k ≠ l ∧ F (w i 0) ∈ stdTriangleSide k ∧ F (w i 1) ∈ stdTriangleSide l) →
      (∀ z, z ∈ P ↔ ∃ i, z = w i 0 ∨ z = w i 1) →
      ∃ M : P → P, IsTriangleMatching σ M ∧
        ∀ i (x : P), ((x : ℂ) = w i 0 → (M x : ℂ) = w i 1) ∧
          ((x : ℂ) = w i 1 → (M x : ℂ) = w i 0) by
    obtain ⟨M, hMm, hMu⟩ := hM u hu hdu hus hP
    obtain ⟨M', hMm', hMv⟩ := hM v hv hdv hvs hP'
    obtain rfl := hMm.eq hσm hMm'
    have hj : ∀ i, ∃ j, (v j 0 = u i 0 ∧ v j 1 = u i 1) ∨ (v j 0 = u i 1 ∧ v j 1 = u i 0) := by
      intro i
      obtain ⟨j, h | h⟩ := (hP' (u i 0)).1 ((hP _).2 ⟨i, .inl rfl⟩)
      · have h1 := (hMu i ⟨u i 0, (hP _).2 ⟨i, .inl rfl⟩⟩).1 rfl
        rw [(hMv j ⟨u i 0, (hP _).2 ⟨i, .inl rfl⟩⟩).1 h] at h1
        exact ⟨j, .inl ⟨h.symm, h1⟩⟩
      · have h1 := (hMu i ⟨u i 0, (hP _).2 ⟨i, .inl rfl⟩⟩).1 rfl
        rw [(hMv j ⟨u i 0, (hP _).2 ⟨i, .inl rfl⟩⟩).2 h] at h1
        exact ⟨j, .inr ⟨h1, h.symm⟩⟩
    choose e he using hj
    have hend : ∀ {τ : Type} (w : τ → ℝ → ℂ), Pairwise (Disjoint on fun i => w i '' Icc 0 1) →
        ∀ i i', (w i 0 = w i' 0 ∨ w i 0 = w i' 1) → i = i' := fun w hd i i' h => by
      by_contra hne
      refine Set.disjoint_left.1 (hd hne) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)) ?_
      rcases h with h | h <;> rw [h] <;> exact mem_image_of_mem _ (by norm_num)
    have hei : Injective e := fun i i' h => hend u hdu i i' (by
      rcases he i with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he i' with ⟨c, d⟩ | ⟨c, d⟩ <;>
        rw [h] at a b
      exacts [.inl (a.symm.trans c), .inr (a.symm.trans c), .inr (b.symm.trans d),
        .inl (b.symm.trans d)])
    refine ⟨Equiv.ofBijective e ⟨hei, fun j => ?_⟩, he⟩
    obtain ⟨i, h⟩ := (hP (v j 0)).1 ((hP' _).2 ⟨j, .inl rfl⟩)
    refine ⟨i, (hend v hdv j (e i) ?_).symm⟩
    rcases he i with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h with h | h
    exacts [.inl (h.trans a.symm), .inr (h.trans b.symm), .inr (h.trans b.symm),
      .inl (h.trans a.symm)]
  intro τ _ w hw hd hws hPw
  have hw01 : ∀ i, w i 0 ≠ w i 1 := fun i h =>
    zero_ne_one (α := ℝ) ((hw i).injOn (by simp) (by simp) h)
  have hone : ∀ i i', ∀ a ∈ ({0, 1} : Set ℝ), ∀ b ∈ ({0, 1} : Set ℝ),
      w i a = w i' b → i = i' ∧ a = b := by
    intro i i' a ha b hb h
    have hI : ∀ a ∈ ({0, 1} : Set ℝ), a ∈ Icc (0 : ℝ) 1 := by rintro a (rfl | rfl) <;> simp
    obtain rfl : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) (mem_image_of_mem _ (hI a ha))
        (h ▸ mem_image_of_mem _ (hI b hb))
    exact ⟨rfl, (hw i).injOn (hI a ha) (hI b hb) h⟩
  have hmate : ∀ x : P, ∃ y : P, ∀ i, ((x : ℂ) = w i 0 → (y : ℂ) = w i 1) ∧
      ((x : ℂ) = w i 1 → (y : ℂ) = w i 0) := fun x => by
    obtain ⟨i, h | h⟩ := (hPw x).1 x.2
    · refine ⟨⟨w i 1, (hPw _).2 ⟨i, .inr rfl⟩⟩, fun i' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
      · rw [(hone i i' 0 (by simp) 0 (by simp) (h.symm.trans h')).1]
      · exact absurd (hone i i' 0 (by simp) 1 (by simp) (h.symm.trans h')).2 zero_ne_one
    · refine ⟨⟨w i 0, (hPw _).2 ⟨i, .inl rfl⟩⟩, fun i' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
      · exact absurd (hone i i' 1 (by simp) 0 (by simp) (h.symm.trans h')).2 one_ne_zero
      · rw [(hone i i' 1 (by simp) 1 (by simp) (h.symm.trans h')).1]
  choose M hM using hmate
  refine ⟨M, ⟨fun x => ?_, fun x => ?_, fun x y hxy hy => ?_⟩, fun i x => hM x i⟩
  · obtain ⟨i, h | h⟩ := (hPw x).1 x.2
    · exact Subtype.ext (((hM _ i).2 ((hM x i).1 h)).trans h.symm)
    · exact Subtype.ext (((hM _ i).1 ((hM x i).2 h)).trans h.symm)
  · obtain ⟨i, h⟩ := (hPw x).1 x.2
    obtain ⟨k, l, hkl, h0, h1⟩ := hws i
    have key : ∀ (z : P) (m : Fin 3), F z ∈ stdTriangleSide m → σ z = m := fun z m hm => by
      obtain ⟨t, ht, he, hs⟩ := exists_rimPath_eq hm
      rw [← hs, ← hζinj (Ioo_subset_Ico_self (hpos z z.2)) (Ioo_subset_Ico_self ht)
        (hi (sphere_subset_closedBall (hζ1 _ (Ioo_subset_Icc_self (hpos z z.2))))
          (sphere_subset_closedBall (hζ1 _ (Ioo_subset_Icc_self ht)))
          (by rw [hζpos z z.2, hFζ t (Ioo_subset_Icc_self ht), he]))]
    rcases h with h | h
    · rw [key _ l ((hM x i).1 h ▸ h1), key x k (h ▸ h0)]
      exact hkl.symm
    · rw [key _ k ((hM x i).2 h ▸ h0), key x l (h ▸ h1)]
      exact hkl
  · -- an arc between the ends of another one does not leave
    by_contra hcross
    obtain ⟨i, hix⟩ := (hPw x).1 x.2
    obtain ⟨j, hjy⟩ := (hPw y).1 y.2
    have hpair : ∀ {z : P} {i}, ((z : ℂ) = w i 0 ∨ (z : ℂ) = w i 1) →
        ({(z : ℂ), (M z : ℂ)} : Set ℂ) = {w i 0, w i 1} := fun {z i} h => by
      rcases h with h | h
      · rw [h, (hM z i).1 h]
      · rw [h, (hM z i).2 h, pair_comm]
    have hxy' : pos x < pos y := hxy
    have hy' : pos y < pos (M x) := hy
    have hne : i ≠ j := fun h => by
      have hm : (y : ℂ) ∈ ({(x : ℂ), (M x : ℂ)} : Set ℂ) := by
        rw [hpair hix, h]; exact hjy
      rcases hm with h' | h'
      · exact hxy.ne (Subtype.ext h'.symm)
      · exact hy.ne (Subtype.ext h')
    set a := pos x
    set b := pos (M x)
    have ha := hpos x x.2
    have hb := hpos (M x) (M x).2
    set c := pos (M y)
    have hc' := hpos (M y) (M y).2
    have hcout : c < a ∨ b < c := by
      have hMy : ∀ z : P, ((z : ℂ) = w i 0 ∨ (z : ℂ) = w i 1) → c ≠ pos z := fun z hz he => by
        have h1 : (M y : ℂ) ∈ ({(y : ℂ), (M y : ℂ)} : Set ℂ) := Or.inr rfl
        rw [hpair hjy, hposinj he] at h1
        rcases hz with hz | hz <;> rcases h1 with h1 | h1 <;>
          exact hne (hone i j _ (by simp) _ (by simp) (hz.symm.trans h1)).1
      have hMx : (M x : ℂ) = w i 0 ∨ (M x : ℂ) = w i 1 := by
        rcases hix with h | h
        exacts [.inr ((hM x i).1 h), .inl ((hM x i).2 h)]
      by_contra! hin
      exact hcross ⟨hin.1.lt_of_ne' (hMy x hix), hin.2.lt_of_ne (hMy (M x) hMx)⟩
    set K₁ := ζ '' Ioo a b
    set K₂ := ζ '' Ico 0 a ∪ ζ '' Ioc b 3
    have hK₁ : IsPreconnected K₁ := isPreconnected_Ioo.image _ (hζc.mono fun t ht =>
      ⟨ha.1.le.trans ht.1.le, ht.2.le.trans hb.2.le⟩)
    have hK₂ : IsPreconnected K₂ := IsPreconnected.union (ζ 0)
      (mem_image_of_mem _ ⟨le_rfl, ha.1⟩) ⟨3, ⟨hb.2, le_rfl⟩, hζ3⟩
      (isPreconnected_Ico.image _ (hζc.mono fun t ht => ⟨ht.1, ht.2.le.trans ha.2.le⟩))
      (isPreconnected_Ioc.image _ (hζc.mono fun t ht => ⟨hb.1.le.trans ht.1.le, ht.2⟩))
    have hcov : K₁ ∪ K₂ = sphere (0 : ℂ) 1 \ {w i 0, w i 1} := by
      rw [← hpair hix, ← hζpos x x.2, ← hζpos (M x) (M x).2]
      refine Subset.antisymm ?_ fun z hz => ?_
      · have h0 : ∀ t ∈ Ico (0 : ℝ) 3, t ≠ a → t ≠ b →
            ζ t ∈ sphere (0 : ℂ) 1 \ {ζ a, ζ b} := fun t ht h1 h2 => by
          refine ⟨hζ1 t (Ico_subset_Icc_self ht), ?_⟩
          rintro (h | h)
          · exact h1 (hζinj ht (Ioo_subset_Ico_self ha) h)
          · exact h2 (hζinj ht (Ioo_subset_Ico_self hb) h)
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact h0 t ⟨ha.1.le.trans ht.1.le, ht.2.trans hb.2⟩ ht.1.ne' ht.2.ne
        · exact h0 t ⟨ht.1, ht.2.trans ha.2⟩ ht.2.ne (ht.2.trans (hxy'.trans hy')).ne
        · rcases ht.2.lt_or_eq with h | rfl
          · exact h0 t ⟨hb.1.le.trans ht.1.le, h⟩ ((hxy'.trans hy').trans ht.1).ne' ht.1.ne'
          · rw [hζ3]
            exact h0 0 (by norm_num) ha.1.ne hb.1.ne
      · obtain ⟨t, ht, rfl⟩ := hζsurj z hz.1
        have h1 : t ≠ a := fun h => hz.2 (Or.inl (h ▸ rfl))
        have h2 : t ≠ b := fun h => hz.2 (Or.inr (h ▸ rfl))
        rcases lt_or_gt_of_ne h1 with h | h
        · exact .inr (.inl ⟨t, ⟨ht.1, h⟩, rfl⟩)
        rcases lt_or_gt_of_ne h2 with h' | h'
        · exact .inl ⟨t, ⟨h, h'⟩, rfl⟩
        · exact .inr (.inr ⟨t, ⟨h', ht.2.le⟩, rfl⟩)
    have hyK : (y : ℂ) ∈ K₁ := ⟨pos y, ⟨hxy', hy'⟩, hζpos y y.2⟩
    have hMyK : (M y : ℂ) ∈ K₂ := by
      rcases hcout with h | h
      · exact .inl ⟨c, ⟨hc'.1.le, h⟩, hζpos _ (M y).2⟩
      · exact .inr ⟨c, ⟨h, hc'.2.le⟩, hζpos _ (M y).2⟩
    have hm : ∀ s ∈ Icc (0 : ℝ) 1, w j s ∈ closedBall (0 : ℂ) 1 := fun s hs => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
      · simp [(hw j).norm_zero]
      · simp [(hw j).norm_one]
      · exact ball_subset_closedBall ((hw j).mapsTo h)
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Icc (0 : ℝ) 1, w j s ∈ w i '' Icc 0 1 := by
      rcases hjy with h | h
      · exact exists_mem_discArc_of_parts (hw i) hK₁ hK₂ hcov (hw j).continuousOn hm (h ▸ hyK)
          ((hM y j).1 h ▸ hMyK)
      · exact exists_mem_discArc_of_parts (hw i) hK₂ hK₁ (union_comm K₂ K₁ ▸ hcov)
          (hw j).continuousOn hm ((hM y j).2 h ▸ hMyK) (h ▸ hyK)
    exact Set.disjoint_left.1 (hd hne.symm) (mem_image_of_mem _ hs) hs'

end Canon

end
