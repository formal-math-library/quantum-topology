import Canon.Models.InvarianceOfDomain.CellsPointlike

open Set Metric LocalHomologyPairs

namespace InvarianceOfDomain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Mayer–Vietoris step: for closed pointlike `A`, `B` in a ball and `y ∈ A ∩ B`, the connecting
map `LH_{i+1}(A ∩ B) → LH_i(A ∪ B)` is a bijection between the kernels of the restrictions to
`y`. -/
theorem ker_step {x₀ : E} {ρ : ℝ} {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (hAD : A ⊆ closedBall x₀ ρ) (hBD : B ⊆ closedBall x₀ ρ) {y : E} (hy : y ∈ A ∩ B)
    (hPA : IsPointlike A) (hPB : IsPointlike B) (i : ℕ) :
    Function.Bijective ((relδ ℤ hA hB i).restrict (p := LinearMap.ker
      (restrict ℤ (singleton_subset_iff.2 hy) (i + 1))) (q := LinearMap.ker
      (restrict ℤ (singleton_subset_iff.2 (subset_union_left hy.1)) i)) fun c _ => by
        have hdA : restrict ℤ subset_union_left i (relδ ℤ hA hB i c) = 0 :=
          congrArg Prod.fst (((relMV_exact_union ℤ hA hB i) _).2 ⟨c, rfl⟩)
        rw [LinearMap.mem_ker, ← restrict_comp ℤ (singleton_subset_iff.2 hy.1) subset_union_left,
          hdA, map_zero]) := by
  have hyD : y ∈ closedBall x₀ ρ := hAD hy.1
  have hAB : A ∩ B ⊆ closedBall x₀ ρ := inter_subset_left.trans hAD
  have hδ0 : ∀ γ, relδ ℤ hA hB i (restrict ℤ hAB (i + 1) γ) = 0 := by
    intro γ
    have hs : relSum ℤ A B (i + 1) (restrict ℤ hAD (i + 1) γ, 0) = restrict ℤ hAB (i + 1) γ := by
      simp only [relSum, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_zero, sub_zero, restrict_comp]
    exact ((relMV_exact_inter ℤ hA hB i) _).2 ⟨_, hs⟩
  refine ⟨?_, ?_⟩
  ·
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨c, hc⟩ hz
    have hz' : relδ ℤ hA hB i c = 0 := congrArg Subtype.val hz
    obtain ⟨⟨a, b⟩, hab⟩ := ((relMV_exact_inter ℤ hA hB i) c).1 hz'
    obtain ⟨γa, rfl⟩ := good_of_isPointlike hAD hPA ⟨y, hy.1⟩ (i + 1) a
    obtain ⟨γb, rfl⟩ := good_of_isPointlike hBD hPB ⟨y, hy.2⟩ (i + 1) b
    have hc' : c = restrict ℤ hAB (i + 1) (γa - γb) := by
      rw [← hab]
      simp only [relSum, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_sub, restrict_comp]
    have hγ : γa - γb = 0 := by
      apply (ball_bijective hyD (i + 1)).1
      rw [map_zero, ← restrict_comp ℤ (singleton_subset_iff.2 hy) hAB, ← hc']
      exact hc
    apply Subtype.ext
    show c = 0
    rw [hc', hγ, map_zero]
  ·
    rintro ⟨α, hα⟩
    have hαA : restrict ℤ subset_union_left i α = 0 := by
      apply (hPA y hy.1 i).1
      rw [restrict_comp, map_zero]
      exact hα
    have hαB : restrict ℤ subset_union_right i α = 0 := by
      apply (hPB y hy.2 i).1
      rw [restrict_comp, map_zero]
      exact hα
    obtain ⟨c, hc⟩ := ((relMV_exact_union ℤ hA hB i) α).1 (Prod.ext hαA hαB)
    obtain ⟨γ, hγ⟩ := (ball_bijective hyD (i + 1)).2
      (restrict ℤ (singleton_subset_iff.2 hy) (i + 1) c)
    refine ⟨⟨c - restrict ℤ hAB (i + 1) γ, ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, map_sub, restrict_comp, hγ, sub_self]
    · show relδ ℤ hA hB i (c - restrict ℤ hAB (i + 1) γ) = α
      rw [map_sub, hδ0, sub_zero, hc]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Two points `p ≠ q`: restricting to `q` is a bijection from the kernel of
`LH_i({p, q}) → LH_i(p)` onto `LH_i(q)`. -/
theorem ker_pair_bijective {p q : E} (hpq : p ≠ q) (i : ℕ) :
    Function.Bijective ((restrict ℤ (subset_union_right : ({q} : Set E) ⊆ {p} ∪ {q}) i).comp
      (LinearMap.ker (restrict ℤ (subset_union_left : ({p} : Set E) ⊆ {p} ∪ {q}) i)).subtype) := by
  have hempty : ({p} ∩ {q} : Set E) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl rfl
    exact hpq rfl
  have hsub : ∀ j, Subsingleton (LH ℤ E ({p} ∩ {q}) j) := by
    intro j
    rw [hempty]
    exact ConvexUnionLocalHomology.subsingleton_LH_empty ℤ j
  have hp : IsClosed ({p} : Set E) := isClosed_singleton
  have hq : IsClosed ({q} : Set E) := isClosed_singleton
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun b => ?_⟩
  · rintro ⟨a, ha⟩ h0
    have hd : relDiff ℤ {p} {q} i a = 0 := Prod.ext ha h0
    obtain ⟨c, rfl⟩ := ((relMV_exact_union ℤ hp hq i) a).1 hd
    apply Subtype.ext
    show relδ ℤ hp hq i c = 0
    rw [(hsub (i + 1)).elim c 0, map_zero]
  · have hs : relSum ℤ {p} {q} i (0, b) = 0 := (hsub i).elim _ _
    obtain ⟨a, ha⟩ := ((relMV_exact_mid ℤ hp hq i) (0, b)).1 hs
    exact ⟨⟨a, congrArg Prod.fst ha⟩, congrArg Prod.snd ha⟩

/-- For `K` in a closed ball and `x, y ∈ K`, the kernels of `LH_i(K) → LH_i(x)` and
`LH_i(K) → LH_i(y)` are isomorphic. -/
theorem ker_basepoint {x₀ : E} {ρ : ℝ} {K : Set E} (hKD : K ⊆ closedBall x₀ ρ) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (i : ℕ) :
    Nonempty (LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i) ≃+
      LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hy) i)) := by
  let ey := LinearEquiv.ofBijective _ (ball_bijective (hKD hy) i)
  let ex := LinearEquiv.ofBijective _ (ball_bijective (hKD hx) i)
  have hey : ∀ c, restrict ℤ (singleton_subset_iff.2 (hKD hy)) i (ey.symm c) = c :=
    fun c => ey.apply_symm_apply c
  let g : LH ℤ E K i →+ LH ℤ E K i :=
    { toFun := fun a => a - restrict ℤ hKD i (ey.symm (restrict ℤ (singleton_subset_iff.2 hy) i a))
      map_zero' := by simp only [map_zero, sub_self]
      map_add' := fun a b => by simp only [map_add]; abel }
  have hg : ∀ a, g a ∈ LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hy) i) := by
    intro a
    show restrict ℤ _ i (a - restrict ℤ hKD i _) = 0
    rw [map_sub, restrict_comp, hey, sub_self]
  let f : LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i) →+
      LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hy) i) :=
    { toFun := fun a => ⟨g a.1, hg a.1⟩
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g a.1 b.1) }
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 ?_, ?_⟩⟩
  · rintro ⟨a, ha⟩ h0
    have h0' : a = restrict ℤ hKD i (ey.symm (restrict ℤ (singleton_subset_iff.2 hy) i a)) :=
      sub_eq_zero.1 (congrArg Subtype.val h0)
    set γ := ey.symm (restrict ℤ (singleton_subset_iff.2 hy) i a)
    have hγ : γ = 0 := by
      apply (ball_bijective (hKD hx) i).1
      rw [map_zero, ← restrict_comp ℤ (singleton_subset_iff.2 hx) hKD, ← h0']
      exact ha
    apply Subtype.ext
    show a = 0
    rw [h0', hγ, map_zero]
  · rintro ⟨b, hb⟩
    set γ' := ex.symm (restrict ℤ (singleton_subset_iff.2 hx) i b)
    have hex : restrict ℤ (singleton_subset_iff.2 (hKD hx)) i γ' =
        restrict ℤ (singleton_subset_iff.2 hx) i b := ex.apply_symm_apply _
    refine ⟨⟨b - restrict ℤ hKD i γ', ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, map_sub, restrict_comp, hex, sub_self]
    · show g (b - restrict ℤ hKD i γ') = b
      have hcl :
          ey.symm (restrict ℤ (singleton_subset_iff.2 hy) i (b - restrict ℤ hKD i γ')) = -γ' := by
        apply ey.injective
        rw [LinearEquiv.apply_symm_apply, map_neg]
        show _ = -restrict ℤ (singleton_subset_iff.2 (hKD hy)) i γ'
        rw [map_sub, restrict_comp, LinearMap.mem_ker.1 hb, zero_sub]
      show (b - restrict ℤ hKD i γ') - restrict ℤ hKD i (ey.symm _) = b
      rw [hcl, map_neg, sub_neg_eq_add, sub_add_cancel]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Embedded cells are compact. -/
theorem isCompact_of_isCell {k : ℕ} {K : Set E} (h : IsCell k K) : IsCompact K := by
  obtain ⟨f, hc, -, rfl⟩ := h
  exact isCompact_Icc.image_of_continuousOn hc

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Embedded spheres are compact. -/
theorem isCompact_of_isSphere {k : ℕ} {K : Set E} (h : IsSphere k K) : IsCompact K := by
  obtain ⟨f, hc, -, rfl⟩ := h
  exact (isCompact_sphere 0 1).image_of_continuousOn hc

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Embedded spheres are nonempty. -/
theorem IsSphere.nonempty {k : ℕ} {K : Set E} (h : IsSphere k K) : K.Nonempty := by
  obtain ⟨f, -, -, rfl⟩ := h
  exact ⟨f (EuclideanSpace.single 0 1), mem_image_of_mem f
    (by simp only [mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one])⟩

/-- **Hatcher 2B.1(b)** from `Shapes` (cells are pointlike by 2B.1(a), `cellsPointlike`). -/
theorem sphereLH_of_shapes (hD : Shapes) : SphereLH := by
  intro E _ _ _ k
  induction k with
  | zero =>
    intro K hn hK x hx i
    obtain ⟨p, q, hpq, hK'⟩ := hD.2.2 E K hK
    have hKe : K = {p} ∪ {q} := by rw [hK', insert_eq]
    subst hKe
    obtain ⟨ρ, hρ⟩ := (isCompact_of_isSphere hK).isBounded.subset_closedBall (0 : E)
    have hp : p ∈ ({p} ∪ {q} : Set E) := Or.inl rfl
    obtain ⟨e₁⟩ := ker_basepoint hρ hx hp i
    have e₂ := AddEquiv.ofBijective _ (ker_pair_bijective hpq i)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨e₁.trans (e₂.trans
        (ConvexUnionLocalHomology.localEquivAt ℤ (n := i) (by omega) q).toAddEquiv)⟩
    · have := ConvexUnionLocalHomology.subsingleton_LH_at ℤ (n := Module.finrank ℝ E) (k := i)
        rfl (by omega) q
      exact (e₁.trans e₂).toEquiv.subsingleton
  | succ k ih =>
    intro K hn hK x hx i
    obtain ⟨A, B, S, hA, hB, hS, hAB, hABS⟩ := hD.2.1 E k K hK
    subst hAB
    subst hABS
    obtain ⟨ρ, hρ⟩ := (isCompact_of_isSphere hK).isBounded.subset_closedBall (0 : E)
    obtain ⟨y, hy⟩ := hS.nonempty
    have hyK : y ∈ A ∪ B := Or.inl hy.1
    obtain ⟨e₁⟩ := ker_basepoint hρ hx hyK i
    have hAD : A ⊆ closedBall 0 ρ := subset_union_left.trans hρ
    have hBD : B ⊆ closedBall 0 ρ := subset_union_right.trans hρ
    have e₂ := AddEquiv.ofBijective _ (ker_step (isCompact_of_isCell hA).isClosed
      (isCompact_of_isCell hB).isClosed hAD hBD hy (cellsPointlike E _ A hA)
      (cellsPointlike E _ B hB) i)
    have hih := ih (A ∩ B) (by omega) hS y hy (i + 1)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨e₃⟩ := hih.1 (by omega)
      exact ⟨e₁.trans (e₂.symm.trans e₃)⟩
    · have := hih.2 (by omega)
      exact (e₁.trans e₂.symm).toEquiv.subsingleton

end InvarianceOfDomain
