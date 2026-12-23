/-
The trivial loop relation off the wall.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.Spectator
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.TransverseRep
import Canon.Lemmas.Skein.Wall.WallChart

/-!
# The trivial loop relation off the wall

Let `W` be a wall curve of the oriented surface `S`.

* `Skein.IsWallCurve.interior_eq_empty`: a wall curve has no interior points.
* `Skein.IsOrientedBall.exists_affine_off_wall`: inside every oriented coordinate ball of the
  thickened surface there is a smaller one, an affine image of it, with no point over the wall.
* `Skein.KRel.exists_isWallTransverse_rel_of`: **transverse representatives relative to a closed
  set off the wall.**  A stated tangle `T` which does not meet a closed set `K` lying over the
  boundary and over a closed set off the wall is isotopic to a stated tangle `T₁` transverse to
  the wall which does not meet `K` either; and for a stated tangle inside `K` the heights of
  whose ends `K` shields, the union of `T` with it is isotopic to the union of `T₁` with it,
  which is transverse to the wall.
* `Skein.StatedTangle.exists_isTrivialLoopUnionOff_of`: **Trivial loops off the wall.**  A stated
  tangle and its union with a trivial loop are isotopic to such a pair whose ball does not meet
  the wall and whose members are transverse to the wall.

The three inputs of the two theorems are hypotheses of their statements.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A wall curve has no interior points. -/
theorem IsWallCurve.interior_eq_empty {W : Set S} (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) : interior W = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨e, -, -, heU, het, -, -, -, hwall⟩ :=
    hW.exists_openPartialHomeomorph hE (interior_subset hx) (isOpen_interior.mem_nhds hx)
  have hmem : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈ e.target := by
    rw [het]
    exact mem_univ _
  have h1 := (hwall _ (e.map_target hmem)).1 (interior_subset (heU (e.map_target hmem)))
  rw [e.right_inv hmem] at h1
  simp at h1

/-- The points of the standard ball have norm at most `6`. -/
theorem norm_le_six_of_mem_standardBall {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standardBall) :
    ‖x‖ ≤ 6 := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ k : Fin 3, ‖x k‖ ^ 2 ≤ 6 ^ 2 := by
    have h2 : ∀ k ∈ (Finset.univ : Finset (Fin 3)), ‖x k‖ ^ 2 ≤ 3 ^ 2 := fun k _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
    have h3 := Finset.sum_le_sum h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    norm_num at h3 ⊢
    linarith
  calc Real.sqrt (∑ k : Fin 3, ‖x k‖ ^ 2) ≤ Real.sqrt (6 ^ 2) := Real.sqrt_le_sqrt h1
    _ = 6 := Real.sqrt_sq (by norm_num)

/-- **A smaller ball off the wall.**  Inside the image of the standard ball under an oriented
coordinate ball of the thickened surface there is the image of the standard ball under an affine
contraction `x ↦ x₀ + r • x` no point of which lies over the wall curve `W`. -/
theorem IsOrientedBall.exists_affine_off_wall [T2Space S] {o : Manifold.Orientation I S}
    {W : Set S} (hW : IsWallCurve I W) (hE : Module.finrank ℝ E = 2)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ r ≤ 1 / 3 ∧ (∀ k, |x₀ k| ≤ 2) ∧
      ∀ x ∈ standardBall, (φ (x₀ + r • x)).1 ∉ W := by
  obtain ⟨hφs, hφo, -⟩ := hφ
  have : CompleteSpace (E × ℝ) := FiniteDimensional.complete ℝ _
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ φ := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hφs y) (by
        obtain ⟨B, hB, -⟩ := hφo x
        have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) φ x) = ⇑B :=
          funext fun v => (hB v).symm
        rw [this]
        exact B.bijective)
  -- a point of the ball of radius `2` which does not lie over the wall
  obtain ⟨x₀, hx₀, hx₀W⟩ : ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2,
      (φ x₀).1 ∉ W := by
    by_contra hcon
    push Not at hcon
    have hopen : IsOpen (Prod.fst '' (φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)) :=
      isOpenMap_fst _ (hloc.isOpenMap _ Metric.isOpen_ball)
    have hsub : Prod.fst '' (φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) ⊆ interior W :=
      interior_maximal (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact hcon x hx) hopen
    rw [hW.interior_eq_empty hE] at hsub
    exact hsub ⟨_, ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩, rfl⟩
  -- a small ball about it which does not lie over the wall
  have hU : IsOpen ((fun x => (φ x).1) ⁻¹' Wᶜ) :=
    hW.isClosed.isOpen_compl.preimage (continuous_fst.comp hφs.continuous)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀W
  refine ⟨x₀, min (1 / 3) (δ / 12), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun k => ?_, fun x hx => ?_⟩
  · have h1 : ‖x₀ k‖ ≤ ‖x₀‖ := PiLp.norm_apply_le x₀ k
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖x₀‖ < 2 := by simpa using hx₀
    linarith
  · refine hδU ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_min (by norm_num) (by positivity))]
    have h1 := norm_le_six_of_mem_standardBall hx
    have h2 : min (1 / 3) (δ / 12) ≤ δ / 12 := min_le_right _ _
    have h3 : min (1 / 3) (δ / 12) * ‖x‖ ≤ δ / 12 * 6 :=
      mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The bands of a boundary tangle made thinner along the smooth path of widths from `1` to `w`
form a smooth deformation of bands. -/
theorem IsTangleParam.isSmoothBandDeformation_widthPath {X : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) (fun u => Skein.thinBand (KRel.widthPath w u) c)
      fun u => Skein.thinBand (KRel.widthPath w u) a := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, KRel.widthPath w p.1 * p.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (((KRel.contDiff_widthPath w).comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
  have hfun : ∀ {M : Type _} {k : ℕ} (b : Fin k → ℝ × ℝ → M) (i : Fin k),
      (fun p : ℝ × ℝ × ℝ => Skein.thinBand (KRel.widthPath w p.1) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, KRel.widthPath w p.1 * p.2.2) := by
    intro M k b i
    funext p
    simp [Skein.thinBand, widthAffine]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [hfun c i]
    exact (h.1.1.1 i).comp hφ.contMDiff
  · rw [hfun a j]
    refine (h.1.2.1 j).comp hφ.contMDiff.contMDiffOn ?_
    rintro ⟨u, t, s⟩ ⟨-, hp⟩
    have := KRel.widthAffine_mem_bandRect (KRel.widthPath_pos hw hw1 u)
      (KRel.widthPath_le_one hw1 u) hp
    rwa [widthAffine_apply, zero_add] at this

namespace KRel

open StatedTangle

/-- **Transverse representatives relative to a closed set off the wall.**  Let `K` be a closed
subset of the thickened surface all of whose points lie over the boundary or over a closed set
`Q` which does not meet the wall `W`, a set which does not meet the boundary; and let `T` be a
stated tangle which does not meet `K`.  Suppose that isotopy is an equivalence relation,
that every germ of a tangle is carried to good position by the end of a smooth family of
diffeomorphisms of the thickened surface which fix the points over `Q` and over the boundary,
and that germs in good position have vertical realisations.  Then `T` is isotopic
to a stated tangle `T₁` transverse to the wall which does not meet `K`.  Moreover, let a stated
tangle, the *spectator*, lie inside `K`, and let `K` contain every point over the boundary
which has the height of a boundary point of the spectator over the same component of the
boundary.  Then the union of `T` with the spectator is isotopic to the union of `T₁` with it,
which is transverse to the wall.

The isotopies are: the bands are made thin; the thin bands follow the family of diffeomorphisms;
they follow the homotopy of the framing of the realisation.  The spectator does not move, and
thin bands stay off `K` because their cores do; so they never meet the spectator, and none of
their ends has the height of one of its ends over the same component of the boundary. -/
theorem exists_isWallTransverse_rel_of [T2Space S] (o : Manifold.Orientation I S) {W : Set S}
    (hWb : Disjoint W (I.boundary S))
    (heqv : Equivalence (IsotopicB (I := I) (X := I.boundary S) (L := ℤˣ)))
    (hjunc : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → ∀ {Q : Set S}, IsClosed Q → Disjoint Q W →
      ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧
        (∀ x, Ψ 0 x = x) ∧ (∀ v x, x.1 ∈ Q ∪ I.boundary S → Ψ v x = x) ∧
        IsCoreGood o W (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q)))
    (hfrm : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    {T : StatedSurfaceTangle I S} {K : Set (S × ℝ)} (hK : IsClosed K)
    (hTK : Disjoint T.1.1 K) {Q : Set S} (hQ : IsClosed Q) (hQW : Disjoint Q W)
    (hKQ : ∀ x ∈ K, x.1 ∈ Q ∪ I.boundary S) :
    ∃ T₁ : StatedSurfaceTangle I S, T₁.IsWallTransverse W ∧ T.IsotopicB T₁ ∧
      Disjoint T₁.1.1 K ∧
      ∀ {k k' : ℕ} (sc : Fin k → ℝ × ℝ → S × ℝ) (sa : Fin k' → ℝ × ℝ → S × ℝ)
        (τ : Fin k' → Bool → ℤˣ), IsTangleParam I (I.boundary S) sc sa →
        bandSystemSet sc sa ⊆ K →
        (∀ q ∈ bandSystemSet sc sa, q.1 ∈ I.boundary S → ∀ p : S × ℝ, p.1 ∈ I.boundary S →
          connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 →
          p.2 = q.2 → p ∈ K) →
        ∀ T' : StatedSurfaceTangle I S,
        T'.1 = (T.1.1 ∪ bandSystemSet sc sa, fun l => T.1.2 l ∪ bandEnds sa τ l) →
        ∃ T₁' : StatedSurfaceTangle I S,
          T₁'.1 = (T₁.1.1 ∪ bandSystemSet sc sa, fun l => T₁.1.2 l ∪ bandEnds sa τ l) ∧
          T'.IsotopicB T₁' ∧ T₁'.IsWallTransverse W := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- a parametrisation of `T` and its germ
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  have hg₀ : IsTangleGerm I (I.boundary S) c (clampArc a) := h.isTangleGerm_clampArc
  have hcoreT : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c (clampArc a) k s ∈ T.1.1 := by
    rintro (i | j) s hs
    · rw [hB]
      exact Or.inl ⟨i, s, 0, by simp, rfl⟩
    · rw [hB, core_inr, clampArc_zero]
      exact Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, ⟨by norm_num, zero_le_one⟩⟩, rfl⟩)
  -- the family of diffeomorphisms which carries the germ to good position
  obtain ⟨Ψ, hΨ, hΨ0, hfix, hgood⟩ := hjunc hg₀ hQ hQW
  have hF₁ := hg₀.isTangleGermFamily_diffeomorph hΨ fun v x hx => hfix v x (Or.inr hx)
  set C₁ : ℝ → Fin n → ℝ × ℝ → S × ℝ := fun v i q => Ψ v (c i q) with hC₁
  set A₁ : ℝ → Fin m → ℝ × ℝ → S × ℝ := fun v j q => Ψ v (clampArc a j q) with hA₁
  have hC₁0 : C₁ 0 = c := by
    funext i q
    exact hΨ0 _
  have hA₁0 : A₁ 0 = clampArc a := by
    funext j q
    exact hΨ0 _
  have hmiss₁ : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core (C₁ v) (A₁ v) k s ∉ K := by
    intro v _ k s hs hmem
    have hcore : core (C₁ v) (A₁ v) k s = Ψ v (core c (clampArc a) k s) := by
      cases k <;> rfl
    rw [hcore] at hmem
    have hfixed : Ψ v (Ψ v (core c (clampArc a) k s)) = Ψ v (core c (clampArc a) k s) :=
      hfix v _ (hKQ _ hmem)
    rw [(Ψ v).injective hfixed] at hmem
    exact disjoint_left.1 hTK (hcoreT k s hs) hmem
  -- the vertical realisation of the germ in good position
  obtain ⟨T₀, c', a', w₀, hw₀, ⟨C₂, A₂, hF₂, hC20, hA20, hC21, hA21, hsame⟩, -, hT₀, hvc, hva,
    hheight⟩ := hfrm (hF₁.isTangleGerm h1) hgood σ
  rw [hT₀] at hheight
  have hmiss₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core (C₂ u) (A₂ u) k s ∉ K := by
    intro u hu k s hs
    rw [hsame u hu k s hs]
    exact hmiss₁ 1 h1 k s hs
  -- one width for everything
  obtain ⟨δ₁, hδ₁, hpar₁⟩ := hF₁.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨δ₂, hδ₂, hpar₂⟩ := hF₂.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨ε₁, hε₁, hoff₁⟩ := hF₁.exists_pos_forall_disjoint_thinBand hK hmiss₁
  obtain ⟨ε₂, hε₂, hoff₂⟩ := hF₂.exists_pos_forall_disjoint_thinBand hK hmiss₂
  obtain ⟨w, hw, hw2, hwδ₁, hwδ₂, hwε₁, hwε₂, hww₀⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ w ≤ δ₁ ∧
      w ≤ δ₂ ∧ w ≤ ε₁ ∧ w ≤ ε₂ ∧ w ≤ w₀ := by
    refine ⟨min (1 / 2) (min (min δ₁ δ₂) (min (min ε₁ ε₂) w₀)), ?_, min_le_left _ _, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact lt_min (by norm_num) (lt_min (lt_min hδ₁ hδ₂) (lt_min (lt_min hε₁ hε₂) hw₀))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hw1 : w ≤ 1 := hw2.trans (by norm_num)
  -- the thin bands of the realisation
  have hthin : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → S × ℝ),
      thinBand (w / w₀) (thinBand w₀ b) = thinBand w b := fun b => by
    rw [thinBand_thinBand, mul_div_cancel₀ w hw₀.ne']
  have hp : IsTangleParam I (I.boundary S) (thinBand w c') (thinBand w a') := by
    have := hpar₂ 1 h1 w hw hwδ₂
    rwa [hC21, hA21] at this
  have hoffT₁ : Disjoint (bandSystemSet (thinBand w c') (thinBand w a')) K := by
    have := hoff₂ 1 h1 w hw hwε₂
    rwa [hC21, hA21] at this
  have hcongr : ∀ j, ∀ p ∈ bandRect, thinBand w (clampArc a) j p = thinBand w a j p :=
    fun j p hp => thinBand_clampArc a hw hw2 j hp.2
  have hclamp : bandSystemSet (thinBand w c) (thinBand w (clampArc a)) =
      bandSystemSet (thinBand w c) (thinBand w a) := by
    rw [bandSystemSet, bandSystemSet, arcBandSet_congr hcongr]
  -- the chain of isotopies, with a tangle inside `K` standing by
  have chain : ∀ {k k' : ℕ} (sc : Fin k → ℝ × ℝ → S × ℝ) (sa : Fin k' → ℝ × ℝ → S × ℝ)
      (τ : Fin k' → Bool → ℤˣ), IsTangleParam I (I.boundary S) sc sa →
      bandSystemSet sc sa ⊆ K →
      (∀ q ∈ bandSystemSet sc sa, q.1 ∈ I.boundary S → ∀ p : S × ℝ, p.1 ∈ I.boundary S →
        connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 →
        p.2 = q.2 → p ∈ K) →
      ∀ T' : StatedSurfaceTangle I S,
      T'.1 = (T.1.1 ∪ bandSystemSet sc sa, fun l => T.1.2 l ∪ bandEnds sa τ l) →
      ∃ T₁' : StatedSurfaceTangle I S,
        T₁'.1 = (bandSystemSet (thinBand w c') (thinBand w a') ∪ bandSystemSet sc sa,
          fun l => bandEnds (thinBand w a') σ l ∪ bandEnds sa τ l) ∧
        T'.IsotopicB T₁' ∧ T₁'.IsWallTransverse W := by
    intro k k' sc sa τ hs hsK hsE T' hT'
    have hsW : ∀ x ∈ bandSystemSet sc sa, x.1 ∉ W := fun x hx hxW =>
      (hKQ x (hsK hx)).elim (fun hxQ => disjoint_left.1 hQW hxQ hxW)
        fun hxb => disjoint_left.1 hWb hxW hxb
    -- a tangle off `K` and the spectator form a tangle
    have happ : ∀ {b : Fin n → ℝ × ℝ → S × ℝ} {d : Fin m → ℝ × ℝ → S × ℝ},
        IsTangleParam I (I.boundary S) b d → Disjoint (bandSystemSet b d) K →
        IsTangleParam I (I.boundary S) (Fin.append b sc) (Fin.append d sa) := by
      intro b d hbd hoff
      refine TangleStack.isTangleParam_append_of_ends hbd hs (hoff.mono_right hsK)
        fun p hp q hq hpb hqb hpq hh => ?_
      rw [TangleStack.mem_boundary_prod_real_iff] at hpb hqb
      exact disjoint_left.1 hoff hp (hsE q hq hqb p hpb hpq hh)
    have hstate : ∀ d : Fin m → ℝ × ℝ → S × ℝ, bandEnds (Fin.append d sa) (Fin.append σ τ) =
        fun l => bandEnds d σ l ∪ bandEnds sa τ l := fun d =>
      funext fun l => TangleStack.bandEnds_append _ _ σ τ l
    have hconst := TangleStack.isSmoothBandDeformation_const hs.1
    -- the tangle params with the spectator beside them
    have hparW : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S)
        (Fin.append (thinBand (widthPath w u) c) sc)
        (Fin.append (thinBand (widthPath w u) a) sa) := fun u _ =>
      happ (h.thinBand (widthPath_pos hw hw1 u) (widthPath_le_one hw1 u))
        ((hB ▸ hTK).mono_left
          (bandSystemSet_thinBand_subset (widthPath_pos hw hw1 u) (widthPath_le_one hw1 u) c a))
    have hpar₁' : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S)
        (Fin.append (thinBand w (C₁ u)) sc) (Fin.append (thinBand w (A₁ u)) sa) := fun u hu =>
      happ (hpar₁ u hu w hw hwδ₁) (hoff₁ u hu w hw hwε₁)
    have hpar₂' : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S)
        (Fin.append (thinBand w (C₂ u)) sc) (Fin.append (thinBand w (A₂ u)) sa) := fun u hu =>
      happ (hpar₂ u hu w hw hwδ₂) (hoff₂ u hu w hw hwε₂)
    have hp' : IsTangleParam I (I.boundary S) (Fin.append (thinBand w c') sc)
        (Fin.append (thinBand w a') sa) := happ hp hoffT₁
    -- the width
    have e₁ : T'.IsotopicB (ofParam (hpar₁' 0 h0) (Fin.append σ τ)) := by
      refine ⟨n + k, m + k', fun u => Fin.append (thinBand (widthPath w u) c) sc,
        fun u => Fin.append (thinBand (widthPath w u) a) sa, Fin.append σ τ,
        TangleStack.isSmoothBandDeformation_append (h.isSmoothBandDeformation_widthPath hw hw1)
          hconst, hparW, ?_, ?_⟩
      · simp only [widthPath_zero, thinBand_one]
        rw [hT', hB, he, TangleStack.bandSystemSet_append, hstate]
      · simp only [widthPath_one, ofParam_val]
        rw [hC₁0, hA₁0, TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_append,
          hstate, hstate, hclamp, bandEnds_congr hcongr]
    -- the family of diffeomorphisms
    have e₂ : (ofParam (hpar₁' 0 h0) (Fin.append σ τ)).IsotopicB
        (ofParam (hpar₁' 1 h1) (Fin.append σ τ)) :=
      ⟨n + k, m + k', fun u => Fin.append (thinBand w (C₁ u)) sc,
        fun u => Fin.append (thinBand w (A₁ u)) sa, Fin.append σ τ,
        TangleStack.isSmoothBandDeformation_append
          ⟨fun i => contMDiff_thinBand_family (hF₁.contMDiff i) contDiff_const,
            fun j => contMDiffOn_thinBand_family (hF₁.contMDiffOn j) contDiff_const⟩ hconst,
        hpar₁', rfl, rfl⟩
    -- the homotopy of the framing
    have e₃ : (ofParam (hpar₁' 1 h1) (Fin.append σ τ)).IsotopicB
        (ofParam hp' (Fin.append σ τ)) := by
      refine ⟨n + k, m + k', fun u => Fin.append (thinBand w (C₂ u)) sc,
        fun u => Fin.append (thinBand w (A₂ u)) sa, Fin.append σ τ,
        TangleStack.isSmoothBandDeformation_append
          ⟨fun i => contMDiff_thinBand_family (hF₂.contMDiff i) contDiff_const,
            fun j => contMDiffOn_thinBand_family (hF₂.contMDiffOn j) contDiff_const⟩ hconst,
        hpar₂', ?_, ?_⟩
      · show _ = (bandSystemSet (Fin.append (thinBand w (C₂ 0)) sc)
          (Fin.append (thinBand w (A₂ 0)) sa),
          bandEnds (Fin.append (thinBand w (A₂ 0)) sa) (Fin.append σ τ))
        rw [hC20, hA20]
        rfl
      · show _ = (bandSystemSet (Fin.append (thinBand w (C₂ 1)) sc)
          (Fin.append (thinBand w (A₂ 1)) sa),
          bandEnds (Fin.append (thinBand w (A₂ 1)) sa) (Fin.append σ τ))
        rw [hC21, hA21]
        rfl
    refine ⟨ofParam hp' (Fin.append σ τ), ?_, heqv.trans e₁ (heqv.trans e₂ e₃), ?_⟩
    · rw [ofParam_val, TangleStack.bandSystemSet_append, hstate]
    · have hp'' : IsTangleParam I (I.boundary S)
          (Fin.append (thinBand (w / w₀) (thinBand w₀ c')) sc)
          (Fin.append (thinBand (w / w₀) (thinBand w₀ a')) sa) := by
        rwa [hthin, hthin]
      have key := isWallTransverse_ofParam_append_thinBand (σ := σ) (τ := τ) hvc hva hheight hsW
        (div_pos hw hw₀) ((div_le_one hw₀).2 hww₀) hp''
      have hEq : ofParam hp'' (Fin.append σ τ) = ofParam hp' (Fin.append σ τ) :=
        Subtype.ext (by rw [ofParam_val, ofParam_val, hthin, hthin])
      rwa [hEq] at key
  refine ⟨ofParam hp σ, ?_, ?_, hoffT₁, fun sc sa τ hs hsK hsE T' hT' =>
    chain sc sa τ hs hsK hsE T' hT'⟩
  · have hp'' : IsTangleParam I (I.boundary S) (thinBand (w / w₀) (thinBand w₀ c'))
        (thinBand (w / w₀) (thinBand w₀ a')) := by
      rwa [hthin, hthin]
    have key := isWallTransverse_ofParam_thinBand (σ := σ) hvc hva hheight (div_pos hw hw₀)
      ((div_le_one hw₀).2 hww₀) hp''
    have hEq : ofParam hp'' σ = ofParam hp σ :=
      Subtype.ext (by rw [ofParam_val, ofParam_val, hthin, hthin])
    rwa [hEq] at key
  · -- no tangle standing by
    have hempty : bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ))
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → S × ℝ)) = ∅ := by
      rw [bandSystemSet_fin_zero_right, bandSet_fin_zero]
    obtain ⟨T₁', hT₁', e, -⟩ := chain (fun i : Fin 0 => i.elim0) (fun j : Fin 0 => j.elim0)
      (fun j : Fin 0 => j.elim0) TangleStack.isTangleParam_empty
      (by rw [hempty]; exact empty_subset _) (by rw [hempty]; exact fun q hq => hq.elim) T
      (by simp only [hempty, union_empty, bandEnds_fin_zero])
    have hEq : T₁' = ofParam hp σ :=
      Subtype.ext (by simp only [hT₁', hempty, union_empty, bandEnds_fin_zero, ofParam_val])
    rwa [hEq] at e

end KRel

namespace StatedTangle

open KRel

/-- **Trivial loops off the wall, from three inputs.**  Let `W` be a wall curve of the oriented
surface `S`.  Suppose that isotopy of stated tangles is an equivalence relation, that every germ
of a tangle is carried to good position by the end of a smooth family of diffeomorphisms of the
thickened surface which fix the points over a given closed set off the wall and over the
boundary, and that germs in good position have vertical realisations.  Then a
stated tangle and its union with a trivial loop are isotopic to such a pair whose ball does not
meet `W × ℝ` and whose members are transverse to `W`.

The ball of the loop is first contracted, inside itself, to a ball with no point over the wall;
the loop follows by an isotopy.  Then the tangle is put in transverse position by isotopies
which do not touch the small ball (`Skein.KRel.exists_isWallTransverse_rel_of`). -/
theorem exists_isTrivialLoopUnionOff_of [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    (heqv : Equivalence (IsotopicB (I := I) (X := I.boundary S) (L := ℤˣ)))
    (hjunc : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → ∀ {Q : Set S}, IsClosed Q → Disjoint Q W →
      ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧
        (∀ x, Ψ 0 x = x) ∧ (∀ v x, x.1 ∈ Q ∪ I.boundary S → Ψ v x = x) ∧
        IsCoreGood o W (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q)))
    (hfrm : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    {T T' : StatedSurfaceTangle I S} (h : IsTrivialLoopUnion o T T') :
    ∃ T₁ T₁' : StatedSurfaceTangle I S, IsTrivialLoopUnionOff o W T₁ T₁' ∧
      T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧ T₁.IsWallTransverse W ∧ T₁'.IsWallTransverse W := by
  obtain ⟨φ, hφ, hdisj, hT', hends⟩ := h
  -- the contraction of the ball
  obtain ⟨x₀, r, hr, hr3, hx₀, hoff⟩ := hφ.exists_affine_off_wall hW hE
  set α : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u x => u • x₀ + (1 - u + u * r) • x with hα
  have hl : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u + u * r := fun u hu => by
    have := mul_nonneg hu.1 hr.le
    rcases hu.2.eq_or_lt with rfl | hlt
    · simpa using hr
    · linarith
  have hαball : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ standardBall, α u x ∈ standardBall := by
    intro u hu x hx k
    have h1 : |u * x₀ k| ≤ u * 2 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact mul_le_mul_of_nonneg_left (hx₀ k) hu.1
    have h2 : |(1 - u + u * r) * x k| ≤ (1 - u + u * r) * 3 := by
      rw [abs_mul, abs_of_pos (hl u hu)]
      exact mul_le_mul_of_nonneg_left (hx k) (hl u hu).le
    have h3 : α u x k = u * x₀ k + (1 - u + u * r) * x k := by
      simp [hα]
    rw [h3]
    have h4 := abs_add_le (u * x₀ k) ((1 - u + u * r) * x k)
    have h5 : u * r ≤ u * (1 / 3) := mul_le_mul_of_nonneg_left hr3 hu.1
    linarith
  have hball : ∀ u ∈ Icc (0 : ℝ) 1,
      IsOrientedBall (thickenedOrientation o) fun p => φ (α u p) := fun u hu =>
    hφ.comp_affine (u • x₀) (hl u hu) (hφ.2.2.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact hαball u hu x hx))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hα0 : ∀ x, α 0 x = x := fun x => by simp [hα]
  have hα1 : ∀ x, α 1 x = x₀ + r • x := fun x => by simp [hα]
  -- the loops
  set ℓ : ℝ → Fin 1 → ℝ × ℝ → S × ℝ := fun u _ q => φ (α u (tiltedBand 0 q)) with hℓ
  have hℓband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (ℓ u) := fun u hu =>
    SkeinModule.isBandFamily_comp_tiltedBand (hball u hu) 0
  have hℓset : ∀ u, bandSet (ℓ u) = (fun p => φ (α u p)) '' standardAnnulus := fun u => by
    rw [← bandSet_tiltedBand_zero]
    exact bandSet_comp (fun p => φ (α u p)) fun _ : Fin 1 => tiltedBand 0
  have hℓsub : ∀ u ∈ Icc (0 : ℝ) 1, bandSet (ℓ u) ⊆ φ '' standardBall := by
    rintro u hu _ ⟨-, s, t, ht, rfl⟩
    exact mem_image_of_mem φ (hαball u hu _ (tiltedBand_mem_standardBall 0 ht))
  have hℓs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => ℓ p.1 i p.2 := fun _ =>
    hφ.1.comp (ContDiff.contMDiff (f := fun p : ℝ × ℝ × ℝ =>
      p.1 • x₀ + (1 - p.1 + p.1 * r) • tiltedBand 0 p.2)
      ((contDiff_fst.smul contDiff_const).add
        (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).smul
          ((contDiff_tiltedBand_apply 0).comp contDiff_snd))))
  -- the small ball
  set φ' : EuclideanSpace ℝ (Fin 3) → S × ℝ := fun p => φ (x₀ + r • p) with hφ'
  have hφ'ball : IsOrientedBall (thickenedOrientation o) φ' := by
    have := hball 1 h1
    simpa only [hα1] using this
  have hKc : IsCompact (φ' '' standardBall) := isCompact_standardBall.image hφ'ball.1.continuous
  have hKφ : φ' '' standardBall ⊆ φ '' standardBall := by
    rintro _ ⟨x, hx, rfl⟩
    have := hαball 1 h1 x hx
    rw [hα1] at this
    exact mem_image_of_mem φ this
  have hTK : Disjoint T.1.1 (φ' '' standardBall) := (hdisj.mono_left hKφ).symm
  have hQc : IsCompact (Prod.fst '' (φ' '' standardBall)) := hKc.image continuous_fst
  have hQW : Disjoint (Prod.fst '' (φ' '' standardBall)) W := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hoff x hx
  -- the tangle in transverse position, off the small ball
  obtain ⟨T₁, hT₁W, e₁, hT₁K, hspec⟩ := exists_isWallTransverse_rel_of o hW.disjoint_boundary
    heqv hjunc hfrm hKc.isClosed hTK hQc.isClosed hQW fun x hx => Or.inl (mem_image_of_mem _ hx)
  -- the union of `T` with the small loop
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  have hparℓ : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (Fin.append c (ℓ u)) a :=
    fun u hu => hpar.append_closed (hℓband u hu)
      ((hB ▸ hdisj.symm).mono_right (hℓsub u hu))
  have hℓ1 : ℓ 1 = fun _ q => φ' (tiltedBand 0 q) := by
    funext i q
    show φ (α 1 (tiltedBand 0 q)) = φ (x₀ + r • tiltedBand 0 q)
    rw [hα1]
  have hℓ1set : bandSet (ℓ 1) = φ' '' standardAnnulus := by
    rw [hℓset 1]
    exact image_congr fun x _ => by rw [hα1]
  have hℓ1K : bandSet (ℓ 1) ⊆ φ' '' standardBall := by
    rw [hℓ1set]
    refine image_mono fun x hx => ?_
    rw [← bandSet_tiltedBand_zero] at hx
    obtain ⟨-, s, t, ht, rfl⟩ := hx
    exact tiltedBand_mem_standardBall 0 ht
  have hℓ1sys : bandSystemSet (ℓ 1) (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → S × ℝ)) =
      bandSet (ℓ 1) := bandSystemSet_fin_zero_right _ _
  obtain ⟨T₁', hT₁', e₂, hT₁'W⟩ := hspec (ℓ 1) (fun j : Fin 0 => j.elim0)
    (fun j : Fin 0 => j.elim0) (isTangleParam_of_isBandFamily (hℓband 1 h1) _)
    (by rw [hℓ1sys]; exact hℓ1K)
    (fun q hq hqb => by
      rw [hℓ1sys] at hq
      obtain ⟨i, s, t, ht, rfl⟩ := hq
      rw [← TangleStack.mem_boundary_prod_real_iff] at hqb
      exact absurd hqb (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        ((hℓband 1 h1).2.2.2.2 i s t ht)))
    (ofParam (hparℓ 1 h1) σ) (by
      simp only [ofParam_val, bandSystemSet_append_closed, hB, he, hℓ1sys, bandEnds_fin_zero,
        union_empty])
  -- the contraction of the loop is an isotopy
  have e₀ : T'.IsotopicB (ofParam (hparℓ 1 h1) σ) := by
    refine ⟨n + 1, m, fun u => Fin.append c (ℓ u), fun _ => a, σ,
      IsSmoothBandDeformation.append_closed (TangleStack.isSmoothBandDeformation_const hpar.1) hℓs,
      hparℓ, ?_, rfl⟩
    refine Prod.ext ?_ (hends.trans he)
    show T'.1.1 = bandSystemSet (Fin.append c (ℓ 0)) a
    rw [hT', bandSystemSet_append_closed, hB, hℓset 0]
    exact congrArg _ (image_congr fun x _ => by rw [hα0])
  refine ⟨T₁, T₁', ⟨φ', hφ'ball, ?_, hT₁K.symm, ?_, ?_⟩, e₁, heqv.trans e₀ e₂, hT₁W, hT₁'W⟩
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxW
    exact hoff x hx hxW
  · rw [hT₁', hℓ1sys, hℓ1set]
  · simp only [hT₁', bandEnds_fin_zero, union_empty]

end StatedTangle

end Skein
