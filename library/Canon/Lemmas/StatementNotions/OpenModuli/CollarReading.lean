/-
A loop of diffeomorphisms of a surface, read in the collar of a boundary circle.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.StableMappingClass.EarleEells.Move

/-!
# Families of diffeomorphisms near a boundary circle

A move of a surface which is the identity for large parameters preserves each boundary circle. Read
in a collar `[0, ∞) × S¹` of the circle, it maps short half lines to the collar, its level maps are
immersions and the height of its inverse increases along half lines, below one height for all
parameters.

## Main results

* `StatementNotions.OpenModuli.exists_collar_strip`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]

/-- A self-map of a product with injective differential which carries a slice into a slice induces
an immersion of the slice, and its first coordinate with the old second one is an immersion. -/
theorem injective_mfderiv_of_slice {h : X × Y → X × Y} {q₀ : X × Y} {x₁ : X}
    (hh : MDifferentiableAt (I.prod J) (I.prod J) h q₀)
    (hinj : Injective (mfderiv (I.prod J) (I.prod J) h q₀))
    (hfix : ∀ y, (h (q₀.1, y)).1 = x₁) :
    Injective (mfderiv J J (fun y => (h (q₀.1, y)).2) q₀.2) ∧
      Injective (mfderiv (I.prod J) (I.prod J) (fun q : X × Y => ((h q).1, q.2)) q₀) := by
  set D : E × F →L[ℝ] E × F := mfderiv (I.prod J) (I.prod J) h q₀ with hDdef
  set A : F →L[ℝ] F := mfderiv J J (fun y => (h (q₀.1, y)).2) q₀.2 with hA
  have hι : MDifferentiableAt J (I.prod J) (fun y : Y => (q₀.1, y)) q₀.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hh' : MDifferentiableAt (I.prod J) (I.prod J) h ((fun y : Y => (q₀.1, y)) q₀.2) := hh
  have hβ : MDifferentiableAt J J (fun y => (h (q₀.1, y)).2) q₀.2 :=
    mdifferentiableAt_snd.comp q₀.2 (hh'.comp q₀.2 hι)
  have h1 : mfderiv J (I.prod J) (fun y : Y => h (q₀.1, y)) q₀.2 =
      (mfderiv (I.prod J) (I.prod J) h q₀).comp
        (mfderiv J (I.prod J) (fun y : Y => (q₀.1, y)) q₀.2) :=
    mfderiv_comp q₀.2 hh' hι
  have h2 : (fun y : Y => h (q₀.1, y)) = fun y : Y => (x₁, (h (q₀.1, y)).2) :=
    funext fun y => Prod.ext (hfix y) rfl
  have h3 : mfderiv J (I.prod J) (fun y : Y => (x₁, (h (q₀.1, y)).2)) q₀.2 =
      (mfderiv J I (fun _ : Y => x₁) q₀.2).prod (mfderiv J J (fun y => (h (q₀.1, y)).2) q₀.2) :=
    mfderiv_prodMk mdifferentiableAt_const hβ
  rw [h2, h3, mfderiv_prod_right, mfderiv_const] at h1
  have hslice : ∀ w : F, D (0, w) = (0, A w) := fun w => (DFunLike.congr_fun h1 w).symm
  have hAinj : Injective A := (injective_iff_map_eq_zero A).2 fun w hw => by
    have h4 : ((0 : E), w) = 0 :=
      (injective_iff_map_eq_zero D).1 hinj _ ((hslice w).trans (by rw [hw]; rfl))
    exact congrArg Prod.snd h4
  refine ⟨hAinj, ?_⟩
  have hAsurj : Surjective A := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hAinj
  have hD : HasMFDerivAt (I.prod J) (I.prod J) (fun q : X × Y => ((h q).1, q.2)) q₀
      (((ContinuousLinearMap.fst ℝ E F).comp D).prod (ContinuousLinearMap.snd ℝ E F)) :=
    ((hasMFDerivAt_fst (I := I) (I' := J) (h q₀)).comp q₀ hh.hasMFDerivAt).prodMk
      (hasMFDerivAt_snd q₀)
  rw [hD.mfderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv1 : (D v).1 = 0 := congrArg Prod.fst hv
  have hv2 : v.2 = 0 := congrArg Prod.snd hv
  obtain ⟨w, hw⟩ := hAsurj (D v).2
  have h4 : v = (0, w) := hinj ((Prod.ext hv1 hw.symm : D v = (0, A w)).trans (hslice w).symm)
  exact Prod.ext (by rw [h4]; rfl) hv2

/-- The points at which the members of a smooth family of self-maps are immersions are inner. -/
theorem eventually_injective_mfderiv_slice [FiniteDimensional ℝ E] [IsManifold I 1 X]
    [IsManifold J 1 Y] {k : X × Y → Y} {w₀ : X × Y} (hk : ContMDiffAt (I.prod J) J ∞ k w₀)
    (h : Injective (mfderiv J J (fun y => k (w₀.1, y)) w₀.2)) :
    ∀ᶠ w in 𝓝 w₀, Injective (mfderiv J J (fun y => k (w.1, y)) w.2) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hk1 : ContMDiffAt (I.prod J) J 1 k w₀ := hk.of_le (by simp)
  have hg : ∀ w, ContMDiffAt (I.prod J) J 1 k w →
      ContMDiffAt (I.prod J) (I.prod J) 1 (fun w : X × Y => (w.1, k w)) w := fun w hw =>
    contMDiffAt_fst.prodMk hw
  filter_upwards [eventually_bijective_mfderiv (hg _ hk1) (bijective_mfderiv_of_injective
    ((injective_mfderiv_iff_of_fst_eq ((hg _ hk1).mdifferentiableAt one_ne_zero)
      fun _ => rfl).2 h)), (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hk1] with w hw hw'
  exact (injective_mfderiv_iff_of_fst_eq ((hg _ hw').mdifferentiableAt one_ne_zero)
    fun _ => rfl).1 hw.1

end Slice

/-- An open set of points of a family of collars which contains the end, and everything for large
parameters, contains a strip of one height. -/
theorem exists_uniform_strip {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {N : Type*} [TopologicalSpace N] [CompactSpace N]
    {O : Set (P × (EuclideanHalfSpace 1 × N))} (hO : IsOpen O)
    (h0 : ∀ p y, (p, (halfLineMk 0, y)) ∈ O) {R : ℝ} (hR : ∀ p z, R ≤ ‖p‖ → (p, z) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p (z : EuclideanHalfSpace 1 × N), halfLineCoord z.1 < δ → (p, z) ∈ O := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have : CompactSpace (Metric.closedBall (0 : P) R) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, h⟩ := exists_forall_halfLineCoord_lt_mem
    (N := Metric.closedBall (0 : P) R × N)
    (O := (fun q : EuclideanHalfSpace 1 × (Metric.closedBall (0 : P) R × N) =>
      ((q.2.1 : P), (q.1, q.2.2))) ⁻¹' O) (hO.preimage (by fun_prop)) fun x => h0 _ _
  refine ⟨δ, hδ, fun p z hz => ?_⟩
  by_cases hp : ‖p‖ ≤ R
  · exact h (z.1, (⟨p, by simpa using hp⟩, z.2)) hz
  · exact hR p z (not_le.1 hp).le

section Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z] [Nonempty Z] {c : Z → S}

/-- A family of self-maps of a manifold, read in an injective parametrisation of a part of it. -/
def reading (c : Z → S) (k : P × S → S) (w : P × Z) : Z := invFunOn c univ (k (w.1, c w.2))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace S] [TopologicalSpace Z] in
/-- The defining property of the reading. -/
theorem apply_reading {k : P × S → S} {w : P × Z} (h : k (w.1, c w.2) ∈ range c) :
    c (reading c k w) = k (w.1, c w.2) := by
  obtain ⟨z, hz⟩ := h
  exact invFunOn_eq ⟨z, mem_univ z, hz⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace S] [TopologicalSpace Z] in
/-- The reading of a point that goes to a given point. -/
theorem reading_eq (hinj : Injective c) {k : P × S → S} {w : P × Z} {z : Z}
    (h : k (w.1, c w.2) = c z) : reading c k w = z :=
  hinj ((apply_reading ⟨z, h.symm⟩).trans h)

/-- The reading of a smooth family is smooth where it stays in the part. -/
theorem contMDiffAt_reading (hc : IsLocalDiffeomorph J I ∞ c) (hinj : Injective c)
    {k : P × S → S} (hk : ContMDiff (𝓘(ℝ, P).prod I) I ∞ k) {w : P × Z}
    (h : k (w.1, c w.2) ∈ range c) : ContMDiffAt (𝓘(ℝ, P).prod J) J ∞ (reading c k) w := by
  obtain ⟨z, hz⟩ := h
  have h1 : ContMDiffAt I J ∞ (invFunOn c univ) (k (w.1, c w.2)) := by
    rw [← hz]
    exact (isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ z) (hc z)).contMDiffAt
  exact h1.comp w ((hk.comp (contMDiff_fst.prodMk (hc.contMDiff.comp contMDiff_snd))).contMDiffAt)

/-- The member of a move, as a diffeomorphism. -/
def member (f : Move I P S) (p : P) : S ≃ₘ^∞⟮I, I⟯ S where
  toFun x := f.toFun (p, x)
  invFun x := f.invFun (p, x)
  left_inv := f.left_inv p
  right_inv := f.right_inv p
  contMDiff_toFun := f.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := f.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id)

/-- The members of a move are read as local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_reading (hc : IsLocalDiffeomorph J I ∞ c) (hinj : Injective c)
    (f : Move I P S) {w : P × Z} (h : f.toFun (w.1, c w.2) ∈ range c) :
    IsLocalDiffeomorphAt J J ∞ (fun z => reading c f.toFun (w.1, z)) w.2 := by
  refine isLocalDiffeomorphAt_of_comp_left hinj (hc _) ?_
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp I S (hc w.2) ((member f w.1).isLocalDiffeomorph (c w.2))) ?_
  have hcont : Continuous fun z => f.toFun (w.1, c z) :=
    f.contMDiff_toFun.continuous.comp (continuous_const.prodMk hc.contMDiff.continuous)
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hc.isOpen_range.mem_nhds h)] with z hz
  exact (apply_reading (w := (w.1, z)) hz).symm

end Reading

/-- The half-open cylinder is connected. -/
theorem preconnectedSpace_cylinder : PreconnectedSpace (EuclideanHalfSpace 1 × Circle) :=
  DenseRange.preconnectedSpace (f := fun p : ℝ × ℝ => (halfLineMk p.1, Circle.exp p.2))
    (Surjective.denseRange fun z => by
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective z.2
      exact ⟨(halfLineCoord z.1, θ), Prod.ext (halfLineMk_coord _) hθ⟩)
    ((continuous_halfLineMk.comp continuous_fst).prodMk (Circle.exp.continuous.comp continuous_snd))

/-- What holds near a point of the end of the half-open cylinder holds on the half lines below the
points near it. -/
theorem eventually_forall_le {p : EuclideanHalfSpace 1 × Circle → Prop} {y : Circle}
    (h : ∀ᶠ z in 𝓝 (halfLineMk 0, y), p z) : ∀ᶠ z in 𝓝 ((halfLineMk 0, y) :
      EuclideanHalfSpace 1 × Circle), ∀ t, halfLineCoord t ≤ halfLineCoord z.1 → p (t, z.2) := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (continuous_halfLineMk.continuousAt hu)
  filter_upwards [prod_mem_nhds ((isOpen_lt continuous_halfLineCoord continuous_const).mem_nhds
    ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hη)) hv] with z hz t ht
  refine huv ⟨?_, hz.2⟩
  have h2 := hball (show halfLineCoord t ∈ Metric.ball (0 : ℝ) η by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (halfLineCoord_nonneg t)]
    exact lt_of_le_of_lt ht hz.1)
  rwa [mem_preimage, halfLineMk_coord] at h2

/-- The boundary points of the half-open cylinder are those of its end. -/
theorem isBoundaryPoint_cylinder_iff (z : EuclideanHalfSpace 1 × Circle) :
    ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint z ↔ halfLineCoord z.1 = 0 := by
  have h1 : ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint z ↔ (𝓡∂ 1).IsBoundaryPoint z.1 := by
    change z ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle) ↔ _
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  rw [h1, ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

section Circle

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {c : EuclideanHalfSpace 1 × Circle → S}

/-- The end of a collar consists of boundary points. -/
theorem isBoundaryPoint_end (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (y : Circle) :
    (𝓡∂ 2).IsBoundaryPoint (c (halfLineMk 0, y)) :=
  ((hc _).isBoundaryPoint_iff (by simp)).1
    ((isBoundaryPoint_cylinder_iff _).2 (halfLineCoord_mk_of_nonneg le_rfl))

/-- A path of boundary points that meets a boundary circle stays in it. -/
theorem exists_eq_end [T2Space S] (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c)
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {k : T → S} (hk : Continuous k)
    (hb : ∀ t, (𝓡∂ 2).IsBoundaryPoint (k t)) {t₀ : T} {y : Circle}
    (h0 : k t₀ = c (halfLineMk 0, y)) (t : T) : ∃ y', k t = c (halfLineMk 0, y') := by
  set C : Set S := range fun y : Circle => c (halfLineMk 0, y) with hC
  have hCc : IsClosed C := (isCompact_range
    (hc.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))).isClosed
  have hopen : IsOpen (k ⁻¹' C) := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    obtain ⟨y', hy'⟩ := ht
    filter_upwards [hk.continuousAt.preimage_mem_nhds
      (hc.isOpen_range.mem_nhds ⟨_, hy'⟩)] with t' ht'
    obtain ⟨z, hz⟩ := ht'
    have h1 : halfLineCoord z.1 = 0 := (isBoundaryPoint_cylinder_iff z).1
      (((hc z).isBoundaryPoint_iff (by simp)).2 (hz ▸ hb t'))
    have h2 : z = (halfLineMk 0, z.2) :=
      Prod.ext (halfLine_ext (h1.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)) rfl
    exact ⟨z.2, (congrArg c h2.symm).trans hz⟩
  have huniv : k ⁻¹' C = univ := IsClopen.eq_univ ⟨hCc.preimage hk, hopen⟩ ⟨t₀, y, h0.symm⟩
  obtain ⟨y', hy'⟩ : t ∈ k ⁻¹' C := huniv ▸ mem_univ t
  exact ⟨y', hy'.symm⟩

/-- A loop of diffeomorphisms preserves every boundary circle. -/
theorem exists_apply_end [Nontrivial P] [T2Space S]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (f : Move (𝓡∂ 2) P S) {R : ℝ}
    (hR : ∀ p x, R ≤ ‖p‖ → f.toFun (p, x) = x) (p : P) (y : Circle) :
    ∃ y', f.toFun (p, c (halfLineMk 0, y)) = c (halfLineMk 0, y') := by
  obtain ⟨p₀, hp₀⟩ := NormedSpace.exists_lt_norm ℝ P R
  refine exists_eq_end hc (k := fun p => f.toFun (p, c (halfLineMk 0, y)))
    (f.contMDiff_toFun.continuous.comp (continuous_id.prodMk continuous_const))
    (fun p => ?_) (hR p₀ _ hp₀.le) p
  exact (((member f p).isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).1
    (isBoundaryPoint_end hc y)

/-- **Normal form near a boundary circle.** Below one height, for all parameters, a family of
diffeomorphisms that preserves the circle and its inverse stay in the collar, the level maps are
immersions and so is the inverse with the circle coordinate kept. -/
theorem exists_collar_strip [FiniteDimensional ℝ P]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (f : Move (𝓡∂ 2) P S) {R : ℝ} (hR : ∀ p x, R ≤ ‖p‖ → f.toFun (p, x) = x)
    (hf : ∀ p y, ∃ y', f.toFun (p, c (halfLineMk 0, y)) = c (halfLineMk 0, y'))
    (hf' : ∀ p y, ∃ y', f.invFun (p, c (halfLineMk 0, y)) = c (halfLineMk 0, y')) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p (z : EuclideanHalfSpace 1 × Circle), halfLineCoord z.1 < δ →
      f.toFun (p, c z) ∈ range c ∧ f.invFun (p, c z) ∈ range c ∧
      Injective (mfderiv (𝓡 1) (𝓡 1) (fun y => (reading c f.toFun (p, (z.1, y))).2) z.2) ∧
      Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
        (fun z => ((reading c f.invFun (p, z)).1, z.2)) z) := by
  have hR' : ∀ p x, R ≤ ‖p‖ → f.symm.toFun (p, x) = x := fun p x hp => by
    conv_lhs => rw [← hR p x hp]
    exact f.left_inv p x
  have hend : ∀ g : Move (𝓡∂ 2) P S,
      (∀ p y, ∃ y', g.toFun (p, c (halfLineMk 0, y)) = c (halfLineMk 0, y')) → ∀ p y,
      g.toFun (p, c (halfLineMk 0, y)) ∈ range c ∧
        (reading c g.toFun (p, (halfLineMk 0, y))).1 = halfLineMk 0 := fun g hg p y => by
    obtain ⟨y', hy'⟩ := hg p y
    exact ⟨⟨_, hy'.symm⟩, congrArg Prod.fst (reading_eq hinj (w := (p, (halfLineMk 0, y))) hy')⟩
  have hcc : Continuous c := hc.contMDiff.continuous
  have hin : ∀ g : Move (𝓡∂ 2) P S,
      IsOpen {w : P × (EuclideanHalfSpace 1 × Circle) | g.toFun (w.1, c w.2) ∈ range c} :=
    fun g => hc.isOpen_range.preimage
      (g.contMDiff_toFun.continuous.comp (continuous_fst.prodMk (hcc.comp continuous_snd)))
  have hinjd : ∀ (g : Move (𝓡∂ 2) P S) {w : P × (EuclideanHalfSpace 1 × Circle)},
      g.toFun (w.1, c w.2) ∈ range c → Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1))
        ((𝓡∂ 1).prod (𝓡 1)) (fun z => reading c g.toFun (w.1, z)) w.2) := fun g w h =>
    ((isLocalDiffeomorphAt_reading hc hinj g h).mfderivToContinuousLinearEquiv (by simp)).injective
  set O : Set (P × (EuclideanHalfSpace 1 × Circle)) := {w |
    f.toFun (w.1, c w.2) ∈ range c ∧ f.symm.toFun (w.1, c w.2) ∈ range c ∧
      Injective (mfderiv (𝓡 1) (𝓡 1) (fun y => (reading c f.toFun (w.1, (w.2.1, y))).2) w.2.2) ∧
      Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
        (fun z => ((reading c f.symm.toFun (w.1, z)).1, z.2)) w.2)} with hOdef
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    have h1 := (hin f).mem_nhds hw.1
    have h2 := (hin f.symm).mem_nhds hw.2.1
    have h3 : ∀ᶠ w' : (P × EuclideanHalfSpace 1) × Circle in 𝓝 ((w.1, w.2.1), w.2.2),
        Injective (mfderiv (𝓡 1) (𝓡 1)
          (fun y => (reading c f.toFun (w'.1.1, (w'.1.2, y))).2) w'.2) := by
      refine eventually_injective_mfderiv_slice (I := 𝓘(ℝ, P).prod (𝓡∂ 1)) (J := 𝓡 1)
        (k := fun w' : (P × EuclideanHalfSpace 1) × Circle =>
          (reading c f.toFun (w'.1.1, (w'.1.2, w'.2))).2) ?_ hw.2.2.1
      exact contMDiffAt_snd.comp _ (ContMDiffAt.comp (g := reading c f.toFun)
        ((w.1, w.2.1), w.2.2)
        (contMDiffAt_reading hc hinj f.contMDiff_toFun (w := (w.1, (w.2.1, w.2.2))) hw.1)
        ((contMDiff_fst.comp contMDiff_fst).prodMk
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt)
    have h4 := eventually_injective_mfderiv_slice (I := 𝓘(ℝ, P)) (J := (𝓡∂ 1).prod (𝓡 1))
      (k := fun w' : P × (EuclideanHalfSpace 1 × Circle) =>
        ((reading c f.symm.toFun w').1, w'.2.2)) (w₀ := w)
      ((contMDiffAt_fst.comp _
        (contMDiffAt_reading hc hinj f.symm.contMDiff_toFun hw.2.1)).prodMk
        (contMDiff_snd.comp contMDiff_snd).contMDiffAt) hw.2.2.2
    have hc3 : Continuous fun w : P × (EuclideanHalfSpace 1 × Circle) => ((w.1, w.2.1), w.2.2) := by
      fun_prop
    filter_upwards [h1, h2, hc3.continuousAt.eventually h3, h4] with w' h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have h0 : ∀ p y, (p, (halfLineMk 0, y)) ∈ O := fun p y =>
    ⟨(hend f hf p y).1, (hend f.symm hf' p y).1,
      (injective_mfderiv_of_slice (h := fun z => reading c f.toFun (p, z))
        (q₀ := (halfLineMk 0, y)) ((isLocalDiffeomorphAt_reading hc hinj f
          (w := (p, (halfLineMk 0, y))) (hend f hf p y).1).mdifferentiableAt (by simp))
        (hinjd f (w := (p, (halfLineMk 0, y))) (hend f hf p y).1)
        fun y => (hend f hf p y).2).1,
      (injective_mfderiv_of_slice (h := fun z => reading c f.symm.toFun (p, z))
        (q₀ := (halfLineMk 0, y)) ((isLocalDiffeomorphAt_reading hc hinj f.symm
          (w := (p, (halfLineMk 0, y))) (hend f.symm hf' p y).1).mdifferentiableAt (by simp))
        (hinjd f.symm (w := (p, (halfLineMk 0, y))) (hend f.symm hf' p y).1)
        fun y => (hend f.symm hf' p y).2).2⟩
  have hfar : ∀ p z, R ≤ ‖p‖ → (p, z) ∈ O := fun p z hp => by
    have h1 : ∀ z, reading c f.toFun (p, z) = z := fun z =>
      reading_eq hinj (w := (p, z)) (hR p _ hp)
    have h2 : ∀ z, reading c f.symm.toFun (p, z) = z := fun z =>
      reading_eq hinj (w := (p, z)) (hR' p _ hp)
    refine ⟨⟨z, (hR p _ hp).symm⟩, ⟨z, (hR' p _ hp).symm⟩, ?_, ?_⟩
    · change Injective (mfderiv (𝓡 1) (𝓡 1) (fun y => (reading c f.toFun (p, (z.1, y))).2) z.2)
      rw [show (fun y => (reading c f.toFun (p, (z.1, y))).2) = id from
        funext fun y => by rw [h1]; rfl, mfderiv_id]
      exact fun _ _ h => h
    · change Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
        (fun z => ((reading c f.symm.toFun (p, z)).1, z.2)) z)
      rw [show (fun z : EuclideanHalfSpace 1 × Circle =>
        ((reading c f.symm.toFun (p, z)).1, z.2)) = id from funext fun z => by rw [h2]; rfl,
        mfderiv_id]
      exact fun _ _ h => h
  obtain ⟨δ, hδ, h⟩ := exists_uniform_strip hO h0 hfar
  exact ⟨δ, hδ, h⟩

end Circle

end StatementNotions.OpenModuli
