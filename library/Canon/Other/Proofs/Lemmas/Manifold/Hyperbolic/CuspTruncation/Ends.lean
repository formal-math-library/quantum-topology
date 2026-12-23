import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTori
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Margin

/-!
# The ends and the core of a horoball truncation

Above a height in the margin each cusp is a product of the torus and a half-line, openly embedded
in the quotient, and the core is what these products leave below the heights of the truncation.

## Main results

* `Canon.IsHoroballTruncationBy.cuspEnd`
* `Canon.IsHoroballTruncationBy.isOpenEmbedding_cuspEnds`
* `Canon.IsHoroballTruncationBy.proj_mem_range_iff`
* `Canon.IsHoroballTruncationBy.exists_isCompact_forall_exists_smul_mem`
-/

noncomputable section

open Set Topology Filter Metric Real
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M]

namespace IsHoroballTruncationBy

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

/-- The projection of hyperbolic space to the quotient. -/
def proj (_ : IsHoroballTruncationBy Γ g h a b j e) (p : UpperHalfSpace3) :
    MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
  Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p

/-- Two points have one image exactly when an element of the group carries one to the other. -/
theorem proj_eq_proj {p q : UpperHalfSpace3} : H.proj p = H.proj q ↔ ∃ γ : Γ, γ • q = p :=
  ⟨fun hpq => MulAction.orbitRel_apply.1 (Quotient.exact' hpq), fun hγ =>
    Quotient.sound' (MulAction.orbitRel_apply.2 hγ)⟩

/-- The projection is continuous. -/
theorem continuous_proj : Continuous H.proj := continuous_quotient_mk'

/-- The projection is open. -/
theorem isOpenMap_proj : IsOpenMap H.proj := isOpenMap_quotient_mk'_mul

/-- The projection is onto. -/
theorem proj_surjective : Function.Surjective H.proj := Quotient.mk''_surjective

/-- The basis `a i`, `b i` as a linear isomorphism of the coordinate plane with `ℂ`. -/
def coordinates (i : ι) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective
    ((LinearMap.fst ℝ ℝ ℝ).smulRight (a i) + (LinearMap.snd ℝ ℝ ℝ).smulRight (b i))
    ⟨fun x y hxy => (H.existsUnique_coordinates i (x.1 * a i + x.2 * b i)).unique rfl
      (by simpa [Complex.real_smul] using hxy),
    fun z => let ⟨x, hx, _⟩ := H.existsUnique_coordinates i z
      ⟨x, by simpa [Complex.real_smul] using hx.symm⟩⟩).toContinuousLinearEquiv

/-- The coordinates in the basis are `s a i + t b i`. -/
theorem coordinates_apply (i : ι) (x : ℝ × ℝ) : H.coordinates i x = x.1 * a i + x.2 * b i := by
  show ((LinearMap.fst ℝ ℝ ℝ).smulRight (a i) + (LinearMap.snd ℝ ℝ ℝ).smulRight (b i)) x = _
  simp [Complex.real_smul]

/-- The points over height `c` in the frame of the cusp `i`, by coordinates. -/
def frame (i : ι) {c : ℝ} (hc : 0 < c) (x : (ℝ × ℝ) × Ioi c) : UpperHalfSpace3 :=
  g i • ⟨H.coordinates i x.1, x.2, hc.trans x.2.2⟩

/-- The height of a frame point in its cusp. -/
theorem height_inv_smul_frame (i : ι) {c : ℝ} (hc : 0 < c) (x : (ℝ × ℝ) × Ioi c) :
    ((g i)⁻¹ • H.frame i hc x).height = x.2 := by
  rw [frame, inv_smul_smul]

/-- The frame is an open embedding onto a horoball. -/
theorem isOpenEmbedding_frame (i : ι) {c : ℝ} (hc : 0 < c) :
    IsOpenEmbedding (H.frame i hc) := by
  have hcont : Continuous (H.frame i hc) :=
    (continuous_const_smul _).comp (UpperHalfSpace3.continuous_mk
      ((H.coordinates i).continuous.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) _)
  have hrange : range (H.frame i hc) = {p | c < ((g i)⁻¹ • p).height} := by
    refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨x, rfl⟩
      show c < ((g i)⁻¹ • H.frame i hc x).height
      rw [height_inv_smul_frame]
      exact x.2.2
    · refine ⟨((H.coordinates i).symm ((g i)⁻¹ • p).base, ⟨_, hp⟩), ?_⟩
      refine MulAction.injective (g i)⁻¹ ?_
      show (g i)⁻¹ • H.frame i hc _ = (g i)⁻¹ • p
      rw [frame, inv_smul_smul]
      exact UpperHalfSpace3.ext ((H.coordinates i).apply_symm_apply _) rfl
  refine ⟨⟨⟨?_⟩, fun x y hxy => ?_⟩, ?_⟩
  · let k : UpperHalfSpace3 → (ℝ × ℝ) × ℝ := fun p =>
      ((H.coordinates i).symm ((g i)⁻¹ • p).base, ((g i)⁻¹ • p).height)
    have hk : Continuous k :=
      ((H.coordinates i).symm.continuous.comp
        (UpperHalfSpace3.continuous_base.comp (continuous_const_smul _))).prodMk
        (continuous_height.comp (continuous_const_smul _))
    refine (IsInducing.of_comp hcont hk ?_).eq_induced
    have : k ∘ H.frame i hc = Prod.map id Subtype.val := by
      funext x
      simp [k, frame]
      rfl
    rw [this]
    exact IsInducing.id.prodMap IsInducing.subtypeVal
  · have h1 := MulAction.injective (g i) hxy
    exact Prod.ext ((H.coordinates i).injective (congrArg UpperHalfSpace3.base h1))
      (Subtype.ext (congrArg UpperHalfSpace3.height h1))
  · rw [hrange]
    exact isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))

/-- Integral shifts of the coordinates are translations in the group. -/
theorem translation_frame (i : ι) {c : ℝ} (hc : 0 < c) (m n : ℤ) (x : (ℝ × ℝ) × Ioi c) :
    H.translation i m n • H.frame i hc x = H.frame i hc (x.1 + ((m : ℝ), (n : ℝ)), x.2) := by
  rw [H.translation_smul, frame, inv_smul_smul]
  refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ ?_)
  · rw [translationMatrix_smul_base]
    simp only [coordinates_apply, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  · rw [translationMatrix_smul_height]

/-- The end of the cusp `i` above height `c`, a torus times a half-line. -/
def cuspEnd (i : ι) {c : ℝ} (hc : 0 < c) (x : Torus × Ioi c) :
    MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
  H.proj (H.frame i hc ((Complex.arg x.1.1 / (2 * π), Complex.arg x.1.2 / (2 * π)), x.2))

/-- The end, lifted to the coordinate plane. -/
theorem cuspEnd_torusExp (i : ι) {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ) (t : Ioi c) :
    H.cuspEnd i hc (Gaussian.torusExp v, t) = H.proj (H.frame i hc (v, t)) := by
  have hv : Gaussian.torusExp (Complex.arg (Gaussian.torusExp v).1 / (2 * π),
      Complex.arg (Gaussian.torusExp v).2 / (2 * π)) = Gaussian.torusExp v := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Gaussian.torusExp, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0), Circle.exp_arg]
  obtain ⟨m, n, hmn⟩ := Gaussian.exists_eq_add_of_torusExp_eq hv
  exact H.proj_eq_proj.2 ⟨H.translation i m n, by rw [H.translation_frame, ← hmn]⟩

/-- Where margins allow, a cusp end is continuous and open. -/
theorem continuous_and_isOpenMap_cuspEnd (i : ι) {c : ℝ} (hc : 0 < c) :
    Continuous (H.cuspEnd i hc) ∧ IsOpenMap (H.cuspEnd i hc) := by
  have hP : IsOpenQuotientMap (Prod.map Gaussian.torusExp (id : Ioi c → Ioi c)) :=
    Gaussian.isOpenQuotientMap_torusExp.prodMap .id
  have he : H.cuspEnd i hc ∘ Prod.map Gaussian.torusExp id = H.proj ∘ H.frame i hc :=
    funext fun x => H.cuspEnd_torusExp i hc x.1 x.2
  constructor
  · rw [← hP.continuous_comp_iff, he]
    exact H.continuous_proj.comp (H.isOpenEmbedding_frame i hc).continuous
  · intro O hO
    rw [← image_preimage_eq O hP.surjective, ← image_comp, he]
    exact (H.isOpenMap_proj.comp (H.isOpenEmbedding_frame i hc).isOpenMap) _
      (hO.preimage hP.continuous)

/-- The torus read at the height of the truncation in its end. -/
theorem apply_torus_eq_cuspEnd (i : ι) {c : ℝ} (hc : 0 < c) (hch : c < h i) (z : Torus) :
    j (e i z) = H.cuspEnd i hc (z, ⟨h i, hch⟩) := by
  obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
  rw [H.cuspEnd_torusExp]
  refine (H.apply_spherePoint i v).trans (congrArg H.proj ?_)
  simp [frame, spherePoint, coordinates_apply]

/-- A margin: horoballs of heights `c i` below those of the truncation meet only along the
lattices. -/
def IsMargin (c : ι → ℝ) : Prop :=
  ∀ i k (γ δ : Γ) (p : UpperHalfSpace3), γ • p ∈ horoball g c i → δ • p ∈ horoball g c k →
    i = k ∧ ∃ m n : ℤ, δ = H.translation i m n * γ

include H in
/-- Some heights below those of the truncation form a margin. -/
theorem exists_isMargin [Finite ι] :
    ∃ c : ι → ℝ, (∀ i, 0 < c i ∧ c i < h i) ∧ H.IsMargin c := by
  obtain ⟨η, hη, hm⟩ := H.exists_margin
  exact ⟨fun i => h i / (1 + η), fun i => ⟨div_pos (H.height_pos i) (by linarith),
    div_lt_self (H.height_pos i) (by linarith)⟩, hm _ fun i =>
      (mul_div_cancel₀ _ (by linarith : (1 : ℝ) + η ≠ 0)).ge⟩

variable {c : ι → ℝ}

/-- Higher horoballs of a margin form one too. -/
theorem IsMargin.mono {H : IsHoroballTruncationBy Γ g h a b j e} (hm : H.IsMargin c)
    {c' : ι → ℝ} (hcc : ∀ i, c i ≤ c' i) : H.IsMargin c' :=
  fun i k γ δ p hp hq => hm i k γ δ p (mem_horoball.2 ((hcc i).trans_lt (mem_horoball.1 hp)))
    (mem_horoball.2 ((hcc k).trans_lt (mem_horoball.1 hq)))

/-- All the ends above a margin, as one map. -/
def cuspEnds (hc : ∀ i, 0 < c i) (x : (i : ι) × (Torus × Ioi (c i))) :
    MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
  H.cuspEnd x.1 (hc x.1) x.2

/-- Above a margin the ends are disjointly and openly embedded. -/
theorem isOpenEmbedding_cuspEnds (hc : ∀ i, 0 < c i) (hm : H.IsMargin c) :
    IsOpenEmbedding (H.cuspEnds hc) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_sigma fun i => (H.continuous_and_isOpenMap_cuspEnd i (hc i)).1) ?_
    (isOpenMap_sigma.2 fun i => (H.continuous_and_isOpenMap_cuspEnd i (hc i)).2)
  rintro ⟨i, z, t⟩ ⟨k, w, u⟩ hxy
  obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
  obtain ⟨v', rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective w
  change H.cuspEnd i _ _ = H.cuspEnd k _ _ at hxy
  rw [H.cuspEnd_torusExp, H.cuspEnd_torusExp] at hxy
  obtain ⟨γ, hγ⟩ := H.proj_eq_proj.1 hxy
  have hk : (1 : Γ) • H.frame k (hc k) (v', u) ∈ horoball g c k := by
    rw [one_smul, mem_horoball, height_inv_smul_frame]
    exact u.2
  have hi : γ • H.frame k (hc k) (v', u) ∈ horoball g c i := by
    rw [hγ, mem_horoball, height_inv_smul_frame]
    exact t.2
  obtain ⟨rfl, m, n, hT⟩ := hm k i 1 γ _ hk hi
  rw [mul_one] at hT
  rw [hT, H.translation_frame] at hγ
  have h1 := (H.isOpenEmbedding_frame k (hc k)).injective hγ
  obtain ⟨h2, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h1
  refine congrArg (Sigma.mk k) (Prod.ext ?_ rfl)
  subst h2
  refine Prod.ext ?_ ?_ <;> simp only [Gaussian.torusExp, Prod.fst_add, Prod.snd_add]
  · exact Circle.exp_eq_exp.2 ⟨m, by ring⟩
  · exact Circle.exp_eq_exp.2 ⟨n, by ring⟩

/-- The ends above heights `c` are the orbits that enter one of these horoballs. -/
theorem proj_mem_range_cuspEnds_iff (hc : ∀ i, 0 < c i) {p : UpperHalfSpace3} :
    H.proj p ∈ range (H.cuspEnds hc) ↔ ∃ i, ∃ γ : Γ, γ • p ∈ horoball g c i := by
  constructor
  · rintro ⟨⟨i, z, t⟩, he⟩
    obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
    change H.cuspEnd i _ _ = _ at he
    rw [H.cuspEnd_torusExp] at he
    obtain ⟨γ, hγ⟩ := H.proj_eq_proj.1 he
    refine ⟨i, γ, ?_⟩
    rw [hγ, mem_horoball, height_inv_smul_frame]
    exact t.2
  · rintro ⟨i, γ, hγ⟩
    rw [mem_horoball] at hγ
    refine ⟨⟨i, Gaussian.torusExp ((H.coordinates i).symm ((g i)⁻¹ • γ • p).base), ⟨_, hγ⟩⟩, ?_⟩
    refine (H.cuspEnd_torusExp i _ _ _).trans (H.proj_eq_proj.2 ⟨γ, ?_⟩)
    refine MulAction.injective (g i)⁻¹ ?_
    show (g i)⁻¹ • γ • p = (g i)⁻¹ • H.frame i (hc i) _
    rw [frame, inv_smul_smul]
    exact UpperHalfSpace3.ext ((H.coordinates i).apply_symm_apply _).symm rfl

/-- A point lies in the core exactly when its orbit misses the open horoballs. -/
theorem proj_mem_range_iff {p : UpperHalfSpace3} :
    H.proj p ∈ range j ↔ ∀ i (γ : Γ), γ • p ∉ horoball g h i := by
  rw [H.range_eq, mem_compl_iff, mem_iUnion, not_exists]
  refine forall_congr' fun i => ⟨fun hn γ hγ => hn ⟨_, hγ, ?_⟩, fun hn ⟨q, hq, hqp⟩ => ?_⟩
  · exact Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)
  · obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' hqp)
    exact hn γ hq

/-- A point is on the `i`-th torus exactly when its orbit reaches that horosphere. -/
theorem proj_mem_image_torus_iff (i : ι) {p : UpperHalfSpace3} :
    H.proj p ∈ j '' range (e i) ↔ ∃ γ : Γ, ((g i)⁻¹ • γ • p).height = h i := by
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, hz⟩
    obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
    obtain ⟨γ, hγ⟩ := H.proj_eq_proj.1 ((H.apply_spherePoint i v).symm.trans hz)
    exact ⟨γ, by rw [hγ, spherePoint, inv_smul_smul]⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨v, hv⟩ := H.exists_eq_spherePoint i hγ
    exact ⟨_, ⟨Gaussian.torusExp v, rfl⟩,
      (H.apply_spherePoint i v).trans (H.proj_eq_proj.2 ⟨γ, hv⟩)⟩

include H in
/-- A compact set meets every orbit of the core. -/
theorem exists_isCompact_forall_exists_smul_mem : ∃ K : Set UpperHalfSpace3, IsCompact K ∧
    ∀ p, H.proj p ∈ range j → ∃ γ : Γ, γ • p ∈ K := by
  have := H.compactSpace
  obtain ⟨t, ht⟩ := (isCompact_range H.isEmbedding.continuous).elim_finite_subcover
    (fun p => H.proj '' ball p 1) (fun p => H.isOpenMap_proj _ isOpen_ball)
    (fun x _ => by
      obtain ⟨p, rfl⟩ := H.proj_surjective x
      exact mem_iUnion.2 ⟨p, _, mem_ball_self one_pos, rfl⟩)
  refine ⟨⋃ p ∈ t, closedBall p 1,
    t.finite_toSet.isCompact_biUnion fun p _ => isCompact_closedBall _ _, fun p hp => ?_⟩
  obtain ⟨x, hx, q, hq, hqp⟩ := mem_iUnion₂.1 (ht hp)
  obtain ⟨γ, rfl⟩ := H.proj_eq_proj.1 hqp
  exact ⟨γ, mem_iUnion₂.2 ⟨x, hx, ball_subset_closedBall hq⟩⟩

/-- Points whose orbit stays below heights `d` have a neighbourhood of such points below `d'`. -/
theorem eventually_forall_height_lt [Finite ι] {d d' : ι → ℝ} (hdd : ∀ i, 0 < d i ∧ d i < d' i)
    {p : UpperHalfSpace3} (hp : ∀ i (γ : Γ), ((g i)⁻¹ • γ • p).height ≤ d i) :
    ∀ᶠ q in 𝓝 p, ∀ i (γ : Γ), ((g i)⁻¹ • γ • q).height < d' i := by
  refine eventually_all.2 fun i => ?_
  have hr : 0 < Real.log (d' i / d i) := Real.log_pos ((one_lt_div (hdd i).1).2 (hdd i).2)
  filter_upwards [ball_mem_nhds p hr] with q hq γ
  refine (height_le_exp_dist ((g i)⁻¹ • γ • p) _).trans_lt ?_
  rw [dist_smul, dist_isometry_smul, dist_comm]
  have hd' : 0 < d' i / d i := div_pos ((hdd i).1.trans (hdd i).2) (hdd i).1
  calc exp (dist q p) * ((g i)⁻¹ • γ • p).height ≤ exp (dist q p) * d i :=
        mul_le_mul_of_nonneg_left (hp i γ) (exp_pos _).le
    _ < d' i / d i * d i := by
        refine mul_lt_mul_of_pos_right ?_ (hdd i).1
        rw [← exp_log hd']
        exact exp_lt_exp.2 hq
    _ = d' i := div_mul_cancel₀ _ (hdd i).1.ne'

end IsHoroballTruncationBy

end Canon

end
