/-
The monotone union of half-space cells.
-/
import Canon.Lemmas.Port.Topology.Shrinking
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The monotone union of half-space cells

Brown's monotone union theorem relative to a boundary plane.  If every compact subset of a space
with a marked subset lies in an open copy of a closed half-space whose bounding plane is what the
copy has of the marked subset, then the whole space is such a copy.  The squeezes of a half-space
are radial about a point of the bounding plane, so they keep the plane.

## Main results

* `Canon.exists_halfSpace_squeeze`: a squeeze of a half-space that keeps its plane.
* `Canon.exists_homeomorph_halfSpace_of_compact_subset_cell`: the monotone union theorem.
-/

noncomputable section

open Set Metric Filter Topology Port

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : F →L[ℝ] ℝ)

/-- A homeomorphism of a half-space equal to the identity near `0` and far from it that keeps the
bounding plane and squeezes the ball of radius `M` into that of radius `ρ`. -/
theorem exists_halfSpace_squeeze {ρ M : ℝ} (hρ : 0 < ρ) (hρM : ρ < M) :
    ∃ h : {x : F // 0 ≤ φ x} ≃ₜ {x : F // 0 ≤ φ x}, (∀ x, φ (h x).1 = 0 ↔ φ x.1 = 0) ∧
      (∀ x, ‖x.1‖ < ρ / 2 → h x = x) ∧ (∀ x, 2 * M ≤ ‖x.1‖ → h x = x) ∧
      ∀ x, ‖x.1‖ ≤ M → ‖(h x).1‖ ≤ ρ := by
  -- the profile is a squeeze of the line
  obtain ⟨a, ha, hfar, hsq⟩ := exists_squeeze (0 : ℝ) hρ hρM
  have ha0 : a 0 = 0 := ha 0 (mem_ball_self (half_pos hρ))
  have hmono : StrictMono a := by
    refine (a.continuous.strictMono_of_inj a.injective).resolve_right fun hanti => ?_
    have h₁ : a (2 * M) = 2 * M := hfar _ (by simp [abs_of_pos (hρ.trans hρM)])
    have h₂ := hanti (by linarith : (0 : ℝ) < 2 * M)
    linarith
  let θ : ℝ → ℝ := fun t => if t ≤ 0 then t else a t
  let θ' : ℝ → ℝ := fun t => if t ≤ 0 then t else a.symm t
  have hsymm : ∀ t, 0 < t → 0 < a.symm t := fun t ht =>
    hmono.lt_iff_lt.1 (by rwa [ha0, a.apply_symm_apply])
  have hlow : ∀ t ≤ ρ / 4, θ t = t := fun t ht => by
    by_cases h : t ≤ 0
    · exact if_pos h
    · exact (if_neg h).trans (ha t (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (not_le.1 h)]; linarith))
  have hlow' : ∀ t ≤ ρ / 4, θ' t = t := fun t ht => by
    by_cases h : t ≤ 0
    · exact if_pos h
    · refine (if_neg h).trans (a.symm_apply_eq.2 ?_)
      have := hlow t ht
      rw [show θ t = a t from if_neg h] at this
      exact this.symm
  have hθm : StrictMono θ := fun s t hst => by
    by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [θ, hs, ht, if_true, if_false]
    · exact hst
    · exact hs.trans_lt (ha0 ▸ hmono (not_le.1 ht))
    · exact absurd (hst.le.trans ht) hs
    · exact hmono hst
  have hθm' : StrictMono θ' := fun s t hst => by
    by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [θ', hs, ht, if_true, if_false]
    · exact hst
    · exact hs.trans_lt (hsymm t (not_le.1 ht))
    · exact absurd (hst.le.trans ht) hs
    · exact hmono.lt_iff_lt.1 (by simpa using hst)
  have hc : Continuous θ :=
    continuous_id.if_le a.continuous continuous_id continuous_const fun t ht => by
      subst ht; exact ha0.symm
  have hc' : Continuous θ' :=
    continuous_id.if_le a.symm.continuous continuous_id continuous_const fun t ht => by
      subst ht; exact (a.symm_apply_eq.2 ha0.symm).symm
  have hρ4 : (0 : ℝ) < ρ / 4 := by linarith
  have hcomp : ∀ (s t : ℝ → ℝ), StrictMono s → (∀ r ≤ ρ / 4, s r = r) →
      (∀ r, 0 ≤ r → t (s r) = r) → ∀ x : F, radial t 0 (radial s 0 x) = x := by
    intro s t hs hs' hst x
    rcases eq_or_ne x 0 with rfl | hne
    · simp [radial]
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hne
    have hsn : 0 < s ‖x‖ := hs' 0 hρ4.le ▸ hs hn
    have he : ‖radial s 0 x‖ = s ‖x‖ := by simpa using norm_radial_sub hs hρ4 hs' (0 : F) x
    conv_lhs => unfold radial
    simp only [zero_add, sub_zero] at he ⊢
    rw [show (s ‖x‖ / ‖x‖) • x = radial s 0 x by simp [radial], he, hst _ hn.le]
    simp only [radial, zero_add, sub_zero, smul_smul]
    rw [div_mul_div_cancel₀ hsn.ne', div_self hn.ne', one_smul]
  have hval : ∀ (s : ℝ → ℝ) (x : F), φ (radial s 0 x) = s ‖x‖ / ‖x‖ * φ x := fun s x => by
    simp [radial]
  have hmem : ∀ (s : ℝ → ℝ), StrictMono s → (∀ r ≤ ρ / 4, s r = r) →
      ∀ x : {x : F // 0 ≤ φ x}, 0 ≤ φ (radial s 0 x.1) := fun s hs hs' x => by
    rw [hval]
    refine mul_nonneg (div_nonneg ?_ (norm_nonneg _)) x.2
    exact (hs' 0 hρ4.le).symm.trans_le (hs.monotone (norm_nonneg _))
  refine ⟨⟨⟨fun x => ⟨radial θ 0 x.1, hmem θ hθm hlow x⟩,
      fun x => ⟨radial θ' 0 x.1, hmem θ' hθm' hlow' x⟩,
      fun x => Subtype.ext (hcomp θ θ' hθm hlow (fun r hr => ?_) x.1),
      fun x => Subtype.ext (hcomp θ' θ hθm' hlow' (fun r hr => ?_) x.1)⟩,
      ((continuous_radial hc hρ4 hlow 0).comp continuous_subtype_val).subtype_mk _,
      ((continuous_radial hc' hρ4 hlow' 0).comp continuous_subtype_val).subtype_mk _⟩,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hr.eq_or_lt with rfl | h
    · simp [θ, θ']
    · have h' : 0 < a r := ha0 ▸ hmono h
      simp [θ, θ', not_le.2 h, not_le.2 h']
  · rcases hr.eq_or_lt with rfl | h
    · simp [θ, θ']
    · simp [θ, θ', not_le.2 h, not_le.2 (hsymm r h)]
  · show φ (radial θ 0 x.1) = 0 ↔ _
    rw [hval]
    rcases eq_or_ne x.1 0 with h | h
    · simp [h]
    · have hn : 0 < ‖x.1‖ := norm_pos_iff.2 h
      have : 0 < θ ‖x.1‖ := (hlow 0 hρ4.le).symm.trans_lt (hθm hn)
      simp [(div_pos this hn).ne']
  · refine Subtype.ext (radial_eq_self ?_)
    rw [sub_zero]
    by_cases h : ‖x.1‖ ≤ 0
    · exact if_pos h
    · exact (if_neg h).trans (ha _ (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_norm]))
  · refine Subtype.ext (radial_eq_self ?_)
    rw [sub_zero]
    by_cases h : ‖x.1‖ ≤ 0
    · exact if_pos h
    · exact (if_neg h).trans (hfar _ (by rwa [sub_zero, Real.norm_eq_abs, abs_norm]))
  · show ‖radial θ 0 x.1‖ ≤ ρ
    have := norm_radial_sub hθm hρ4 hlow (0 : F) x.1
    rw [sub_zero, sub_zero] at this
    rw [this]
    by_cases h : ‖x.1‖ ≤ 0
    · simp only [θ, h, if_true]
      linarith [norm_nonneg x.1]
    · simp only [θ, h, if_false]
      have h' := hsq ‖x.1‖ (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_norm])
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h'
      exact (le_abs_self _).trans h'

variable {φ} [ProperSpace F] {M : Type*} [TopologicalSpace M] [T2Space M] {B : Set M}

private theorem mem_of_fixed_outside {X : Type*} [TopologicalSpace X] (ψ : X ≃ₜ X) {A : Set X}
    (h : ∀ y ∉ A, ψ y = y) {y : X} (hy : y ∈ A) : ψ y ∈ A :=
  by_contra fun hn => hn (by rw [ψ.injective (h _ hn)]; exact hy)

omit [ProperSpace F] in
/-- A homeomorphism of the model that keeps the plane extends along a cell to one of the space
that keeps the marked set. -/
private theorem exists_extend_keep {g : {x : F // 0 ≤ φ x} → M} (hg : IsOpenEmbedding g)
    (hgB : ∀ x, g x ∈ B ↔ φ x.1 = 0) (a : {x : F // 0 ≤ φ x} ≃ₜ {x : F // 0 ≤ φ x})
    (ha : ∀ x, φ (a x).1 = 0 ↔ φ x.1 = 0) {K : Set {x : F // 0 ≤ φ x}} (hK : IsCompact K)
    (haK : ∀ x ∉ K, a x = x) :
    ∃ ψ : M ≃ₜ M, (∀ x, ψ (g x) = g (a x)) ∧ (∀ y ∉ g '' K, ψ y = y) ∧
      ∀ y, ψ y ∈ B ↔ y ∈ B := by
  obtain ⟨ψ, hψ, hψK⟩ := exists_homeomorph_extend hg a hK haK
  refine ⟨ψ, hψ, hψK, fun y => ?_⟩
  by_cases hy : y ∈ g '' K
  · obtain ⟨x, -, rfl⟩ := hy
    rw [hψ, hgB, hgB, ha]
  · rw [hψK y hy]

private theorem isCompact_halfBall (φ : F →L[ℝ] ℝ) (r : ℝ) :
    IsCompact {x : {x : F // 0 ≤ φ x} | ‖x.1‖ ≤ r} := by
  rw [show {x : {x : F // 0 ≤ φ x} | ‖x.1‖ ≤ r} = Subtype.val ⁻¹' closedBall 0 r by ext; simp]
  exact (isClosed_le continuous_const φ.continuous).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall _ _)

/-- A cell can be changed outside a given half-ball, keeping the marked set, so that the half-ball
of twice the radius covers a given compact set. -/
private theorem exists_halfCell_stretch (hcell : ∀ C : Set M, IsCompact C →
      ∃ g : {x : F // 0 ≤ φ x} → M, IsOpenEmbedding g ∧ (∀ x, g x ∈ B ↔ φ x.1 = 0) ∧ C ⊆ range g)
    {f : {x : F // 0 ≤ φ x} → M} (hf : IsOpenEmbedding f) (hfB : ∀ x, f x ∈ B ↔ φ x.1 = 0)
    {r : ℝ} (hr : 0 < r) {C : Set M} (hC : IsCompact C) :
    ∃ f' : {x : F // 0 ≤ φ x} → M, IsOpenEmbedding f' ∧ (∀ x, f' x ∈ B ↔ φ x.1 = 0) ∧
      EqOn f' f {x | ‖x.1‖ ≤ r} ∧ C ⊆ f' '' {x | ‖x.1‖ ≤ 2 * r} := by
  set D := f '' {x | ‖x.1‖ ≤ 2 * r} with hD
  have hDc : IsCompact D := (isCompact_halfBall φ _).image hf.continuous
  obtain ⟨g₀, hg₀, hg₀B, hsub₀⟩ := hcell _ (hC.union hDc)
  let o : {x : F // 0 ≤ φ x} := ⟨0, by simp⟩
  obtain ⟨p, hp⟩ : f o ∈ range g₀ :=
    hsub₀ (Or.inr (mem_image_of_mem f (show ‖o.1‖ ≤ 2 * r by simp [o, hr.le])))
  have hp0 : φ p.1 = 0 := (hg₀B p).1 (hp ▸ (hfB o).2 (by simp [o]))
  -- move the centre of the second cell to that of the first
  let τ : {x : F // 0 ≤ φ x} ≃ₜ {x : F // 0 ≤ φ x} :=
    (Homeomorph.addRight p.1).subtype fun x => by simp [hp0]
  set g := g₀ ∘ τ with hgdef
  have hg : IsOpenEmbedding g := hg₀.comp τ.isOpenEmbedding
  have hgB : ∀ x, g x ∈ B ↔ φ x.1 = 0 := fun x => (hg₀B _).trans (by simp [τ, hp0])
  have hsub : C ∪ D ⊆ range g := by rwa [hgdef, τ.surjective.range_comp]
  have hgo : g o = f o := by
    rw [← hp]
    exact congrArg g₀ (Subtype.ext (zero_add _))
  obtain ⟨ρ, hρ, hρD⟩ : ∃ ρ > 0, g '' {x | ‖x.1‖ ≤ ρ} ⊆ D := by
    have : g ⁻¹' D ∈ 𝓝 o := hg.continuous.continuousAt.preimage_mem_nhds (by
      rw [hgo]
      refine hf.isOpenMap.image_mem_nhds (mem_of_superset
        (closedBall_mem_nhds o (by linarith : (0 : ℝ) < 2 * r)) fun x hx => ?_)
      simpa [Subtype.dist_eq, o] using hx)
    obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.mem_iff.1 this
    exact ⟨ρ, hρ, image_subset_iff.2 fun x (hx : ‖x.1‖ ≤ ρ) =>
      h (by simpa [Subtype.dist_eq, o] using hx)⟩
  obtain ⟨ε, hε, hεr, hεg⟩ : ∃ ε > 0, ε < r ∧
      f '' {x | ‖x.1‖ ≤ ε} ⊆ g '' {x | ‖x.1‖ < ρ / 2} := by
    have : f ⁻¹' (g '' {x | ‖x.1‖ < ρ / 2}) ∈ 𝓝 o :=
      hf.continuous.continuousAt.preimage_mem_nhds (hgo ▸ hg.isOpenMap.image_mem_nhds
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [o] using half_pos hρ)))
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1 this
    refine ⟨min ε (r / 2), lt_min hε (half_pos hr), (min_le_right _ _).trans_lt (half_lt_self hr),
      image_subset_iff.2 fun x (hx : ‖x.1‖ ≤ _) => h ?_⟩
    simpa [Subtype.dist_eq, o] using hx.trans (min_le_left _ _)
  obtain ⟨a, haB, -, ha, har⟩ := exists_halfSpace_squeeze φ hε hεr
  obtain ⟨s, hs, hsD, hsB⟩ := exists_extend_keep hf hfB a haB (isCompact_halfBall φ (2 * r))
    fun x hx => ha x (not_le.1 hx).le
  obtain ⟨R, hR, hCR⟩ : ∃ R, ρ < R ∧ C ∪ D ⊆ g '' {x | ‖x.1‖ ≤ R} := by
    obtain ⟨R, hR⟩ := ((hg.isInducing.isCompact_preimage' (hC.union hDc) hsub).image
      continuous_subtype_val).isBounded.subset_closedBall (0 : F)
    refine ⟨max R (ρ + 1), (lt_add_one ρ).trans_le (le_max_right _ _), fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := hsub hy
    exact mem_image_of_mem g (le_trans (mem_closedBall_zero_iff.1
      (hR (mem_image_of_mem _ hy))) (le_max_left _ _))
  obtain ⟨b, hbB, hbfix, hb, hbR⟩ := exists_halfSpace_squeeze φ hρ hR
  obtain ⟨G, hG, -, hGB⟩ := exists_extend_keep hg hgB b hbB (isCompact_halfBall φ (2 * R))
    fun x hx => hb x (not_le.1 hx).le
  have hsD' : ∀ y ∉ D, s.symm y = y := fun y hy => by
    rw [s.symm_apply_eq, hsD y hy]
  let θ : M ≃ₜ M := (s.trans G.symm).trans s.symm
  have hθB : ∀ y, θ y ∈ B ↔ y ∈ B := fun y => by
    show s.symm (G.symm (s y)) ∈ B ↔ _
    rw [← hsB (s.symm _), s.apply_symm_apply, ← hGB (G.symm _), G.apply_symm_apply, hsB]
  refine ⟨θ ∘ f, θ.isOpenEmbedding.comp hf, fun x => (hθB _).trans (hfB x), fun x hx => ?_,
    fun y hy => ?_⟩
  · obtain ⟨z, hz, hzx⟩ := hεg (mem_image_of_mem f (har x hx))
    show s.symm (G.symm (s (f x))) = f x
    rw [s.symm_apply_eq, G.symm_apply_eq, hs, ← hzx, hG, hbfix z hz]
  · have hsy : s y ∈ C ∪ D := by
      by_cases hyD : y ∈ D
      · exact Or.inr (mem_of_fixed_outside s hsD hyD)
      · exact Or.inl (by rwa [hsD y hyD])
    obtain ⟨z, hz, hzy⟩ := hCR hsy
    have hGs : G (s y) ∈ D := hρD ⟨b z, hbR z hz, by rw [← hzy, hG]⟩
    obtain ⟨x, hx, hxy⟩ := mem_of_fixed_outside s.symm hsD' hGs
    refine ⟨x, hx, ?_⟩
    show s.symm (G.symm (s (f x))) = y
    rw [hxy, s.apply_symm_apply, G.symm_apply_apply, s.symm_apply_apply]

/-- **Monotone union of half-space cells.**  If every compact set lies in an open half-space cell
whose plane is its part of the marked set, the whole space is a half-space whose plane is the
marked set. -/
theorem exists_homeomorph_halfSpace_of_compact_subset_cell [SigmaCompactSpace M]
    (hcell : ∀ C : Set M, IsCompact C →
      ∃ g : {x : F // 0 ≤ φ x} → M, IsOpenEmbedding g ∧ (∀ x, g x ∈ B ↔ φ x.1 = 0) ∧
        C ⊆ range g) :
    ∃ e : {x : F // 0 ≤ φ x} ≃ₜ M, ∀ x, e x ∈ B ↔ φ x.1 = 0 := by
  obtain ⟨f₀, hf₀, hf₀B, -⟩ := hcell ∅ isCompact_empty
  choose next hnext hnextB hnexteq hnextcov using
    fun (f : {f : {x : F // 0 ≤ φ x} → M // IsOpenEmbedding f ∧ ∀ x, f x ∈ B ↔ φ x.1 = 0})
      (n : ℕ) => exists_halfCell_stretch hcell f.2.1 f.2.2 (r := (2 : ℝ) ^ n) (by positivity)
        (isCompact_compactCovering M n)
  let G : ℕ → {f : {x : F // 0 ≤ φ x} → M // IsOpenEmbedding f ∧ ∀ x, f x ∈ B ↔ φ x.1 = 0} :=
    Nat.rec ⟨f₀, hf₀, hf₀B⟩ fun n f => ⟨next f n, hnext f n, hnextB f n⟩
  have hG : ∀ m n, n ≤ m → EqOn (G m).1 (G n).1 {x | ‖x.1‖ ≤ 2 ^ n} := by
    intro m n hnm
    induction m, hnm using Nat.le_induction with
    | base => exact eqOn_refl _ _
    | succ m hm ih =>
      exact fun x hx => (hnexteq (G m) m (le_trans (show ‖x.1‖ ≤ _ from hx)
        (pow_le_pow_right₀ one_le_two hm))).trans (ih hx)
  choose N hN using fun x : {x : F // 0 ≤ φ x} =>
    pow_unbounded_of_one_lt ‖x.1‖ (one_lt_two (α := ℝ))
  let H : {x : F // 0 ≤ φ x} → M := fun x => (G (N x)).1 x
  have hH : ∀ n, EqOn H (G n).1 {x | ‖x.1‖ ≤ 2 ^ n} := fun n x hx => by
    rcases le_total n (N x) with h | h
    · exact hG _ _ h hx
    · exact (hG _ _ h (hN x).le).symm
  have hloc : ∀ x, H =ᶠ[𝓝 x] (G (N x)).1 := fun x =>
    eventuallyEq_of_mem ((isOpen_lt (continuous_subtype_val.norm ) continuous_const).mem_nhds
      (show x ∈ {y : {y : F // 0 ≤ φ y} | ‖y.1‖ < (2 : ℝ) ^ N x} from hN x))
      fun y (hy : ‖y.1‖ < _) => hH _ hy.le
  have hcont : Continuous H := continuous_iff_continuousAt.2 fun x =>
    (G (N x)).2.1.continuous.continuousAt.congr (hloc x).symm
  have hopen : IsOpenMap H := isOpenMap_iff_nhds_le.2 fun x => by
    rw [map_congr (hloc x)]
    exact (G (N x)).2.1.isOpenMap.nhds_le x
  have hinj : Function.Injective H := fun x y hxy => by
    rcases le_total (N x) (N y) with h | h
    · have hx : ‖x.1‖ ≤ 2 ^ N y := (hN x).le.trans (pow_le_pow_right₀ one_le_two h)
      exact (G (N y)).2.1.injective ((hH _ hx).symm.trans hxy)
    · have hy : ‖y.1‖ ≤ 2 ^ N x := (hN y).le.trans (pow_le_pow_right₀ one_le_two h)
      exact (G (N x)).2.1.injective (hxy.trans (hH _ hy))
  have hsurj : Function.Surjective H := fun y => by
    obtain ⟨n, hn⟩ := exists_mem_compactCovering y
    obtain ⟨x, hx, rfl⟩ := hnextcov (G n) n hn
    exact ⟨x, hH (n + 1) (show ‖x.1‖ ≤ _ by rw [pow_succ']; exact hx)⟩
  exact ⟨(Equiv.ofBijective H ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun x => (G (N x)).2.2 x⟩

end Canon

end
