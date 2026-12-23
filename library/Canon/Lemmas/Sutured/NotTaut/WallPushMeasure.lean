/-
The Euler measure of a piece after a push of its walls.
-/
import Canon.Lemmas.Sutured.NotTaut.WallPush

/-!
# The Euler measure after a push

The quartic section of the crossing families and the squeezed section of the walls turn against
each other along none of the fixed and pushed circles, the squeezed one and the section of the
walls along none of the walls.  At the zeros of the squeezed section, none of which lies in a
closed finger, the pushed domain is the indicator of the piece.  So four times its Euler measure
is the number of the zeros of the section of the walls in the piece, four times the Euler
characteristic.

## Main results

* `Sutured.IsWallPush.eulerMeasure_eq`: the Euler measure.
-/

noncomputable section

namespace Sutured

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily
open HeegaardFloer.ModelDisk
open FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
open FloerAnalysis.BP (IsDisc)
open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Discs about finitely many points, apart from each other and from two closed sets at the
points off them. -/
theorem exists_radii (P : Finset S) {W W' : Set S} (hW : IsClosed W) (hW' : IsClosed W') :
    ∃ r : S → ℝ, (∀ q, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target) ∧
      (P : Set S).PairwiseDisjoint
        (fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) ∧
      ∀ q, (q ∉ W → Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) W) ∧
        (q ∉ W' → Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) W') := by
  classical
  obtain ⟨O, hO, hOdisj⟩ := P.finite_toSet.t2_separation
  have hrad : ∀ q : S, ∃ r > 0, closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∩
      (chartAt ℂ q).symm ⁻¹' (O q ∩ ((if q ∈ W then univ else Wᶜ) ∩
        if q ∈ W' then univ else W'ᶜ)) := fun q => by
    have h1 : (if q ∈ W then univ else Wᶜ) ∈ 𝓝 q := by
      by_cases h : q ∈ W <;> simp [h, hW.isOpen_compl.mem_nhds]
    have h2 : (if q ∈ W' then univ else W'ᶜ) ∈ 𝓝 q := by
      by_cases h : q ∈ W' <;> simp [h, hW'.isOpen_compl.mem_nhds]
    exact nhds_basis_closedBall.mem_iff.1 (inter_mem ((chartAt ℂ q).open_target.mem_nhds
      (mem_chart_target ℂ q)) (((chartAt ℂ q).continuousAt_symm
        (mem_chart_target ℂ q)).preimage_mem_nhds (by
          rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
          exact inter_mem ((hO q).2.mem_nhds (hO q).1) (inter_mem h1 h2))))
  choose r hr0 hr using hrad
  have hsub : ∀ q, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆
      O q ∩ ((if q ∈ W then univ else Wᶜ) ∩ if q ∈ W' then univ else W'ᶜ) :=
    fun q => image_subset_iff.2 ((hr q).trans inter_subset_right)
  refine ⟨r, fun q => ⟨hr0 q, (hr q).trans inter_subset_left⟩,
    fun p hp q hq hne => (hOdisj hp hq hne).mono ((hsub p).trans inter_subset_left)
      ((hsub q).trans inter_subset_left), fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine disjoint_left.2 fun y hy hyW => ?_
    have := (hsub q hy).2.1
    rw [if_neg h] at this
    exact this hyW
  · refine disjoint_left.2 fun y hy hyW => ?_
    have := (hsub q hy).2.2
    rw [if_neg h] at this
    exact this hyW

namespace IsWallPush

variable {m n d : ℕ} {ι : Type*} [Finite ι] [CompactSpace S] {Φ : ι → ℂ → S}
  {fixed : Fin m → Circle → S} {before after : Fin n → Circle → S}

open scoped Classical in
/-- **The Euler measure.**  A function that is the indicator of a piece of the walls off the
closed fingers and jumps only across the fixed and the pushed circles has the Euler
characteristic of the piece as Euler measure. -/
theorem eulerMeasure_eq (h : IsWallPush Φ fixed before after) {A B : Fin d → Circle → S}
    (hA : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A k))
    (hAdis : Pairwise fun k k' => Disjoint (range (A k)) (range (A k')))
    (hB : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B k))
    (hBdis : Pairwise fun k k' => Disjoint (range (B k)) (range (B k')))
    (hAB : Crosses A B) (hfA : ∀ i, ∃ k, fixed i = A k) (haB : ∀ j, ∃ k, after j = B k)
    {f : S → ℤ} (hfreg : ∀ R ∈ regions (range ∘ A) (range ∘ B), ∀ x ∈ R, f x = regionValue f R)
    (hf : IsSplit (Manifold3.circleSet fixed) (Manifold3.circleSet after) f)
    {P : Set S} (hPo : IsOpen P) (hPc : IsPreconnected P) (hPne : P.Nonempty)
    (hPW : ∀ x ∈ P, x ∉ ⋃ k, range (Fin.append fixed before k))
    (hPfr : frontier P ⊆ ⋃ k, range (Fin.append fixed before k))
    {o : S} (ho : o ∉ closure P ∪ ⋃ k, range (Fin.append fixed before k))
    (hfP : ∀ x ∉ ⋃ C, Φ C '' closedFingerStrip, f x = P.indicator 1 x) :
    eulerMeasure (range ∘ A) (range ∘ B) f = AlgebraicTopology.eulerCharacteristic ↥P := by
  have := Fintype.ofFinite ι
  set w := Fin.append fixed before
  set W : Set S := ⋃ k, range (w k) with hWdef
  set W₁ : Set S := Manifold3.circleSet fixed ∪ Manifold3.circleSet after with hW₁def
  have hwfam := h.isCurveFamily_walls
  have hafam := h.isCurveFamily_after
  have hffam : IsCurveFamily fixed :=
    isCurveFamily_of_isSmoothEmbedding h.fixed_isSmoothEmbedding fun i i' hne => by
      have := h.walls_disjoint (show Fin.castAdd n i ≠ Fin.castAdd n i' from
        fun e => hne (Fin.castAdd_injective _ _ e))
      simpa [Fin.append_left] using this
  have hAfam := isCurveFamily_of_isSmoothEmbedding hA hAdis
  have hBfam := isCurveFamily_of_isSmoothEmbedding hB hBdis
  have hsm : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    hc.contMDiff.comp contMDiff_circleExp
  have hclosed : ∀ {k : ℕ} {c : Fin k → Circle → S}, IsCurveFamily c →
      IsClosed (⋃ i, range (c i)) := fun hc =>
    isClosed_iUnion_of_finite fun i => (isCompact_range (hc.continuous i)).isClosed
  have hWc : IsClosed W := hclosed hwfam
  have hW₁c : IsClosed W₁ := (hclosed hffam).union (hclosed hafam)
  -- the section of the walls, with small circles away from the piece
  obtain ⟨b, hb, hbs, hbU⟩ := Link.exists_small_family (S := S) (m + n)
    ((isClosed_closure.union hWc).isOpen_compl.mem_nhds ho)
  have hbW : ∀ k l s, w k s ∉ range (b l) := fun k l s hs =>
    hbU l hs (Or.inr (mem_iUnion.2 ⟨k, s, rfl⟩))
  obtain ⟨σ, Z, sgn, -, hσ, hzero, hsgn, hσa, -, -, -, hsum⟩ :=
    RegionIndex.exists_quarticSection hwfam hb
      (fun i l s t e => absurd ⟨t, e.symm⟩ (hbW i l s))
      (fun k => hsm (h.walls_isSmoothEmbedding k)) hbs
  have hPreg : P ∈ regions (range ∘ w) (range ∘ b) := by
    obtain ⟨x₀, hx₀⟩ := hPne
    have hsub : P ⊆ offCurves (range ∘ w) (range ∘ b) := fun y hy hyc => hyc.elim (hPW y hy)
      fun hyb => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hyb
        exact hbU l hl (Or.inl (subset_closure hy))
    refine ⟨x₀, hsub hx₀, Subset.antisymm ?_ (hPc.subset_connectedComponentIn hx₀ hsub)⟩
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hPo
      isClosed_closure.isOpen_compl (disjoint_left.2 fun y hy hyc => hyc (subset_closure hy))
      (fun y hy => ?_) ⟨x₀, mem_connectedComponentIn (hsub hx₀), hx₀⟩
    by_cases hyc : y ∈ closure P
    · refine Or.inl (by_contra fun hyP => connectedComponentIn_subset _ _ hy
        (Or.inl (hPfr ⟨hyc, fun hi => hyP ?_⟩)))
      exact interior_subset hi
    · exact Or.inr hyc
  have hno : FloerAnalysis.cornerCount (range ∘ w) (range ∘ b) P = 0 := by
    have : IsEmpty {p : S // IsCrossing (range ∘ w) (range ∘ b) p} := ⟨fun p => by
      obtain ⟨c, hc⟩ := p.2
      obtain ⟨k, s, hs⟩ := mem_iUnion.1 hc.mem_lower
      obtain ⟨l, hl⟩ := mem_iUnion.1 hc.mem_upper
      exact hbW k l s (hs ▸ hl)⟩
    simp [FurtherNotions.cornerCount_eq_ncard_crossings, eq_empty_of_isEmpty]
  have hχ : ∑ q ∈ Z, sgn q * P.indicator 1 q =
      4 * AlgebraicTopology.eulerCharacteristic ↥P := by
    have e := hsum P hPreg
    rw [hno, Nat.cast_zero, sub_zero, Finset.sum_filter] at e
    rw [← e]
    exact Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ P <;> simp [hq]
  -- the squeezed section
  obtain ⟨τ, Y, hτ, hY, hτo, Θ, hΘ⟩ :=
    exists_squeezed_section hσ h.isDisc h.disc_disjoint hzero
  choose hΘc hΘ hcore using hΘ
  -- the section of the families
  obtain ⟨σ₁, Z₁, sgn₁, ψ, hσ₁, hzero₁, hsgn₁, hσ₁a, hψ, hσ₁b, -, hsum₁⟩ :=
    RegionIndex.exists_quarticSection hAfam hBfam hAB (fun k => hsm (hA k)) fun k => hsm (hB k)
  have hZ₁ : ↑Z₁ ⊆ offCurves (range ∘ A) (range ∘ B) := by
    rintro q hq (hq' | hq') <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hq'
    · obtain ⟨r, hr, e⟩ := hσ₁a k t
      rw [(hzero₁ _).2 hq] at e
      simp [hr.ne', hAfam.velocity_ne_zero k t] at e
    · obtain ⟨r, hr, e⟩ := hσ₁b k t
      rw [(hzero₁ _).2 hq] at e
      simp [hr.ne', hBfam.velocity_ne_zero k t, Complex.exp_ne_zero] at e
  have he := IND.sum_mul_eq_four_mul_eulerMeasure hfreg hZ₁ hsum₁
  -- the phases
  have hwall : ∀ k t, σ (w k t) ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ τ (w k t) = ρ * σ (w k t) := fun k t =>
    h.squeezed_on_walls hσa hτo hΘ (mem_iUnion.2 ⟨k, t, rfl⟩)
  have hfix : ∀ i t, τ (fixed i t) ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ σ₁ (fixed i t) =
      ρ * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * τ (fixed i t) := by
    intro i t
    obtain ⟨k, hk⟩ := hfA i
    obtain ⟨r, hr, e⟩ := hσ₁a k t
    obtain ⟨r', hr', e'⟩ := hσa (Fin.castAdd n i) t
    obtain ⟨h0, ρ, hρ, eτ⟩ := hwall (Fin.castAdd n i) t
    simp only [w, Fin.append_left] at h0 eτ e'
    rw [hk] at e'
    refine ⟨eτ ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') h0, r / (r' * ρ),
      div_pos hr (mul_pos hr' hρ), ?_⟩
    rw [eτ, hk, e, e']
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hr'.ne', Complex.ofReal_ne_zero.2 hρ.ne']
    simp
  have haft : ∀ j, ∃ φ : Circle → ℝ, Continuous φ ∧ ∀ t, τ (after j t) ≠ 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ σ₁ (after j t) = ρ * Complex.exp (φ t * Complex.I) * τ (after j t) :=
    h.exists_phase_after hσa hτo hΘ hσ hψ (fun j t => by
      obtain ⟨k, hk⟩ := haB j
      rw [hk]
      exact hσ₁b k t) hΘc hcore
  have hY₁ : ∀ y ∈ Y, y ∉ W₁ := by
    rintro y hy (hy' | hy') <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy'
    · exact (hfix i t).1 ((hY _).2 hy)
    · exact ((haft i).choose_spec.2 t).1 ((hY _).2 hy)
  have hYW : ∀ y ∈ Y, y ∉ W := fun y hy hyW => by
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hyW
    obtain ⟨h0, ρ, hρ, e⟩ := hwall k t
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') h0 (e ▸ (hY _).2 hy)
  have hYs : ∀ y ∈ Y, f y = P.indicator 1 y := fun y hy => hfP y fun hs => by
    obtain ⟨C, z, hz, rfl⟩ := mem_iUnion.1 hs
    have hzc := closedFingerStrip_subset_squeezeCore hz
    have h0 := (hY _).2 hy
    rw [(hΘ C z (squeezeCore_subset hzc)).2.2] at h0
    exact mul_ne_zero (hcore C z hzc)
      (discFrame_ne_zero (h.isDisc C) (squeezeCore_subset hzc)) h0
  -- the discs and the windings
  set Q := Z₁ ∪ Z ∪ Y
  obtain ⟨r, hr, hdisj, hdW⟩ := exists_radii Q hW₁c hWc
  have honly : ∀ q ∈ Q, ∀ p ∈ Q,
      p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) → p = q :=
    fun q hq p hp hpq => by_contra fun hne => disjoint_left.1 (hdisj hp hq hne)
      ⟨_, mem_closedBall_self (hr p).1.le, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩ hpq
  have hZQ : ∀ q ∈ Z, q ∈ Q := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hZ₁Q : ∀ q ∈ Z₁, q ∈ Q := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  have hYQ : ∀ q ∈ Y, q ∈ Q := fun q hq => Finset.mem_union_right _ hq
  have hn₁ : ∀ q ∈ Q, HasWinding (fun z => IND.quarticComponent σ₁ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) (if q ∈ Z₁ then sgn₁ q else 0) := fun q hq =>
    hasWinding_quarticComponent hσ₁ hzero₁ hsgn₁ (hr q).1 (hr q).2 fun p hp hpq =>
      honly q hq p (hZ₁Q p hp) hpq
  have hn : ∀ q ∈ Q, HasWinding (fun z => IND.quarticComponent σ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) (if q ∈ Z then sgn q else 0) := fun q hq =>
    hasWinding_quarticComponent hσ hzero hsgn (hr q).1 (hr q).2 fun p hp hpq =>
      honly q hq p (hZQ p hp) hpq
  have hwindτ : ∀ q, ∃ k : ℤ, q ∈ Q →
      HasWinding (fun z => IND.quarticComponent τ (chartAt ℂ q)
        ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) k ∧ (q ∉ Y → k = 0) := by
    intro q
    by_cases hq : q ∈ Q
    · by_cases hqY : q ∈ Y
      · obtain ⟨k, hk⟩ := exists_hasWinding_section hτ (hr q).1 (hr q).2 fun z hz h0 => by
          have hm : chartAt ℂ q q + r q * z ∈ closedBall (chartAt ℂ q q) (r q) := by
            simp [dist_eq_norm, hz, abs_of_pos (hr q).1]
          have := congrArg (chartAt ℂ q) (honly q hq _ (hYQ _ ((hY _).1 h0)) ⟨_, hm, rfl⟩)
          rw [(chartAt ℂ q).right_inv ((hr q).2 hm), add_eq_left, mul_eq_zero,
            or_iff_right (Complex.ofReal_ne_zero.2 (hr q).1.ne')] at this
          simp [this] at hz
        exact ⟨k, fun _ => ⟨hk, fun hn => absurd hqY hn⟩⟩
      · exact ⟨0, fun _ => ⟨hasWinding_section_zero hτ (hr q).1 (hr q).2 fun x hx h0 =>
          hqY (honly q hq x (hYQ _ ((hY _).1 h0)) hx ▸ (hY _).1 h0), fun _ => rfl⟩⟩
    · exact ⟨0, fun hq' => absurd hq' hq⟩
  choose k hk using hwindτ
  -- the jumps across the fixed and the pushed circles
  have hfin : (Manifold3.circleSet fixed ∩ Manifold3.circleSet after).Finite :=
    (finite_curves_inter hAfam hBfam hAB).subset (inter_subset_inter
      (iUnion_subset fun i => (hfA i).choose_spec ▸
        subset_iUnion (fun k => range (A k)) (hfA i).choose)
      (iUnion_subset fun j => (haB j).choose_spec ▸
        subset_iUnion (fun k => range (B k)) (haB j).choose))
  have hf' : IsSplit (Manifold3.circleSet after) (Manifold3.circleSet fixed) f := fun p => by
    obtain ⟨U, hU, hpU, g₁, g₂, h₁, h₂, he'⟩ := hf p
    exact ⟨U, hU, hpU, g₂, g₁, h₂, h₁, fun x hx => by
      rw [he' x ⟨hx.1, fun hh => hx.2 hh.symm⟩, add_comm]⟩
  choose J₁ hJ₁ using fun i => exists_hasJump_of_isSplit hffam (hclosed hafam) hfin hf i
  choose J₂ hJ₂ using fun j =>
    exists_hasJump_of_isSplit hafam (hclosed hffam) (by rwa [inter_comm]) hf' j
  set c : Fin m ⊕ Fin n → Circle → S := Sum.elim fixed after
  have hcW : (⋃ i, range (c i)) = W₁ := by
    simp [c, iUnion_sum, W₁, Manifold3.circleSet]
  have hcarr : IsArrangement c := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (i | j); exacts [hffam.injective i, hafam.injective j]
    · rintro (i | j); exacts [hffam.contMDiff i, hafam.contMDiff j]
    · rintro (i | j); exacts [hffam.velocity_ne_zero i, hafam.velocity_ne_zero j]
    · rintro (i | i) (j | j) hne
      · exact Set.Finite.subset finite_empty
          (hffam.disjoint fun e => hne (congrArg Sum.inl e)).le_bot
      · exact hfin.subset (inter_subset_inter (subset_iUnion (fun i => range (fixed i)) i)
          (subset_iUnion (fun j => range (after j)) j))
      · exact hfin.subset fun y hy => ⟨mem_iUnion.2 ⟨j, hy.2⟩, mem_iUnion.2 ⟨i, hy.1⟩⟩
      · exact Set.Finite.subset finite_empty
          (hafam.disjoint fun e => hne (congrArg Sum.inr e)).le_bot
  have key₁ := sum_winding_mul_eq hτ hσ₁ hcarr (g := f)
    (fun p hp => eventually_eq_of_continuousOn hW₁c.isOpen_compl hf.continuousOn (hcW ▸ hp))
    (A := Sum.elim J₁ J₂)
    (by
      rintro (i | j) θ hθ
      · exact hJ₁ i θ fun hm => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hm
          exact hθ (Sum.inr j) (by simp) hj
      · exact hJ₂ j θ fun hm => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          exact hθ (Sum.inl i) (by simp) hi)
    (P := Z₁ ∪ Y) (fun p hp h0 => hp (Finset.mem_union_right _ ((hY p).1 h0)))
    (fun p hp h0 => hp (Finset.mem_union_left _ ((hzero₁ p).1 h0)))
    (fun q _ => hr q)
    (hdisj.subset fun q hq => (Finset.mem_union.1 hq).elim (hZ₁Q q) (hYQ q))
    (fun q hq i => ((hdW q).1 ((Finset.mem_union.1 hq).elim (fun hq hm => hZ₁ hq (hm.imp
      (fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨(hfA i).choose,
          show q ∈ range (A (hfA i).choose) from (hfA i).choose_spec ▸ hi⟩)
      fun hm => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨(haB j).choose,
          show q ∈ range (B (haB j).choose) from (haB j).choose_spec ▸ hj⟩))
        (hY₁ q))).mono_right (hcW ▸ subset_iUnion (fun i => range (c i)) i))
    (fun q hq => (hk q ((Finset.mem_union.1 hq).elim (hZ₁Q q) (hYQ q))).1)
    (fun q hq => hn₁ q ((Finset.mem_union.1 hq).elim (hZ₁Q q) (hYQ q)))
    (by rintro (i | j); exacts [⟨fun _ => 0, continuous_const, hfix i⟩, haft j])
  -- the jumps across the walls
  have hind : ContinuousOn (P.indicator (1 : S → ℤ)) Wᶜ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxP : x ∈ P
    · refine (continuousAt_const (y := (1 : ℤ))).congr ?_
      filter_upwards [hPo.mem_nhds hxP] with y hy
      simp [hy]
    · refine (continuousAt_const (y := (0 : ℤ))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun hc => hx
        (hPfr ⟨hc, fun hi => hxP (interior_subset hi)⟩)] with y hy
      simp [show y ∉ P from fun hyP => hy (subset_closure hyP)]
  have hsplit : IsSplit (Manifold3.circleSet w) ∅ (P.indicator (1 : S → ℤ)) := fun p =>
    ⟨univ, isOpen_univ, mem_univ p, P.indicator 1, 0, hind.mono fun x hx => hx.2,
      continuousOn_const, fun x _ => by simp⟩
  choose J hJ using fun i =>
    exists_hasJump_of_isSplit hwfam isClosed_empty (by simp) hsplit i
  have key := sum_winding_mul_eq hσ hτ (c := w)
    ⟨hwfam.injective, hwfam.contMDiff, hwfam.velocity_ne_zero,
      fun i j hne => Set.Finite.subset finite_empty (hwfam.disjoint hne).le_bot⟩
    (g := P.indicator 1) (fun p hp => eventually_eq_of_continuousOn hWc.isOpen_compl hind hp)
    (A := J) (fun i θ _ => hJ i θ (notMem_empty _))
    (P := Z ∪ Y) (fun p hp h0 => hp (Finset.mem_union_left _ ((hzero p).1 h0)))
    (fun p hp h0 => hp (Finset.mem_union_right _ ((hY p).1 h0)))
    (fun q _ => hr q)
    (hdisj.subset fun q hq => (Finset.mem_union.1 hq).elim (hZQ q) (hYQ q))
    (fun q hq i => ((hdW q).2 ((Finset.mem_union.1 hq).elim (fun hq hm => by
      obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hm
      exact (hwall l t).1 ((hzero _).2 hq)) (hYW q))).mono_right
        (subset_iUnion (fun i => range (w i)) i))
    (fun q hq => hn q ((Finset.mem_union.1 hq).elim (hZQ q) (hYQ q)))
    (fun q hq => (hk q ((Finset.mem_union.1 hq).elim (hZQ q) (hYQ q))).1)
    (fun i => ⟨fun _ => 0, continuous_const, fun t => ⟨(hwall i t).1,
      (hwall i t).2.imp fun ρ hρ => ⟨hρ.1, by simpa using hρ.2⟩⟩⟩)
  -- only the zeros of the squeezed section are left
  have hcut : ∀ g : S → ℤ, ∀ T : Finset S, (∀ q ∈ T, q ∈ Q) →
      ∑ q ∈ T ∪ Y, k q * g q = ∑ q ∈ Y, k q * g q := fun g T hT =>
    (Finset.sum_subset Finset.subset_union_right fun q hq hqY => by
      rw [(hk q ((Finset.mem_union.1 hq).elim (hT q) (hYQ q))).2 hqY, zero_mul]).symm
  rw [hcut f Z₁ hZ₁Q] at key₁
  rw [hcut _ Z hZQ] at key
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 Finset.subset_union_left] at key₁ key
  have hsame : ∑ q ∈ Y, k q * f q = ∑ q ∈ Y, k q * P.indicator 1 q :=
    Finset.sum_congr rfl fun q hq => by rw [hYs q hq]
  rw [← key₁, hsame, ← key, hχ] at he
  push_cast at he
  linarith

end IsWallPush

end Sutured

end
