/-
Connected sums are associative.
-/
import Canon.Lemmas.TopManifold.ConnectedSum.Glue
import Canon.Lemmas.TopManifold.ConnectedSum.Move

/-!
# Connected sums are associative

A sum `(A # B) # K` is a sum `A # (B # K)`.  The chart of the second sum may be moved into the part
of `B` which the piece of `A` does not meet, if the manifold `A # B` is connected.

## Main results

* `TopManifold.IsConnectedSum.exists_assoc`: from dimension two on, connected sums of connected
  manifolds can be bracketed again.
-/

open FiniteTypeFoundations.LocalDegree Set Filter Topology Metric Function

noncomputable section

universe u

namespace TopManifold

/-- An inverse on an open set of an open embedding of it. -/
theorem exists_leftInverse_of_domRestrict {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [Nonempty X] {f : X → Z} {U : Set X} (hU : IsOpen U) (hf : IsOpenEmbedding (U.domRestrict f)) :
    ∃ k : Z → X, (∀ x ∈ U, k (f x) = x) ∧ IsOpenEmbedding ((f '' U).domRestrict k) := by
  have hinj : InjOn f U := injOn_iff_injective.2 hf.injective
  refine ⟨invFunOn f U, fun x hx => hinj.leftInvOn_invFunOn hx, ?_⟩
  have hr : range (U.domRestrict f) = f '' U := range_domRestrict f U
  have hcomp : (f '' U).domRestrict (invFunOn f U) =
      Subtype.val ∘ ((Homeomorph.setCongr hr.symm).trans hf.isEmbedding.toHomeomorph.symm) := by
    funext ⟨z, x, hx, hxz⟩
    subst hxz
    show invFunOn f U (f x) = _
    rw [hinj.leftInvOn_invFunOn hx]
    have h := congrArg Subtype.val (hf.isEmbedding.toHomeomorph.symm_apply_apply ⟨x, hx⟩)
    exact h.symm
  rw [hcomp]
  exact hU.isOpenEmbedding_subtypeVal.comp (Homeomorph.isOpenEmbedding _)

variable {n : ℕ} [NeZero n] {A B K N M : OrientedManifold.{u} n}

/-- An inverse of the first map of a connected sum keeps orientations. -/
theorem IsSumBy.carries_leftInverse {i₁ : EuclideanSpace ℝ (Fin n) → A.carrier}
    {i₂ : EuclideanSpace ℝ (Fin n) → B.carrier} {j₁ : A.carrier → N.carrier}
    {j₂ : B.carrier → N.carrier} (h : IsSumBy i₁ i₂ j₁ j₂) {k : N.carrier → A.carrier}
    (hk : ∀ a ∈ ({i₁ 0}ᶜ : Set A.carrier), k (j₁ a) = a) {a : A.carrier} (ha : a ≠ i₁ 0)
    (hai : a ∈ manifoldInterior n A.carrier) :
    Carries (localClass N.orientation) (localClass A.orientation) k (j₁ a) := by
  have := A.isTopologicalManifold.t2Space
  refine Carries.of_comp isOpen_compl_singleton ha h.piece₁ (h.carries₁ ha hai)
    ((Carries.self _ _).congr ?_)
  filter_upwards [isOpen_compl_singleton.mem_nhds ha] with b hb
  exact (hk b hb).symm

/-- The sum `(A # B) # K` is `A # (B # K)` as soon as the chart of the second sum lies in the part
of `B` outside the first overlap. -/
theorem exists_assoc_of_range_subset {i₁ : EuclideanSpace ℝ (Fin n) → A.carrier}
    {i₂ : EuclideanSpace ℝ (Fin n) → B.carrier} {j₁ : A.carrier → N.carrier}
    {j₂ : B.carrier → N.carrier} {k₁ : EuclideanSpace ℝ (Fin n) → N.carrier}
    {k₂ : EuclideanSpace ℝ (Fin n) → K.carrier} {l₁ : N.carrier → M.carrier}
    {l₂ : K.carrier → M.carrier} (hd : IsSumBy i₁ i₂ j₁ j₂) (he : IsSumBy k₁ k₂ l₁ l₂)
    (hsub : range k₁ ⊆ j₂ '' {i₂ 0}ᶜ) (hdisj : ∀ a, a ≠ i₁ 0 → j₁ a ∉ range k₁) :
    ∃ Q : OrientedManifold.{u} n, IsConnectedSum B K Q ∧ IsConnectedSum A Q M := by
  have hA := A.isTopologicalManifold
  have hM := M.isTopologicalManifold
  have := hA.t2Space
  have := B.isTopologicalManifold.t2Space
  have := K.isTopologicalManifold.t2Space
  have := N.isTopologicalManifold.t2Space
  have := hM.t2Space
  have : Nonempty B.carrier := ⟨i₂ 0⟩
  have : Nonempty K.carrier := ⟨k₂ 0⟩
  obtain ⟨κ, hκj, hκe⟩ := exists_leftInverse_of_domRestrict isOpen_compl_singleton hd.piece₂
  let k : EuclideanSpace ℝ (Fin n) → B.carrier := κ ∘ k₁
  have hjk : ∀ x, k x ≠ i₂ 0 ∧ j₂ (k x) = k₁ x := fun x => by
    obtain ⟨b, hb, hbx⟩ := hsub (mem_range_self x)
    show κ (k₁ x) ≠ _ ∧ j₂ (κ (k₁ x)) = _
    rw [← hbx, hκj b hb]
    exact ⟨hb, rfl⟩
  have hS : IsOpen (j₂ '' {i₂ 0}ᶜ) := range_domRestrict j₂ _ ▸ hd.piece₂.isOpen_range
  have hk : IsOpenEmbedding k :=
    hκe.comp (IsOpenEmbedding.of_comp
      (fun x => (⟨k₁ x, hsub (mem_range_self x)⟩ : ↥(j₂ '' {i₂ 0}ᶜ)))
      hS.isOpenEmbedding_subtypeVal he.chart₁)
  have hki : ∀ x y, k x ≠ i₂ y := fun x y h => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact (hjk x).1 h
    refine hdisj (i₁ (EuclideanGeometry.inversion 0 1 y))
      (fun e => inversion_zero_one_ne_zero hy (hd.chart₁.injective e)) ⟨x, ?_⟩
    rw [← (hjk x).2, h, ← hd.swap.glue y hy]
  -- the sum of `B` and `K`
  obtain ⟨ν, hν, -⟩ := exists_leftInverse_of_domRestrict isOpen_compl_singleton he.piece₂
  have hk0 : ∀ x, x ≠ 0 → k₁ x ≠ k₁ 0 := fun x hx e => hx (he.chart₁.injective e)
  have hk0' : ∀ x, x ≠ 0 → k₂ (EuclideanGeometry.inversion 0 1 x) ≠ k₂ 0 := fun x hx e =>
    inversion_zero_one_ne_zero hx (he.chart₂.injective e)
  obtain ⟨Q, m₁, m₂, hq⟩ := exists_isSumBy hk he.chart₂ (τ := ν ∘ l₁ ∘ j₂)
    (fun x hx => by
      rw [comp_apply, comp_apply, (hjk x).2, he.glue x hx, hν _ (hk0' x hx)])
    fun x hx => by
      have h₁ := hd.carries₂ (hjk x).1 (mem_manifoldInterior_of_chart hk x)
      have h₂ := he.carries₁ (hk0 x hx) (mem_manifoldInterior_of_chart he.chart₁ x)
      have h₃ := he.swap.carries_leftInverse hν (hk0' x hx)
        (mem_manifoldInterior_of_chart he.chart₂ _)
      rw [← he.glue x hx] at h₃
      rw [← (hjk x).2] at h₂ h₃
      exact h₁.comp (h₂.comp h₃)
  refine ⟨Q, hq.isConnectedSum, ?_⟩
  have hQ := Q.isTopologicalManifold
  have := hQ.t2Space
  -- the ball of the first sum in the new summand
  have hir : ∀ x, i₂ x ∈ ({k 0}ᶜ : Set B.carrier) := fun x h => hki 0 x h.symm
  let i : EuclideanSpace ℝ (Fin n) → Q.carrier := m₁ ∘ i₂
  have hi : IsOpenEmbedding i := hq.piece₁.comp (IsOpenEmbedding.of_comp
    (fun x => (⟨i₂ x, hir x⟩ : ({k 0}ᶜ : Set B.carrier)))
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal hd.chart₂)
  -- the map of the new summand
  classical
  obtain ⟨μ₁, hμ₁, -⟩ := exists_leftInverse_of_domRestrict isOpen_compl_singleton hq.piece₁
  obtain ⟨μ₂, hμ₂, -⟩ := exists_leftInverse_of_domRestrict isOpen_compl_singleton hq.piece₂
  let g : Q.carrier → M.carrier := fun z =>
    if z ∈ m₁ '' {k 0}ᶜ then l₁ (j₂ (μ₁ z)) else l₂ (μ₂ z)
  have hg₁ : ∀ b, b ≠ k 0 → g (m₁ b) = l₁ (j₂ b) := fun b hb => by
    show ite _ _ _ = _
    rw [if_pos (mem_image_of_mem m₁ hb), hμ₁ b hb]
  have hg₂ : ∀ c, c ≠ k₂ 0 → g (m₂ c) = l₂ c := fun c hc => by
    by_cases h : m₂ c ∈ m₁ '' {k 0}ᶜ
    · obtain ⟨b, hb, hbc⟩ := h
      obtain ⟨x, hx, rfl, rfl⟩ := hq.exists_of_eq hb hc hbc
      rw [← hbc, hg₁ _ hb, (hjk x).2]
      exact he.glue x hx
    · show ite _ _ _ = _
      rw [if_neg h, hμ₂ c hc]
  let U₁ : Set B.carrier := {k 0}ᶜ ∩ {i₂ 0}ᶜ
  have hU₁ : IsOpen U₁ := isOpen_compl_singleton.inter isOpen_compl_singleton
  have hj₂ne : ∀ b ∈ U₁, j₂ b ∈ ({k₁ 0}ᶜ : Set N.carrier) := fun b hb e =>
    hb.1 (hd.injOn₂ hb.2 (hjk 0).1 (e.trans (hjk 0).2.symm))
  have hW : ({i 0}ᶜ : Set Q.carrier) ⊆ m₁ '' U₁ ∪ m₂ '' {k₂ 0}ᶜ := fun z hz => by
    rcases hq.cover.ge (mem_univ z) with ⟨b, hb, rfl⟩ | h
    · exact .inl ⟨b, ⟨hb, fun e => hz (by rw [show b = i₂ 0 from e]; rfl)⟩, rfl⟩
    · exact .inr h
  have hm₂i : ∀ c, c ≠ k₂ 0 → m₂ c ≠ i 0 := fun c hc e => by
    obtain ⟨x, -, hx, -⟩ := hq.exists_of_eq (hir 0) hc e.symm
    exact hki x 0 hx.symm
  have hginj : InjOn g {i 0}ᶜ := by
    intro z hz w hw hzw
    rcases hW hz with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩ <;>
      rcases hW hw with ⟨b', hb', rfl⟩ | ⟨c', hc', rfl⟩
    · rw [hg₁ b hb.1, hg₁ b' hb'.1] at hzw
      rw [hd.injOn₂ hb.2 hb'.2 (he.injOn₁ (hj₂ne b hb) (hj₂ne b' hb') hzw)]
    · rw [hg₁ b hb.1, hg₂ c' hc'] at hzw
      obtain ⟨x, hx, hbx, rfl⟩ := he.exists_of_eq (hj₂ne b hb) hc' hzw
      rw [hd.injOn₂ hb.2 (hjk x).1 (hbx.trans (hjk x).2.symm)]
      exact hq.glue x hx
    · rw [hg₂ c hc, hg₁ b' hb'.1] at hzw
      obtain ⟨x, hx, hbx, rfl⟩ := he.exists_of_eq (hj₂ne b' hb') hc hzw.symm
      rw [hd.injOn₂ hb'.2 (hjk x).1 (hbx.trans (hjk x).2.symm)]
      exact (hq.glue x hx).symm
    · rw [hg₂ c hc, hg₂ c' hc'] at hzw
      rw [he.injOn₂ hc hc' hzw]
  have hf₁ : IsOpenEmbedding (U₁.domRestrict (g ∘ m₁)) := by
    have h : IsOpenEmbedding (U₁.domRestrict (l₁ ∘ j₂)) :=
      he.piece₁.comp (IsOpenEmbedding.of_comp
        (fun b : U₁ => (⟨j₂ b, hj₂ne b b.2⟩ : ({k₁ 0}ᶜ : Set N.carrier)))
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal
        (isOpenEmbedding_domRestrict_mono isOpen_compl_singleton hd.piece₂ hU₁ inter_subset_right))
    convert h using 1
    exact funext fun b => hg₁ b.1 b.2.1
  have hf₂ : IsOpenEmbedding (({k₂ 0}ᶜ : Set K.carrier).domRestrict (g ∘ m₂)) := by
    convert he.piece₂ using 1
    exact funext fun c => hg₂ c.1 c.2
  have hge : IsOpenEmbedding (({i 0}ᶜ : Set Q.carrier).domRestrict g) :=
    isOpenEmbedding_domRestrict_of_cover isOpen_compl_singleton
      (isOpenEmbedding_domRestrict_mono isOpen_compl_singleton hq.piece₁ hU₁ inter_subset_left)
      hq.piece₂ hW hf₁ hf₂ hginj
  have hgp : Q.orientation.PreservesOn M.orientation g {i 0}ᶜ := by
    refine (preservesOn_iff hQ hM isOpen_compl_singleton hge).2 fun z hz hzi => ?_
    rcases hW hz with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · have hbi :=
        (mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hq.piece₁ hb.1).1 hzi
      refine Carries.of_comp hU₁ hb (isOpenEmbedding_domRestrict_mono isOpen_compl_singleton
        hq.piece₁ hU₁ inter_subset_left) (hq.carries₁ hb.1 hbi) (((hd.carries₂ hb.2 hbi).comp
          (he.carries₁ (hj₂ne b hb) ((mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton
            hd.piece₂ hb.2).2 hbi))).congr ?_)
      filter_upwards [hU₁.mem_nhds hb] with b' hb'
      exact (hg₁ b' hb'.1).symm
    · have hci :=
        (mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hq.piece₂ hc).1 hzi
      refine Carries.of_comp isOpen_compl_singleton hc hq.piece₂ (hq.carries₂ hc hci)
        ((he.carries₂ hc hci).congr ?_)
      filter_upwards [isOpen_compl_singleton.mem_nhds hc] with c' hc'
      exact (hg₂ c' hc').symm
  -- the map of the first summand
  have hj₁ne : ∀ a ∈ ({i₁ 0}ᶜ : Set A.carrier), j₁ a ∈ ({k₁ 0}ᶜ : Set N.carrier) := fun a ha e =>
    hdisj a ha ⟨0, (mem_singleton_iff.1 e).symm⟩
  have hje : IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict (l₁ ∘ j₁)) :=
    he.piece₁.comp (IsOpenEmbedding.of_comp
      (fun a : ({i₁ 0}ᶜ : Set A.carrier) => (⟨j₁ a, hj₁ne a a.2⟩ : ({k₁ 0}ᶜ : Set N.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal hd.piece₁)
  have hglue : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      (l₁ ∘ j₁) (i₁ x) = g (i (EuclideanGeometry.inversion 0 1 x)) := fun x hx => by
    show l₁ (j₁ (i₁ x)) = g (m₁ (i₂ _))
    rw [hg₁ _ (hir _), hd.glue x hx]
  refine ⟨i₁, i, l₁ ∘ j₁, g, hd.chart₁, hi, hje, hge, ?_, hgp, ?_, ?_, hglue⟩
  · refine (preservesOn_iff hA hM isOpen_compl_singleton hje).2 fun a ha hai => ?_
    exact (hd.carries₁ ha hai).comp (he.carries₁ (hj₁ne a ha)
      ((mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hd.piece₁ ha).2 hai))
  · refine eq_univ_of_forall fun z => ?_
    rcases he.cover.ge (mem_univ z) with ⟨y, hy, rfl⟩ | ⟨c, hc, rfl⟩
    · rcases hd.cover.ge (mem_univ y) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact .inl ⟨a, ha, rfl⟩
      · have hb' : b ≠ k 0 := fun e => hy (by rw [e, (hjk 0).2]; rfl)
        exact .inr ⟨m₁ b, fun e => hb (hq.injOn₁ hb' (hir 0) e), hg₁ b hb'⟩
    · exact .inr ⟨m₂ c, hm₂i c hc, hg₂ c hc⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, w, hw, hwa⟩
      rcases hW hw with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · rw [hg₁ b hb.1] at hwa
        obtain ⟨x, hx, rfl, -⟩ := hd.exists_of_eq ha hb.2
          (he.injOn₁ (hj₁ne a ha) (hj₂ne b hb) hwa.symm)
        exact ⟨i₁ x, mem_image_of_mem i₁ hx, rfl⟩
      · rw [hg₂ c hc] at hwa
        obtain ⟨x, -, hax, -⟩ := he.exists_of_eq (hj₁ne a ha) hc hwa.symm
        exact absurd ⟨x, hax.symm⟩ (hdisj a ha)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem _ fun e => hx (hd.chart₁.injective e),
        i (EuclideanGeometry.inversion 0 1 x),
        fun e => inversion_zero_one_ne_zero hx (hi.injective e), (hglue x hx).symm⟩

/-- **Connected sums can be bracketed again**: from dimension two on, `(A # B) # K` is
`A # (B # K)` for connected `A` and `B`. -/
theorem IsConnectedSum.exists_assoc (hn : 1 < n) [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (h : IsConnectedSum A B N) (h' : IsConnectedSum N K M) :
    ∃ Q : OrientedManifold.{u} n, IsConnectedSum B K Q ∧ IsConnectedSum A Q M := by
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := h.exists_isSumBy
  obtain ⟨k₁, k₂, l₁, l₂, he⟩ := h'.exists_isSumBy
  have := B.isTopologicalManifold.t2Space
  have := hd.connectedSpace hn
  -- the first sum in a smaller chart of `B`, which leaves an open part of `B` to itself
  have hd' := hd.swap.squeeze.swap
  let W : Set B.carrier := (i₂ '' closedBall 0 2)ᶜ
  have hW : IsOpen W := ((isCompact_closedBall _ _).image
    hd.chart₂.continuous).isClosed.isOpen_compl
  have hpW : i₂ (EuclideanSpace.single 0 3) ∈ W := by
    rintro ⟨x, hx, hxp⟩
    rw [hd.chart₂.injective hxp, mem_closedBall_zero_iff] at hx
    norm_num at hx
  have hW0 : W ⊆ {(i₂ ∘ squeezeBall) 0}ᶜ := fun b hb e => hb ⟨0, by simp,
    ((mem_singleton_iff.1 e).trans (congrArg i₂ squeezeBall_zero)).symm⟩
  have hWe : IsOpenEmbedding (W.domRestrict j₂) :=
    isOpenEmbedding_domRestrict_mono isOpen_compl_singleton hd'.piece₂ hW hW0
  have hO : IsOpen (j₂ '' W) := range_domRestrict j₂ W ▸ hWe.isOpen_range
  -- the second chart there
  obtain ⟨k₁', k₂', l₁', l₂', he', hrange⟩ := he.exists_range_subset hO
    ⟨_, mem_image_of_mem j₂ hpW, (mem_manifoldInterior_iff_of_embedding hW hWe hpW).2
      (mem_manifoldInterior_of_chart hd.chart₂ _)⟩
  refine exists_assoc_of_range_subset hd' he' (hrange.trans (image_mono hW0)) fun a ha h => ?_
  obtain ⟨b, hb, hab⟩ := hrange h
  obtain ⟨x, -, -, hbx⟩ := hd'.exists_of_eq ha (hW0 hb) hab.symm
  exact hb ⟨_, mem_closedBall_zero_iff.2 (norm_squeezeBall_lt _).le, hbx.symm⟩

end TopManifold
