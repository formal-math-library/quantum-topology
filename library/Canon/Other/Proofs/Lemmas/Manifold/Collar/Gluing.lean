import Canon.Other.Proofs.Manifold.CollarGluing

/-!
# The pieces of a collar-gluing

Finitary manifolds are closed under homeomorphism and finite disjoint unions. Hence in a
collar-gluing the preimage of every complement of finitely many closed intervals of the open
interval is finitary.
-/

open Set TopologicalSpace

namespace Canon

variable {n : ℕ}

/-- Finitary manifolds are closed under homeomorphism. -/
theorem IsFinitaryManifold.of_homeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (h : IsFinitaryManifold n M) (e : M ≃ₜ N) : IsFinitaryManifold n N := by
  obtain ⟨hT, ι, hι, U, hcov, hgood⟩ := h
  refine ⟨e.t2Space, ι, hι, fun i ↦ Opens.comap ⟨e.symm, e.symm.continuous⟩ (U i), ?_, ?_⟩
  · refine Opens.ext (eq_univ_of_forall fun y ↦ ?_)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov ▸ Opens.mem_top (e.symm y))
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  intro s hs hne
  have key : ((s.inf fun i ↦ Opens.comap ⟨e.symm, e.symm.continuous⟩ (U i) : Opens N) : Set N) =
      e.symm ⁻¹' ((s.inf U : Opens M) : Set M) := by
    simp only [Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Opens.coe_comap,
      ContinuousMap.coe_mk, preimage_iInter, Function.comp_apply]
  rw [key] at hne ⊢
  obtain ⟨y, hy⟩ := hne
  obtain ⟨g⟩ := hgood s hs ⟨_, hy⟩
  exact ⟨(e.symm.subtype fun _ ↦ Iff.rfl).trans g⟩

/-- An empty space is a finitary manifold. -/
theorem IsFinitaryManifold.of_isEmpty (n : ℕ) (M : Type*) [TopologicalSpace M] [IsEmpty M] :
    IsFinitaryManifold n M := by
  refine ⟨⟨fun x ↦ isEmptyElim x⟩, Fin 0, inferInstance, fun i ↦ i.elim0, ?_, ?_⟩
  · exact Opens.ext (eq_univ_of_forall fun x ↦ isEmptyElim x)
  · intro s _ hne
    exact isEmptyElim hne.some

/-- Euclidean space is a finitary manifold. -/
theorem isFinitaryManifold_euclideanSpace (n : ℕ) :
    IsFinitaryManifold n (EuclideanSpace ℝ (Fin n)) :=
  ⟨inferInstance, Fin 1, inferInstance, fun _ ↦ ⊤, by simp, fun s hs _ ↦
    ⟨(Homeomorph.setCongr (by simp [Finset.inf_const hs])).trans (Homeomorph.Set.univ _)⟩⟩

/-- The union of two disjoint open finitary pieces is finitary. -/
theorem IsFinitaryManifold.union {M : Type*} [TopologicalSpace M] {A B : Set M} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (h₁ : IsFinitaryManifold n A)
    (h₂ : IsFinitaryManifold n B) : IsFinitaryManifold n (A ∪ B : Set M) := by
  obtain ⟨hT₁, ι, hι, U, hU, hgU⟩ := h₁
  obtain ⟨hT₂, κ, hκ, V, hV, hgV⟩ := h₂
  let iA : A → (A ∪ B : Set M) := inclusion subset_union_left
  let iB : B → (A ∪ B : Set M) := inclusion subset_union_right
  have hiA : Topology.IsOpenEmbedding iA :=
    .of_comp _ (hA.union hB).isOpenEmbedding_subtypeVal hA.isOpenEmbedding_subtypeVal
  have hiB : Topology.IsOpenEmbedding iB :=
    .of_comp _ (hA.union hB).isOpenEmbedding_subtypeVal hB.isOpenEmbedding_subtypeVal
  have hdisj : ∀ a b, iA a ≠ iB b := fun a b h ↦
    hAB.le_bot ⟨a.2, (congrArg Subtype.val h) ▸ b.2⟩
  let F : ι ⊕ κ → Opens (A ∪ B : Set M) := Sum.elim
    (fun i ↦ ⟨iA '' U i, hiA.isOpenMap _ (U i).isOpen⟩)
    (fun j ↦ ⟨iB '' V j, hiB.isOpenMap _ (V j).isOpen⟩)
  refine ⟨?_, ι ⊕ κ, inferInstance, F, ?_, ?_⟩
  · refine ⟨fun x y hxy ↦ ?_⟩
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
    · obtain ⟨O₁, O₂, h1, h2, h3, h4, h5⟩ := t2_separation (x := (⟨x.1, hx⟩ : A)) (y := ⟨y.1, hy⟩)
        fun h ↦ hxy (Subtype.ext (congrArg Subtype.val h :))
      exact ⟨iA '' O₁, iA '' O₂, hiA.isOpenMap _ h1, hiA.isOpenMap _ h2, ⟨_, h3, rfl⟩,
        ⟨_, h4, rfl⟩, disjoint_image_of_injective hiA.injective h5⟩
    · exact ⟨range iA, range iB, hiA.isOpen_range, hiB.isOpen_range, ⟨⟨x.1, hx⟩, rfl⟩,
        ⟨⟨y.1, hy⟩, rfl⟩, disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ hdisj a b (ha.trans hb.symm)⟩
    · exact ⟨range iB, range iA, hiB.isOpen_range, hiA.isOpen_range, ⟨⟨x.1, hx⟩, rfl⟩,
        ⟨⟨y.1, hy⟩, rfl⟩, disjoint_left.2 fun _ ⟨b, hb⟩ ⟨a, ha⟩ ↦ hdisj a b (ha.trans hb.symm)⟩
    · obtain ⟨O₁, O₂, h1, h2, h3, h4, h5⟩ := t2_separation (x := (⟨x.1, hx⟩ : B)) (y := ⟨y.1, hy⟩)
        fun h ↦ hxy (Subtype.ext (congrArg Subtype.val h :))
      exact ⟨iB '' O₁, iB '' O₂, hiB.isOpenMap _ h1, hiB.isOpenMap _ h2, ⟨_, h3, rfl⟩,
        ⟨_, h4, rfl⟩, disjoint_image_of_injective hiB.injective h5⟩
  · refine Opens.ext (eq_univ_of_forall fun x ↦ ?_)
    rcases x.2 with hx | hx
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU ▸ Opens.mem_top (⟨x.1, hx⟩ : A))
      exact Opens.mem_iSup.2 ⟨Sum.inl i, ⟨_, hi, rfl⟩⟩
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV ▸ Opens.mem_top (⟨x.1, hx⟩ : B))
      exact Opens.mem_iSup.2 ⟨Sum.inr i, ⟨_, hi, rfl⟩⟩
  intro s hs hne
  obtain ⟨x, hx'⟩ := hne
  have hx : x ∈ ⋂ k ∈ s, ((F k : Opens (A ∪ B : Set M)) : Set (A ∪ B : Set M)) := by
    simpa only [Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Function.comp_apply] using hx'
  rcases x.2 with hxA | hxB
  · have hs' : ∀ k ∈ s, k.isLeft := fun k hk ↦ by
      rcases k with i | j
      · rfl
      · obtain ⟨b, -, hb⟩ := mem_iInter₂.1 hx _ hk
        exact absurd hb.symm (hdisj ⟨x.1, hxA⟩ b)
    have himage : ((s.inf F : Opens (A ∪ B : Set M)) : Set (A ∪ B : Set M)) =
        iA '' ((s.toLeft.inf U : Opens A) : Set A) := by
      simp only [F, Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Function.comp_apply]
      obtain ⟨k₀, hk₀⟩ := hs
      refine Subset.antisymm (fun y hy ↦ ?_) ?_
      · rcases k₀ with i₀ | j₀
        · obtain ⟨a, -, rfl⟩ := mem_iInter₂.1 hy _ hk₀
          refine ⟨a, mem_iInter₂.2 fun i hi ↦ ?_, rfl⟩
          obtain ⟨a', ha', heq⟩ := mem_iInter₂.1 hy _ (Finset.mem_toLeft.1 hi)
          exact hiA.injective heq ▸ ha'
        · exact absurd (hs' _ hk₀) Bool.false_ne_true
      · rintro _ ⟨a, ha, rfl⟩
        refine mem_iInter₂.2 fun k hk ↦ ?_
        rcases k with i | j
        · exact ⟨a, mem_iInter₂.1 ha i (Finset.mem_toLeft.2 hk), rfl⟩
        · exact absurd (hs' _ hk) Bool.false_ne_true
    obtain ⟨a, ha, -⟩ := himage ▸ hx'
    obtain ⟨g⟩ := hgU s.toLeft (by
      obtain ⟨k, hk⟩ := hs
      rcases k with i | j
      · exact ⟨i, Finset.mem_toLeft.2 hk⟩
      · exact absurd (hs' _ hk) Bool.false_ne_true) ⟨a, ha⟩
    exact ⟨((Homeomorph.setCongr himage).trans (hiA.isEmbedding.homeomorphImage _).symm).trans g⟩
  · have hs' : ∀ k ∈ s, k.isRight := fun k hk ↦ by
      rcases k with i | j
      · obtain ⟨a, -, ha⟩ := mem_iInter₂.1 hx _ hk
        exact absurd ha (hdisj a ⟨x.1, hxB⟩)
      · rfl
    have himage : ((s.inf F : Opens (A ∪ B : Set M)) : Set (A ∪ B : Set M)) =
        iB '' ((s.toRight.inf V : Opens B) : Set B) := by
      simp only [F, Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Function.comp_apply]
      obtain ⟨k₀, hk₀⟩ := hs
      refine Subset.antisymm (fun y hy ↦ ?_) ?_
      · rcases k₀ with i₀ | j₀
        · exact absurd (hs' _ hk₀) Bool.false_ne_true
        · obtain ⟨b, -, rfl⟩ := mem_iInter₂.1 hy _ hk₀
          refine ⟨b, mem_iInter₂.2 fun j hj ↦ ?_, rfl⟩
          obtain ⟨b', hb', heq⟩ := mem_iInter₂.1 hy _ (Finset.mem_toRight.1 hj)
          exact hiB.injective heq ▸ hb'
      · rintro _ ⟨b, hb, rfl⟩
        refine mem_iInter₂.2 fun k hk ↦ ?_
        rcases k with i | j
        · exact absurd (hs' _ hk) Bool.false_ne_true
        · exact ⟨b, mem_iInter₂.1 hb j (Finset.mem_toRight.2 hk), rfl⟩
    obtain ⟨b, hb, -⟩ := himage ▸ hx'
    obtain ⟨g⟩ := hgV s.toRight (by
      obtain ⟨k, hk⟩ := hs
      rcases k with i | j
      · exact absurd (hs' _ hk) Bool.false_ne_true
      · exact ⟨j, Finset.mem_toRight.2 hk⟩) ⟨b, hb⟩
    exact ⟨((Homeomorph.setCongr himage).trans (hiB.isEmbedding.homeomorphImage _).symm).trans g⟩

/-- The disjoint union of two finitary manifolds is finitary. -/
theorem IsFinitaryManifold.sum {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (h₁ : IsFinitaryManifold n M) (h₂ : IsFinitaryManifold n N) :
    IsFinitaryManifold n (M ⊕ N) :=
  (IsFinitaryManifold.union isOpen_range_inl isOpen_range_inr
      (disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ Sum.inl_ne_inr (ha.trans hb.symm))
      (h₁.of_homeomorph Topology.IsEmbedding.inl.toHomeomorph)
      (h₂.of_homeomorph Topology.IsEmbedding.inr.toHomeomorph)).of_homeomorph
    ((Homeomorph.setCongr range_inl_union_range_inr).trans (Homeomorph.Set.univ _))

namespace IsCollarGluing

variable {M : Type} [TopologicalSpace M]

/-- A homeomorphism of `M₀ × (-1, 1)` with the part of it over a smaller open interval. -/
theorem nonempty_homeomorph_between {f : C(M, Icc (-1 : ℝ) 1)}
    (h : ∃ e : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} ≃ₜ
      {x : M | (f x : ℝ) = 0} × Ioo (-1 : ℝ) 1, ∀ x, ((e x).2 : ℝ) = f x.1) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Nonempty ({x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} ≃ₜ
      {x : M | a < (f x : ℝ) ∧ (f x : ℝ) < b}) := by
  obtain ⟨e, he⟩ := h
  let up : C(ℝ, ℝ) := ⟨fun t ↦ a + (t + 1) * ((b - a) / 2), by fun_prop⟩
  let dn : C(ℝ, ℝ) := ⟨fun t ↦ (t - a) * (2 / (b - a)) - 1, by fun_prop⟩
  have hpos : 0 < (b - a) / 2 := by linarith
  have hup : ∀ t ∈ Ioo (-1 : ℝ) 1, up t ∈ Ioo a b := fun t ht ↦ by
    have h1 : 0 < (t + 1) * ((b - a) / 2) := mul_pos (by linarith [ht.1]) hpos
    have h2 : (t + 1) * ((b - a) / 2) < 2 * ((b - a) / 2) :=
      mul_lt_mul_of_pos_right (by linarith [ht.2]) hpos
    exact ⟨by simp [up]; linarith, by simp [up]; linarith⟩
  have hdn : ∀ t ∈ Ioo a b, dn t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    have hq : 0 < 2 / (b - a) := div_pos two_pos (by linarith)
    have h1 : 0 < (t - a) * (2 / (b - a)) := mul_pos (by linarith [ht.1]) hq
    have h2 : (t - a) * (2 / (b - a)) < (b - a) * (2 / (b - a)) :=
      mul_lt_mul_of_pos_right (by linarith [ht.2]) hq
    rw [mul_div_cancel₀ _ (by linarith)] at h2
    exact ⟨by simp [dn]; linarith, by simp [dn]; linarith⟩
  have hne : b - a ≠ 0 := by linarith
  have hud : ∀ t, up (dn t) = t := fun t ↦ by simp [up, dn]; field_simp; ring
  have hdu : ∀ t, dn (up t) = t := fun t ↦ by simp [up, dn]; field_simp; ring
  have hwide : ∀ t ∈ Ioo a b, t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨{
    toFun := fun x ↦
      let y := e.symm ((e x).1, ⟨up (e x).2, hwide _ (hup _ (e x).2.2)⟩)
      ⟨y.1, by
        have hy := he y
        simp only [y, Homeomorph.apply_symm_apply] at hy
        exact mem_ofPred.2 (hy ▸ hup _ (e x).2.2 :)⟩
    invFun := fun y ↦
      let x : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} := ⟨y.1, hwide _ y.2⟩
      e.symm ((e x).1, ⟨dn (e x).2, hdn _ (by rw [he x]; exact y.2)⟩)
    left_inv := fun x ↦ ?_
    right_inv := fun y ↦ ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · dsimp only
    refine e.injective ((e.apply_symm_apply _).trans (Prod.ext ?_ (Subtype.ext ?_)))
    · exact (congrArg Prod.fst (e.apply_symm_apply
        ((e x).1, (⟨up (e x).2, hwide _ (hup _ (e x).2.2)⟩ : Ioo (-1 : ℝ) 1))) :)
    · exact (congrArg (fun q ↦ dn (q.2 : ℝ)) (e.apply_symm_apply
        ((e x).1, (⟨up (e x).2, hwide _ (hup _ (e x).2.2)⟩ : Ioo (-1 : ℝ) 1)))).trans (hdu _)
  · refine Subtype.ext ?_
    simp [hud]
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp ((continuous_fst.comp
      e.continuous).prodMk ((up.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp
        e.continuous))).subtype_mk _)))).subtype_mk _
  · have hc : Continuous fun y : {x : M | a < (f x : ℝ) ∧ (f x : ℝ) < b} ↦
        e (⟨y.1, hwide _ y.2⟩ : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1}) :=
      e.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact e.symm.continuous.comp ((continuous_fst.comp hc).prodMk
      ((dn.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp hc))).subtype_mk _))

/-- A reparametrisation of the interval which fixes a neighbourhood of `-1` moves the points of
`M` along the collar. -/
theorem exists_shift {f : C(M, Icc (-1 : ℝ) 1)}
    (e : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} ≃ₜ {x : M | (f x : ℝ) = 0} × Ioo (-1 : ℝ) 1)
    (he : ∀ x, ((e x).2 : ℝ) = f x.1) {c u v : ℝ} (hc : -1 < c) (hcv : c < v) (hu : u ≤ 1)
    (hv : v ≤ 1) (φ : C(ℝ, ℝ)) (hfix : ∀ t ≤ c, φ t = t)
    (hmap : ∀ t, -1 < t → t < u → φ t ∈ Ioo (-1 : ℝ) v) :
    ∃ Φ : C({x : M | (f x : ℝ) < u}, {x : M | (f x : ℝ) < v}),
      ∀ x, (¬ -1 < (f x.1 : ℝ) → (Φ x).1 = x.1) ∧
        ∀ hx : -1 < (f x.1 : ℝ), ∃ hy : -1 < (f (Φ x).1 : ℝ),
          (f (Φ x).1 : ℝ) = φ (f x.1) ∧
          (e ⟨(Φ x).1, hy, lt_of_lt_of_le (Φ x).2 hv⟩).1 =
            (e ⟨x.1, hx, lt_of_lt_of_le x.2 hu⟩).1 := by
  classical
  let P : ∀ x : {x : M | (f x : ℝ) < u}, -1 < (f x.1 : ℝ) →
      {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} := fun x hx ↦
    e.symm ((e ⟨x.1, hx, lt_of_lt_of_le x.2 hu⟩).1, ⟨φ (f x.1), (hmap _ hx x.2).1,
      lt_of_lt_of_le (hmap _ hx x.2).2 hv⟩)
  have hP : ∀ x hx, (f (P x hx).1 : ℝ) = φ (f x.1) ∧ e (P x hx) =
      ((e ⟨x.1, hx, lt_of_lt_of_le x.2 hu⟩).1, ⟨φ (f x.1), (hmap _ hx x.2).1,
        lt_of_lt_of_le (hmap _ hx x.2).2 hv⟩) := fun x hx ↦
    ⟨(he (P x hx)).symm.trans (congrArg (fun q ↦ (q.2 : ℝ)) (e.apply_symm_apply _)),
      e.apply_symm_apply _⟩
  have hPid : ∀ x hx, (f x.1 : ℝ) ≤ c → (P x hx).1 = x.1 := fun x hx hle ↦ by
    refine congrArg Subtype.val (e.injective ((hP x hx).2.trans (Prod.ext rfl (Subtype.ext ?_))) :
      P x hx = ⟨x.1, hx, lt_of_lt_of_le x.2 hu⟩)
    exact (hfix _ hle).trans (he ⟨x.1, hx, lt_of_lt_of_le x.2 hu⟩).symm
  let G : {x : M | (f x : ℝ) < u} → M := fun x ↦ if hx : -1 < (f x.1 : ℝ) then (P x hx).1 else x.1
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : -1 < (f x.1 : ℝ)
    · let O : Set {x : M | (f x : ℝ) < u} := {y | -1 < (f y.1 : ℝ)}
      have hO : IsOpen O := isOpen_lt continuous_const
        (continuous_subtype_val.comp (f.continuous.comp continuous_subtype_val))
      have hPc : Continuous fun y : O ↦ (P y.1 y.2).1 := by
        have hc : Continuous fun y : O ↦
            (⟨y.1.1, y.2, lt_of_lt_of_le y.1.2 hu⟩ :
              {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1}) :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        exact continuous_subtype_val.comp (e.symm.continuous.comp
          ((continuous_fst.comp (e.continuous.comp hc)).prodMk ((φ.continuous.comp
            (continuous_subtype_val.comp (f.continuous.comp
              (continuous_subtype_val.comp hc)))).subtype_mk _)))
      refine (continuousOn_iff_continuous_domRestrict.2 (hPc.congr fun y ↦ ?_)).continuousAt
        (hO.mem_nhds hx)
      show _ = G y.1
      simp only [G]
      split_ifs with h
      · rfl
      · exact absurd y.2 h
    · let O : Set {x : M | (f x : ℝ) < u} := {y | (f y.1 : ℝ) < c}
      have hO : IsOpen O := isOpen_lt
        (continuous_subtype_val.comp (f.continuous.comp continuous_subtype_val)) continuous_const
      have hx' : (f x.1 : ℝ) < c := by linarith [not_lt.1 hx]
      refine (continuous_subtype_val.continuousAt (x := x)).congr ?_
      filter_upwards [hO.mem_nhds hx'] with y hy
      simp only [G]
      split_ifs with h
      · exact (hPid y h (le_of_lt hy)).symm
      · rfl
  have hGv : ∀ x, (f (G x) : ℝ) < v := fun x ↦ by
    by_cases hx : -1 < (f x.1 : ℝ)
    · simp only [G, dif_pos hx, (hP x hx).1]
      exact (hmap _ hx x.2).2
    · simp only [G, dif_neg hx]
      linarith [not_lt.1 hx]
  refine ⟨⟨fun x ↦ ⟨G x, hGv x⟩, hG.subtype_mk _⟩, fun x ↦ ⟨fun hx ↦ dif_neg hx, ?_⟩⟩
  intro hx
  have hGx : G x = (P x hx).1 := dif_pos hx
  have hy : -1 < (f (G x) : ℝ) := by rw [hGx]; exact (P x hx).2.1
  have hy₁ : (f (G x) : ℝ) < 1 := by rw [hGx]; exact (P x hx).2.2
  refine ⟨hy, ?_, ?_⟩
  · show (f (G x) : ℝ) = _
    rw [hGx]
    exact (hP x hx).1
  · refine (congrArg (fun q ↦ (e q).1) (Subtype.ext hGx :
      (⟨G x, hy, hy₁⟩ : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1}) = P x hx)).trans ?_
    rw [(hP x hx).2]

/-- The piece over `[-1, 1)` is homeomorphic to that over `[-1, b)`. -/
theorem nonempty_homeomorph_below {f : C(M, Icc (-1 : ℝ) 1)}
    (h : ∃ e : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} ≃ₜ
      {x : M | (f x : ℝ) = 0} × Ioo (-1 : ℝ) 1, ∀ x, ((e x).2 : ℝ) = f x.1) {b : ℝ}
    (hb₀ : -1 < b) (hb : b ≤ 1) :
    Nonempty ({x : M | (f x : ℝ) < 1} ≃ₜ {x : M | (f x : ℝ) < b}) := by
  obtain ⟨e, he⟩ := h
  let c : ℝ := (b - 1) / 2
  have hc₀ : -1 < c := by simp only [c]; linarith
  have hcb : c < b := by simp only [c]; linarith
  have hc1 : c < 1 := by linarith
  let k : ℝ := (b - c) / (1 - c)
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  let up : C(ℝ, ℝ) := ⟨fun t ↦ min t c + k * (max t c - c), by fun_prop⟩
  let dn : C(ℝ, ℝ) := ⟨fun t ↦ min t c + k⁻¹ * (max t c - c), by fun_prop⟩
  have hup : ∀ t, -1 < t → t < 1 → up t ∈ Ioo (-1 : ℝ) b := fun t h₁ h₂ ↦ by
    rcases le_total t c with htc | htc
    · simp [up, min_eq_left htc, max_eq_right htc]; constructor <;> linarith
    · have h3 : k * (t - c) < k * (1 - c) := mul_lt_mul_of_pos_left (by linarith) hk
      rw [show k * (1 - c) = b - c from div_mul_cancel₀ _ (by linarith)] at h3
      have h4 : 0 ≤ k * (t - c) := mul_nonneg hk.le (by linarith)
      simp [up, min_eq_right htc, max_eq_left htc]; constructor <;> linarith
  have hdn : ∀ t, -1 < t → t < b → dn t ∈ Ioo (-1 : ℝ) 1 := fun t h₁ h₂ ↦ by
    rcases le_total t c with htc | htc
    · simp [dn, min_eq_left htc, max_eq_right htc]; constructor <;> linarith
    · have h3 : k⁻¹ * (t - c) < k⁻¹ * (b - c) :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hk)
      rw [show k⁻¹ * (b - c) = 1 - c by
        have : b - c ≠ 0 := by linarith
        simp only [k]
        field_simp] at h3
      have h4 : 0 ≤ k⁻¹ * (t - c) := mul_nonneg (inv_pos.2 hk).le (by linarith)
      simp [dn, min_eq_right htc, max_eq_left htc]; constructor <;> linarith
  have hinv : ∀ {p q : ℝ}, 0 < p → p * q = 1 → ∀ t : ℝ,
      min (min t c + p * (max t c - c)) c + q * (max (min t c + p * (max t c - c)) c - c) = t := by
    intro p q hp hpq t
    rcases le_total t c with htc | htc
    · simp [min_eq_left htc, max_eq_right htc]
    · have hge : c ≤ c + p * (t - c) := le_add_of_nonneg_right (mul_nonneg hp.le (by linarith))
      simp only [min_eq_right htc, max_eq_left htc, min_eq_right hge, max_eq_left hge]
      linear_combination (t - c) * hpq
  obtain ⟨Φ, hΦ⟩ := exists_shift e he hc₀ hcb le_rfl hb up
    (fun t ht ↦ by simp [up, min_eq_left ht, max_eq_right ht]) hup
  obtain ⟨Ψ, hΨ⟩ := exists_shift e he hc₀ hc1 hb le_rfl dn
    (fun t ht ↦ by simp [dn, min_eq_left ht, max_eq_right ht]) hdn
  refine ⟨⟨⟨Φ, Ψ, fun x ↦ ?_, fun y ↦ ?_⟩, Φ.continuous, Ψ.continuous⟩⟩
  · refine Subtype.ext ?_
    by_cases hx : -1 < (f x.1 : ℝ)
    · obtain ⟨hy, hyv, hye⟩ := (hΦ x).2 hx
      obtain ⟨hz, hzv, hze⟩ := (hΨ (Φ x)).2 hy
      exact (congrArg Subtype.val (e.injective (Prod.ext (hze.trans hye) (Subtype.ext (by
        rw [he, he]
        exact hzv.trans ((congrArg dn hyv).trans (hinv hk (mul_inv_cancel₀ hk.ne') _))))) :
        (⟨(Ψ (Φ x)).1, hz, (Ψ (Φ x)).2⟩ : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1}) =
          ⟨x.1, hx, x.2⟩) :)
    · have h₁ := (hΦ x).1 hx
      rw [(hΨ (Φ x)).1 (by rwa [h₁]), h₁]
  · refine Subtype.ext ?_
    by_cases hy : -1 < (f y.1 : ℝ)
    · obtain ⟨hx, hxv, hxe⟩ := (hΨ y).2 hy
      obtain ⟨hz, hzv, hze⟩ := (hΦ (Ψ y)).2 hx
      exact (congrArg Subtype.val (e.injective (Prod.ext (hze.trans hxe) (Subtype.ext (by
        rw [he, he]
        exact hzv.trans ((congrArg up hxv).trans
          (hinv (inv_pos.2 hk) (inv_mul_cancel₀ hk.ne') _))))) :
        (⟨(Φ (Ψ y)).1, hz, lt_of_lt_of_le (Φ (Ψ y)).2 hb⟩ :
          {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1}) = ⟨y.1, hy, lt_of_lt_of_le y.2 hb⟩) :)
    · have h₁ := (hΨ y).1 hy
      rw [(hΦ (Ψ y)).1 (by rwa [h₁]), h₁]

/-- The reversal of the interval `[-1, 1]`. -/
def reversal : C(Icc (-1 : ℝ) 1, Icc (-1 : ℝ) 1) :=
  ⟨fun t ↦ ⟨-(t : ℝ), neg_le_neg t.2.2, le_of_le_of_eq (neg_le_neg t.2.1) (neg_neg 1)⟩,
    (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩

/-- A trivialisation over the open interval gives one over the reversed interval. -/
theorem exists_trivialization_reversal {f : C(M, Icc (-1 : ℝ) 1)}
    (h : ∃ e : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} ≃ₜ
      {x : M | (f x : ℝ) = 0} × Ioo (-1 : ℝ) 1, ∀ x, ((e x).2 : ℝ) = f x.1) :
    ∃ e : {x : M | -1 < (reversal.comp f x : ℝ) ∧ (reversal.comp f x : ℝ) < 1} ≃ₜ
      {x : M | (reversal.comp f x : ℝ) = 0} × Ioo (-1 : ℝ) 1,
      ∀ x, ((e x).2 : ℝ) = reversal.comp f x.1 := by
  obtain ⟨e, he⟩ := h
  have hm : {x : M | -1 < -(f x : ℝ) ∧ -(f x : ℝ) < 1} =
      {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} :=
    ext fun x ↦ ⟨fun hx ↦ by simp only [mem_ofPred] at *; constructor <;> linarith [hx.1, hx.2],
      fun hx ↦ by simp only [mem_ofPred] at *; constructor <;> linarith [hx.1, hx.2]⟩
  have h0 : {x : M | -(f x : ℝ) = 0} = {x : M | (f x : ℝ) = 0} := ext fun x ↦ neg_eq_zero
  let r : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 :=
    (Homeomorph.neg ℝ).subtype fun t ↦ by
      show t ∈ Ioo (-1 : ℝ) 1 ↔ -t ∈ Ioo (-1 : ℝ) 1
      constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
  show ∃ e' : {x : M | -1 < -(f x : ℝ) ∧ -(f x : ℝ) < 1} ≃ₜ
      {x : M | -(f x : ℝ) = 0} × Ioo (-1 : ℝ) 1, ∀ x, ((e' x).2 : ℝ) = -(f x.1 : ℝ)
  refine ⟨((Homeomorph.setCongr hm).trans e).trans
    ((Homeomorph.setCongr h0.symm).prodCongr r), fun x ↦ ?_⟩
  show -((e (Homeomorph.setCongr hm x)).2 : ℝ) = -(f x.1 : ℝ)
  rw [he]
  rfl

/-- With a collar, the part over every open interval is finitary once the whole, the two pieces
and the collar are. -/
theorem finitary_interval_of_pieces {f : C(M, Icc (-1 : ℝ) 1)}
    (h : ∃ e : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} ≃ₜ
      {x : M | (f x : ℝ) = 0} × Ioo (-1 : ℝ) 1, ∀ x, ((e x).2 : ℝ) = f x.1)
    (hM : IsFinitaryManifold n M) (hl : IsFinitaryManifold n {x : M | (f x : ℝ) < 1})
    (hr : IsFinitaryManifold n {x : M | -1 < (f x : ℝ)})
    (hc : IsFinitaryManifold n {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1}) (a b : ℝ) :
    IsFinitaryManifold n {x : M | a < (f x : ℝ) ∧ (f x : ℝ) < b} := by
  by_cases hemp : b ≤ a ∨ b ≤ -1 ∨ 1 ≤ a
  · have : IsEmpty {x : M | a < (f x : ℝ) ∧ (f x : ℝ) < b} := ⟨fun x ↦ by
      have := (f x.1).2
      rcases x with ⟨x, h₁, h₂⟩
      rcases hemp with h | h | h <;> linarith [this.1, this.2]⟩
    exact .of_isEmpty n _
  obtain ⟨hab, hb₀, ha₁⟩ : a < b ∧ -1 < b ∧ a < 1 := by simpa [not_or] using hemp
  rcases lt_or_ge a (-1) with ha | ha <;> rcases lt_or_ge 1 b with hb | hb
  · refine hM.of_homeomorph ((Homeomorph.Set.univ M).symm.trans
      (Homeomorph.setCongr (ext fun x ↦ iff_of_true trivial ?_)))
    exact ⟨by linarith [(f x).2.1], by linarith [(f x).2.2]⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_below h hb₀ hb
    exact hl.of_homeomorph (e.trans (Homeomorph.setCongr
      (ext fun x ↦ ⟨fun hx ↦ ⟨by linarith [(f x).2.1], hx⟩, And.right⟩)))
  · obtain ⟨e⟩ := nonempty_homeomorph_below (exists_trivialization_reversal h)
      (b := -a) (by linarith) (by linarith)
    refine IsFinitaryManifold.of_homeomorph ?_ (e.trans (Homeomorph.setCongr (ext fun x ↦
      ⟨fun (hx : -(f x : ℝ) < -a) ↦ ⟨by linarith, by linarith [(f x).2.2]⟩,
        fun hx ↦ show -(f x : ℝ) < -a by linarith [hx.1]⟩)))
    exact hr.of_homeomorph (Homeomorph.setCongr (ext fun x ↦
      ⟨fun (hx : -1 < (f x : ℝ)) ↦ show -(f x : ℝ) < 1 by linarith,
        fun (hx : -(f x : ℝ) < 1) ↦ show -1 < (f x : ℝ) by linarith⟩))
  · obtain ⟨e⟩ := nonempty_homeomorph_between h ha hab hb
    exact hc.of_homeomorph e

/-- A collar-gluing from its finitary whole, pieces and collar. -/
theorem of_pieces {f : C(M, Icc (-1 : ℝ) 1)} (hM : IsFinitaryManifold n M)
    (hl : IsFinitaryManifold n {x : M | (f x : ℝ) < 1})
    (hr : IsFinitaryManifold n {x : M | -1 < (f x : ℝ)})
    (hc : IsFinitaryManifold n {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1})
    (hN : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) {x : M | (f x : ℝ) = 0}))
    (h : ∃ e : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} ≃ₜ
      {x : M | (f x : ℝ) = 0} × Ioo (-1 : ℝ) 1, ∀ x, ((e x).2 : ℝ) = f x.1) :
    IsCollarGluing n f :=
  ⟨finitary_interval_of_pieces h hM hl hr hc, hN, h⟩

/-- The whole of a collar-gluing is finitary. -/
theorem finitary {f : C(M, Icc (-1 : ℝ) 1)} (h : IsCollarGluing n f) : IsFinitaryManifold n M :=
  (h.finitary_interval (-2) 2).of_homeomorph ((Homeomorph.setCongr (t := univ) (ext fun x ↦
    iff_of_true (show -2 < (f x : ℝ) ∧ (f x : ℝ) < 2 from
      ⟨by linarith [(f x).2.1], by linarith [(f x).2.2]⟩) trivial)).trans (Homeomorph.Set.univ M))

/-- The preimage of an open interval less finitely many closed intervals is finitary. -/
theorem finitary_preimage {f : C(M, Icc (-1 : ℝ) 1)} (h : IsCollarGluing n f) :
    ∀ (I : List (ℝ × ℝ)), (∀ i ∈ I, i.1 ≤ i.2) → ∀ a b : ℝ,
      IsFinitaryManifold n
        {x : M | a < (f x : ℝ) ∧ (f x : ℝ) < b ∧ ∀ i ∈ I, (f x : ℝ) ∉ Icc i.1 i.2}
  | [], _, a, b => (h.finitary_interval a b).of_homeomorph (Homeomorph.setCongr (ext fun x ↦
      ⟨fun hx ↦ ⟨hx.1, hx.2, fun _ hi ↦ nomatch hi⟩, fun hx ↦ ⟨hx.1, hx.2.1⟩⟩))
  | (p, q) :: I, hI, a, b => by
    have hpq : p ≤ q := hI (p, q) List.mem_cons_self
    have hI' : ∀ i ∈ I, i.1 ≤ i.2 := fun i hi ↦ hI i (List.mem_cons_of_mem _ hi)
    have hopen : ∀ c d : ℝ,
        IsOpen {x : M | c < (f x : ℝ) ∧ (f x : ℝ) < d ∧
          ∀ i ∈ I, (f x : ℝ) ∉ Icc i.1 i.2} := fun c d ↦ by
      have hf : Continuous fun x ↦ (f x : ℝ) := continuous_subtype_val.comp f.continuous
      refine (isOpen_lt continuous_const hf).inter ((isOpen_lt hf continuous_const).inter ?_)
      have hI : {x : M | ∀ i ∈ I, (f x : ℝ) ∉ Icc i.1 i.2} =
          ⋂ i ∈ (I.toFinset : Set (ℝ × ℝ)), ((fun x ↦ (f x : ℝ)) ⁻¹' Icc i.1 i.2)ᶜ := by
        ext x
        simp
      show IsOpen {x : M | ∀ i ∈ I, (f x : ℝ) ∉ Icc i.1 i.2}
      rw [hI]
      exact I.toFinset.finite_toSet.isOpen_biInter
        fun i _ ↦ (isClosed_Icc.preimage hf).isOpen_compl
    refine ((IsFinitaryManifold.union (hopen a (min b p)) (hopen (max a q) b)
      (disjoint_left.2 fun x hx hx' ↦ ?_) (h.finitary_preimage I hI' a (min b p))
      (h.finitary_preimage I hI' (max a q) b))).of_homeomorph
        (Homeomorph.setCongr (ext fun x ↦ ?_))
    · linarith [min_le_right b p, le_max_right a q, hx.2.1, hx'.1]
    · simp only [mem_union, mem_ofPred, lt_min_iff, max_lt_iff, List.forall_mem_cons, mem_Icc,
        not_and_or, not_le]
      constructor
      · rintro (⟨h₁, ⟨h₂, h₃⟩, h₄⟩ | ⟨⟨h₁, h₂⟩, h₃, h₄⟩)
        · exact ⟨h₁, h₂, Or.inl h₃, h₄⟩
        · exact ⟨h₁, h₃, Or.inr h₂, h₄⟩
      · rintro ⟨h₁, h₂, h₃ | h₃, h₄⟩
        · exact Or.inl ⟨h₁, ⟨h₂, h₃⟩, h₄⟩
        · exact Or.inr ⟨⟨h₁, h₃⟩, h₂, h₄⟩

end IsCollarGluing

end Canon
