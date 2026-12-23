import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.BallUnion
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Mathlib.Topology.Separation.Profinite

/-!
# Leaving out slabs

If the complement of disjoint slabs in a three-manifold with boundary consists of closed balls, a
slab between two different balls may be left out: with the two balls it forms one ball, and the
other balls stay components. So the slabs of a forest on the balls may all be left out.

## Main results

* `SlabsInBody.comp`: some of the slabs are again slabs in the manifold;
* `SlabsInBody.forall_nonempty_homeomorph_of_merge`: one slab left out;
* `SlabsInBody.forall_nonempty_homeomorph_of_forest`: the slabs of a forest left out;
* `SlabsInBody.exists_one_ball_per_component`: as many left out as leave one ball to a component.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m g : ℕ} {U F : Set X}

omit [T2Space X] in
/-- A slab is a ball with both faces in its sphere. -/
theorem exists_slab_ball {f : Slab → X} (hf : IsEmbedding f) :
    ∃ φ : closedBall (0 : E3) 1 → X, IsEmbedding φ ∧ range φ = range f ∧
      ∀ b z, f (z, faceLevel b) ∈ φ '' {p | ‖p.1‖ = 1} := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_cylinder_closedBall
  let θ : Icc (-1 : ℝ) 1 ≃ₜ unitInterval := iccHomeoI (-1) 1 (by norm_num)
  let Φ : Slab ≃ₜ closedBall (0 : E3) 1 :=
    ((Homeomorph.refl (closedBall (0 : E2) 1)).prodCongr θ).trans Θ
  refine ⟨f ∘ Φ.symm, hf.comp Φ.symm.isEmbedding, Φ.symm.surjective.range_comp f, fun b z =>
    ⟨Φ (z, faceLevel b), (hΘ _).2 (.inr ?_), congrArg f (Φ.symm_apply_apply _)⟩⟩
  cases b
  · exact .inl (Subtype.ext (by simp [θ, faceLevel]))
  · exact .inr (Subtype.ext (by simp [θ, faceLevel]))

/-- A component of a compact set is separated from two others by a relatively clopen compact
part. -/
theorem exists_clopen_part {C : Set X} (hC : IsCompact C) {x a b : X} (hx : x ∈ C)
    (ha : x ∉ connectedComponentIn C a) (hb : x ∉ connectedComponentIn C b) :
    ∃ W, W ⊆ C ∧ x ∈ W ∧ IsCompact W ∧ IsCompact (C \ W) ∧
      Disjoint W (connectedComponentIn C a) ∧ Disjoint W (connectedComponentIn C b) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hsep : ∀ c, x ∉ connectedComponentIn C c → ∃ W : Set C, IsClopen W ∧ ⟨x, hx⟩ ∈ W ∧
      Disjoint (Subtype.val '' W) (connectedComponentIn C c) := fun c hc => by
    by_cases hcC : c ∈ C
    · rw [connectedComponentIn_eq_image hcC] at hc ⊢
      have h1 : (⟨x, hx⟩ : C) ∉ connectedComponent (⟨c, hcC⟩ : C) :=
        fun h' => hc (mem_image_of_mem _ h')
      rw [connectedComponent_eq_iInter_isClopen, mem_iInter, Classical.not_forall] at h1
      obtain ⟨⟨W, hW, hcW⟩, hxW⟩ := h1
      refine ⟨Wᶜ, hW.compl, hxW, (Set.disjoint_image_iff Subtype.val_injective).2 ?_⟩
      exact disjoint_compl_left.mono_right (hW.connectedComponent_subset hcW)
    · exact ⟨univ, isClopen_univ, mem_univ _, by
        simp [connectedComponentIn_eq_empty hcC]⟩
  obtain ⟨V, hV, hxV, hVa⟩ := hsep a ha
  obtain ⟨W, hW, hxW, hWb⟩ := hsep b hb
  refine ⟨Subtype.val '' (V ∩ W), Subtype.coe_image_subset _ _, ⟨⟨x, hx⟩, ⟨hxV, hxW⟩, rfl⟩,
    (hV.inter hW).isClosed.isCompact.image continuous_subtype_val, ?_,
    hVa.mono_left (image_mono inter_subset_left), hWb.mono_left (image_mono inter_subset_right)⟩
  have hdiff : C \ Subtype.val '' (V ∩ W) = Subtype.val '' (V ∩ W)ᶜ := by
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
  rw [hdiff]
  exact (hV.inter hW).compl.isClosed.isCompact.image continuous_subtype_val

namespace SlabsInBody

omit [T2Space X] in
/-- Some of the slabs lie in the manifold as well. -/
theorem comp {e : Fin m → Slab → X} (h : SlabsInBody e U F) {σ : Fin g → Fin m}
    (hσ : Injective σ) : SlabsInBody (e ∘ σ) U F :=
  ⟨h.isManifold, h.isCompact, h.boundary_eq, fun i => h.isEmbedding (σ i),
    fun i => h.range_subset (σ i), fun i => h.mem_iff (σ i),
    fun _ _ hne => h.disjoint (hσ.ne hne)⟩

/-- With a slab between two balls left out the components are balls, and two points of the old
complement share one only if they did before or both lie in the joined balls. -/
theorem nonempty_homeomorph_and_subset_of_merge {e : Fin (m + 1) → Slab → X}
    (h : SlabsInBody e U F)
    (hball : ∀ x ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) x ≃ₜ closedBall (0 : E3) 1))
    {i₀ : Fin (m + 1)} {z w : closedBall (0 : E2) 1}
    (hsep : slabFace e (i₀, false) w ∉
      connectedComponentIn (slabComplement e U) (slabFace e (i₀, true) z)) :
    (∀ x ∈ slabComplement (e ∘ i₀.succAbove) U, Nonempty (connectedComponentIn
      (slabComplement (e ∘ i₀.succAbove) U) x ≃ₜ closedBall (0 : E3) 1)) ∧
    ∀ x ∈ slabComplement e U, ∀ y ∈ slabComplement e U,
      y ∈ connectedComponentIn (slabComplement (e ∘ i₀.succAbove) U) x →
      y ∈ connectedComponentIn (slabComplement e U) x ∨
        ∀ a ∈ ({x, y} : Set X),
          a ∈ connectedComponentIn (slabComplement e U) (slabFace e (i₀, true) z) ∪
            connectedComponentIn (slabComplement e U) (slabFace e (i₀, false) w) := by
  set C := slabComplement e U with hC
  set C' := slabComplement (e ∘ i₀.succAbove) U with hC'
  set A := connectedComponentIn C (slabFace e (i₀, true) z) with hA
  set B := connectedComponentIn C (slabFace e (i₀, false) w) with hB
  have hmem := slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint
  have hfsub : ∀ p u, range (slabFace e p) ⊆ connectedComponentIn C (slabFace e p u) := fun p u =>
    (h.isPreconnected_range_slabFace p).subset_connectedComponentIn (mem_range_self u)
      (range_subset_iff.2 (hmem p))
  have hfA : range (slabFace e (i₀, true)) ⊆ A := hfsub _ z
  have hfB : range (slabFace e (i₀, false)) ⊆ B := hfsub _ w
  have hAB : ∀ x, x ∈ A → x ∉ B := fun x hxA hxB => hsep <| by
    rw [hA, connectedComponentIn_eq hxA, ← connectedComponentIn_eq hxB]
    exact mem_connectedComponentIn (hmem _ w)
  have hCC : C' = C ∪ range (e i₀) := by
    ext x
    simp only [hC', hC, slabComplement, Set.mem_union, Set.mem_sdiff, mem_iUnion, not_exists]
    constructor
    · rintro ⟨hxU, hx⟩
      by_cases hi : x ∈ slabInterior e i₀
      · exact .inr (image_subset_range _ _ hi)
      · refine .inl ⟨hxU, fun j => ?_⟩
        rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨k, rfl⟩
        exacts [hi, hx k]
    · rintro (⟨hxU, hx⟩ | ⟨u, rfl⟩)
      · exact ⟨hxU, fun k => hx (i₀.succAbove k)⟩
      · refine ⟨h.range_subset i₀ (mem_range_self u), fun k ⟨u', _, hu'⟩ => ?_⟩
        exact i₀.succAbove_ne k (slab_apply_eq h.isEmbedding h.disjoint hu').1
  have hslab : range (e i₀) ∩ C ⊆
      range (slabFace e (i₀, true)) ∪ range (slabFace e (i₀, false)) := by
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1 hu
    cases b
    exacts [.inr ⟨u.1, congrArg (e i₀) (Prod.ext rfl hb.symm)⟩,
      .inl ⟨u.1, congrArg (e i₀) (Prod.ext rfl hb.symm)⟩]
  -- the two balls and the slab between them form a ball
  have hsphere : ∀ p u, ∃ φ : closedBall (0 : E3) 1 → X, IsEmbedding φ ∧
      range φ = connectedComponentIn C (slabFace e p u) ∧
      range (slabFace e p) ⊆ φ '' {a | ‖a.1‖ = 1} := fun p u => by
    obtain ⟨ψ⟩ := hball _ (hmem p u)
    refine ⟨Subtype.val ∘ ψ.symm, IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding, ?_, ?_⟩
    · rw [ψ.symm.surjective.range_comp, Subtype.range_coe]
    · rintro _ ⟨v, rfl⟩
      exact ⟨ψ ⟨_, hfsub p u (mem_range_self v)⟩,
        (h.norm_apply_eq_one_iff ψ _).2 (.inr ⟨p, mem_range_self v⟩),
        congrArg Subtype.val (ψ.symm_apply_apply _)⟩
  obtain ⟨φA, hφA, hAr, hAS⟩ := hsphere (i₀, true) z
  obtain ⟨φB, hφB, hBr, hBS⟩ := hsphere (i₀, false) w
  obtain ⟨φ, hφ, hφr, hφS⟩ := exists_slab_ball (h.isEmbedding i₀)
  have hfe : ∀ b, IsEmbedding (slabFace e (i₀, b)) := fun b =>
    (((h.isEmbedding i₀).continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous (slabFace e (i₀, b))).isClosedEmbedding fun u v huv =>
      congrArg Prod.fst ((h.isEmbedding i₀).injective huv)).isEmbedding
  obtain ⟨χ₁, hχ₁, hχ₁r, hχ₁S⟩ := exists_isEmbedding_union_of_disc hφA hφ (hfe true) hAS
    (range_subset_iff.2 (hφS true)) (by
      rw [hAr, hφr]
      rintro x ⟨hxA, hxs⟩
      exact (hslab ⟨hxs, connectedComponentIn_subset _ _ hxA⟩).resolve_right fun hx =>
        hAB x hxA (hfB hx))
  obtain ⟨χ, hχ, hχr, -⟩ := exists_isEmbedding_union_of_disc hχ₁ hφB (hfe false)
    (fun x hx => hχ₁S ⟨.inr (by
        obtain ⟨u, rfl⟩ := hx
        exact hφS false u), fun hxt => hAB x (hfA hxt) (hfB hx)⟩) hBS (by
      rw [hχ₁r, hAr, hφr, hBr]
      rintro x ⟨hx | hx, hxB⟩
      · exact (hAB x hx hxB).elim
      · exact (hslab ⟨hx, connectedComponentIn_subset _ _ hxB⟩).resolve_left fun hxt =>
          hAB x (hfA hxt) hxB)
  rw [hχ₁r, hAr, hφr, hBr] at hχr
  -- the other components stay
  have hstay : ∀ x ∈ C, x ∉ A → x ∉ B →
      connectedComponentIn C' x = connectedComponentIn C x := fun x hx hxA hxB => by
    obtain ⟨W, hWC, hxW, hWc, hWc', hWA, hWB⟩ :=
      exists_clopen_part h.isCompact_slabComplement hx hxA hxB
    have hsub : connectedComponentIn C' x ⊆ C := by
      refine Subset.trans ((isPreconnected_iff_subset_of_disjoint_closed.1
        isPreconnected_connectedComponentIn W ((C \ W) ∪ range (e i₀)) hWc.isClosed
        (hWc'.union (isCompact_range (h.isEmbedding i₀).continuous)).isClosed ?_
        ?_).resolve_right fun hr => ?_) hWC
      · refine (connectedComponentIn_subset _ _).trans (hCC.le.trans ?_)
        rintro y (hy | hy)
        exacts [(em (y ∈ W)).imp id fun hn => .inl ⟨hy, hn⟩, .inr (.inr hy)]
      · refine eq_empty_of_forall_notMem fun y ⟨_, hyW, hy⟩ => ?_
        rcases hy with hy | hy
        · exact hy.2 hyW
        · rcases hslab ⟨hy, hWC hyW⟩ with hy' | hy'
          exacts [disjoint_left.1 hWA hyW (hfA hy'), disjoint_left.1 hWB hyW (hfB hy')]
      · rcases hr (mem_connectedComponentIn (hCC ▸ .inl hx)) with hy | hy
        · exact hy.2 hxW
        · exact (hslab ⟨hy, hx⟩).elim (fun hy => hxA (hfA hy)) fun hy => hxB (hfB hy)
    exact subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hCC ▸ .inl hx)) hsub)
      (connectedComponentIn_mono _ (hCC ▸ subset_union_left))
  have hKC : range χ ∩ C ⊆ A ∪ B := by
    rw [hχr]
    rintro x ⟨(hx | hx) | hx, hxC⟩
    exacts [.inl hx, (hslab ⟨hx, hxC⟩).imp (fun hy => hfA hy) fun hy => hfB hy, .inr hx]
  have hjoined : ∀ x ∈ range χ, connectedComponentIn C' x = range χ := fun x hx => by
    have hKC' : range χ ⊆ C' := by
      rw [hχr, hCC]
      exact union_subset (union_subset_union_left _ (connectedComponentIn_subset _ _))
        ((connectedComponentIn_subset _ _).trans subset_union_left)
    refine subset_antisymm (fun y hy => by_contra fun hyK => ?_) ?_
    · rw [hχr, Set.mem_union, Set.mem_union, not_or, not_or] at hyK
      have hyC : y ∈ C :=
        (hCC.le (connectedComponentIn_subset _ _ hy)).resolve_right hyK.1.2
      have hxy : x ∈ connectedComponentIn C y := by
        rw [← hstay y hyC hyK.1.1 hyK.2, ← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn (hKC' hx)
      rcases hKC ⟨hx, connectedComponentIn_subset _ _ hxy⟩ with hxA | hxB
      · exact hyK.1.1 (by
          rw [connectedComponentIn_eq hxA, ← connectedComponentIn_eq hxy]
          exact mem_connectedComponentIn hyC)
      · exact hyK.2 (by
          rw [connectedComponentIn_eq hxB, ← connectedComponentIn_eq hxy]
          exact mem_connectedComponentIn hyC)
    · have : PreconnectedSpace (closedBall (0 : E3) 1) :=
        Subtype.preconnectedSpace (convex_closedBall (0 : E3) 1).isPreconnected
      exact (isPreconnected_range hχ.continuous).subset_connectedComponentIn hx hKC'
  have hout : ∀ x, x ∉ range χ → x ∉ A ∧ x ∉ B := fun x hx => by
    rw [hχr] at hx
    exact ⟨fun h' => hx (.inl (.inl h')), fun h' => hx (.inr h')⟩
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases hK : x ∈ range χ
    · exact ⟨(hχ.toHomeomorph.trans (Homeomorph.setCongr (hjoined x hK).symm)).symm⟩
    · have hxC : x ∈ C := (hCC.le hx).resolve_right fun h' => hK (hχr ▸ .inl (.inr h'))
      rw [hstay x hxC (hout x hK).1 (hout x hK).2]
      exact hball x hxC
  · by_cases hK : x ∈ range χ
    · rw [hjoined x hK] at hxy
      refine .inr ?_
      rintro a (rfl | rfl)
      exacts [hKC ⟨hK, hx⟩, hKC ⟨hxy, hy⟩]
    · exact .inl (hstay x hx (hout x hK).1 (hout x hK).2 ▸ hxy)

/-- A slab between two different balls of the complement may be left out: the components of the
complement are still balls. -/
theorem forall_nonempty_homeomorph_of_merge {e : Fin (m + 1) → Slab → X} (h : SlabsInBody e U F)
    (hball : ∀ x ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) x ≃ₜ closedBall (0 : E3) 1))
    {i₀ : Fin (m + 1)} {z w : closedBall (0 : E2) 1}
    (hsep : slabFace e (i₀, false) w ∉
      connectedComponentIn (slabComplement e U) (slabFace e (i₀, true) z)) :
    ∀ x ∈ slabComplement (e ∘ i₀.succAbove) U, Nonempty (connectedComponentIn
      (slabComplement (e ∘ i₀.succAbove) U) x ≃ₜ closedBall (0 : E3) 1) :=
  (h.nonempty_homeomorph_and_subset_of_merge hball hsep).1

/-- The slabs of a forest on the balls may be left out: if they come in an order in which each
joins two classes of the ones before it, the components of the complement of the others are
balls. -/
theorem forall_nonempty_homeomorph_of_forest {V : Type*} {v : Fin m × Bool → V}
    {e : Fin m → Slab → X} (h : SlabsInBody e U F)
    (hball : ∀ x ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) x ≃ₜ closedBall (0 : E3) 1))
    (hv : ∀ p q z w,
      slabFace e q w ∈ connectedComponentIn (slabComplement e U) (slabFace e p z) → v p = v q)
    {σ : Fin g → Fin m} (hσ : Injective σ) (L : List (Fin m)) (hL : ∀ i, i ∈ L ↔ i ∉ range σ)
    (hjoin : ∀ l₁ j l₂, L = l₁ ++ j :: l₂ →
      ¬ Relation.EqvGen (fun a b => ∃ i ∈ l₁, v (i, true) = a ∧ v (i, false) = b)
        (v (j, true)) (v (j, false))) :
    ∀ x ∈ slabComplement (e ∘ σ) U,
      Nonempty (connectedComponentIn (slabComplement (e ∘ σ) U) x ≃ₜ closedBall (0 : E3) 1) := by
  suffices hs : (∀ x ∈ slabComplement (e ∘ σ) U,
      Nonempty (connectedComponentIn (slabComplement (e ∘ σ) U) x ≃ₜ closedBall (0 : E3) 1)) ∧
      ∀ p q z w, slabFace (e ∘ σ) q w ∈
        connectedComponentIn (slabComplement (e ∘ σ) U) (slabFace (e ∘ σ) p z) →
        Relation.EqvGen (fun a b => ∃ i ∈ L, v (i, true) = a ∧ v (i, false) = b)
          (v (σ p.1, p.2)) (v (σ q.1, q.2)) from hs.1
  induction L using List.reverseRecOn generalizing g with
  | nil =>
    have heq : slabComplement (e ∘ σ) U = slabComplement e U := by
      have hs : Surjective σ := fun i => by simpa using hL i
      exact congrArg (U \ ·) (hs.iUnion_comp (slabInterior e))
    rw [heq]
    exact ⟨hball, fun p q z w hpq => hv (σ p.1, p.2) (σ q.1, q.2) z w hpq ▸ .refl _⟩
  | append_singleton l j IH =>
    have hj : j ∉ range σ := (hL j).1 (by simp)
    have hjl : j ∉ l := fun hmem => hjoin l j [] rfl (.rel _ _ ⟨j, hmem, rfl, rfl⟩)
    obtain ⟨hb, hcls⟩ := IH (σ := Fin.cons j σ) (Fin.cons_injective_iff.2 ⟨hj, hσ⟩)
      (fun i => by
        rw [Fin.range_cons, Set.mem_insert_iff, not_or, ← hL i, List.mem_append]
        grind)
      fun l₁ k l₂ hl => hjoin l₁ k (l₂ ++ [j]) (by rw [hl]; simp)
    set τ : Fin (g + 1) → Fin m := Fin.cons j σ
    set z₀ : closedBall (0 : E2) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hτ := h.comp (σ := τ) (Fin.cons_injective_iff.2 ⟨hj, hσ⟩)
    have hsep : slabFace (e ∘ τ) (0, false) z₀ ∉ connectedComponentIn (slabComplement (e ∘ τ) U)
        (slabFace (e ∘ τ) (0, true) z₀) := fun hm => by
      simpa [τ] using hjoin l j [] rfl (by simpa [τ] using hcls (0, true) (0, false) _ _ hm)
    obtain ⟨hb', hcls'⟩ := hτ.nonempty_homeomorph_and_subset_of_merge hb hsep
    have heq : (e ∘ τ) ∘ Fin.succAbove 0 = e ∘ σ := funext fun i => by simp [τ]
    rw [heq] at hb' hcls'
    refine ⟨hb', fun p q z w hpq => ?_⟩
    have hface : ∀ (r : Fin g × Bool) u,
        slabFace (e ∘ τ) (r.1.succ, r.2) u = slabFace (e ∘ σ) r u := fun r u => by
      simp [slabFace, τ]
    have hmem := slabFace_mem_slabComplement hτ.isEmbedding hτ.range_subset hτ.disjoint
    have hmono : ∀ a b, Relation.EqvGen (fun a b => ∃ i ∈ l, v (i, true) = a ∧ v (i, false) = b)
        a b → Relation.EqvGen
          (fun a b => ∃ i ∈ l ++ [j], v (i, true) = a ∧ v (i, false) = b) a b := fun a b hab =>
      hab.mono fun _ _ ⟨i, hi, h'⟩ => ⟨i, List.mem_append_left _ hi, h'⟩
    rcases hcls' _ (hface p z ▸ hmem (p.1.succ, p.2) z) _ (hface q w ▸ hmem (q.1.succ, q.2) w)
      hpq with hc | hc
    · rw [← hface p, ← hface q] at hc
      simpa [τ] using hmono _ _ (hcls _ _ _ _ hc)
    · have hto : ∀ r u, slabFace (e ∘ σ) r u ∈ ({slabFace (e ∘ σ) p z, slabFace (e ∘ σ) q w} :
          Set X) → Relation.EqvGen (fun a b => ∃ i ∈ l ++ [j], v (i, true) = a ∧ v (i, false) = b)
            (v (j, true)) (v (σ r.1, r.2)) := fun r u hr => by
        rcases hc _ hr with hr' | hr' <;> rw [← hface r] at hr'
        · simpa [τ] using hmono _ _ (hcls _ _ _ _ hr')
        · refine .trans _ (v (j, false)) _ (.rel _ _ ⟨j, by simp, rfl, rfl⟩) ?_
          simpa [τ] using hmono _ _ (hcls _ _ _ _ hr')
      exact .trans _ _ _ (.symm _ _ (hto p z (.inl rfl))) (hto q w (.inr rfl))

/-- Slabs which cut into balls may be chosen to cut each component into one ball: a system with
fewest slabs has no slab between two balls. -/
theorem exists_one_ball_per_component {e : Fin m → Slab → X} (h : SlabsInBody e U F)
    (hball : ∀ x ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) x ≃ₜ closedBall (0 : E3) 1)) :
    ∃ (n : ℕ) (e' : Fin n → Slab → X), SlabsInBody e' U F ∧
      (∀ x ∈ slabComplement e' U,
        Nonempty (connectedComponentIn (slabComplement e' U) x ≃ₜ closedBall (0 : E3) 1)) ∧
      ∀ x ∈ slabComplement e' U, connectedComponentIn U x ∩ slabComplement e' U ⊆
        connectedComponentIn (slabComplement e' U) x := by
  induction m with
  | zero => exact ⟨0, e, h, hball, fun x hx => by simp [slabComplement]⟩
  | succ m ih =>
    set z₀ : closedBall (0 : E2) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    by_cases hsep : ∃ i, slabFace e (i, false) z₀ ∉
        connectedComponentIn (slabComplement e U) (slabFace e (i, true) z₀)
    · obtain ⟨i, hi⟩ := hsep
      exact ih (h.comp Fin.succAbove_right_injective)
        (h.forall_nonempty_homeomorph_of_merge hball hi)
    push Not at hsep
    refine ⟨m + 1, e, h, hball, fun x hx y hy => ?_⟩
    by_contra hxy
    obtain ⟨hyU, hyC⟩ := hy
    have hx' : x ∉ connectedComponentIn (slabComplement e U) y := fun hm => hxy <| by
      rw [← connectedComponentIn_eq hm]
      exact mem_connectedComponentIn hyC
    obtain ⟨W, hWC, hxW, hW, hW', hWy, -⟩ :=
      exists_clopen_part h.isCompact_slabComplement hx hx' hx'
    have hmem := slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint
    -- the faces of one slab lie on one side
    have hside : ∀ (i : Fin (m + 1)) b u,
        slabFace e (i, b) u ∈ W ↔ slabFace e (i, true) z₀ ∈ W := fun i b u => by
      set C := slabComplement e U
      have hu : slabFace e (i, b) u ∈ connectedComponentIn C (slabFace e (i, true) z₀) := by
        have hf := (h.isPreconnected_range_slabFace (i, b)).subset_connectedComponentIn
          (mem_range_self z₀) (range_subset_iff.2 (hmem (i, b))) (mem_range_self u)
        cases b
        · rw [connectedComponentIn_eq (hsep i)]
          exact hf
        · exact hf
      rcases isPreconnected_iff_subset_of_disjoint_closed.1
          (isPreconnected_connectedComponentIn (F := C) (x := slabFace e (i, true) z₀)) W (C \ W)
          hW.isClosed hW'.isClosed ((connectedComponentIn_subset _ _).trans
            (union_sdiff_cancel hWC).ge) (by simp) with hc | hc
      · exact iff_of_true (hc hu) (hc (mem_connectedComponentIn (hmem _ _)))
      · exact iff_of_false (hc hu).2 (hc (mem_connectedComponentIn (hmem _ _))).2
    set T : Set (Fin (m + 1)) := {i | slabFace e (i, true) z₀ ∈ W}
    have hclosed : ∀ s : Set (Fin (m + 1)), IsClosed (⋃ i ∈ s, range (e i)) := fun s =>
      s.toFinite.isClosed_biUnion fun i _ => (isCompact_range (h.isEmbedding i).continuous).isClosed
    have hcut : ∀ i u, e i u ∈ slabComplement e U → (e i u ∈ W ↔ i ∈ T) := fun i u hu => by
      obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1 hu
      have he : e i u = slabFace e (i, b) u.1 := congrArg (e i) (Prod.ext rfl hb)
      rw [he]
      exact hside i b u.1
    have hWY : y ∉ W := fun hyW => disjoint_left.1 hWy hyW (mem_connectedComponentIn hyC)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_connectedComponentIn (F := U) (x := x))
        (W ∪ ⋃ i ∈ T, range (e i)) ((slabComplement e U \ W) ∪ ⋃ i ∈ Tᶜ, range (e i))
        (hW.isClosed.union (hclosed T)) (hW'.isClosed.union (hclosed Tᶜ))
        (fun v hv => by
          by_cases hvC : v ∈ slabComplement e U
          · exact (em (v ∈ W)).imp Or.inl fun hn => .inl ⟨hvC, hn⟩
          · obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1
              (not_not.1 fun hn => hvC ⟨connectedComponentIn_subset _ _ hv, hn⟩)
            exact (em (i ∈ T)).imp (fun hi => .inr (mem_biUnion hi (mem_range_self u)))
              fun hi => .inr (mem_biUnion (show i ∈ Tᶜ from hi) (mem_range_self u)))
        (eq_empty_of_forall_notMem fun v ⟨_, hv, hv'⟩ => by
          rcases hv with hv | hv <;> rcases hv' with hv' | hv'
          · exact hv'.2 hv
          · obtain ⟨i, hi, u, rfl⟩ := mem_iUnion₂.1 hv'
            exact hi ((hcut i u (hWC hv)).1 hv)
          · obtain ⟨i, hi, u, rfl⟩ := mem_iUnion₂.1 hv
            exact hv'.2 ((hcut i u hv'.1).2 hi)
          · obtain ⟨i, hi, u, rfl⟩ := mem_iUnion₂.1 hv
            obtain ⟨j, hj, u', hu'⟩ := mem_iUnion₂.1 hv'
            exact hj ((slab_apply_eq h.isEmbedding h.disjoint hu').1 ▸ hi)) with hc | hc
    · rcases hc hyU with hv | hv
      · exact hWY hv
      · obtain ⟨i, hi, u, rfl⟩ := mem_iUnion₂.1 hv
        exact hWY ((hcut i u hyC).2 hi)
    · rcases hc (mem_connectedComponentIn hx.1) with hv | hv
      · exact hv.2 hxW
      · obtain ⟨i, hi, u, rfl⟩ := mem_iUnion₂.1 hv
        exact hi ((hcut i u hx).1 hxW)

end SlabsInBody

end Canon
