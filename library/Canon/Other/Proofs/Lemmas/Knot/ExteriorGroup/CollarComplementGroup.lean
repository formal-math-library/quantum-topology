import Canon.Other.Proofs.Lemmas.Topology.PieceGenerators
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Homomorphisms of the groups of links next to a closed set in a collar

Let a compact space `G` have a collar `G × ℝ` in three-space, with tubes around finitely many
curves outside it. The complement of the curves and of a closed subset `γ` of the middle level has
at most `|Γ| ^ (N + m)` homomorphisms to a finite group `Γ`, with `N` independent of `γ` and `m`
the number of components of `G \ γ`: away from the middle level and from the cores finitely many
convex sets cover, the two halves of the collar and the tubes are pushed away from their bottom,
and each component of `G \ γ` gives one crossing.

## Main results

* `Canon.exists_card_monoidHom_collarComplement_le`

## See more

* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Chapter VI.
-/

noncomputable section

open Set Topology Metric

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An open embedding into a set is one into the subtype. -/
theorem isOpenEmbedding_codRestrict {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : IsOpenEmbedding f) {s : Set β} (hs : ∀ x, f x ∈ s) :
    IsOpenEmbedding (s.codRestrict f hs) :=
  ⟨hf.isEmbedding.codRestrict s hs, by
    rw [range_codRestrict]
    exact hf.isOpen_range.preimage continuous_subtype_val⟩

/-- Polar coordinates on the plane without its origin. -/
def circleProdRealHomeomorph : Circle × ℝ ≃ₜ {w : ℂ // w ≠ 0} where
  toFun p := ⟨Real.exp p.2 • (p.1 : ℂ),
    smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero _)⟩
  invFun w := (⟨(‖w.1‖)⁻¹ • w.1, mem_sphere_zero_iff_norm.2 (by
    simp [inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)])⟩, Real.log ‖w.1‖)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [Circle.norm_coe, Complex.exp_ne_zero]
    · simp [Circle.norm_coe]
  right_inv w := by
    refine Subtype.ext ?_
    simp [Real.exp_log (norm_pos_iff.2 w.2), w.2]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact ((continuous_norm.comp continuous_subtype_val).inv₀
        fun w => norm_ne_zero_iff.2 w.2).smul continuous_subtype_val
    · exact (continuous_norm.comp continuous_subtype_val).log fun w => norm_ne_zero_iff.2 w.2

/-- The point of polar coordinates `(φ, t)`, of modulus `exp t`. -/
def expPolarPoint (p : Circle × ℝ) : ℂ := Real.exp p.2 • (p.1 : ℂ)

/-- Polar coordinates are an open embedding in the plane. -/
theorem isOpenEmbedding_expPolarPoint : IsOpenEmbedding expPolarPoint :=
  (isOpen_ne.isOpenEmbedding_subtypeVal).comp circleProdRealHomeomorph.isOpenEmbedding

/-- The modulus of a point in polar coordinates. -/
theorem norm_expPolarPoint (p : Circle × ℝ) : ‖expPolarPoint p‖ = Real.exp p.2 := by
  simp [expPolarPoint, Circle.norm_coe]

/-- A closed set inside an open set with bounded complement is covered by finitely many open
convex subsets of the open set. -/
theorem exists_finite_convex_cover {A O : Set E} (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O)
    (hb : Bornology.IsBounded Oᶜ) :
    ∃ (n : ℕ) (S : Fin n → Set E), (∀ i, IsOpen (S i) ∧ Convex ℝ (S i) ∧ (S i).Nonempty ∧
      S i ⊆ O) ∧ A ⊆ ⋃ i, S i := by
  obtain ⟨ρ₀, hρ₀⟩ := hb.subset_closedBall 0
  set ρ := max ρ₀ 0
  have hρ : Oᶜ ⊆ closedBall (0 : E) ρ :=
    hρ₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  choose r hr hrO using fun a (ha : a ∈ A) => Metric.isOpen_iff.1 hO a (hAO ha)
  obtain ⟨t, ht⟩ := ((isCompact_closedBall (0 : E) (2 * ρ + 2)).inter_left hA).elim_finite_subcover
    (fun a : A => ball (a : E) (r a a.2)) (fun _ => isOpen_ball) fun y hy =>
      mem_iUnion.2 ⟨⟨y, hy.1⟩, mem_ball_self (hr y hy.1)⟩
  let H : Fin 3 × Bool → Set E := fun d => {y | ρ < (if d.2 then 1 else -1) * y d.1}
  let e := Fintype.equivFin (t ⊕ Fin 3 × Bool)
  refine ⟨_, fun i => Sum.elim (fun a : t => ball (a.1 : E) (r a.1 a.1.2)) H (e.symm i),
    fun i => ?_, fun y hy => ?_⟩
  · dsimp only
    generalize e.symm i = a
    rcases a with a | ⟨d, s⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact ⟨isOpen_ball, convex_ball _ _, ⟨_, mem_ball_self (hr _ a.1.2)⟩, hrO _ a.1.2⟩
    · refine ⟨isOpen_lt continuous_const (by fun_prop), ?_,
        ⟨EuclideanSpace.single d ((if s then 1 else -1) * (ρ + 1)), ?_⟩, fun y hy => ?_⟩
      · exact convex_halfSpace_gt
          ⟨fun x y => by simp [mul_add], fun c x => by simp [mul_left_comm]⟩ _
      · cases s <;> simp [H]
      · by_contra hyO
        have h1 : ‖y d‖ ≤ ‖y‖ := PiLp.norm_apply_le y d
        have h2 : ‖y‖ ≤ ρ := mem_closedBall_zero_iff.1 (hρ hyO)
        have h3 : ρ < (if s then 1 else -1) * y d := hy
        rw [Real.norm_eq_abs] at h1
        rcases abs_le.1 (h1.trans h2) with ⟨h4, h5⟩
        cases s <;> simp at h3 <;> linarith
  · by_cases hy' : y ∈ closedBall (0 : E) (2 * ρ + 2)
    · obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (ht ⟨hy, hy'⟩)
      exact mem_iUnion.2 ⟨e (.inl ⟨a, ha⟩), by simpa using hya⟩
    · obtain ⟨d, hd⟩ : ∃ d, ρ < |y d| := by
        by_contra hn
        push Not at hn
        apply hy'
        rw [mem_closedBall_zero_iff]
        refine (pow_le_pow_iff_left₀ (norm_nonneg y) (by linarith) two_ne_zero).1 ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs]
        nlinarith [hn 0, hn 1, hn 2, abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
      rcases lt_abs.1 hd with hd | hd
      · exact mem_iUnion.2 ⟨e (.inr (d, true)), by simpa [H] using hd⟩
      · exact mem_iUnion.2 ⟨e (.inr (d, false)), by simpa [H] using hd⟩

variable {G : Type*} [TopologicalSpace G] {n : ℕ}

/-- The complement of the cores of the tubes and of `γ` in the middle level of the collar. -/
def collarComplement (C : G × ℝ → E) (f : Fin n → Circle × ℂ → E) (γ : Set G) : Set E :=
  (C '' (γ ×ˢ {0}) ∪ ⋃ i, f i '' (univ ×ˢ {0}))ᶜ

/-- The number of homomorphisms to a finite group from the group of the complement is bounded by
a power whose exponent is a constant and the number of components of `G \ γ`. -/
theorem exists_card_monoidHom_collarComplement_le [CompactSpace G] [T2Space G]
    [LocallyPathConnectedSpace G] {C : G × ℝ → E} (hC : IsOpenEmbedding C)
    {f : Fin n → Circle × ℂ → E}
    (hf : IsOpenEmbedding fun p : Fin n × Circle × ℂ => f p.1 p.2)
    (hdisj : ∀ i, Disjoint (range C) (range (f i))) :
    ∃ N : ℕ, ∀ (γ : Set G), IsClosed γ → Finite (ConnectedComponents ↥γᶜ) →
      PathConnectedSpace ↥(collarComplement C f γ) →
      ∀ (x : ↥(collarComplement C f γ)) (Γ : Type*) [Group Γ] [Finite Γ],
        Finite (FundamentalGroup ↥(collarComplement C f γ) x →* Γ) ∧
          Nat.card (FundamentalGroup ↥(collarComplement C f γ) x →* Γ) ≤
            Nat.card Γ ^ (N + Nat.card (ConnectedComponents ↥γᶜ)) := by
  have hfi : ∀ i, IsOpenEmbedding (f i) := fun i =>
    hf.comp (f := fun q : Circle × ℂ => (i, q))
      (.of_continuous_injective_isOpenMap (by fun_prop) (fun _ _ e => (Prod.ext_iff.1 e).2)
        fun s hs => by
          convert (isOpen_discrete ({i} : Set (Fin n))).prod hs using 1
          ext ⟨j, q⟩
          simp [Prod.ext_iff, eq_comm, and_comm, and_assoc])
  have hff : ∀ i j q q', f i q = f j q' → i = j ∧ q = q' := fun i j q q' e =>
    Prod.ext_iff.1 (hf.injective (a₁ := (i, q)) (a₂ := (j, q')) e)
  have hCf : ∀ i p q, C p ≠ f i q := fun i p q e =>
    Set.disjoint_left.1 (hdisj i) ⟨p, rfl⟩ ⟨q, e.symm⟩
  -- the fixed obstacles of three sizes
  let K : ℝ → Set E := fun a =>
    C '' (univ ×ˢ Icc (-a) a) ∪ ⋃ i, f i '' (univ ×ˢ closedBall 0 a)
  let K' : Set E := C '' (univ ×ˢ Ioo (-1) 1) ∪ ⋃ i, f i '' (univ ×ˢ ball 0 1)
  have hKc : ∀ a, IsCompact (K a) := fun a =>
    ((isCompact_univ.prod isCompact_Icc).image hC.continuous).union
      (isCompact_iUnion fun i => (isCompact_univ.prod (isCompact_closedBall _ _)).image
        (hfi i).continuous)
  have hK'o : IsOpen K' := (hC.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).union
    (isOpen_iUnion fun i => (hfi i).isOpenMap _ (isOpen_univ.prod isOpen_ball))
  have hhalf : K (1 / 2) ⊆ K' := union_subset_union
    (image_mono (prod_mono le_rfl (Icc_subset_Ioo (by norm_num) (by norm_num))))
    (iUnion_mono fun i => image_mono (prod_mono le_rfl (closedBall_subset_ball (by norm_num))))
  obtain ⟨m, S, hS, hcov⟩ := exists_finite_convex_cover hK'o.isClosed_compl
    (hKc (1 / 2)).isClosed.isOpen_compl (compl_subset_compl.2 hhalf)
    (by simpa using (hKc (1 / 2)).isBounded)
  refine ⟨m * m + (2 + n), fun γ hγ hfin hpc => ?_⟩
  set Y := collarComplement C f γ with hY
  intro x Γ _ _
  have hKY : (K (1 / 2))ᶜ ⊆ Y := compl_subset_compl.2 (union_subset_union
    (image_mono (prod_mono (subset_univ _) (singleton_subset_iff.2 (by norm_num))))
    (iUnion_mono fun i => image_mono (prod_mono le_rfl
      (singleton_subset_iff.2 (mem_closedBall_self (by norm_num))))))
  -- the set covered by convex sets
  let R : Set ↥Y := {y | (y : E) ∈ (K 1)ᶜ}
  have hR : IsOpen R := (hKc 1).isClosed.isOpen_compl.preimage continuous_subtype_val
  let c : Fin m → ↥Y := fun i => ⟨(hS i).2.2.1.some, hKY ((hS i).2.2.2 (hS i).2.2.1.some_mem)⟩
  let T : Fin m → Set ↥Y := fun i => {y | (y : E) ∈ S i}
  have hsub : ∀ i, S i ⊆ Y := fun i => (hS i).2.2.2.trans hKY
  have hjoin : ∀ (D : Set E) (hD : Convex ℝ D) (hDY : D ⊆ Y) (a b : ↥Y), (a : E) ∈ D →
      (b : E) ∈ D → JoinedIn {y : ↥Y | (y : E) ∈ D} a b := fun D hD hDY a b ha hb =>
    have hs : ∀ u, Path.segment (a : E) b u ∈ D := fun u =>
      hD.segment_subset ha hb (Path.range_segment (a : E) b ▸ mem_range_self u)
    ⟨⟨⟨fun u => ⟨Path.segment (a : E) b u, hDY (hs u)⟩, by fun_prop⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩, hs⟩
  obtain ⟨p₁, g₁, h₁⟩ := exists_basedClass_mem_closure_of_cover (x₀ := x) (C := T) (c := c) hR
    (fun i => (hS i).1.preimage continuous_subtype_val) (fun i => (hS i).2.2.1.some_mem)
    (fun i a ha b hb => hjoin _ (hS i).2.1 (hsub i) a b ha hb)
    (fun i j a ha b hb => hjoin _ ((hS i).2.1.inter (hS j).2.1)
      (inter_subset_left.trans (hsub i)) a b ha hb)
    (fun i a b α β hα hβ => ⟨{
      toFun := fun q => ⟨(1 - (q.1 : ℝ)) • (α q.2 : E) + (q.1 : ℝ) • (β q.2 : E),
        hsub i ((hS i).2.1 (hα (mem_range_self _)) (hβ (mem_range_self _))
          (by linarith [q.1.2.2]) q.1.2.1 (by ring))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun u => Subtype.ext (by simp)
      map_one_left := fun u => Subtype.ext (by simp)
      prop' := fun u v hv => by
        rcases hv with rfl | rfl <;> refine Subtype.ext ?_ <;> simp [← add_smul] }⟩)
    fun y hy => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (show (y : E) ∈ K'ᶜ from fun h => hy (by
        rcases h with ⟨q, hq, e⟩ | h
        · exact .inl ⟨q, ⟨trivial, Ioo_subset_Icc_self hq.2⟩, e⟩
        · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
          exact .inr (mem_iUnion.2 ⟨i, q, ⟨trivial, ball_subset_closedBall hq.2⟩, e⟩))))
      exact mem_iUnion.2 ⟨i, hi⟩
  -- membership in the complement
  have hCY : ∀ z t, C (z, t) ∈ Y ↔ z ∉ γ ∨ t ≠ 0 := fun z t => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hn
      push Not at hn
      exact h (.inl ⟨(z, t), ⟨hn.1, hn.2⟩, rfl⟩)
    · rintro (⟨q, hq, e⟩ | h')
      · obtain rfl := hC.injective e
        exact h.elim (fun h => h hq.1) fun h => h hq.2
      · obtain ⟨i, q, -, e⟩ := mem_iUnion.1 h'
        exact hCf i _ _ e.symm
  have hfY : ∀ i q, q.2 ≠ 0 → f i q ∈ Y := fun i q hq => by
    rintro (⟨q', -, e⟩ | h')
    · exact hCf i _ _ e
    · obtain ⟨j, q', hq', e⟩ := mem_iUnion.1 h'
      obtain ⟨rfl, rfl⟩ := hff j i q' q e
      exact hq hq'.2
  have hRC : ∀ z t (h : C (z, t) ∈ Y), (⟨_, h⟩ : ↥Y) ∈ R ↔ 1 < |t| := fun z t h => by
    show C (z, t) ∉ K 1 ↔ _
    rw [← not_le, abs_le, not_iff_not]
    refine ⟨fun h' => ?_, fun h' => .inl ⟨(z, t), ⟨trivial, h'⟩, rfl⟩⟩
    rcases h' with ⟨q, hq, e⟩ | h'
    · obtain rfl := hC.injective e; exact hq.2
    · obtain ⟨i, q, -, e⟩ := mem_iUnion.1 h'; exact absurd e.symm (hCf i _ _)
  -- the halves of the collar
  let hb : Bool → G × ℝ → ↥Y := fun s q =>
    ⟨C (q.1, (cond s (1 : ℝ) (-1)) * Real.exp q.2),
      (hCY _ _).2 (.inr (mul_ne_zero (by cases s <;> simp) (Real.exp_ne_zero _)))⟩
  have hbopen : ∀ s, IsOpenEmbedding (hb s) := fun s => by
    refine isOpenEmbedding_codRestrict (hC.comp (.prodMap .id (g := fun t : ℝ =>
      (cond s (1 : ℝ) (-1)) * Real.exp t) ?_)) _
    exact (Homeomorph.mulLeft₀ _ (by cases s <;> simp)).isOpenEmbedding.comp
      Real.isOpenEmbedding_exp
  obtain ⟨p₂, g₂, h₂⟩ := exists_basedClass_mem_extend_of_pieces (Z := fun _ : Bool => G) hR h₁
    hbopen (fun s s' hne => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨q', e⟩
      have e' := congrArg Prod.snd (hC.injective (congrArg Subtype.val e))
      cases s <;> cases s' <;> simp at hne e' <;>
        linarith [Real.exp_pos q.2, Real.exp_pos q'.2])
    (l := fun _ => 0) (fun _ => ⟨le_rfl, two_pos⟩) fun s => .inl fun q => by
      rw [show hb s q = ⟨_, _⟩ from rfl, hRC, abs_mul, abs_of_pos (Real.exp_pos _)]
      cases s <;> simp
  -- the tubes
  let hT : Fin n → (Circle × Circle) × ℝ → ↥Y := fun i q =>
    ⟨f i (q.1.1, expPolarPoint (q.1.2, q.2)), hfY _ _ (by
      simp [expPolarPoint, Circle.coe_ne_zero])⟩
  let R₁ := R ∪ ⋃ s, range (hb s)
  have hR₁ : IsOpen R₁ := hR.union (isOpen_iUnion fun s => (hbopen s).isOpen_range)
  have hTopen : ∀ i, IsOpenEmbedding (hT i) := fun i =>
    isOpenEmbedding_codRestrict ((hfi i).comp ((IsOpenEmbedding.id.prodMap
      isOpenEmbedding_expPolarPoint).comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding)) _
  obtain ⟨p₃, g₃, h₃⟩ := exists_basedClass_mem_extend_of_pieces
    (Z := fun _ : Fin n => Circle × Circle) hR₁ h₂ hTopen (fun i j hne => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨q', e⟩
      exact hne (hff _ _ _ _ (congrArg Subtype.val e)).1.symm)
    (l := fun _ => 0) (fun _ => ⟨le_rfl, two_pos⟩) fun i => .inl fun q => by
      have hnot : hT i q ∉ ⋃ s, range (hb s) := by
        simp only [mem_iUnion, mem_range, not_exists]
        exact fun s q' e => hCf i _ _ (congrArg Subtype.val e)
      rw [show (hT i q ∈ R₁) ↔ hT i q ∈ R from or_iff_left hnot]
      show f i _ ∉ K 1 ↔ _
      rw [← not_le, not_iff_not]
      refine ⟨?_, fun h => .inr (mem_iUnion.2 ⟨i, _, ⟨trivial, ?_⟩, rfl⟩)⟩
      · rintro (⟨q', -, e⟩ | h)
        · exact absurd e (hCf i _ _)
        · obtain ⟨j, q', hq', e⟩ := mem_iUnion.1 h
          obtain ⟨rfl, rfl⟩ := hff _ _ _ _ e
          simpa [norm_expPolarPoint] using hq'.2
      · simpa [norm_expPolarPoint] using h
  -- the windows
  let W : ConnectedComponents ↥γᶜ → Set G := fun w =>
    Subtype.val '' ((↑) ⁻¹' {w} : Set ↥γᶜ)
  have : LocallyPathConnectedSpace ↥γᶜ := hγ.isOpen_compl.locallyPathConnectedSpace
  have hW : ∀ w, IsOpen (W w) ∧ IsPathConnected (W w) := fun w => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe w
    have e : ((↑) ⁻¹' {(z : ConnectedComponents ↥γᶜ)} : Set ↥γᶜ) = connectedComponent z :=
      connectedComponents_preimage_singleton
    refine ⟨hγ.isOpen_compl.isOpenMap_subtype_val _ (e ▸ isOpen_connectedComponent), ?_⟩
    have := (isOpen_connectedComponent (x := z)).isConnected_iff_isPathConnected.1
      isConnected_connectedComponent
    exact (e ▸ this).image continuous_subtype_val
  have : ∀ w, PathConnectedSpace (W w) := fun w =>
    isPathConnected_iff_pathConnectedSpace.1 (hW w).2
  have hWγ : ∀ w, ∀ z ∈ W w, z ∉ γ := fun w => by rintro _ ⟨z, -, rfl⟩; exact z.2
  let hw : ∀ w, W w × ℝ → ↥Y := fun w q =>
    ⟨C (q.1, q.2), (hCY _ _).2 (.inl (hWγ w _ q.1.2))⟩
  have hwopen : ∀ w, IsOpenEmbedding (hw w) := fun w => isOpenEmbedding_codRestrict
    (hC.comp ((hW w).1.isOpenEmbedding_subtypeVal.prodMap .id)) _
  let R₂ := R₁ ∪ ⋃ i, range (hT i)
  have hR₂ : IsOpen R₂ := hR₁.union (isOpen_iUnion fun i => (hTopen i).isOpen_range)
  obtain ⟨p₄, g₄, h₄⟩ := exists_basedClass_mem_extend_of_pieces (Z := fun w => ↥(W w)) hR₂ h₃
    hwopen (fun w w' hne => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨⟨z, t⟩, rfl⟩ ⟨⟨z', t'⟩, e⟩
      obtain ⟨a, ha, ea⟩ := z.2
      obtain ⟨a', ha', ea'⟩ := z'.2
      have : a' = a := Subtype.ext (by
        rw [ea, ea']; exact congrArg Prod.fst (hC.injective (congrArg Subtype.val e)))
      exact hne (((this ▸ ha' : (a : ConnectedComponents ↥γᶜ) = w').symm.trans ha).symm))
    (l := fun _ => 0) (fun _ => ⟨le_rfl, two_pos⟩) fun w => .inr ⟨inferInstance, fun q => by
      refine ⟨fun h => abs_pos.2 fun e0 => ?_, fun h => ?_⟩
      · rcases h with (h | h) | h
        · have := (hRC _ _ _).1 h
          rw [e0] at this
          norm_num at this
        · obtain ⟨s, q', e⟩ := mem_iUnion.1 h
          have := congrArg Prod.snd (hC.injective (congrArg Subtype.val e))
          cases s <;> simp [e0, Real.exp_ne_zero] at this
        · obtain ⟨i, q', e⟩ := mem_iUnion.1 h
          exact hCf i _ _ (congrArg Subtype.val e).symm
      · refine .inl (.inr (mem_iUnion.2 ⟨decide (0 < q.2), (q.1, Real.log |q.2|), ?_⟩))
        refine Subtype.ext (congrArg C (Prod.ext rfl ?_))
        rw [Real.exp_log h]
        by_cases h0 : 0 < q.2
        · simp [h0, abs_of_pos h0]
        · simp [h0, abs_of_nonpos (not_lt.1 h0)]⟩
  -- everything is covered
  have hall : ∀ y : ↥Y, y ∈ R₂ ∪ ⋃ w, range (hw w) := by
    intro y
    by_cases hy : (y : E) ∈ K 1
    · rcases hy with ⟨⟨z, t⟩, -, e⟩ | hy
      · by_cases ht : t = 0
        · have hz : z ∉ γ := ((hCY z t).1 (e ▸ y.2)).resolve_right (not_not_intro ht)
          exact .inr (mem_iUnion.2 ⟨((⟨z, hz⟩ : ↥γᶜ) : ConnectedComponents ↥γᶜ),
            (⟨z, ⟨z, hz⟩, rfl, rfl⟩, t), Subtype.ext e⟩)
        · refine .inl (.inl (.inr (mem_iUnion.2
            ⟨decide (0 < t), (z, Real.log |t|), Subtype.ext (Eq.trans ?_ e)⟩)))
          refine congrArg C (Prod.ext rfl ?_)
          rw [Real.exp_log (abs_pos.2 ht)]
          by_cases h0 : 0 < t
          · simp [h0, abs_of_pos h0]
          · simp [h0, abs_of_nonpos (not_lt.1 h0)]
      · obtain ⟨i, ⟨θ, w⟩, -, e⟩ := mem_iUnion.1 hy
        have hw0 : w ≠ 0 := fun h0 => (e ▸ y.2 : f i (θ, w) ∈ Y)
          (.inr (mem_iUnion.2 ⟨i, (θ, w), ⟨trivial, h0⟩, rfl⟩))
        refine .inl (.inr (mem_iUnion.2 ⟨i, ((θ, (circleProdRealHomeomorph.symm ⟨w, hw0⟩).1),
          (circleProdRealHomeomorph.symm ⟨w, hw0⟩).2), Subtype.ext (Eq.trans ?_ e)⟩))
        exact congrArg (fun v => f i (θ, v))
          (congrArg Subtype.val (circleProdRealHomeomorph.apply_symm_apply ⟨w, hw0⟩))
    · exact .inl (.inl (.inl hy))
  have hfin' := Fintype.ofFinite (ConnectedComponents ↥γᶜ)
  let g := Sum.elim (Sum.elim g₁ (Sum.elim g₂ g₃)) g₄
  obtain ⟨h', hle⟩ := card_monoidHom_le_of_forall_basedClass_mem (g := g) (p := p₄) (fun a b α => by
    refine SetLike.le_def.1 ?_ (h₄ a b α fun y _ => hall y)
    simp only [sup_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> refine Subgroup.op_le_op_iff.2 (Subgroup.closure_mono ?_) <;>
      rintro _ ⟨i, rfl⟩
    exacts [⟨.inl (.inl i), rfl⟩, ⟨.inl (.inr (.inl i)), rfl⟩, ⟨.inl (.inr (.inr i)), rfl⟩,
      ⟨.inr i, rfl⟩]) Γ
  refine ⟨h', hle.trans_eq ?_⟩
  simp

end Canon
