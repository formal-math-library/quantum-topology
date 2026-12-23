import Canon.Lemmas.StatementNotions.PLPolytope.Skeleton

/-!
# Attaching cells

The image of a compact semilinear set under a continuous map whose fibres form a semilinear
relation is obtained from the empty set by attaching cubes, one after the other.

## Main results

* `PLBlob.induction_on_cells`: properties of the image are proved by attaching cubes.
-/

open Function Module Set PiecewiseLinear

namespace PLBlob

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace Y] [T2Space Y] {f : V → Y} {N : Set V} {d : ℕ}

/-- Finitely many numbers in the same order as others cut the line in the same way. -/
private theorem exists_sign_sub_eq {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, SignType.sign (p i - p j) = SignType.sign (q i - q j)) (t : ℝ) :
    ∃ t' : ℝ, ∀ i ∈ s, SignType.sign (t - p i) = SignType.sign (t' - q i) := by
  classical
  by_cases ht : ∃ i ∈ s, p i = t
  · obtain ⟨i, hi, rfl⟩ := ht
    exact ⟨q i, fun j hj => h i hi j hj⟩
  have hlt : ∀ i ∈ s, ∀ j ∈ s, p i < t → t < p j → q i < q j := fun i hi j hj h1 h2 => by
    have h3 := h j hj i hi
    rw [sign_pos (sub_pos.2 (h1.trans h2))] at h3
    exact sub_pos.1 (sign_eq_one_iff.1 h3.symm)
  obtain ⟨t', h1, h2⟩ : ∃ t' : ℝ, (∀ i ∈ s, p i < t → q i < t') ∧
      ∀ i ∈ s, t < p i → t' < q i := by
    by_cases hA : (s.filter fun i => p i < t).Nonempty
    · obtain ⟨a, ha, hA'⟩ := Finset.exists_max_image _ q hA
      rw [Finset.mem_filter] at ha
      by_cases hB : (s.filter fun i => t < p i).Nonempty
      · obtain ⟨b, hb, hB'⟩ := Finset.exists_min_image _ q hB
        rw [Finset.mem_filter] at hb
        have hab := hlt a ha.1 b hb.1 ha.2 hb.2
        refine ⟨(q a + q b) / 2, fun i hi h3 => ?_, fun i hi h3 => ?_⟩
        · have h4 := hA' i (Finset.mem_filter.2 ⟨hi, h3⟩)
          linarith
        · have h4 := hB' i (Finset.mem_filter.2 ⟨hi, h3⟩)
          linarith
      · refine ⟨q a + 1, fun i hi h3 => ?_, fun i hi h3 =>
          (hB ⟨i, Finset.mem_filter.2 ⟨hi, h3⟩⟩).elim⟩
        have h4 := hA' i (Finset.mem_filter.2 ⟨hi, h3⟩)
        linarith
    · by_cases hB : (s.filter fun i => t < p i).Nonempty
      · obtain ⟨b, hb, hB'⟩ := Finset.exists_min_image _ q hB
        refine ⟨q b - 1, fun i hi h3 => (hA ⟨i, Finset.mem_filter.2 ⟨hi, h3⟩⟩).elim,
          fun i hi h3 => ?_⟩
        have h4 := hB' i (Finset.mem_filter.2 ⟨hi, h3⟩)
        linarith
      · exact ⟨0, fun i hi h3 => (hA ⟨i, Finset.mem_filter.2 ⟨hi, h3⟩⟩).elim,
          fun i hi h3 => (hB ⟨i, Finset.mem_filter.2 ⟨hi, h3⟩⟩).elim⟩
  refine ⟨t', fun i hi => ?_⟩
  rcases lt_trichotomy (p i) t with h3 | h3 | h3
  · rw [sign_pos (sub_pos.2 h3), sign_pos (sub_pos.2 (h1 i hi h3))]
  · exact (ht ⟨i, hi, h3⟩).elim
  · have h4 := h2 i hi h3
    rw [sign_neg (by linarith : t - p i < 0), sign_neg (by linarith : t' - q i < 0)]

/-- Elimination of one direction from finitely many affine functions. -/
private theorem exists_elim_direction {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Λ : Finset (W →ᵃ[ℝ] ℝ)) (v : W) :
    ∃ Λ' : Finset (W →ᵃ[ℝ] ℝ), (∀ l ∈ Λ', l.linear v = 0) ∧
      (∀ u : W, (∀ l ∈ Λ, l.linear u = 0) → ∀ l ∈ Λ', l.linear u = 0) ∧
      ∀ x y : W, (∀ l ∈ Λ', SignType.sign (l x) = SignType.sign (l y)) → ∀ t : ℝ, ∃ t' : ℝ,
        ∀ l ∈ Λ, SignType.sign (l (x + t • v)) = SignType.sign (l (y + t' • v)) := by
  classical
  have hv (l : W →ᵃ[ℝ] ℝ) (x : W) (t : ℝ) : l (x + t • v) = l x + t * l.linear v := by
    have h := l.map_vadd x (t • v)
    rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul] at h
    rw [add_comm x, h, add_comm]
  have hg (l m : W →ᵃ[ℝ] ℝ) (a b : ℝ) (x : W) : (a • l - b • m) x = a * l x - b * m x := by
    simp
  have hg' (l m : W →ᵃ[ℝ] ℝ) (a b : ℝ) (x : W) :
      (a • l - b • m).linear x = a * l.linear x - b * m.linear x := by
    simp
  refine ⟨Λ.filter (fun l => l.linear v = 0) ∪ (Λ ×ˢ Λ).image
    (fun p => p.2.linear v • p.1 - p.1.linear v • p.2), fun l hl => ?_, fun u hu l hl => ?_,
    fun x y h t => ?_⟩
  · rcases Finset.mem_union.1 hl with hl | hl
    · exact (Finset.mem_filter.1 hl).2
    · obtain ⟨⟨m, n⟩, _, rfl⟩ := Finset.mem_image.1 hl
      exact (hg' m n (n.linear v) (m.linear v) v).trans (by ring)
  · rcases Finset.mem_union.1 hl with hl | hl
    · exact hu l (Finset.mem_filter.1 hl).1
    · obtain ⟨⟨m, n⟩, hmn, rfl⟩ := Finset.mem_image.1 hl
      have hm := hu m (Finset.mem_product.1 hmn).1
      have hn := hu n (Finset.mem_product.1 hmn).2
      exact (hg' m n (n.linear v) (m.linear v) u).trans (by simp [hm, hn])
  · have e (a a' b b' L M : ℝ) (h1 : a * a' = 1) (h2 : b * b' = 1) :
        -(a' * L) - -(b' * M) = -(a' * b') * (b * L - a * M) := by
      linear_combination L * a' * h2 - M * b' * h1
    have e' (a a' L r : ℝ) (h1 : a * a' = 1) : L + r * a = a * (r - -(a' * L)) := by
      linear_combination (-L) * h1
    have hpq : ∀ l ∈ Λ.filter (fun l => l.linear v ≠ 0),
        ∀ m ∈ Λ.filter (fun l => l.linear v ≠ 0),
        SignType.sign (-((l.linear v)⁻¹ * l x) - -((m.linear v)⁻¹ * m x)) =
          SignType.sign (-((l.linear v)⁻¹ * l y) - -((m.linear v)⁻¹ * m y)) := by
      intro l hl m hm
      rw [Finset.mem_filter] at hl hm
      have h1 : SignType.sign (m.linear v * l x - l.linear v * m x) =
          SignType.sign (m.linear v * l y - l.linear v * m y) := by
        rw [← hg l m _ _ x, ← hg l m _ _ y]
        exact h _ (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(l, m), Finset.mem_product.2 ⟨hl.1, hm.1⟩, rfl⟩))
      rw [e _ _ _ _ (l x) (m x) (mul_inv_cancel₀ hl.2) (mul_inv_cancel₀ hm.2),
        e _ _ _ _ (l y) (m y) (mul_inv_cancel₀ hl.2) (mul_inv_cancel₀ hm.2),
        sign_mul, sign_mul, h1]
    obtain ⟨t', ht'⟩ := exists_sign_sub_eq (Λ.filter (fun l => l.linear v ≠ 0))
      (fun l => -((l.linear v)⁻¹ * l x)) (fun l => -((l.linear v)⁻¹ * l y)) hpq t
    refine ⟨t', fun l hl => ?_⟩
    rw [hv l x t, hv l y t']
    by_cases hc : l.linear v = 0
    · rw [hc, mul_zero, mul_zero, add_zero, add_zero]
      exact h l (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hl, hc⟩))
    · have h5 : SignType.sign (t - -((l.linear v)⁻¹ * l x)) =
          SignType.sign (t' - -((l.linear v)⁻¹ * l y)) := ht' l (Finset.mem_filter.2 ⟨hl, hc⟩)
      rw [e' _ _ (l x) t (mul_inv_cancel₀ hc), e' _ _ (l y) t' (mul_inv_cancel₀ hc),
        sign_mul, sign_mul, h5]

/-- Elimination of finitely many directions from finitely many affine functions. -/
private theorem exists_elim_span {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Finset W) (Λ : Finset (W →ᵃ[ℝ] ℝ)) :
    ∃ Λ' : Finset (W →ᵃ[ℝ] ℝ), (∀ l ∈ Λ', ∀ u ∈ s, l.linear u = 0) ∧
      ∀ x y : W, (∀ l ∈ Λ', SignType.sign (l x) = SignType.sign (l y)) →
        ∀ w ∈ Submodule.span ℝ (s : Set W), ∃ w' ∈ Submodule.span ℝ (s : Set W),
          ∀ l ∈ Λ, SignType.sign (l (x + w)) = SignType.sign (l (y + w')) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Λ, by simp, fun x y h w hw => ⟨0, zero_mem _, ?_⟩⟩
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hw
    rw [hw, add_zero, add_zero]
    exact h
  | insert v s _ ih =>
    obtain ⟨Λ₁, h1, h2⟩ := ih
    obtain ⟨Λ₂, h3, h4, h5⟩ := exists_elim_direction Λ₁ v
    refine ⟨Λ₂, fun l hl u hu => ?_, fun x y h w hw => ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact h3 l hl
      · exact h4 u (fun m hm => h1 m hm u hu) l hl
    · rw [Finset.coe_insert, Submodule.mem_span_insert] at hw
      obtain ⟨t, z, hz, rfl⟩ := hw
      obtain ⟨t', ht'⟩ := h5 x y h t
      obtain ⟨z', hz', h6⟩ := h2 _ _ ht' z hz
      refine ⟨t' • v + z', ?_, fun l hl => ?_⟩
      · rw [Finset.coe_insert]
        exact Submodule.mem_span_insert.2 ⟨t', z', hz', rfl⟩
      · rw [← add_assoc, ← add_assoc]
        exact h6 l hl

/-- The projection of a semilinear set is semilinear. -/
private theorem isSemilinear_exists {S : Set (V × V)} (hS : IsSemilinear S) :
    IsSemilinear {x : V | ∃ y : V, (x, y) ∈ S} := by
  classical
  obtain ⟨Λ, hΛ⟩ := hS
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.range (LinearMap.inr ℝ V V))
  obtain ⟨Λ', _, h2⟩ := exists_elim_span s Λ
  rw [hs] at h2
  refine ⟨Λ'.image fun l => l.comp (LinearMap.inl ℝ V V).toAffineMap, fun x x' h hx => ?_⟩
  obtain ⟨y, hy⟩ := hx
  have h' : ∀ l ∈ Λ', SignType.sign (l ((x, 0) : V × V)) =
      SignType.sign (l ((x', 0) : V × V)) := fun l hl => by
    have h3 := h (l.comp (LinearMap.inl ℝ V V).toAffineMap) (Finset.mem_image.2 ⟨l, hl, rfl⟩)
    exact h3
  obtain ⟨w, hw, h3⟩ := h2 (x, 0) (x', 0) h' (0, y) (LinearMap.mem_range.2 ⟨y, rfl⟩)
  obtain ⟨y', rfl⟩ := LinearMap.mem_range.1 hw
  refine ⟨y', hΛ (x, y) (x', y') (fun l hl => ?_) hy⟩
  simpa only [LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h3 l hl

/-- Among the points of each fibre, those at which finitely many linear functions are minimal, one
after the other. -/
theorem exists_selection_aux (hN : IsCompact N) (hf : ContinuousOn f N)
    (hR : IsSemilinear {z : V × V | z.1 ∈ N ∧ z.2 ∈ N ∧ f z.1 = f z.2}) (s : Finset (V →ₗ[ℝ] ℝ)) :
    ∃ T ⊆ N, IsSemilinear T ∧
      (∀ x ∈ N, IsCompact {y ∈ T | f y = f x} ∧ {y ∈ T | f y = f x}.Nonempty) ∧
      ∀ x ∈ T, ∀ y ∈ T, f x = f y → ∀ l ∈ s, l x = l y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨N, subset_rfl, ?_, fun x hx => ⟨?_, x, hx, rfl⟩, by simp⟩
    · exact Eq.subst (Set.ext fun x => by simp)
        (hR.preimage ((AffineMap.id ℝ V).prod (AffineMap.id ℝ V)))
    · exact hN.of_isClosed_subset
        (hf.preimage_isClosed_of_isClosed hN.isClosed isClosed_singleton) inter_subset_left
  | insert l s _ ih =>
    obtain ⟨T, hTN, hT, hc, hs⟩ := ih
    refine ⟨{x ∈ T | ∀ y ∈ T, f x = f y → l x ≤ l y}, fun x hx => hTN hx.1, ?_, fun x hx => ?_,
      fun x hx y hy hxy => Finset.forall_mem_insert _ _ _ |>.2 ⟨le_antisymm (hx.2 y hy.1 hxy)
        (hy.2 x hx.1 hxy.symm), hs x hx.1 y hy.1 hxy⟩⟩
    · have h1 := (hT.preimage (AffineMap.snd : V × V →ᵃ[ℝ] V)).and hR
      have h2 := (isSemilinear_pos (l.toAffineMap.comp (AffineMap.fst : V × V →ᵃ[ℝ] V) -
        l.toAffineMap.comp AffineMap.snd)).not
      have h3 : IsSemilinear {x : V | ∀ y : V, (y ∈ T ∧ x ∈ N ∧ y ∈ N ∧ f x = f y) →
          ¬ 0 < l x - l y} := by
        have h4 : IsSemilinear {x : V | ¬ ∃ y : V, ¬ ((y ∈ T ∧ x ∈ N ∧ y ∈ N ∧ f x = f y) →
            ¬ 0 < l x - l y)} := (isSemilinear_exists (h1.imp h2).not).not
        simpa only [not_exists_not] using h4
      refine Eq.subst (Set.ext fun x => and_congr_right fun hx => forall_congr' fun y => ?_)
        (hT.and h3)
      rw [sub_pos, not_lt, and_imp]
      exact forall_congr' fun hy => by simp [hTN hx, hTN hy]
    · obtain ⟨hK, hne⟩ := hc x hx
      have hl := l.continuous_of_finiteDimensional
      obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne hl.continuousOn
      have he : {y ∈ {x ∈ T | ∀ y ∈ T, f x = f y → l x ≤ l y} | f y = f x} =
          {y ∈ T | f y = f x} ∩ {y | l y ≤ l m} := by
        ext y
        constructor
        · rintro ⟨⟨hy, h⟩, hyx⟩
          exact ⟨⟨hy, hyx⟩, h m hm.1 (hyx.trans hm.2.symm)⟩
        · rintro ⟨⟨hy, hyx⟩, h⟩
          exact ⟨⟨hy, fun z hz hyz => h.trans (hmin ⟨hz, hyz.symm.trans hyx⟩)⟩, hyx⟩
      rw [he]
      exact ⟨hK.inter_right (isClosed_le hl continuous_const), m, hm, le_refl (l m)⟩

/-- The fibres of a map that form a semilinear relation have a semilinear set of
representatives. -/
theorem exists_selection (hN : IsCompact N) (hf : ContinuousOn f N)
    (hR : IsSemilinear {z : V × V | z.1 ∈ N ∧ z.2 ∈ N ∧ f z.1 = f z.2}) :
    ∃ T ⊆ N, IsSemilinear T ∧ InjOn f T ∧ N ⊆ f ⁻¹' (f '' T) := by
  classical
  obtain ⟨T, hTN, hT, hc, hs⟩ := exists_selection_aux hN hf hR
    (Finset.univ.image (finBasis ℝ V).coord)
  refine ⟨T, hTN, hT, fun x hx y hy hxy => (finBasis ℝ V).ext_elem fun i => ?_, fun x hx => ?_⟩
  · exact hs x hx y hy hxy _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact (hc x hx).2

/-- Representatives in a sufficiently fine arrangement: the cells of dimension `d` are not met by
the fibres of the points of the skeleton. -/
theorem exists_selection_skeleton (hN : IsCompact N) (hf : ContinuousOn f N)
    (hR : IsSemilinear {z : V × V | z.1 ∈ N ∧ z.2 ∈ N ∧ f z.1 = f z.2}) {L : Finset (V →ᵃ[ℝ] ℝ)}
    (hL : N ⊆ skeleton L (d + 1)) :
    ∃ T ⊆ N, InjOn f T ∧ N ⊆ f ⁻¹' (f '' T) ∧ ∃ L' : Finset (V →ᵃ[ℝ] ℝ),
      (∀ x y, (∀ l ∈ L', SignType.sign (l x) = SignType.sign (l y)) → x ∈ T → y ∈ T) ∧
      T ⊆ skeleton L' (d + 1) ∧
      ∀ x ∈ closure T ∩ skeleton L' d, ∀ y ∈ T, f x = f y → y ∈ skeleton L' d := by
  classical
  obtain ⟨T, hTN, hT, hinj, hsurj⟩ := exists_selection hN hf hR
  obtain ⟨M, hM⟩ := id hT
  have hM' (x y) (h : ∀ l ∈ L ∪ M, SignType.sign (l x) = SignType.sign (l y)) :=
    hM x y fun l hl => h l (Finset.mem_union_right _ hl)
  have hd : T ⊆ skeleton (L ∪ M) (d + 1) :=
    (hTN.trans hL).trans (skeleton_mono Finset.subset_union_left)
  have hcl : closure T ⊆ N := closure_minimal hTN hN.isClosed
  have hΓ : IsSemilinear {z : V × V | z.1 ∈ closure T ∧ z.1 ∈ skeleton (L ∪ M) d ∧ z.2 ∈ T ∧
      f z.1 = f z.2} := by
    refine Eq.subst (Set.ext fun z => ?_)
      (((isSemilinear_closure hT).preimage (AffineMap.fst : V × V →ᵃ[ℝ] V)).and
        (((isSemilinear_skeleton (L ∪ M) d).preimage (AffineMap.fst : V × V →ᵃ[ℝ] V)).and
          ((hT.preimage (AffineMap.snd : V × V →ᵃ[ℝ] V)).and hR)))
    exact and_congr_right fun h1 => and_congr_right fun _ => and_congr_right fun h2 =>
      ⟨fun h => h.2.2, fun h => ⟨hcl h1, hTN h2, h⟩⟩
  obtain ⟨K, hK⟩ := exists_image_snd_subset_skeleton hΓ
    (fun z hz w hw h => Prod.ext h (hinj hz.2.2.1 hw.2.2.1
      (hz.2.2.2.symm.trans ((congrArg f h).trans hw.2.2.2)))) fun z hz => hz.2.1
  refine ⟨T, hTN, hinj, hsurj, L ∪ M ∪ K, fun x y h => hM' x y fun l hl =>
    h l (Finset.mem_union_left _ hl), hd.trans (skeleton_mono Finset.subset_union_left),
    fun x hx y hy hxy => ?_⟩
  by_cases hx' : x ∈ skeleton (L ∪ M) d
  · exact skeleton_mono Finset.subset_union_right (hK ⟨(x, y), ⟨hx.1, hx', hy, hxy⟩, rfl⟩)
  · exact hinj (mem_of_notMem_skeleton hM' hd hx.1 hx') hy hxy ▸ hx.2

/-- Induction on cells for the images of subsets, by induction on the dimension. -/
theorem induction_on_cells_aux {P : Set V} {p : Set Y → Prop} (empty : p ∅)
    (attach : ∀ (Q : Set Y) (d : ℕ) (χ : cube d → P), IsClosed Q → p Q → IsPL χ →
      (∀ x, f (χ x) ∈ Q ↔ ∃ i, x.1 i = 0 ∨ x.1 i = 1) →
      InjOn (fun x => f (χ x)) {x | f (χ x) ∉ Q} → p (Q ∪ range fun x => f (χ x)))
    (hf : ContinuousOn f P)
    (hR : IsSemilinear {z : V × V | z.1 ∈ P ∧ z.2 ∈ P ∧ f z.1 = f z.2}) (d : ℕ) :
    ∀ N ⊆ P, IsCompact N → IsSemilinear N →
      ∀ L : Finset (V →ᵃ[ℝ] ℝ), N ⊆ skeleton L d → p (f '' N) := by
  induction d with
  | zero =>
    intro N hNP hN hNs L hL
    have : N = ∅ := subset_empty_iff.1 fun x hx => (Nat.not_lt_zero _ (hL hx) :)
    rwa [this, image_empty]
  | succ d ih =>
    intro N hNP hN hNs L hL
    have hRN : IsSemilinear {z : V × V | z.1 ∈ N ∧ z.2 ∈ N ∧ f z.1 = f z.2} := by
      refine Eq.subst (Set.ext fun z => ?_)
        ((hNs.preimage (AffineMap.fst : V × V →ᵃ[ℝ] V)).and
          ((hNs.preimage (AffineMap.snd : V × V →ᵃ[ℝ] V)).and hR))
      exact and_congr_right fun h1 => and_congr_right fun h2 =>
        ⟨fun h => h.2.2, fun h => ⟨hNP h1, hNP h2, h⟩⟩
    obtain ⟨T, hTN, hinj, hsurj, L', hT, hTL, hsep⟩ :=
      exists_selection_skeleton hN (hf.mono hNP) hRN hL
    have hcl : closure T ⊆ N := closure_minimal hTN hN.isClosed
    have hTc := closure_eq_biUnion_closedCell hT
    let N' := closure T ∩ skeleton L' d
    have hN' : IsCompact N' := hN.of_isClosed_subset
      (isClosed_closure.inter (isClosed_skeleton L' d)) (inter_subset_left.trans hcl)
    have h0 : p (f '' N') := ih N' ((inter_subset_left.trans hcl).trans hNP) hN'
      ((isSemilinear_closure ⟨L', hT⟩).and (isSemilinear_skeleton L' d)) L' inter_subset_right
    have hcell (y) (hy : y ∈ T) : closedCell L' y ⊆ closure T :=
      hTc ▸ subset_biUnion_of_mem (u := closedCell L') hy
    suffices h : p (f '' N' ∪ ⋃ K ∈ closedCell L' '' (T \ skeleton L' d), f '' K) by
      refine Eq.subst (Subset.antisymm (union_subset (image_mono (inter_subset_left.trans hcl))
        (iUnion₂_subset ?_)) ?_) h
      · rintro _ ⟨y, hy, rfl⟩
        exact image_mono ((hcell y hy.1).trans hcl)
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨t, ht, htx⟩ := hsurj hx
        rw [← htx]
        by_cases h : t ∈ skeleton L' d
        · exact .inl ⟨t, ⟨subset_closure ht, h⟩, rfl⟩
        · exact .inr (mem_biUnion (mem_image_of_mem _ ⟨ht, h⟩) ⟨t, self_mem_closedCell L' t, rfl⟩)
    refine ((finite_range_closedCell L').subset (image_subset_range _ _)).induction_on_subset
      (motive := fun 𝒦 _ => p (f '' N' ∪ ⋃ K ∈ 𝒦, f '' K)) _ (by simpa using h0) ?_
    rintro _ 𝒦 ⟨y, hy, rfl⟩ h𝒦 hy𝒦 hp
    have hKN := (hcell y hy.1).trans hcl
    have hc (y) (hy : y ∈ T) : IsCompact (closedCell L' y) :=
      hN.of_isClosed_subset (isPolyhedron_closedCell L' y).isClosed ((hcell y hy).trans hcl)
    obtain ⟨e, he⟩ := exists_plHomeo_closedCell (hc y hy.1)
      ((Nat.le_of_lt_succ (hTL hy.1)).antisymm (not_lt.1 hy.2))
    have hQ (t) (ht : t ∈ closedCell L' y) :
        f t ∈ f '' N' ∪ ⋃ K ∈ 𝒦, f '' K ↔ t ∈ skeleton L' d := by
      refine ⟨fun h => ?_, fun h => .inl ⟨t, ⟨hcell y hy.1 ht, h⟩, rfl⟩⟩
      by_contra ht'
      have htT := mem_of_notMem_skeleton hT hTL (hcell y hy.1 ht) ht'
      rcases h with ⟨q, hq, hqt⟩ | h
      · exact ht' (hsep q hq t htT hqt)
      obtain ⟨K, hK, u, hu, hut⟩ := mem_iUnion₂.1 h
      obtain ⟨z, hz, rfl⟩ := h𝒦 hK
      by_cases hu' : u ∈ skeleton L' d
      · exact ht' (hsep u ⟨hcell z hz.1 hu, hu'⟩ t htT hut)
      obtain rfl := hinj (mem_of_notMem_skeleton hT hTL (hcell z hz.1 hu) hu') htT hut
      rw [← closedCell_eq_of_notMem_skeleton hu (hTL hz.1) hu',
        closedCell_eq_of_notMem_skeleton ht (hTL hy.1) hu'] at hK
      exact hy𝒦 hK
    have hclosed {K : Set V} (hK : IsCompact K) (hKN : K ⊆ N) : IsClosed (f '' K) :=
      (hK.image_of_continuousOn (hf.mono (hKN.trans hNP))).isClosed
    have h := attach _ d (inclusion (hKN.trans hNP) ∘ e)
      ((hclosed hN' (inter_subset_left.trans hcl)).union
        (((finite_range_closedCell L').subset (h𝒦.trans (image_subset_range _ _))).isClosed_biUnion
          fun K hK => by
            obtain ⟨z, hz, rfl⟩ := h𝒦 hK
            exact hclosed (hc z hz.1) ((hcell z hz.1).trans hcl)))
      hp ((isPL_inclusion _).comp e.isPL) (fun x => (hQ _ (e x).2).trans (he x))
      fun x hx x' hx' hxx' => e.injective (Subtype.ext (hinj
        (mem_of_notMem_skeleton hT hTL (hcell y hy.1 (e x).2) fun h => hx ((hQ _ (e x).2).2 h))
        (mem_of_notMem_skeleton hT hTL (hcell y hy.1 (e x').2) fun h => hx' ((hQ _ (e x').2).2 h))
        hxx'))
    have hrange : (range fun x => f ((inclusion (hKN.trans hNP) ∘ e) x)) =
        f '' closedCell L' y := by
      refine Subset.antisymm (range_subset_iff.2 fun x => ⟨e x, (e x).2, rfl⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨e.symm ⟨t, ht⟩, congrArg (f ∘ Subtype.val) (e.apply_symm_apply ⟨t, ht⟩)⟩
    rwa [biUnion_insert, union_left_comm, union_comm, ← hrange]

/-- **Induction on cells.**  The image of a compact set under a continuous map whose fibres form a
semilinear relation is obtained from the empty set by attaching cubes. -/
theorem induction_on_cells {P : Set V} (hP : IsCompact P) {f : P → Y} (hf : Continuous f)
    (hR : IsSemilinear {z : V × V | ∃ (h : z.1 ∈ P) (h' : z.2 ∈ P), f ⟨z.1, h⟩ = f ⟨z.2, h'⟩})
    {p : Set Y → Prop} (empty : p ∅)
    (attach : ∀ (Q : Set Y) (d : ℕ) (χ : cube d → P), IsClosed Q → p Q → IsPL χ →
      (∀ x, f (χ x) ∈ Q ↔ ∃ i, x.1 i = 0 ∨ x.1 i = 1) →
      InjOn (fun x => f (χ x)) {x | f (χ x) ∉ Q} → p (Q ∪ range fun x => f (χ x))) :
    p (range f) := by
  rcases isEmpty_or_nonempty P with h | ⟨⟨x₀⟩⟩
  · rwa [range_eq_empty]
  have hF (x : P) : extend Subtype.val f (fun _ => f x₀) x = f x :=
    Subtype.val_injective.extend_apply f _ x
  let F := extend Subtype.val f fun _ => f x₀
  have hP' : IsSemilinear P := by
    refine Eq.subst (Set.ext fun x => ?_) (hR.preimage ((AffineMap.id ℝ V).prod (.id ℝ V)))
    exact ⟨fun h => h.1, fun h => ⟨h, h, rfl⟩⟩
  have hR' : IsSemilinear {z : V × V | z.1 ∈ P ∧ z.2 ∈ P ∧ F z.1 = F z.2} := by
    refine Eq.subst (Set.ext fun z => ?_) hR
    exact ⟨fun ⟨h, h', he⟩ => ⟨h, h', (hF ⟨_, h⟩).trans (he.trans (hF ⟨_, h'⟩).symm)⟩,
      fun ⟨h, h', he⟩ => ⟨h, h', (hF ⟨_, h⟩).symm.trans (he.trans (hF ⟨_, h'⟩))⟩⟩
  have hFc : ContinuousOn F P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun x => (hF x).symm
  have := induction_on_cells_aux empty (by simpa only [F, hF] using attach) hFc hR'
    (finrank ℝ V + 1) P subset_rfl hP hP' ∅ fun x _ => Nat.lt_succ_of_le (Submodule.finrank_le _)
  rwa [image_eq_range, funext hF] at this

end PLBlob
