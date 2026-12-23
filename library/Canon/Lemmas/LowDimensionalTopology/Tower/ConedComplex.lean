/-
A complex in space with a cone vertex over each marked subcomplex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.InnerComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.Triangulation.Realization

/-!
# Coned complexes

A complex in space whose marked subsets are disjoint unions of its simplices becomes an abstract
complex with one further vertex for each marked subset, coned to the simplices in it.  The
barycentric coordinates are affine on the simplices and carry the space onto the part of the
realisation in which the further vertices have no weight.

## Main results

* `LowDimensionalTopology.Tower.exists_conedComplex`: the complex and the coordinates.
-/

open Set AbstractSimplicialComplex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Affine maps that agree at some points agree on their hull. -/
theorem eqOn_convexHull_of_affine {F : Type*} [AddCommGroup F] [Module ℝ F] (f g : E →ᵃ[ℝ] F)
    {S : Set E} (h : EqOn f g S) : EqOn f g (convexHull ℝ S) :=
  convexHull_min h fun x (hx : f x = g x) y (hy : f y = g y) a b _ _ hab => by
    show f (a • x + b • y) = g (a • x + b • y)
    rw [Convex.combo_affine_apply hab, Convex.combo_affine_apply hab, hx, hy]

open scoped Classical in
/-- The coordinates of the simplices of a complex: affine maps with the unit vectors at the
vertices, equal on common faces. -/
theorem exists_affineCoords {m : ℕ} {T : Finset (Finset E)}
    (hind : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → E))
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ u)) (e : E → Fin m) :
    ∃ L : T → E →ᵃ[ℝ] Fin m → ℝ, (∀ s : T, ∀ v ∈ s.1, L s v = fun i => ∑ w ∈ s.1,
        if w = v ∧ i = e w then (1 : ℝ) else 0) ∧
      ∀ s u : T, EqOn (L s) (L u) (convexHull ℝ (s.1 : Set E) ∩ convexHull ℝ (u.1 : Set E)) := by
  choose ℓ hℓ using fun (s : T) (w : E) => exists_weight (hind s.1 s.2) {w}
  let L : T → E →ᵃ[ℝ] Fin m → ℝ := fun s =>
    AffineMap.pi fun i => ∑ w ∈ s.1, (if i = e w then (1 : ℝ) else 0) • ℓ s w
  have hsum : ∀ (s : T) (i : Fin m) (A : Finset E) (x : E),
      (∑ w ∈ A, (if i = e w then (1 : ℝ) else 0) • ℓ s w : E →ᵃ[ℝ] ℝ) x =
        ∑ w ∈ A, (if i = e w then (1 : ℝ) else 0) * ℓ s w x := fun s i A x => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert w A hw ih =>
      rw [Finset.sum_insert hw, Finset.sum_insert hw, AffineMap.coe_add, Pi.add_apply, ih,
      AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hv : ∀ s : T, ∀ v ∈ s.1, L s v = fun i => ∑ w ∈ s.1,
      if w = v ∧ i = e w then (1 : ℝ) else 0 := fun s v hv => funext fun i => by
    show (∑ w ∈ s.1, (if i = e w then (1 : ℝ) else 0) • ℓ s w : E →ᵃ[ℝ] ℝ) v = _
    rw [hsum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hℓ s w v hv]
    by_cases h1 : w = v <;> by_cases h2 : i = e w <;> simp [h1, h2, eq_comm (a := v)]
  refine ⟨L, hv, fun s u x hx => ?_⟩
  have hone : ∀ {t : T}, ∀ v ∈ t.1, L t v = Pi.single (e v) 1 := fun {t} v hvt => by
    rw [hv t v hvt]
    funext i
    rw [Finset.sum_eq_single v (fun w _ hw => if_neg fun h => hw h.1) fun h => absurd hvt h]
    by_cases hi : i = e v <;> simp [hi]
  have heq : EqOn (L s) (L u) ((s.1 : Set E) ∩ u.1) := fun v hv => by rw [hone v hv.1, hone v hv.2]
  exact eqOn_convexHull_of_affine (L s) (L u) heq (hint s.1 s.2 u.1 u.2 hx)

open scoped Classical in
/-- **The coned complex.** -/
theorem exists_conedComplex {T : Finset (Finset E)}
    (hT : ∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ u)) {k : ℕ} (comp : Fin k → Set E)
    (hdisj : Pairwise fun i j => Disjoint (comp i) (comp j))
    (hcomp : ∀ i, ∀ x ∈ comp i, ∃ s ∈ T,
      convexHull ℝ (s : Set E) ⊆ comp i ∧ x ∈ convexHull ℝ (s : Set E)) :
    ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) (vtx : Fin n → E)
      (a : Fin k → Fin n) (bary : E → Fin n → ℝ),
      n ≤ (T.biUnion id).card + k ∧ Function.Injective a ∧ A = Finset.univ.image a ∧
      InjOn vtx {i | i ∉ A} ∧ (∀ s ∈ K.faces, (s ∩ A).card ≤ 1) ∧
      (∀ s ∈ K.faces, Disjoint s A → ∀ c ∈ A, ∀ d ∈ A,
        insert c s ∈ K.faces → insert d s ∈ K.faces → c = d) ∧
      (∀ s, Disjoint s A → (s ∈ K.faces ↔ s.image vtx ∈ T)) ∧
      (∀ s ∈ K.faces, Disjoint s A → ∀ i, insert (a i) s ∈ K.faces ↔
        convexHull ℝ (s.image vtx : Set E) ⊆ comp i) ∧
      ContinuousOn bary (⋃ s ∈ T, convexHull ℝ (s : Set E)) ∧
      HasPiecesOn T.card bary (⋃ s ∈ T, convexHull ℝ (s : Set E)) ∧
      BijOn bary (⋃ s ∈ T, convexHull ℝ (s : Set E))
        (K.stdRealization ∩ {x | ∀ c ∈ A, x c = 0}) ∧
      (∀ x ∈ ⋃ s ∈ T, convexHull ℝ (s : Set E), ∑ i, bary x i • vtx i = x) ∧
      (∀ s ∈ K.faces, Disjoint s A → ∀ x ∈ ⋃ u ∈ T, convexHull ℝ (u : Set E),
        (bary x ∈ closedFace s ↔ x ∈ convexHull ℝ (s.image vtx : Set E))) ∧
      ∀ i, ∀ x ∈ ⋃ s ∈ T, convexHull ℝ (s : Set E), x ∈ comp i ↔
        ∃ s ∈ K.faces, Disjoint s A ∧ insert (a i) s ∈ K.faces ∧ bary x ∈ closedFace s := by
  set W := T.biUnion id
  set ε := W.equivFin
  set a : Fin k → Fin (W.card + k) := fun i => Fin.natAdd _ i
  set A : Finset (Fin (W.card + k)) := Finset.univ.image a
  let vtx : Fin (W.card + k) → E := Fin.addCases (fun i => (ε.symm i : E)) fun _ => 0
  have hvA : ∀ i, Fin.castAdd k i ∉ A := fun i hi => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi
    have := congrArg Fin.val hj
    simp only [a, Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have haA : ∀ i, a i ∈ A := fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hsplit : ∀ i, i ∉ A → ∃ j, Fin.castAdd k j = i := fun i hi => by
    induction i using Fin.addCases with
    | left j => exact ⟨j, rfl⟩
    | right j => exact absurd (haA j) hi
  have hinj : InjOn vtx {i | i ∉ A} := fun i hi j hj h => by
    obtain ⟨i, rfl⟩ := hsplit i hi
    obtain ⟨j, rfl⟩ := hsplit j hj
    simp only [vtx, Fin.addCases_left] at h
    rw [ε.symm.injective (Subtype.ext h)]
  rcases isEmpty_or_nonempty (Fin (W.card + k)) with hn | hn
  · have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun s hs => by
      obtain ⟨v, hv⟩ := (hT s hs).1
      exact hn.false (Fin.castAdd k (ε ⟨v, Finset.subset_biUnion_of_mem id hs hv⟩))
    subst hT0
    refine ⟨W.card + k, ⊥, A, vtx, a, fun _ => 0, le_rfl,
      fun i => (hn.false (a i)).elim, rfl, hinj, ?_⟩
    simp [HasPiecesOn, Finset.eq_empty_of_isEmpty]
    refine ⟨fun h => ((⊥ : AbstractSimplicialComplex (Fin (W.card + k))).isRelLowerSet_faces h
      ).1.ne_empty rfl, fun _ _ => ?_, fun h => ?_⟩
    all_goals
      exact absurd rfl
        (((⊥ : AbstractSimplicialComplex (Fin (W.card + k))).isRelLowerSet_faces ‹_›).1.ne_empty)
  let e : E → Fin (W.card + k) := fun v =>
    if hv : v ∈ W then Fin.castAdd k (ε ⟨v, hv⟩) else Classical.arbitrary _
  have he : ∀ s ∈ T, ∀ v ∈ s, vtx (e v) = v ∧ e v ∉ A := fun s hs v hv => by
    have hvW : v ∈ W := Finset.subset_biUnion_of_mem id hs hv
    simp only [e, dif_pos hvW]
    exact ⟨by simp [vtx], hvA _⟩
  have hvW : ∀ i, i ∉ A → vtx i ∈ W ∧ e (vtx i) = i := fun i hi => by
    obtain ⟨j, rfl⟩ := hsplit i hi
    have h : vtx (Fin.castAdd k j) ∈ W := by simp [vtx]
    refine ⟨h, ?_⟩
    simp only [e, dif_pos h]
    simp [vtx]
  let faces : Set (Finset (Fin (W.card + k))) :=
    {s | s.Nonempty ∧ (s ∩ A).card ≤ 1 ∧ (s \ A = ∅ ∨ (s \ A).image vtx ∈ T) ∧
      ∀ i, a i ∈ s → s \ A = ∅ ∨ convexHull ℝ ((s \ A).image vtx : Set E) ⊆ comp i}
  let K : AbstractSimplicialComplex (Fin (W.card + k)) :=
    { faces := faces
      isRelLowerSet_faces := fun s ⟨hne, hcard, himg, hin⟩ => ⟨hne, fun u hu hune => by
        have hus : u \ A ⊆ s \ A := Finset.sdiff_subset_sdiff hu (subset_refl A)
        refine ⟨hune, (Finset.card_le_card (Finset.inter_subset_inter_right hu)).trans hcard,
          ?_, fun i hi => ?_⟩
        · rcases (u \ A).eq_empty_or_nonempty with h | h
          · exact .inl h
          · rcases himg with h' | h'
            · exact absurd (Finset.subset_empty.1 (hus.trans h'.subset)) h.ne_empty
            · exact .inr ((hT _ h').2.2 _ (Finset.image_subset_image hus) (h.image vtx))
        · exact (hin i (hu hi)).imp (fun h => Finset.subset_empty.1 (hus.trans h.subset))
            fun h =>
              (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hus))).trans h⟩
      singleton_mem := fun v => by
        refine ⟨Finset.singleton_nonempty v, (Finset.card_le_card Finset.inter_subset_left).trans
          (Finset.card_singleton v).le, ?_, fun i hi => .inl ?_⟩
        · by_cases hv : v ∈ A
          · exact .inl (Finset.sdiff_eq_empty_iff_subset.2 (by simpa using hv))
          · obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 (hvW v hv).1
            refine .inr ?_
            rw [Finset.sdiff_eq_self_of_disjoint (by simpa using hv), Finset.image_singleton]
            exact (hT s hs).2.2 _ (by simpa using hvs) (Finset.singleton_nonempty _)
        · rw [Finset.mem_singleton] at hi
          exact Finset.sdiff_eq_empty_iff_subset.2 (by simpa [← hi] using haA i) }
  have hK : ∀ s, Disjoint s A → (s ∈ K.faces ↔ s.image vtx ∈ T) := fun s hs => by
    have hd : s \ A = s := Finset.sdiff_eq_self_of_disjoint hs
    refine ⟨fun ⟨hne, _, h, _⟩ => ?_, fun h => ⟨Finset.image_nonempty.1 (hT _ h).1, ?_, ?_, ?_⟩⟩
    · rw [hd] at h
      exact h.resolve_left hne.ne_empty
    · rw [Finset.disjoint_iff_inter_eq_empty.1 hs]
      simp
    · exact .inr (hd.symm ▸ h)
    · exact fun i hi => absurd (haA i) (Finset.disjoint_left.1 hs hi)
  have hins : ∀ s ∈ K.faces, Disjoint s A → ∀ i, insert (a i) s ∈ K.faces ↔
      convexHull ℝ (s.image vtx : Set E) ⊆ comp i := fun s hs hd i => by
    have hsd : insert (a i) s \ A = s := by
      rw [Finset.insert_sdiff_of_mem _ (haA i), Finset.sdiff_eq_self_of_disjoint hd]
    constructor
    · intro h
      have := h.2.2.2 i (Finset.mem_insert_self _ _)
      rw [hsd] at this
      exact this.resolve_left hs.1.ne_empty
    · refine fun h => ⟨Finset.insert_nonempty _ _, ?_, .inr (hsd.symm ▸ (hK s hd).1 hs),
        fun j hj => ?_⟩
      · rw [Finset.insert_inter_of_mem (haA i), Finset.disjoint_iff_inter_eq_empty.1 hd]
        simp
      · rcases Finset.mem_insert.1 hj with hj | hj
        · rw [Fin.natAdd_injective _ _ hj]
          exact .inr (hsd.symm ▸ h)
        · exact absurd (haA j) (Finset.disjoint_left.1 hd hj)
  -- the coordinates
  obtain ⟨L, hL, hLeq⟩ := exists_affineCoords (fun s hs => (hT s hs).2.1) hint e
  let bary : E → Fin (W.card + k) → ℝ := fun x =>
    if h : ∃ s : T, x ∈ convexHull ℝ (s.1 : Set E) then L h.choose x else 0
  have hbary : ∀ s : T, EqOn bary (L s) (convexHull ℝ (s.1 : Set E)) := fun s x hx => by
    simp only [bary, dif_pos (⟨s, hx⟩ : ∃ s : T, x ∈ convexHull ℝ (s.1 : Set E))]
    exact hLeq _ s ⟨Exists.choose_spec (⟨s, hx⟩ : ∃ s : T, x ∈ convexHull ℝ (s.1 : Set E)), hx⟩
  let back : (Fin (W.card + k) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ vtx
  have hback : ∀ y, back y = ∑ i, y i • vtx i := fun y => rfl
  have hvert : ∀ s : T, ∀ v ∈ s.1, L s v = Pi.single (e v) 1 := fun s v hv => by
    rw [hL s v hv]
    funext i
    rw [Finset.sum_eq_single v (fun w _ hw => if_neg fun h => hw h.1) fun h => absurd hv h]
    by_cases hi : i = e v <;> simp [hi]
  have hid : ∀ s : T, EqOn (back ∘ L s) id (convexHull ℝ (s.1 : Set E)) := fun s => by
    have h : EqOn (back.toAffineMap.comp (L s)) (AffineMap.id ℝ E) (s.1 : Set E) := fun v hv => by
      show back (L s v) = v
      rw [hvert s v hv, hback, Finset.sum_eq_single (e v) (fun i _ hi => by simp [hi])
        fun hv => absurd (Finset.mem_univ _) hv]
      simpa using (he s.1 s.2 v hv).1
    exact eqOn_convexHull_of_affine _ _ h
  have hface : ∀ s : T, MapsTo (L s) (convexHull ℝ (s.1 : Set E)) (closedFace (s.1.image e)) :=
    fun s => convexHull_min (fun v hv => by
      show v ∈ L s ⁻¹' closedFace (s.1.image e)
      rw [mem_preimage]
      rw [hvert s v hv]
      exact single_mem_closedFace (Finset.mem_image_of_mem e hv))
      ((convex_closedFace _).affine_preimage (L s))
  -- the hull of the vertices of a face, and its points
  have hs' : ∀ s ∈ K.faces, Disjoint s A → (s.image vtx).image e = s := fun s hs hd => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun i hi => (hvW i (Finset.disjoint_left.1 hd hi)).2).trans
      Finset.image_id
  have hfacemem : ∀ s ∈ K.faces, Disjoint s A → ∀ y ∈ closedFace s,
      back y ∈ convexHull ℝ (s.image vtx : Set E) ∧ bary (back y) = y := fun s hs hd y hy => by
    have hu : s.image vtx ∈ T := (hK s hd).1 hs
    have hmem : back y ∈ convexHull ℝ (s.image vtx : Set E) := by
      rw [hback, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
        rw [hy.2 i hi, zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => hy.1.1 i) ?_ fun i hi =>
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem vtx hi))
      rw [← hy.1.2]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hy.2 i hi
    refine ⟨hmem, ?_⟩
    rw [hbary ⟨_, hu⟩ hmem, hback, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
        rw [hy.2 i hi, zero_smul]]
    have hsum : ∑ i ∈ s, y i = 1 := hy.1.2 ▸
      Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hy.2 i hi
    rw [← Finset.affineCombination_eq_linear_combination s vtx y hsum, Finset.map_affineCombination
      s vtx y hsum, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [hvert ⟨_, hu⟩ _ (Finset.mem_image_of_mem vtx hi),
        (hvW i (Finset.disjoint_left.1 hd hi)).2]]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) fun h => absurd hj h]
      simp
    · rw [hy.2 j hj]
      exact Finset.sum_eq_zero fun i hi => by simp [show j ≠ i from fun h => hj (h ▸ hi)]
  have himage : ∀ s : T, Disjoint (s.1.image e) A ∧ s.1.image e ∈ K.faces := fun s => by
    have hd : Disjoint (s.1.image e) A := Finset.disjoint_left.2 fun i hi => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact (he s.1 s.2 v hv).2
    refine ⟨hd, (hK _ hd).2 ?_⟩
    rw [Finset.image_image,
      Finset.image_congr (f := vtx ∘ e) (g := id) fun v hv => (he s.1 s.2 v hv).1, Finset.image_id]
    exact s.2
  have hequiv : ∀ s ∈ K.faces, Disjoint s A → ∀ x ∈ ⋃ u ∈ T, convexHull ℝ (u : Set E),
      (bary x ∈ closedFace s ↔ x ∈ convexHull ℝ (s.image vtx : Set E)) := fun s hs hd x hx => by
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
    constructor
    · intro h
      have hh := (hfacemem s hs hd _ h).1
      rw [hbary ⟨u, hu⟩ hxu] at hh
      rwa [show back (L ⟨u, hu⟩ x) = x from hid ⟨u, hu⟩ hxu] at hh
    · intro h
      have hh := hface ⟨_, (hK s hd).1 hs⟩ h
      rw [← hbary ⟨_, (hK s hd).1 hs⟩ h] at hh
      rwa [hs' s hs hd] at hh
  refine ⟨_, K, A, vtx, a, bary, le_rfl, fun i j h => Fin.natAdd_injective _ _ h, rfl, hinj,
    fun s hs => hs.2.1, fun s hs hd c hc d hd' hcs hds => ?_, hK, hins, ?_, ?_,
    ⟨fun x hx => ?_, fun x hx y hy hxy => ?_,
      fun y hy => ?_⟩, fun x hx => ?_, hequiv, fun i x hx => ⟨fun hxi => ?_, ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd'
    by_contra hne
    obtain ⟨v, hv⟩ := ((hT _ ((hK s hd).1 hs)).1)
    have hv' : v ∈ convexHull ℝ (s.image vtx : Set E) := subset_convexHull ℝ _ hv
    exact disjoint_left.1 (hdisj fun h => hne (congrArg a h)) ((hins s hs hd i).1 hcs hv')
      ((hins s hs hd j).1 hds hv')
  · exact ((locallyFinite_of_finite fun s : T => convexHull ℝ (s.1 : Set E)).continuousOn_iUnion
      (fun s => (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed) fun s =>
        (L s).continuous_of_finiteDimensional.continuousOn.congr (hbary s)).mono
      (iUnion₂_subset fun s hs => subset_iUnion_of_subset ⟨s, hs⟩ subset_rfl)
  · refine ⟨fun i => L (T.equivFin.symm i), fun x hx => ?_⟩
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
    exact ⟨T.equivFin ⟨u, hu⟩, by simpa using hbary ⟨u, hu⟩ hxu⟩
  · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
    have h := hface ⟨u, hu⟩ hxu
    rw [← hbary ⟨u, hu⟩ hxu] at h
    exact ⟨closedFace_subset_realization K (himage ⟨u, hu⟩).2 h,
      fun c hc => h.2 c fun hcu => Finset.disjoint_left.1 (himage ⟨u, hu⟩).1 hcu hc⟩
  · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hy
    rw [hbary ⟨u, hu⟩ hxu, hbary ⟨w, hw⟩ hyw] at hxy
    simpa [Function.comp] using
      ((hid ⟨u, hu⟩ hxu).symm.trans (congrArg back hxy)).trans (hid ⟨w, hw⟩ hyw)
  · obtain ⟨hyK, hy0⟩ := hy
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyK
    have hys' : y ∈ closedFace (s \ A) := ⟨hys.1, fun i hi => by
      by_cases his : i ∈ s
      · exact hy0 i (by_contra fun hiA => hi (Finset.mem_sdiff.2 ⟨his, hiA⟩))
      · exact hys.2 i his⟩
    have hne : (s \ A).Nonempty := by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hys.1.2.trans_ne one_ne_zero)
      exact ⟨i, mem_of_mem_closedFace_of_ne_zero hys' hi⟩
    have hsA : s \ A ∈ K.faces := (K.isRelLowerSet_faces hs).2 Finset.sdiff_subset hne
    obtain ⟨hmem, heq⟩ := hfacemem _ hsA Finset.sdiff_disjoint y hys'
    exact ⟨_, mem_iUnion₂.2 ⟨_, (hK _ Finset.sdiff_disjoint).1 hsA, hmem⟩, heq⟩
  · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
    rw [← hback, hbary ⟨u, hu⟩ hxu]
    exact hid ⟨u, hu⟩ hxu
  · obtain ⟨u, hu, hui, hxu⟩ := hcomp i x hxi
    obtain ⟨hd, hs⟩ := himage ⟨u, hu⟩
    refine ⟨_, hs, hd, (hins _ hs hd i).2 ?_, ?_⟩
    · rwa [Finset.image_image,
        Finset.image_congr (f := vtx ∘ e) (g := id) fun v hv => (he u hu v hv).1, Finset.image_id]
    · rw [hbary ⟨u, hu⟩ hxu]
      exact hface ⟨u, hu⟩ hxu
  · rintro ⟨s, hs, hd, hi, hxs⟩
    exact (hins s hs hd i).1 hi ((hequiv s hs hd x hx).1 hxs)

end LowDimensionalTopology.Tower

end
