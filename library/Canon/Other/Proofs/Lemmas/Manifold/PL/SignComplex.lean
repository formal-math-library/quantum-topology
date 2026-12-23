import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Canon.Other.Proofs.Lemmas.Manifold.PL.Triangulate

/-!
# The complex of the sign cells of finitely many affine functions

Let `L` be a finite set of affine functions and `U` a bounded set which, with each point, contains
all points whose sign vector is a face of that of the point. The chains of cells, each cell
represented by the mean of its vertices, are then the faces of a simplicial complex on `U`. It is
constant in sign on each open face, each sign-closed subset is a full subcomplex, and it is carried
into itself by the affine symmetries of `L` and `U`.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {L L' : Finset (E →ᴬ[ℝ] ℝ)} {U V : Set E} {x y z : E} {s : Finset E}

/-- A set is closed for the cells of `L` if with each point it contains the closed cell of that
point. -/
def IsSignClosed (L : Finset (E →ᴬ[ℝ] ℝ)) (U : Set E) : Prop :=
  ∀ y ∈ U, ∀ z, IsSignFace (signVector L z) (signVector L y) → z ∈ U

/-- The signs for more functions determine the signs for fewer. -/
theorem IsSignFace.anti (h : L ⊆ L') (hf : IsSignFace (signVector L' z) (signVector L' y)) :
    IsSignFace (signVector L z) (signVector L y) :=
  fun ℓ ↦ hf ⟨ℓ.1, h ℓ.2⟩

/-- A set closed for some cells is closed for the finer cells of more functions. -/
theorem IsSignClosed.mono (hU : IsSignClosed L U) (h : L ⊆ L') : IsSignClosed L' U :=
  fun y hy z hz ↦ hU y hy z (hz.anti h)

/-- A union of sets closed for the cells is closed for them. -/
theorem IsSignClosed.biUnion {ι : Type*} {S : Set ι} {V : ι → Set E}
    (h : ∀ i ∈ S, IsSignClosed L (V i)) : IsSignClosed L (⋃ i ∈ S, V i) := fun y hy z hz ↦ by
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion₂.2 ⟨i, hi, h i hi y hyi z hz⟩

/-- An intersection of two sets closed for the cells is closed for them. -/
theorem IsSignClosed.inter (hU : IsSignClosed L U) (hV : IsSignClosed L V) :
    IsSignClosed L (U ∩ V) :=
  fun y hy z hz ↦ ⟨hU y hy.1 z hz, hV y hy.2 z hz⟩

/-- A polyhedron cut out by some of the functions is closed for their cells. -/
theorem isSignClosed_halfSpaceInter {Q : Finset (E →ᴬ[ℝ] ℝ)} (hQ : Q ⊆ L) :
    IsSignClosed L (halfSpaceInter Q) := by
  intro y hy z hz ℓ hℓ
  rcases hz ⟨ℓ, hQ hℓ⟩ with h | h
  · exact (sign_eq_zero_iff.1 h).ge
  · exact not_lt.1 fun hlt ↦ not_lt.2 (hy ℓ hℓ)
      (sign_eq_neg_one_iff.1 (h.symm.trans (sign_neg hlt)))

/-- The cell of a point of a bounded closed set is bounded. -/
theorem IsSignClosed.isBounded_cell (hU : IsSignClosed L U) (hb : Bornology.IsBounded U)
    (hy : y ∈ U) : Bornology.IsBounded {z | signVector L z = signVector L y} :=
  hb.subset fun z hz ↦ hU y hy z (hz ▸ IsSignFace.refl _)

/-- The vertices of the closed cell of a point: the one-point cells which are faces of it. -/
def signVertices (L : Finset (E →ᴬ[ℝ] ℝ)) (y : E) : Set E :=
  {v | IsSignFace (signVector L v) (signVector L y) ∧
    ∀ z, signVector L z = signVector L v → z = v}

/-- A cell has finitely many vertices. -/
theorem finite_signVertices (L : Finset (E →ᴬ[ℝ] ℝ)) (y : E) : (signVertices L y).Finite :=
  Set.Finite.of_finite_image (Set.toFinite (signVector L '' signVertices L y))
    fun v _ _ hw h ↦ hw.2 v h

/-- The centre of the cell of a point: the mean of its vertices. -/
noncomputable def cellCentre (L : Finset (E →ᴬ[ℝ] ℝ)) (y : E) : E :=
  ∑ v ∈ (finite_signVertices L y).toFinset, ((finite_signVertices L y).toFinset.card : ℝ)⁻¹ • v

/-- The centre depends on the cell alone. -/
theorem cellCentre_congr (h : signVector L z = signVector L y) :
    cellCentre L z = cellCentre L y := by
  have : signVertices L z = signVertices L y := by simp [signVertices, h]
  have h' : (finite_signVertices L z).toFinset = (finite_signVertices L y).toFinset :=
    Finite.toFinset_inj.2 this
  rw [cellCentre, cellCentre, h']

/-- A bounded closed cell is the convex hull of its vertices. -/
theorem IsSignClosed.mem_convexHull_signVertices (hU : IsSignClosed L U)
    (hb : Bornology.IsBounded U) (hy : y ∈ U) : y ∈ convexHull ℝ (signVertices L y) := by
  classical
  induction hn : (Finset.univ.filter fun i ↦ signVector L y i ≠ 0).card
    using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    subst hn
    by_cases hone : ∀ z, signVector L z = signVector L y → z = y
    · exact subset_convexHull ℝ _ ⟨IsSignFace.refl _, hone⟩
    push Not at hone
    obtain ⟨c, hc, hne⟩ := hone
    obtain ⟨r, hr, ha, hane⟩ := exists_ray_exit hne.symm hc (hU.isBounded_cell hb hy)
    obtain ⟨r', hr', hb', hbne⟩ := exists_ray_exit hne hc.symm
      (by rw [hc]; exact hU.isBounded_cell hb hy)
    rw [hc] at hb' hbne
    have hsub : ∀ {a}, IsSignFace (signVector L a) (signVector L y) →
        signVertices L a ⊆ signVertices L y := fun h v hv ↦ ⟨hv.1.trans h, hv.2⟩
    have hA := convexHull_mono (hsub ha) (ih _ (ha.card_lt hane) (hU y hy _ ha) rfl)
    have hB := convexHull_mono (hsub hb') (ih _ (hb'.card_lt hbne) (hU y hy _ hb') rfl)
    have hd : 0 < r + r' - 1 := by linarith
    have hdne := hd.ne'
    convert (convex_convexHull ℝ (signVertices L y)) hA hB (a := r' / (r + r' - 1))
      (b := (r - 1) / (r + r' - 1)) (by positivity) (div_nonneg (by linarith) hd.le)
      (by field_simp; ring) using 1
    match_scalars <;> field_simp <;> ring

/-- The centre of the cell of a point of a bounded closed set lies in that cell. -/
theorem IsSignClosed.signVector_cellCentre (hU : IsSignClosed L U) (hb : Bornology.IsBounded U)
    (hy : y ∈ U) : signVector L (cellCentre L y) = signVector L y := by
  classical
  have hmem := hU.mem_convexHull_signVertices hb hy
  set W := (finite_signVertices L y).toFinset with hWdef
  have hW : ∀ {v}, v ∈ W ↔ v ∈ signVertices L y := (finite_signVertices L y).mem_toFinset
  have hne : W.Nonempty := by
    obtain ⟨v, hv⟩ := convexHull_nonempty_iff.1 ⟨y, hmem⟩
    exact ⟨v, hW.2 hv⟩
  have hpos : 0 < (W.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hne.card_pos)
  have hsum : ∑ _v ∈ W, (W.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hne.card_pos.ne')
  funext ℓ
  change SignType.sign (ℓ.1 (cellCentre L y)) = SignType.sign (ℓ.1 y)
  rw [cellCentre, ← hWdef, affine_map_finsetSum _ _ hsum]
  have hv : ∀ v ∈ W, SignType.sign (ℓ.1 v) = 0 ∨
      SignType.sign (ℓ.1 v) = SignType.sign (ℓ.1 y) := fun v hv ↦ (hW.1 hv).1 ℓ
  by_cases hy0 : ℓ.1 y = 0
  · rw [hy0, sign_zero] at hv ⊢
    refine sign_eq_zero_iff.2 (Finset.sum_eq_zero fun v hvW ↦ ?_)
    simp [sign_eq_zero_iff.1 ((hv v hvW).elim id id)]
  · obtain ⟨v₀, hv₀, hv₀ne⟩ : ∃ v ∈ W, ℓ.1 v ≠ 0 := by
      by_contra! h
      exact hy0 (convexHull_min (t := (ℓ.1 : E →ᵃ[ℝ] ℝ) ⁻¹' {0}) (fun v hv ↦ h v (hW.2 hv))
        ((convex_singleton 0).affine_preimage _) hmem)
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · rw [sign_neg hlt] at hv ⊢
      refine sign_eq_neg_one_iff.2 (Finset.sum_neg' (fun v hvW ↦ ?_) ⟨v₀, hv₀, ?_⟩) <;>
        rw [smul_eq_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos hpos.le ((hv v hvW).elim
          (fun h ↦ (sign_eq_zero_iff.1 h).le) fun h ↦ (sign_eq_neg_one_iff.1 h).le)
      · exact mul_neg_of_pos_of_neg hpos
          (sign_eq_neg_one_iff.1 ((hv v₀ hv₀).resolve_left (mt sign_eq_zero_iff.1 hv₀ne)))
    · rw [sign_pos hgt] at hv ⊢
      refine sign_eq_one_iff.2 (Finset.sum_pos' (fun v hvW ↦ ?_) ⟨v₀, hv₀, ?_⟩) <;>
        rw [smul_eq_mul]
      · exact mul_nonneg hpos.le ((hv v hvW).elim
          (fun h ↦ (sign_eq_zero_iff.1 h).ge) fun h ↦ (sign_eq_one_iff.1 h).le)
      · exact mul_pos hpos
          (sign_eq_one_iff.1 ((hv v₀ hv₀).resolve_left (mt sign_eq_zero_iff.1 hv₀ne)))

/-- A set of centres of pairwise incident cells inside `U`. -/
def IsCellChain (L : Finset (E →ᴬ[ℝ] ℝ)) (U : Set E) (s : Finset E) : Prop :=
  (∀ v ∈ s, v ∈ U ∧ cellCentre L v = v) ∧ ∀ u ∈ s, ∀ v ∈ s,
    IsSignFace (signVector L u) (signVector L v) ∨ IsSignFace (signVector L v) (signVector L u)

/-- A point of the hull of a chain of centres has the sign vector of the highest centre in use. -/
theorem IsCellChain.exists_signVector_eq (hs : IsCellChain L U s)
    (hx : x ∈ convexHull ℝ (s : Set E)) : ∃ t ∈ s, signVector L x = signVector L t := by
  obtain ⟨w, hw₀, hw, rfl⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨t, -, -, ht⟩ := exists_top_of_chain (L := L) (p := ((↑) : s → E))
    (w := fun v : s ↦ w v) (fun v ↦ hw₀ v v.2) (by rwa [Finset.sum_coe_sort s w])
    fun u v _ _ ↦ hs.2 u u.2 v v.2
  exact ⟨t, t.2, by rw [← ht, Finset.sum_coe_sort s fun v ↦ w v • v]⟩

/-- The point of a chain of centres given by two systems of weights has only one. -/
theorem IsCellChain.weights_ext (hs : IsCellChain L U s) {t : Finset E} (ht : IsCellChain L U t)
    {w w' : E → ℝ} (hw₀ : ∀ v ∈ s, 0 ≤ w v) (hw : ∑ v ∈ s, w v = 1)
    (hw₀' : ∀ v ∈ t, 0 ≤ w' v) (hw' : ∑ v ∈ t, w' v = 1)
    (heq : ∑ v ∈ s, w v • v = ∑ v ∈ t, w' v • v) :
    (∀ v ∈ s, v ∉ t → w v = 0) ∧ ∀ v ∈ s, v ∈ t → w v = w' v := by
  classical
  let W : Finset E → (E → ℝ) → E → ℝ := fun a u v ↦ if v ∈ a then u v else 0
  have hsum : ∀ (a : Finset E) (u : E → ℝ), a ⊆ s ∪ t →
      ∑ v : ↥(s ∪ t), W a u v = ∑ v ∈ a, u v ∧
        ∑ v : ↥(s ∪ t), W a u v • (v : E) = ∑ v ∈ a, u v • v := by
    intro a u ha
    rw [Finset.sum_coe_sort (s ∪ t) (W a u), Finset.sum_coe_sort (s ∪ t) fun v ↦ W a u v • v]
    constructor <;>
    · rw [← Finset.sum_subset ha fun v _ hv ↦ by simp [W, hv]]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [W, hv]
  obtain ⟨hs₁, hs₂⟩ := hsum s w Finset.subset_union_left
  obtain ⟨ht₁, ht₂⟩ := hsum t w' Finset.subset_union_right
  have hnn : ∀ (a : Finset E) (u : E → ℝ), (∀ v ∈ a, 0 ≤ u v) → ∀ v, 0 ≤ W a u v :=
    fun a u h v ↦ by
      by_cases hv : v ∈ a <;> simp [W, hv, h]
  have hmem : ∀ (a : Finset E) (u : E → ℝ) (v : E), W a u v ≠ 0 → v ∈ a := fun a u v h ↦
    by_contra fun hv ↦ h (by simp [W, hv])
  have key := weights_eq (L := L) (p := ((↑) : ↥(s ∪ t) → E))
    (fun u v huv ↦ Subtype.ext (by
      have hc : ∀ z ∈ s ∪ t, cellCentre L z = z := fun z hz ↦
        (Finset.mem_union.1 hz).elim (fun h ↦ (hs.1 z h).2) fun h ↦ (ht.1 z h).2
      rw [← hc _ u.2, ← hc _ v.2]
      exact cellCentre_congr huv))
    (fun v ↦ W s w v) (fun v ↦ W t w' v) (fun v ↦ hnn s w hw₀ v) (fun v ↦ hnn t w' hw₀' v)
    (hs₁.trans hw) (ht₁.trans hw') (fun u v hu hv ↦ hs.2 u (hmem s w u hu) v (hmem s w v hv))
    (fun u v hu hv ↦ ht.2 u (hmem t w' u hu) v (hmem t w' v hv))
    (hs₂.trans (heq.trans ht₂.symm))
  refine ⟨fun v hv hvt ↦ ?_, fun v hv hvt ↦ ?_⟩ <;>
  · have := congrFun key ⟨v, Finset.mem_union_left t hv⟩
    simpa [W, hv, hvt] using this

/-- The simplicial complex of the chains of cells in a bounded closed set, each cell represented
by its centre. -/
noncomputable def signComplex (L : Finset (E →ᴬ[ℝ] ℝ)) (U : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ IsCellChain L U s}
  isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1, fun _ hts ht ↦ ⟨ht, fun v hv ↦ hs.2.1 v (hts hv),
    fun u hu v hv ↦ hs.2.2 u (hts hu) v (hts hv)⟩⟩
  indep := by
    classical
    rintro s ⟨hne, hs⟩
    refine affineIndependent_iff.2 fun t w hw hwp i hi ↦ ?_
    let u : s → ℝ := fun v ↦ if v ∈ t then w v else 0
    let a : E → ℝ := Function.extend Subtype.val u 0
    have ha : ∀ v : s, a v = u v := fun v ↦ Subtype.val_injective.extend_apply _ _ v
    let ε : ℝ := (s.card : ℝ)⁻¹ / (∑ v ∈ s, |a v| + 1)
    have hS : 0 ≤ ∑ v ∈ s, |a v| := Finset.sum_nonneg fun v _ ↦ abs_nonneg _
    have hN : 0 < (s.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hne.card_pos)
    have hε : 0 < ε := div_pos hN (by linarith)
    have hsum : ∑ v ∈ s, a v = 0 := by
      rw [← Finset.sum_coe_sort s]; simp only [ha, u]
      rw [Finset.sum_ite_mem, Finset.univ_inter, hw]
    have hsump : ∑ v ∈ s, a v • v = 0 := by
      rw [← Finset.sum_coe_sort s]; simp only [ha, u, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, hwp]
    have hcard : ∑ _v ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hne.card_pos.ne')
    have key := hs.weights_ext hs (w := fun v ↦ (s.card : ℝ)⁻¹ + ε * a v)
      (w' := fun _ ↦ (s.card : ℝ)⁻¹) (fun v hv ↦ ?_) ?_ (fun _ _ ↦ hN.le) hcard ?_
    · have := key.2 i i.2 i.2
      simp only [add_eq_left, mul_eq_zero, hε.ne', false_or, ha] at this
      simpa [u, hi] using this
    · have hle : |a v| ≤ ∑ v ∈ s, |a v| :=
        Finset.single_le_sum (fun v _ ↦ abs_nonneg (a v)) hv
      have h' : ε * |a v| ≤ (s.card : ℝ)⁻¹ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) hN.le
      have := mul_le_mul_of_nonneg_left (neg_abs_le (a v)) hε.le
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hcard, mul_zero, add_zero]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hsump, smul_zero,
        add_zero]
  inter_subset_convexHull := by
    classical
    rintro s t ⟨-, hs⟩ ⟨-, ht⟩ x ⟨hxs, hxt⟩
    obtain ⟨w, hw₀, hw, rfl⟩ := Finset.mem_convexHull'.1 hxs
    obtain ⟨w', hw₀', hw', heq⟩ := Finset.mem_convexHull'.1 hxt
    obtain ⟨hzero, -⟩ := hs.weights_ext ht hw₀ hw hw₀' hw' heq.symm
    rw [← Finset.coe_inter, Finset.mem_convexHull']
    have hout : ∀ v ∈ s, v ∉ s ∩ t → w v = 0 := fun v hv hv' ↦
      hzero v hv fun h ↦ hv' (Finset.mem_inter.2 ⟨hv, h⟩)
    refine ⟨w, fun v hv ↦ hw₀ v (Finset.mem_inter.1 hv).1, ?_, ?_⟩
    · rw [Finset.sum_subset Finset.inter_subset_left hout, hw]
    · exact Finset.sum_subset Finset.inter_subset_left fun v hv hv' ↦ by rw [hout v hv hv',
        zero_smul]

/-- The complex of cells is finite. -/
theorem finite_faces_signComplex (L : Finset (E →ᴬ[ℝ] ℝ)) (U : Set E) :
    (signComplex L U).faces.Finite := by
  have h : {v | v ∈ U ∧ cellCentre L v = v}.Finite :=
    Set.Finite.of_finite_image (Set.toFinite (signVector L '' {v | v ∈ U ∧ cellCentre L v = v}))
      fun v hv w hw hvw ↦ by rw [← hv.2, ← hw.2, cellCentre_congr hvw]
  exact h.toFinset.powerset.finite_toSet.subset fun s hs ↦
    Finset.mem_powerset.2 fun v hv ↦ h.mem_toFinset.2 (hs.2.1 v hv)

/-- A face has a vertex of whose cell the cells of all its points are faces. -/
theorem exists_top_signComplex (hs : s ∈ (signComplex L U).faces) :
    ∃ t ∈ s, ∀ x ∈ convexHull ℝ (s : Set E), IsSignFace (signVector L x) (signVector L t) := by
  obtain ⟨t, ht, htop⟩ := exists_top_signVector (c := signVector L) hs.1 hs.2.2
  refine ⟨t, ht, fun x hx ↦ ?_⟩
  obtain ⟨u, hu, hxu⟩ := hs.2.exists_signVector_eq hx
  exact hxu ▸ htop u hu

/-- All points of an open face of the complex lie in the cell of its top vertex. -/
theorem exists_signVector_eq_of_mem_faces (hs : s ∈ (signComplex L U).faces) :
    ∃ t ∈ s, (∀ x ∈ openFace s, signVector L x = signVector L t) ∧
      ∀ v ∈ s, IsSignFace (signVector L v) (signVector L t) := by
  obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
  refine ⟨t, ht, ?_, fun v hv ↦ htop v (subset_convexHull ℝ _ hv)⟩
  rintro _ ⟨w, hw₀, hw, rfl⟩
  rw [← Finset.sum_coe_sort s fun v ↦ w v • v]
  exact signVector_sum_eq (p := ((↑) : s → E)) (w := fun v : s ↦ w v) (t := ⟨t, ht⟩)
    (fun v ↦ (hw₀ v v.2).le) (by rwa [Finset.sum_coe_sort s w])
    (fun v _ ↦ htop v (subset_convexHull ℝ _ v.2)) (hw₀ t ht).ne' rfl

/-- The signs of the functions are constant on each open face. -/
theorem sign_eq_of_mem_openFace (hs : s ∈ (signComplex L U).faces) (hx : x ∈ openFace s)
    (hy : y ∈ openFace s) {ℓ : E →ᴬ[ℝ] ℝ} (hℓ : ℓ ∈ L) :
    SignType.sign (ℓ x) = SignType.sign (ℓ y) := by
  obtain ⟨t, -, ht, -⟩ := exists_signVector_eq_of_mem_faces hs
  exact congrFun ((ht x hx).trans (ht y hy).symm) ⟨ℓ, hℓ⟩

/-- A face with all vertices in a closed set lies in it: closed sets are full subcomplexes. -/
theorem convexHull_subset_of_vertices (hV : IsSignClosed L V) (hs : s ∈ (signComplex L U).faces)
    (h : ↑s ⊆ V) : convexHull ℝ (s : Set E) ⊆ V := by
  obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
  exact fun x hx ↦ hV t (h ht) x (htop x hx)

/-- A face whose open part meets a closed set lies in it. -/
theorem convexHull_subset_of_openFace_inter (hV : IsSignClosed L V)
    (hs : s ∈ (signComplex L U).faces) (h : (openFace s ∩ V).Nonempty) :
    convexHull ℝ (s : Set E) ⊆ V := by
  obtain ⟨t, -, heq, htop⟩ := exists_signVector_eq_of_mem_faces hs
  obtain ⟨x, hxs, hxV⟩ := h
  exact convexHull_subset_of_vertices hV hs fun v hv ↦
    hV x hxV v ((heq x hxs).symm ▸ htop v hv)

/-- Each point of the set lies in an open face. -/
theorem IsSignClosed.exists_mem_openFace (hU : IsSignClosed L U) (hb : Bornology.IsBounded U)
    (hx : x ∈ U) : ∃ s ∈ (signComplex L U).faces, x ∈ openFace s := by
  classical
  have hcen : ∀ y ∈ U, cellCentre L y ∈ U := fun y hy ↦
    hU y hy _ ((hU.signVector_cellCentre hb hy).symm ▸ IsSignFace.refl _)
  have hfix : ∀ y ∈ U, cellCentre L (cellCentre L y) = cellCentre L y := fun y hy ↦
    cellCentre_congr (hU.signVector_cellCentre hb hy)
  let C := {v | v ∈ U ∧ cellCentre L v = v}
  have hC : C.Finite :=
    Set.Finite.of_finite_image (Set.toFinite (signVector L '' C))
      fun v hv w hw hvw ↦ by rw [← hv.2, ← hw.2, cellCentre_congr hvw]
  obtain ⟨w, hw₀, hw, hch, -, hwx⟩ := exists_weights (L := L) (U := U)
    (p := ((↑) : hC.toFinset → E)) (fun y hy ↦ hU.isBounded_cell hb hy) hU
    (fun y hy ↦ ⟨⟨cellCentre L y, hC.mem_toFinset.2 ⟨hcen y hy, hfix y hy⟩⟩,
      hU.signVector_cellCentre hb hy⟩) x hx
  let W : E → ℝ := Function.extend Subtype.val w 0
  have hW : ∀ v : hC.toFinset, W v = w v := fun v ↦ Subtype.val_injective.extend_apply _ _ v
  let s := hC.toFinset.filter fun v ↦ W v ≠ 0
  have hs : s ⊆ hC.toFinset := Finset.filter_subset _ _
  have hsum : ∑ v ∈ s, W v = 1 := by
    rw [Finset.sum_filter_ne_zero, ← Finset.sum_coe_sort]
    simpa [hW] using hw
  refine ⟨s, ⟨?_, fun v hv ↦ hC.mem_toFinset.1 (hs hv), fun u hu v hv ↦ ?_⟩, W, fun v hv ↦ ?_,
    hsum, ?_⟩
  · exact Finset.nonempty_of_sum_ne_zero (hsum.symm ▸ one_ne_zero)
  · have hu' := (Finset.mem_filter.1 hu).2
    have hv' := (Finset.mem_filter.1 hv).2
    lift u to hC.toFinset using hs hu
    lift v to hC.toFinset using hs hv
    rw [hW] at hu' hv'
    exact hch u v hu' hv'
  · obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
    lift v to hC.toFinset using hv
    rw [hW] at hv' ⊢
    exact (hw₀ v).lt_of_ne' hv'
  · rw [Finset.sum_filter_of_ne (fun v _ hv ↦ (smul_ne_zero_iff.1 hv).1), ← Finset.sum_coe_sort]
    simpa [hW] using hwx

/-- The complex of cells fills the set. -/
theorem IsSignClosed.space_signComplex (hU : IsSignClosed L U) (hb : Bornology.IsBounded U) :
    (signComplex L U).space = U := by
  refine subset_antisymm ?_ fun x hx ↦ ?_
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact convexHull_subset_of_vertices hU hs (fun v hv ↦ (hs.2.1 v hv).1) hxs
  · obtain ⟨s, hs, w, hw₀, hw, hwx⟩ := hU.exists_mem_openFace hb hx
    exact Geometry.SimplicialComplex.mem_space_iff.2
      ⟨s, hs, Finset.mem_convexHull'.2 ⟨w, fun v hv ↦ (hw₀ v hv).le, hw, hwx⟩⟩

/-- The complex of cells subdivides a complex with the same space whose faces are closed for the
cells. -/
theorem isSubdivision_signComplex {K : Geometry.SimplicialComplex ℝ E}
    (hK : ∀ t ∈ K.faces, IsSignClosed L (convexHull ℝ (t : Set E)))
    (hb : Bornology.IsBounded K.space) : IsSubdivision (signComplex L K.space) K := by
  have hU : IsSignClosed L K.space := IsSignClosed.biUnion hK
  refine ⟨hU.space_signComplex hb, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
  obtain ⟨f, hf, htf⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hs.2.1 t ht).1
  exact ⟨f, hf, fun v hv ↦ hK f hf t htf v (htop v (subset_convexHull ℝ _ hv))⟩

/-- The map `g` takes each of the functions to one of them, up to sign. -/
def IsSignSymmetric (L : Finset (E →ᴬ[ℝ] ℝ)) (g : E → E) : Prop :=
  ∀ ℓ ∈ L, ∃ m ∈ L, (∀ x, ℓ (g x) = m x) ∨ ∀ x, ℓ (g x) = -m x

/-- A symmetry of the functions respects the face relation. -/
theorem IsSignSymmetric.isSignFace {g : E → E} (hg : IsSignSymmetric L g)
    (h : IsSignFace (signVector L z) (signVector L y)) :
    IsSignFace (signVector L (g z)) (signVector L (g y)) := fun ℓ ↦ by
  obtain ⟨m, hm, hm'⟩ := hg ℓ.1 ℓ.2
  change SignType.sign _ = 0 ∨ SignType.sign _ = SignType.sign _
  have := h ⟨m, hm⟩
  change SignType.sign _ = 0 ∨ SignType.sign _ = SignType.sign _ at this
  rcases this with h | h <;> rcases hm' with hm' | hm' <;> simp [hm', Left.sign_neg, h]

/-- A symmetry of the functions respects their cells. -/
theorem IsSignSymmetric.signVector_eq {g : E → E} (hg : IsSignSymmetric L g)
    (h : signVector L z = signVector L y) : signVector L (g z) = signVector L (g y) :=
  funext fun ℓ ↦ by
    obtain ⟨m, hm, hm'⟩ := hg ℓ.1 ℓ.2
    change SignType.sign _ = SignType.sign _
    have := congrFun h ⟨m, hm⟩
    change SignType.sign _ = SignType.sign _ at this
    rcases hm' with hm' | hm' <;> simp only [hm', Left.sign_neg, this]

/-- Affine symmetries of the functions and the set carry faces of the complex to faces. -/
theorem image_mem_faces_signComplex [DecidableEq E] (hU : IsSignClosed L U)
    (hb : Bornology.IsBounded U) (g : E ≃ᴬ[ℝ] E) (hg : IsSignSymmetric L g)
    (hg' : IsSignSymmetric L g.symm) (hgU : MapsTo g U U)
    (hs : s ∈ (signComplex L U).faces) : s.image g ∈ (signComplex L U).faces := by
  refine ⟨hs.1.image _, fun a' ha' ↦ ?_, fun u' hu' v' hv' ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha'
    refine ⟨hgU (hs.2.1 v hv).1, ?_⟩
    have hset : (finite_signVertices L (g v)).toFinset
        = (finite_signVertices L v).toFinset.image g := by
      ext a
      simp only [Finite.mem_toFinset, Finset.mem_image]
      refine ⟨fun ha ↦ ⟨g.symm a, ⟨?_, fun z hz ↦ ?_⟩, g.apply_symm_apply a⟩, ?_⟩
      · simpa using hg'.isSignFace ha.1
      · have := ha.2 (g z) (by simpa using hg.signVector_eq hz)
        rw [← this, g.symm_apply_apply]
      · rintro ⟨a, ha, rfl⟩
        refine ⟨hg.isSignFace ha.1, fun z hz ↦ ?_⟩
        have := ha.2 (g.symm z) (by simpa using hg'.signVector_eq hz)
        rw [← this, g.apply_symm_apply]
    have h0 : (finite_signVertices L v).toFinset.Nonempty := by
      obtain ⟨a, ha⟩ := convexHull_nonempty_iff.1
        ⟨v, hU.mem_convexHull_signVertices hb (hs.2.1 v hv).1⟩
      exact ⟨a, (finite_signVertices L v).mem_toFinset.2 ha⟩
    conv_rhs => rw [← (hs.2.1 v hv).2]
    rw [cellCentre, cellCentre, hset, Finset.card_image_of_injective _ g.injective,
      Finset.sum_image g.injective.injOn, ← g.coe_toContinuousAffineMap,
      affine_map_finsetSum g.toContinuousAffineMap _ ?_]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0.card_pos.ne')
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    exact (hs.2.2 u hu v hv).imp hg.isSignFace hg.isSignFace

end Canon
