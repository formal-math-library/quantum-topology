/-
Families of surfaces with long disjoint collars that do not move.
-/
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.CompositeExists
import Canon.Lemmas.StatementNotions.OpenModuli.FlatStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Basic

/-!
# Thick surfaces

A family of surfaces becomes thick when long strips are glued to all of its open boundaries, and
over an interval the thinnest strips, which change nothing, become long ones.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsLongStrip`

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_isThick`
* `StatementNotions.OpenModuli.SurfaceFamily.exists_isLongStrip`
-/

open ChainFactorization Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The dilation of the half-plane by a positive number. -/
def dilation {t : ℝ} (ht : 0 < t) :
    Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) ∞ where
  toFun z := ⟨t • z.1, mul_nonneg ht.le z.2⟩
  invFun z := ⟨t⁻¹ • z.1, mul_nonneg (inv_nonneg.2 ht.le) z.2⟩
  left_inv z := Subtype.ext (inv_smul_smul₀ ht.ne' z.1)
  right_inv z := Subtype.ext (smul_inv_smul₀ ht.ne' z.1)
  contMDiff_toFun := FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace.contMDiff_of_comp
    ((contDiff_const_smul t).contMDiff.comp (𝓡∂ 2).contMDiff)
  contMDiff_invFun := FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace.contMDiff_of_comp
    ((contDiff_const_smul t⁻¹).contMDiff.comp (𝓡∂ 2).contMDiff)

/-- Dilations multiply by a number. -/
theorem coe_dilation {t : ℝ} (ht : 0 < t) (z : EuclideanHalfSpace 2) :
    (dilation ht z).1 = t • z.1 := rfl

/-- Dilations preserve orientation. -/
theorem preservesAt_dilation {t : ℝ} (ht : 0 < t) (z : EuclideanHalfSpace 2) :
    planeOrientation.PreservesAt planeOrientation (dilation ht) z := by
  refine preservesAt_of_hasDerivAt ((hasDerivAt_id _).const_mul (t : ℂ)) ?_
    (Eventually.of_forall fun y => ?_)
  · simpa using ht.ne'
  · rw [coe_dilation, map_smul]
    exact Complex.real_smul

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} {o : Manifold.Orientation (𝓡∂ 2) S}
  {e e' : ι → EuclideanHalfSpace 2 → S} {r R : ℝ}

/-- Maps that embed longer half-annuli and agree with the ends of a surface next to infinity are
ends of it. -/
theorem IsEnds.of_eqOn (h : IsEnds r o e) (hr : 1 < r)
    (he : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < r → e' i z = e i z)
    (h1 : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < R → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e' i) z)
    (h2 : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < R → planeOrientation.PreservesAt o (e' i) z)
    (h3 : ∀ i j z w, 1 < ‖z.1‖ → ‖z.1‖ < R → 1 < ‖w.1‖ → ‖w.1‖ < R → e' i z = e' j w →
      i = j ∧ z = w) : IsEnds R o e' where
  isLocalDiffeomorphAt := h1
  preservesAt := h2
  eq_of_eq := h3
  tendsto i := by
    refine (h.tendsto i).congr' ?_
    filter_upwards [tendsto_comap.eventually (Ioo_mem_nhdsGT hr)] with z hz
    exact (he i z hz.1 hz.2).symm
  isCompact s hs hs' := by
    obtain ⟨q, hq, hq'⟩ := exists_between (lt_min hr hs)
    refine (h.isCompact q hq (hq'.trans_le (min_le_left _ _))).of_isClosed_subset
      (isOpen_iUnion fun i => isOpen_iff_mem_nhds.2 ?_).isClosed_compl
      (compl_subset_compl.2 (iUnion_mono fun i => ?_))
    · rintro _ ⟨z, hz, rfl⟩
      rw [← (h1 i z hz.1 (hz.2.trans hs')).map_nhds_eq']
      exact image_mem_map (((isOpen_lt continuous_const continuous_subtype_val.norm).inter
        (isOpen_lt continuous_subtype_val.norm continuous_const)).mem_nhds hz)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz.1, hz.2.trans (hq'.trans_le (min_le_right _ _))⟩,
        he i z hz.1 (hz.2.trans (hq'.trans_le (min_le_left _ _)))⟩

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- Different points of the incoming collars are different points of the surface. -/
theorem incoming_eq_incoming_iff (X : SurfaceFamily α β n) {k k' : Fin α.numOpen}
    {b : ExtendedSimplex n} {z w : halfAnnulus} :
    X.incoming k b z = X.incoming k' b w ↔ k = k' ∧ z = w := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  obtain rfl : k = k' := by_contra fun hk => X.incoming_ne k k' hk b _ _ h
  exact ⟨rfl, (X.isCollar_incoming k).isEmbeddingFamily.injective b h⟩

/-- Different points of the outgoing collars are different points of the surface. -/
theorem outgoing_eq_outgoing_iff (X : SurfaceFamily α β n) {k k' : Fin β.numOpen}
    {b : ExtendedSimplex n} {z w : halfAnnulus} :
    X.outgoing k b z = X.outgoing k' b w ↔ k = k' ∧ z = w := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  obtain rfl : k = k' := by_contra fun hk => X.outgoing_ne k k' hk b _ _ h
  exact ⟨rfl, (X.isCollar_outgoing k).isEmbeddingFamily.injective b h⟩

/-- Embeddings of surfaces preserve the orientations given by the complex structures. -/
theorem IsSmoothEmbedding.preservesAt {α' β' : OpenClosedBoundary L} {X : SurfaceFamily α β n}
    {Y : SurfaceFamily α' β' n} {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    (h : IsSmoothEmbedding X Y φ) {b : ExtendedSimplex n}
    {o : Manifold.Orientation (𝓡∂ 2) X.carrier} {o' : Manifold.Orientation (𝓡∂ 2) Y.carrier}
    (ho : IsComplexOrientation o (X.J b)) (ho' : IsComplexOrientation o' (Y.J b)) (x : X.carrier) :
    o.PreservesAt o' (φ b) x :=
  ho.preservesAt ho' (X.isComplexFamily.comp_self b) (Y.isComplexFamily.comp_self b)
    (h.isEmbeddingFamily.isInvertible_mfderiv b x).injective (h.oriented b x)

/-- Half-turns turn dilations around. -/
theorem halfTurn_eq_smul_iff {z w : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) (hw : w.1 ≠ 0) (t : ℝ) :
    (halfTurn w).1 = t • (halfTurn z).1 ↔ z.1 = t • w.1 := by
  have hz' := (map_ne_zero_iff _ toComplex.injective).2 hz
  have hw' := (map_ne_zero_iff _ toComplex.injective).2 hw
  rw [← toComplex.injective.eq_iff, ← toComplex.injective.eq_iff, map_smul, map_smul,
    toComplex_halfTurn, toComplex_halfTurn, Complex.real_smul, Complex.real_smul]
  field_simp
  exact neg_inj

/-- The incoming and the outgoing collars of the strips differ by the factor `5`. -/
def IsLongStrip (S : SurfaceFamily α α n) : Prop :=
  ∀ k k' b z w, S.incoming k b z = S.outgoing k' b w ↔ k = k' ∧ z.1.1 = (5 : ℝ) • w.1.1

/-- **Thick surfaces**: a family of surfaces becomes thick when long strips that do not move are
glued to all of its open boundaries. -/
theorem exists_isThick (X : SurfaceFamily α β n) {S : SurfaceFamily α α 0} {T : SurfaceFamily β β 0}
    (hS : S.IsLongStrip) (hT : T.IsLongStrip) (θ : Fin (n + 1) → Fin (0 + 1)) :
    ∃ (Y Z : SurfaceFamily α β n) (i : _) (j : _) (i' : _) (j' : _),
      IsComposite (S.comap θ) X Y i j ∧ IsComposite Y (T.comap θ) Z i' j' ∧ Z.IsThick := by
  have hSi : ∀ k b b', (S.comap θ).incoming k b = (S.comap θ).incoming k b' := fun k b b' =>
    congrArg (S.incoming k) (Subsingleton.elim _ _)
  have hSo : ∀ k b b', (S.comap θ).outgoing k b = (S.comap θ).outgoing k b' := fun k b b' =>
    congrArg (S.outgoing k) (Subsingleton.elim _ _)
  have hTi : ∀ k b b', (T.comap θ).incoming k b = (T.comap θ).incoming k b' := fun k b b' =>
    congrArg (T.incoming k) (Subsingleton.elim _ _)
  have hTo : ∀ k b b', (T.comap θ).outgoing k b = (T.comap θ).outgoing k b' := fun k b b' =>
    congrArg (T.outgoing k) (Subsingleton.elim _ _)
  replace hS : (S.comap θ).IsLongStrip := fun k k' b => hS k k' _
  replace hT : (T.comap θ).IsLongStrip := fun k k' b => hT k k' _
  generalize S.comap θ = S at *
  generalize T.comap θ = T at *
  obtain ⟨Y, i, j, hY, ⟨f, hf⟩, -⟩ := exists_isComposite_eq S X
  obtain ⟨Z, i', j', hZ, ⟨f', hf'⟩, ⟨g', hg'⟩⟩ := exists_isComposite_eq Y T
  refine ⟨Y, Z, i, j, i', j', hY, hZ, ?_⟩
  have b₀ : ExtendedSimplex n := Classical.arbitrary _
  have hi := hY.left.1.1
  have hj := hY.right.1.1
  have hi' := hZ.left.1.1
  have hj' := hZ.right.1.1
  have hr : ∀ {z w : halfAnnulus}, z.1.1 = (5 : ℝ) • w.1.1 → radius z = 5 * radius w :=
    fun {z w} h => by
      rw [radius, h, norm_smul, Real.norm_of_nonneg (by norm_num), radius]
  -- where the strips meet the outgoing collars
  have hA : ∀ b k k' z v, i b (S.incoming k b z) = Y.outgoing k' b v → radius v < 2 :=
    fun b k k' z v h => by
      rw [hY.outgoing] at h
      obtain ⟨m, u, h1, h2⟩ := (hY.eq_iff b _ _).1 h
      have h3 := hr ((hS k m b z u).1 h1.symm).2
      have h4 := X.radius_le_radius m k' b u v h2
      linarith [radius_lt_eight z]
  have hB : ∀ b k k' u v, i b (S.outgoing k b u) = Y.outgoing k' b v → radius v ≤ radius u :=
    fun b k k' u v h => by
      rw [hY.outgoing, (hY.eq_iff b _ _).2 ⟨k, u, rfl, rfl⟩] at h
      exact X.radius_le_radius k k' b u v (hj.injective b h)
  -- the parts that do not move
  have h1 : ∀ b k z, i' b (i b (S.incoming k b z)) = f' (f (S.incoming k b₀ z)) := fun b k z => by
    have h := hf b (S.incoming k b z) fun m u hu e => by
      have h := hr ((hS k m b z u).1 e.symm).2
      linarith [radius_lt_eight z]
    rw [hf' b _ fun m v hv e => (hA b k m z v e.symm).not_ge hv, h, hSi k b b₀]
  have h2 : ∀ b k u, radius u < 2 →
      i' b (i b (S.outgoing k b u)) = f' (f (S.outgoing k b₀ u)) := fun b k u hu => by
    have h := hf b (S.outgoing k b u) fun m u' hu' e => by
      obtain ⟨-, rfl⟩ := S.outgoing_eq_outgoing_iff.1 e
      exact hu.not_ge hu'
    rw [hf' b _ fun m v hv e => hu.not_ge (hv.trans (hB b k m u v e.symm)), h, hSo k b b₀]
  have h3 : ∀ b k w, j' b (T.outgoing k b w) = g' (T.outgoing k b₀ w) := fun b k w => by
    rw [hg' b _ fun m v hv e => ?_, hTo k b b₀]
    have h := hr ((hT m k b v w).1 e).2
    linarith [one_lt_radius w]
  have h4 : ∀ b k v, 4 < radius v → j' b (T.incoming k b v) = g' (T.incoming k b₀ v) :=
    fun b k v hv => by
      rw [hg' b _ fun m v' hv' e => ?_, hTi k b b₀]
      obtain ⟨-, rfl⟩ := T.incoming_eq_incoming_iff.1 e
      exact hv.not_ge hv'
  have hin : ∀ b k (w : halfAnnulus), j b (X.incoming k b w) = i b (S.outgoing k b w) :=
    fun b k w => ((hY.eq_iff b _ _).2 ⟨k, w, rfl, rfl⟩).symm
  have hout : ∀ b k (w : halfAnnulus), i' b (j b (X.outgoing k b w)) = j' b (T.incoming k b w) :=
    fun b k w => (hZ.eq_iff b _ _).2 ⟨k, w, hY.outgoing k b w, rfl⟩
  have hZi : ∀ b k z, Z.ends b (.inl k) z = i' b (i b (S.incoming k b (toHalfAnnulus z))) :=
    fun b k z => (hZ.incoming k b _).trans (congrArg (i' b) (hY.incoming k b _))
  have hZo : ∀ b k z, Z.ends b (.inr k) z = j' b (T.outgoing k b (toHalfAnnulus (halfTurn z))) :=
    fun b k z => hZ.outgoing k b _
  have h5 : ∀ b e e' z w, z ∈ halfAnnulus → 1 < ‖w.1‖ → ‖w.1‖ < 2 →
      (Z.ends b e z = i' b (j b (X.ends b e' w)) ↔ e = e' ∧ z.1 = (5 : ℝ) • w.1) := by
    rintro b (k | k) (k' | k') z w hz hw hw'
    · rw [hZi, show X.ends b (.inl k') w = X.incoming k' b (toHalfAnnulus w) from rfl, hin,
        (hi'.injective b).eq_iff, (hi.injective b).eq_iff, hS, coe_toHalfAnnulus hz,
        coe_toHalfAnnulus ⟨hw, by linarith⟩, Sum.inl.injEq]
    · refine iff_of_false (fun h => ?_) fun h => Sum.inl_ne_inr h.1
      rw [hZi, (hi'.injective b).eq_iff] at h
      have h : radius (toHalfAnnulus (halfTurn w)) < 2 :=
        hA b k k' _ _ (h.trans (hY.outgoing k' b _).symm)
      rw [radius, coe_toHalfAnnulus (halfTurn_mem hw (by linarith)), norm_halfTurn,
        div_lt_iff₀ (by linarith)] at h
      linarith
    · refine iff_of_false (fun h => ?_) fun h => Sum.inr_ne_inl h.1
      rw [hZo, show X.ends b (.inl k') w = X.incoming k' b (toHalfAnnulus w) from rfl, hin] at h
      obtain ⟨m, v, h6, h7⟩ := (hZ.eq_iff b _ _).1 h.symm
      have h8 := hB b k' m _ v h6.symm
      have h9 := hr ((hT m k b v _).1 h7).2
      rw [radius, radius, coe_toHalfAnnulus ⟨hw, by linarith⟩] at h8
      linarith [one_lt_radius (toHalfAnnulus (halfTurn z)), show radius v = ‖v.1.1‖ from rfl]
    · have hw8 : ‖w.1‖ < 8 := by linarith
      rw [hZo, show X.ends b (.inr k') w = X.outgoing k' b (toHalfAnnulus (halfTurn w)) from rfl,
        hout, (hj'.injective b).eq_iff, eq_comm, hT, coe_toHalfAnnulus (halfTurn_mem hz.1 hz.2),
        coe_toHalfAnnulus (halfTurn_mem hw hw8), halfTurn_eq_smul_iff
          (norm_pos_iff.1 (one_pos.trans hz.1)) (norm_pos_iff.1 (one_pos.trans hw)),
        Sum.inr.injEq, eq_comm (a := k)]
  have h6 : ∀ b e e' z w, z ∈ halfAnnulus → w ∈ halfAnnulus → Z.ends b e z = Z.ends b e' w →
      e = e' ∧ z = w := by
    have hne : ∀ b k k' z w, Z.ends b (.inl k) z ≠ Z.ends b (.inr k') w := fun b k k' z w h => by
      rw [hZi, hZo] at h
      obtain ⟨m, v, h6, h7⟩ := (hZ.eq_iff b _ _).1 h
      have h8 := hA b k m _ v h6.symm
      have h9 := hr ((hT m k' b v _).1 h7).2
      linarith [one_lt_radius (toHalfAnnulus (halfTurn w))]
    have hto : ∀ z w, z ∈ halfAnnulus → w ∈ halfAnnulus → toHalfAnnulus z = toHalfAnnulus w →
        z = w := fun z w hz hw h => by rw [← coe_toHalfAnnulus hz, h, coe_toHalfAnnulus hw]
    rintro b (k | k) (k' | k') z w hz hw h
    · obtain ⟨rfl, h'⟩ := Z.incoming_eq_incoming_iff.1 h
      exact ⟨rfl, hto z w hz hw h'⟩
    · exact (hne b k k' z w h).elim
    · exact (hne b k' k w z h.symm).elim
    · obtain ⟨rfl, h'⟩ := Z.outgoing_eq_outgoing_iff.1 h
      have h' := hto _ _ (halfTurn_mem hz.1 hz.2) (halfTurn_mem hw.1 hw.2) h'
      refine ⟨rfl, ?_⟩
      rw [← halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans hz.1)), h',
        halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans hw.1))]
  have h7 : ∀ b e z, Z.ends b₀ e z = Z.ends b e z := by
    rintro b (k | k) z
    · rw [hZi, hZi, h1 b, h1 b₀]
    · rw [hZo, hZo, h3 b, h3 b₀]
  have h8 : ∀ b e w, 1 < ‖w.1‖ → ‖w.1‖ < 2 →
      i' b₀ (j b₀ (X.ends b₀ e w)) = i' b (j b (X.ends b e w)) := by
    rintro b (k | k) w hw hw'
    · have h : radius (toHalfAnnulus w) < 2 := by
        rwa [radius, coe_toHalfAnnulus ⟨hw, by linarith⟩]
      exact (congrArg (i' b₀) (hin b₀ k _)).trans (((h2 b₀ k _ h).trans (h2 b k _ h).symm).trans
        (congrArg (i' b) (hin b k _)).symm)
    · have h : 4 < radius (toHalfAnnulus (halfTurn w)) := by
        rw [radius, coe_toHalfAnnulus (halfTurn_mem hw (by linarith)), norm_halfTurn,
          lt_div_iff₀ (one_pos.trans hw)]
        linarith
      exact (hout b₀ k _).trans (((h4 b₀ k _ h).trans (h4 b k _ h).symm).trans (hout b k _).symm)
  let d := dilation (t := 1 / 5) (by norm_num)
  have hd : ∀ z, ‖(d z).1‖ = ‖z.1‖ / 5 := fun z => by
    rw [coe_dilation, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hd' : ∀ z : EuclideanHalfSpace 2, z.1 = (5 : ℝ) • (d z).1 := fun z => by
    rw [coe_dilation, smul_smul]
    norm_num
  let E : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → Z.carrier := fun e z =>
    if ‖z.1‖ < 8 then Z.ends b₀ e z else i' b₀ (j b₀ (X.ends b₀ e (d z)))
  have hE : ∀ b e z, ‖z.1‖ < 8 → E e z = Z.ends b e z := fun b e z hz =>
    (if_pos hz).trans (h7 b e z)
  have hE' : ∀ b e z, 5 < ‖z.1‖ → ‖z.1‖ < 10 → E e z = i' b (j b (X.ends b e (d z))) :=
    fun b e z hz hz' => by
      have h9 : 1 < ‖(d z).1‖ := by rw [hd]; linarith
      have h10 : ‖(d z).1‖ < 2 := by rw [hd]; linarith
      by_cases h : ‖z.1‖ < 8
      · rw [hE b e z h]
        exact (h5 b e e z (d z) ⟨by linarith, h⟩ h9 h10).2 ⟨rfl, hd' z⟩
      · exact (if_neg h).trans (h8 b e (d z) h9 h10)
  have hn : Continuous fun z : EuclideanHalfSpace 2 => ‖z.1‖ := continuous_subtype_val.norm
  obtain ⟨o, ho⟩ := Z.exists_isComplexOrientation b₀
  refine ⟨10, o, E, by norm_num, ?_, fun b e z _ hz => (hE b e z hz).symm⟩
  -- the maps near the points of the ends
  have h9 : ∀ e z, 1 < ‖z.1‖ → ‖z.1‖ < 10 → ∃ c : EuclideanHalfSpace 2 → Z.carrier,
      E e =ᶠ[𝓝 z] c ∧ IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ c z ∧
        planeOrientation.PreservesAt o c z := fun e z hz hz' => by
    by_cases h : ‖z.1‖ < 8
    · exact ⟨Z.ends b₀ e, (hn.continuousAt.eventually_lt_const h).mono fun y hy => hE b₀ e y hy,
        Z.isLocalDiffeomorphAt_ends b₀ e hz h, preservesAt_ends ho e hz h⟩
    have hz5 : 5 < ‖z.1‖ := by linarith
    have hd1 : 1 < ‖(d z).1‖ := by rw [hd]; linarith
    have hd2 : ‖(d z).1‖ < 8 := by rw [hd]; linarith
    have hφ := hZ.left.comp hY.right
    obtain ⟨o', ho'⟩ := X.exists_isComplexOrientation b₀
    have h10 := X.isLocalDiffeomorphAt_ends b₀ e hd1 hd2
    have h11 := hφ.isEmbeddingFamily.isLocalDiffeomorph_apply b₀ (X.ends b₀ e (d z))
    refine ⟨(i' b₀ ∘ j b₀) ∘ X.ends b₀ e ∘ d, ?_, IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (d.isLocalDiffeomorph z) h10) h11, ?_⟩
    · filter_upwards [hn.continuousAt.eventually_const_lt hz5,
        hn.continuousAt.eventually_lt_const hz'] with y hy hy'
      exact hE' b₀ e y hy hy'
    · exact (hφ.isSmoothEmbedding.preservesAt ho' ho _).comp
        ((preservesAt_ends ho' e hd1 hd2).comp (preservesAt_dilation _ z)
          (h10.mdifferentiableAt (by simp)) (d.mdifferentiable (by simp) z))
        (h11.mdifferentiableAt (by simp))
        ((h10.mdifferentiableAt (by simp)).comp z (d.mdifferentiable (by simp) z))
  refine (isEnds ho).of_eqOn one_lt_two (fun e z _ hz => hE b₀ e z (by linarith))
    (fun e z hz hz' => ?_) (fun e z hz hz' => ?_) fun e e' z w hz hz' hw hw' h => ?_
  · obtain ⟨c, h, h', -⟩ := h9 e z hz hz'
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq h' h.symm
  · obtain ⟨c, h, -, h'⟩ := h9 e z hz hz'
    exact h'.congr_of_eventuallyEq h.symm
  · have h10 : ∀ e e' z w, 1 < ‖z.1‖ → ‖z.1‖ < 8 → ¬ ‖w.1‖ < 8 → ‖w.1‖ < 10 → E e z = E e' w →
        e = e' ∧ z = w := fun e e' z w hz hz' hw hw' h => by
      rw [hE b₀ e z hz', hE' b₀ e' w (by linarith) hw',
        h5 b₀ e e' z (d w) ⟨hz, hz'⟩ (by rw [hd]; linarith) (by rw [hd]; linarith), ← hd'] at h
      exact ⟨h.1, Subtype.ext h.2⟩
    by_cases hz8 : ‖z.1‖ < 8 <;> by_cases hw8 : ‖w.1‖ < 8
    · rw [hE b₀ e z hz8, hE b₀ e' w hw8] at h
      exact h6 b₀ e e' z w ⟨hz, hz8⟩ ⟨hw, hw8⟩ h
    · exact h10 e e' z w hz hz8 hw8 hw' h
    · exact (h10 e' e w z hw hw8 hz8 hz' h.symm).imp Eq.symm Eq.symm
    · obtain ⟨o', ho'⟩ := X.exists_isComplexOrientation b₀
      rw [hE' b₀ e z (by linarith) hz', hE' b₀ e' w (by linarith) hw',
        (hi'.injective b₀).eq_iff, (hj.injective b₀).eq_iff] at h
      exact ((isEnds ho').eq_of_eq e e' (d z) (d w) (by rw [hd]; linarith) (by rw [hd]; linarith)
        (by rw [hd]; linarith) (by rw [hd]; linarith) h).imp_right fun h => d.injective h

/-- **The strip path**: over an interval the thinnest strips become long ones. -/
theorem exists_isLongStrip (hα : α.numClosed = 0) : ∃ P : SurfaceFamily α α 1,
    IsStrip (.refl α) (P.comap (Fin.succAbove 1)) ∧ (P.comap (Fin.succAbove 0)).IsLongStrip := by
  have hp : ∀ b : ExtendedSimplex 0, b = ⟨fun _ => 1, by simp⟩ := fun b => Subsingleton.elim b _
  have h0 : ∀ b : ExtendedSimplex 0,
      (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b).1 1 = 0 := fun b => by
    simp [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]
  have h1 : ∀ b : ExtendedSimplex 0,
      (ExtendedSimplex.map (Fin.succAbove (0 : Fin 2)) b).1 1 = 1 := fun b => by
    rw [hp b]
    simp only [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]
    simp
    rfl
  obtain ⟨P, hP, hP'⟩ := exists_flatStrip (BoundaryIso.refl α) hα (n := 1)
    (q := fun b => 2 * b.1 1)
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 1)).contMDiff.comp contMDiff_simplexVal)
  have h2 : ∀ b k z, P.outgoing ((BoundaryIso.refl α).intervals k)
      (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b) z =
        P.incoming k (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b) z := fun b k z =>
    ((hP k k _ z z).2 ⟨rfl, by simp [h0]⟩).symm
  refine ⟨P, ⟨fun k b z => h2 b k z, fun b x => ?_⟩, fun k k' b z w => ?_⟩
  · obtain ⟨k, z, h | h⟩ := hP' (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b)
      (by simp [h0]) x
    · exact ⟨k, z, h⟩
    · exact ⟨k, z, (h2 b k z).symm.trans h⟩
  · refine (hP k k' _ z w).trans ?_
    rw [h1]
    norm_num

end SurfaceFamily

end StatementNotions.OpenModuli
