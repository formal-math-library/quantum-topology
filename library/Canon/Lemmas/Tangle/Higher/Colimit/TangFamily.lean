import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Canon.Lemmas.Tangle.Higher.Squash

/-!
# Families of tangles as families of manifolds over the last directions

In a tangle in `ℝ^N × ℝ^k` the first `N` coordinates lie in gaps of the intervals, so that the
tangle is a family of manifolds over the boxes of the last `k` directions alone.  Conversely such
a family whose first coordinates lie in gaps of given intervals is a simplex of embedded bordisms
cut in all `N + k` directions.

## Main definitions and results

* `HigherBord.headTotal`, `HigherBord.joinTotal`: the two readings of the points.
* `HigherTangle.TangSimplex.isFamily_headTotal`: the tangle as a family.
* `HigherBord.IsFamily.toTangBord`: the family as a simplex over all directions.
-/

open Filter Topology
open scoped ContDiff

namespace HigherBord

variable {N k l : ℕ}

/-- A point of `ℝ^(N+k) × |Δ^l|_e` read as one of `ℝ^N × ℝ^k × |Δ^l|_e`. -/
def headTotal (x : Total 0 (N + k) l) : Total N k l :=
  (fun i => x.2.1 (Fin.castAdd k i), fun j => x.2.1 (Fin.natAdd N j), x.2.2)

/-- A point of `ℝ^N × ℝ^k × |Δ^l|_e` read as one of `ℝ^(N+k) × |Δ^l|_e`. -/
def joinTotal (y : Total N k l) : Total 0 (N + k) l :=
  (0, Fin.addCases y.1 y.2.1, y.2.2)

/-- Joining undoes splitting. -/
theorem joinTotal_headTotal (x : Total 0 (N + k) l) : joinTotal (headTotal x) = x := by
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) rfl)
  induction i using Fin.addCases <;> simp [joinTotal, headTotal]

/-- Splitting undoes joining. -/
theorem headTotal_joinTotal (y : Total N k l) : headTotal (joinTotal y) = y := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) rfl) <;>
    simp [joinTotal, headTotal]

/-- Splitting is continuous. -/
theorem continuous_headTotal : Continuous (headTotal (N := N) (k := k) (l := l)) := by
  unfold headTotal
  fun_prop

/-- Joining is continuous. -/
theorem continuous_joinTotal : Continuous (joinTotal (N := N) (k := k) (l := l)) := by
  refine continuous_const.prodMk ((continuous_pi fun i => ?_).prodMk
    (continuous_snd.comp continuous_snd))
  induction i using Fin.addCases with
  | left i => simpa using (continuous_apply i).comp' continuous_fst
  | right j => simpa using (continuous_apply j).comp' (continuous_fst.comp continuous_snd)

/-- Splitting, on the ambient spaces. -/
noncomputable def headEquiv (N k l : ℕ) : Ambient 0 (N + k) l ≃L[ℝ] Ambient N k l :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun e => (fun i => e.2.1 (Fin.castAdd k i), fun j => e.2.1 (Fin.natAdd N j), e.2.2)
      invFun := fun e => (0, Fin.addCases e.1 e.2.1, e.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun e => by
        refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) rfl)
        induction i using Fin.addCases <;> simp
      right_inv := fun e => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) rfl) <;> simp }

/-- Splitting commutes with the inclusions in the ambient spaces. -/
theorem headEquiv_toAmbient (x : Total 0 (N + k) l) :
    headEquiv N k l x.toAmbient = (headTotal x).toAmbient :=
  rfl

/-- Joining commutes with the inclusions in the ambient spaces. -/
theorem headEquiv_symm_toAmbient (y : Total N k l) :
    (headEquiv N k l).symm y.toAmbient = (joinTotal y).toAmbient :=
  rfl

/-- The set of split points is the preimage under joining. -/
theorem image_toAmbient_headTotal (M : Set (Total 0 (N + k) l)) :
    Total.toAmbient '' (headTotal '' M) =
      (headEquiv N k l).symm ⁻¹' (Total.toAmbient '' M) := by
  rw [Set.image_image, ← (headEquiv N k l).image_eq_preimage_symm, Set.image_image]
  rfl

/-- The set of joined points is the preimage under splitting. -/
theorem image_toAmbient_joinTotal (M : Set (Total N k l)) :
    Total.toAmbient '' (joinTotal '' M) = headEquiv N k l ⁻¹' (Total.toAmbient '' M) := by
  rw [Set.image_image, ← (headEquiv N k l).image_symm_eq_preimage, Set.image_image]
  rfl

/-- Submersivity is invariant under linear isomorphisms that respect the projections. -/
theorem IsSubmersiveOnAt.preimage_equiv {E E' G G' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [AddCommGroup G] [Module ℝ G]
    [AddCommGroup G'] [Module ℝ G'] (e : E' ≃L[ℝ] E) {d : ℕ} {M : Set E} {x' : E'}
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {p' : E' →ₗ[ℝ] G'} {T' : Submodule ℝ G'}
    (h : IsSubmersiveOnAt d M p T (e x'))
    (hp : ∀ w' ∈ T', ∃ w ∈ T, ∀ v, p (e v) = w → p' v = w')
    (hmaps : ∀ v, p (e v) ∈ T → p' v ∈ T') :
    IsSubmersiveOnAt d (e ⁻¹' M) p' T' x' := by
  refine IsSubmersiveOnAt.preimage_linear (e : E' →L[ℝ] E)
    (by rw [e.toLinearEquiv.finrank_eq]) h
    (fun L _ y => ⟨e.symm y, 0, L.zero_mem, by simp⟩) (fun L hL w' hw' => ?_) hmaps
  obtain ⟨w, hw, hv⟩ := hp w' hw'
  obtain ⟨v, hvL, hvw⟩ := hL w hw
  exact ⟨e.symm v, by simpa using hvL, hv _ (by simpa using hvw)⟩

/-- A vertical vector of the split points is a vertical vector of the points. -/
theorem mem_verticalSpace_headTotal (M : Set (Total 0 (N + k) l)) {x : Total 0 (N + k) l}
    (hx : x ∈ M) {c : ℕ} {F : Ambient 0 (N + k) l → Fin c → ℝ}
    (hF : IsLocalEquation (Total.toAmbient '' M) x.toAmbient F)
    (u : (Fin N → ℝ) × (Fin k → ℝ)) :
    u ∈ verticalSpace (headTotal '' M) (headTotal x) ↔
      ((0 : Fin 0 → ℝ), (Fin.addCases u.1 u.2 : Fin (N + k) → ℝ)) ∈ verticalSpace M x := by
  have he : ((headEquiv N k l).symm : Ambient N k l →L[ℝ] Ambient 0 (N + k) l)
      (headTotal x).toAmbient = x.toAmbient := by
    rw [← headEquiv_toAmbient]
    exact (headEquiv N k l).symm_apply_apply _
  rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap,
    image_toAmbient_headTotal]
  rw [← he] at hF ⊢
  have ht := tangentSpace_preimage_linear
    ((headEquiv N k l).symm : Ambient N k l →L[ℝ] Ambient 0 (N + k) l)
    (x' := (headTotal x).toAmbient) (he.symm ▸ ⟨x, hx, rfl⟩) hF fun y => by
      obtain ⟨v, hv⟩ := hF.2.1 y
      exact ⟨headEquiv N k l v, by simpa using hv⟩
  simp only [ContinuousLinearEquiv.coe_coe] at ht ⊢
  rw [ht]
  rfl

/-- A vertical vector of the joined points is a vertical vector of the points. -/
theorem mem_verticalSpace_joinTotal (M : Set (Total N k l)) {y : Total N k l}
    (hy : y ∈ M) {c : ℕ} {F : Ambient N k l → Fin c → ℝ}
    (hF : IsLocalEquation (Total.toAmbient '' M) y.toAmbient F)
    (v : (Fin 0 → ℝ) × (Fin (N + k) → ℝ)) :
    v ∈ verticalSpace (joinTotal '' M) (joinTotal y) ↔
      ((fun i => v.2 (Fin.castAdd k i)), fun j => v.2 (Fin.natAdd N j)) ∈ verticalSpace M y := by
  have he : (headEquiv N k l : Ambient 0 (N + k) l →L[ℝ] Ambient N k l)
      (joinTotal y).toAmbient = y.toAmbient := by
    rw [← headEquiv_symm_toAmbient]
    exact (headEquiv N k l).apply_symm_apply _
  rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap,
    image_toAmbient_joinTotal]
  rw [← he] at hF ⊢
  have ht := tangentSpace_preimage_linear
    (headEquiv N k l : Ambient 0 (N + k) l →L[ℝ] Ambient N k l)
    (x' := (joinTotal y).toAmbient) (he.symm ▸ ⟨y, hy, rfl⟩) hF fun w => by
      obtain ⟨e, hv⟩ := hF.2.1 w
      exact ⟨(headEquiv N k l).symm e, by simpa using hv⟩
  simp only [ContinuousLinearEquiv.coe_coe] at ht ⊢
  rw [ht]
  rfl

/-- A point in a gap lies in the box and in no interval. -/
theorem IntSimplex.InGap.not_mem {K : ℕ} {I : IntSimplex K l} {c : Fin K} {s : ExtSimplex l}
    {t : ℝ} (h : I.InGap c s t) :
    (I.a 0 s < t ∧ t < I.b (Fin.last K) s) ∧ ∀ j, ¬(I.a j s ≤ t ∧ t ≤ I.b j s) := by
  refine ⟨⟨((I.a_mono 0 _ (Fin.zero_le _) s).trans_lt (I.lt _ s)).trans h.1,
    (h.2.trans (I.lt _ s)).trans_le (I.b_mono _ _ (Fin.le_last _) s)⟩, fun j hj => ?_⟩
  rcases le_or_gt j c.castSucc with hc | hc
  · exact absurd h.1 (hj.2.trans (I.b_mono _ _ hc s)).not_gt
  · exact absurd h.2 ((I.a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 hc) s).trans hj.1).not_gt

variable {K : Fin (N + k) → ℕ}

/-- A family of manifolds over the last `k` directions whose first `N` coordinates lie in gaps of
the intervals is a simplex of embedded bordisms cut in all directions. -/
noncomputable def IsFamily.toTangBord {n : ℕ} {M : Set (Total N k l)}
    (I : ∀ i, IntSimplex (K i) l) (h : IsFamily n (fun j => I (Fin.natAdd N j)) M)
    (hgap : ∀ y ∈ M, ∀ i : Fin N, ∃ c, (I (Fin.castAdd k i)).InGap c y.2.2 (y.1 i)) :
    PBordSimplex 0 n (N + k) K l where
  I := I
  M := joinTotal '' M
  subset_box := by
    rintro _ ⟨y, hy, rfl⟩ i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨c, hc⟩ := hgap y hy i
      simpa [joinTotal] using! hc.not_mem.1
    | right j => simpa [joinTotal] using! h.subset_box y hy j
  isBounded := (Metric.isBounded_closedBall (x := (0 : Fin 0 → ℝ)) (r := 0)).subset fun v _ => by
    simp [Subsingleton.elim v 0]
  isClosed x hx hbox := by
    have hx' : headTotal x ∈ M := by
      refine h.mem_of_mem_closure ?_ fun j => hbox (Fin.natAdd N j)
      have := image_closure_subset_closure_image continuous_headTotal ⟨x, hx, rfl⟩
      simpa [Set.image_image, headTotal_joinTotal] using this
    exact ⟨headTotal x, hx', joinTotal_headTotal x⟩
  proper Q hQ hQc := by
    let φ : (Fin (N + k) → ℝ) × ExtSimplex l → (Fin k → ℝ) × ExtSimplex l :=
      fun q => (fun j => q.1 (Fin.natAdd N j), q.2)
    have hφ : Continuous φ := by fun_prop
    refine ((h.proper (φ '' Q) ?_ (hQc.image hφ)).image continuous_joinTotal).of_isClosed_subset
      ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩ j
      exact hQ hq (Fin.natAdd N j)
    · have heq : joinTotal '' M ∩ Prod.snd ⁻¹' Q =
          joinTotal '' (M ∩ Prod.snd ⁻¹' (φ '' Q)) ∩ Prod.snd ⁻¹' Q := by
        ext x
        refine ⟨fun ⟨⟨y, hy, hyx⟩, hxQ⟩ => ⟨⟨y, ⟨hy, _, hxQ, ?_⟩, hyx⟩, hxQ⟩,
          fun hx => ⟨Set.image_mono Set.inter_subset_left hx.1, hx.2⟩⟩
        subst hyx
        exact Prod.ext (funext fun j => by simp [φ, joinTotal]) rfl
      rw [heq]
      exact ((h.proper (φ '' Q) (by rintro _ ⟨q, hq, rfl⟩ j; exact hQ hq (Fin.natAdd N j))
        (hQc.image hφ)).image continuous_joinTotal).isClosed.inter
          (hQc.isClosed.preimage continuous_snd)
    · rintro _ ⟨⟨y, hy, rfl⟩, hyQ⟩
      exact ⟨y, ⟨hy, _, hyQ, Prod.ext (funext fun j => by simp [φ, joinTotal]) rfl⟩, rfl⟩
  submersion := by
    rintro _ ⟨y, hy, rfl⟩
    rw [image_toAmbient_joinTotal]
    refine IsSubmersiveOnAt.preimage_equiv (p := simplexProj N k l) (T := simplexDirection l)
      (headEquiv N k l) ?_ (fun w hw => ⟨w, hw, fun v hv => hv⟩)
      fun _ hv => hv
    rw [headEquiv_toAmbient, headTotal_joinTotal]
    exact h.submersion y hy
  cut_submersive i j := by
    rintro _ ⟨y, hy, rfl⟩ h1 h2
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨c, hc⟩ := hgap y hy i
      simp only [joinTotal, Fin.addCases_left] at h1 h2
      exact absurd ⟨h1, h2⟩ (hc.not_mem.2 j)
    | right i =>
      rw [image_toAmbient_joinTotal]
      refine IsSubmersiveOnAt.preimage_equiv (p := cutProj N k l i)
        (T := Submodule.prod ⊤ (simplexDirection l)) (headEquiv N k l) (hmaps := fun _ hv => ⟨trivial, hv.2⟩)
        ?_ fun w hw =>
        ⟨(fun a => w.1 ⟨Fin.natAdd N a.1, Fin.le_def.2 (by simpa using Fin.le_def.1 a.2)⟩, w.2),
          ⟨trivial, hw.2⟩, fun v hv => ?_⟩
      · rw [headEquiv_toAmbient, headTotal_joinTotal]
        exact h.cut_submersive i j y hy (by simpa [joinTotal] using! h1)
          (by simpa [joinTotal] using! h2)
      · refine Prod.ext (funext fun a => ?_) (congrArg Prod.snd hv :)
        obtain ⟨a, ha⟩ := a
        induction a using Fin.addCases with
        | left a =>
          have := Fin.le_def.1 ha
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          exact absurd a.2 (by omega)
        | right a =>
          exact congrFun (congrArg Prod.fst hv)
            ⟨a, Fin.le_def.2 (by simpa using Fin.le_def.1 ha)⟩

end HigherBord

namespace HigherTangle

open HigherBord

variable {N k l : ℕ} {K : Fin (N + k) → ℕ} (σ : TangSimplex 0 N k K l)

/-- A family of tangles is a family of manifolds over the boxes of the last directions. -/
theorem TangSimplex.isFamily_headTotal :
    IsFamily k (fun j => σ.I (Fin.natAdd N j)) (headTotal '' σ.M) where
  subset_box := by
    rintro _ ⟨x, hx, rfl⟩ j
    exact σ.subset_box x hx _
  proper Q hQJ hQ := by
    have heq : headTotal '' σ.M ∩ Prod.snd ⁻¹' Q =
        headTotal '' (⋃ c : ∀ i, Fin (K (Fin.castAdd k i)),
        σ.M ∩ Prod.snd ⁻¹' (σ.slab c ∩ (fun q => (fun j => q.1 (Fin.natAdd N j), q.2)) ⁻¹' Q)) := by
      rw [← Set.image_inter_preimage]
      refine congrArg _ (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · obtain ⟨c, hc, -⟩ := σ.existsUnique_piece hx.1
        rw [σ.piece_eq] at hc
        exact Set.mem_iUnion.2 ⟨c, hx.1, hc.2, hx.2⟩
      · obtain ⟨c, h1, -, h2⟩ := Set.mem_iUnion.1 hx
        exact ⟨h1, h2⟩
    rw [heq]
    refine (isCompact_iUnion fun c => σ.proper _ (fun q hq i => ?_)
      (σ.isCompact_slab c hQ)).image continuous_headTotal
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨h1, h2⟩ := hq.1 i
      constructor
      · exact (((σ.I _).a_mono 0 _ (Fin.zero_le _) _).trans_lt ((σ.I _).lt _ _)).trans_le h1
      · exact h2.trans_lt (((σ.I _).lt _ _).trans_le ((σ.I _).b_mono _ _ (Fin.le_last _) _))
    | right j => exact hQJ hq.2 j
  submersion := by
    rintro _ ⟨x, hx, rfl⟩
    rw [image_toAmbient_headTotal]
    refine IsSubmersiveOnAt.preimage_equiv (p := simplexProj 0 (N + k) l)
      (T := simplexDirection l) (headEquiv N k l).symm ?_ (fun w hw => ⟨w, hw, fun v hv => hv⟩)
      fun _ hv => hv
    rw [headEquiv_symm_toAmbient, joinTotal_headTotal]
    exact σ.submersion x hx
  cut_submersive i j := by
    rintro _ ⟨x, hx, rfl⟩ h1 h2
    rw [image_toAmbient_headTotal]
    refine IsSubmersiveOnAt.preimage_equiv (p := cutProj 0 (N + k) l (Fin.natAdd N i))
      (T := Submodule.prod ⊤ (simplexDirection l)) (headEquiv N k l).symm
      (hmaps := fun _ hv => ⟨trivial, hv.2⟩) ?_ fun w hw =>
      ⟨(fun a => w.1 ⟨⟨a.1 - N, by
          have := Fin.le_def.1 a.2
          simp only [Fin.val_natAdd] at this
          omega⟩, by
          have := Fin.le_def.1 a.2
          simp only [Fin.val_natAdd] at this
          exact Fin.le_def.2 (by simp only; omega)⟩, w.2),
        ⟨trivial, hw.2⟩, fun v hv => ?_⟩
    · rw [headEquiv_symm_toAmbient, joinTotal_headTotal]
      exact σ.cut_submersive (Fin.natAdd N i) j x hx h1 h2
    · refine Prod.ext (funext fun b => ?_) (congrArg Prod.snd hv :)
      have hb := congrFun (congrArg Prod.fst hv)
        ⟨Fin.natAdd N b.1, Fin.le_def.2 (by simpa using Fin.le_def.1 b.2)⟩
      refine Eq.trans ?_ (hb.trans (congrArg w.1 (Subtype.ext (Fin.ext (by simp)))))
      exact (Fin.addCases_right (motive := fun _ => ℝ) (left := v.1) (right := v.2.1) b.1).symm

end HigherTangle
