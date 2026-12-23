import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.PieceSides
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Traces
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs

/-!
# No closed trace on a triangle when the pieces are discs

Let the pieces in the tetrahedra be discs. A trace circle inside a triangle would be the whole rim
of the pieces on both sides of the triangle. By invariance of domain there are at most two such
tetrahedra, so these discs would be a component of the edge in the image of one tetrahedron or of
two with a common face, a cell of the open set, and no component lies in such a cell.

## Main results

* `Canon.Chartwise.IsStageChain.exists_mem_side`
-/

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff

namespace Canon

section Cell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q r w w₀ w₁ : E}

/-- The affine map from space to the span of a tetrahedron. -/
private def tetMap (p q r w : E) (v : ℝ × ℝ × ℝ) : E :=
  p + v.1 • (q - p) + v.2.1 • (r - p) + v.2.2 • (w - p)

/-- The map that sends the upper half space by one tetrahedron and the lower by the other. -/
private def coneMap (p q r w₀ w₁ : E) (v : ℝ × ℝ × ℝ) : E :=
  p + v.1 • (q - p) + v.2.1 • (r - p) + max v.2.2 0 • (w₀ - p) + max (-v.2.2) 0 • (w₁ - p)

/-- The double cone over a triangle of the plane. -/
private def doubleCone : Set (ℝ × ℝ × ℝ) :=
  {v | 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ v.1 + v.2.1 + |v.2.2| ≤ 1}

private lemma convex_doubleCone : Convex ℝ doubleCone := by
  rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ u v hu hv huv
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  · exact add_nonneg (mul_nonneg hu x1) (mul_nonneg hv y1)
  · exact add_nonneg (mul_nonneg hu x2) (mul_nonneg hv y2)
  · have := abs_add_le (u * x.2.2) (v * y.2.2)
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] at this
    nlinarith

private lemma isCompact_doubleCone : IsCompact doubleCone := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).of_isClosed_subset ?_ fun v hv => ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd).abs) continuous_const))
  · obtain ⟨h1, h2, h3⟩ := hv
    have := abs_nonneg v.2.2
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, abs_le.1 (by linarith)⟩

/-- The half `0 ≤ t` of the double cone covers the tetrahedron and goes into it. -/
private lemma tetMap_mem :
    (∀ v ∈ doubleCone, 0 ≤ v.2.2 → tetMap p q r w v ∈ convexHull ℝ ({p, q, r, w} : Set E)) ∧
      ∀ z ∈ convexHull ℝ ({p, q, r, w} : Set E),
        ∃ v ∈ doubleCone, 0 ≤ v.2.2 ∧ tetMap p q r w v = z := by
  refine ⟨fun v hv ht => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hv
    rw [abs_of_nonneg ht] at h3
    have h := (convex_convexHull ℝ ({p, q, r, w} : Set E)).sum_mem
      (t := Finset.univ) (w := ![1 - v.1 - v.2.1 - v.2.2, v.1, v.2.1, v.2.2]) (z := ![p, q, r, w])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    convert h using 1
    simp [Fin.sum_univ_four, tetMap]
    module
  · suffices h : convexHull ℝ ({p, q, r, w} : Set E) ⊆
        tetMap p q r w '' (doubleCone ∩ {v | 0 ≤ v.2.2}) by
      obtain ⟨v, ⟨hv, ht⟩, rfl⟩ := h hz
      exact ⟨v, hv, ht, rfl⟩
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl | rfl)
      · exact ⟨(0, 0, 0), by simp [doubleCone], by simp [tetMap]⟩
      · exact ⟨(1, 0, 0), by simp [doubleCone], by simp [tetMap]⟩
      · exact ⟨(0, 1, 0), by simp [doubleCone], by simp [tetMap]⟩
      · exact ⟨(0, 0, 1), by simp [doubleCone], by simp [tetMap]⟩
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩ u v hu hv huv
      refine ⟨u • x + v • y, ⟨convex_doubleCone hx hy hu hv huv,
        add_nonneg (mul_nonneg hu hx') (mul_nonneg hv hy')⟩, ?_⟩
      simp only [tetMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      obtain rfl : v = 1 - u := by linarith
      module

open scoped Classical in
/-- On independent vertices the affine map is injective. -/
private lemma tetMap_injective (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hw : w ∉ ({p, q, r} : Finset E))
    (hind : AffineIndependent ℝ ((↑) : ↥(insert w ({p, q, r} : Finset E)) → E)) :
    Function.Injective (tetMap p q r w) := by
  intro x y h
  set d := x - y
  have hd : d.1 • (q - p) + d.2.1 • (r - p) + d.2.2 • (w - p) = 0 := by
    simp only [tetMap] at h
    simp only [d, Prod.fst_sub, Prod.snd_sub]
    linear_combination (norm := module) h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwp, hwq, hwr⟩ := hw
  let c : E → ℝ := fun z => if z = w then d.2.2 else if z = p then -(d.1 + d.2.1 + d.2.2)
    else if z = q then d.1 else d.2.1
  have hw' : w ∉ ({p, q, r} : Finset E) := by simp [hwp, hwq, hwr]
  have hp : p ∉ ({q, r} : Finset E) := by simp [hpq, hpr]
  have hq : q ∉ ({r} : Finset E) := by simp [hqr]
  have key := hind.eq_zero_of_sum_eq_zero_subtype (w := c)
    (by rw [Finset.sum_insert hw', Finset.sum_insert hp, Finset.sum_insert hq, Finset.sum_singleton]
        simp [c, Ne.symm hwp, Ne.symm hwq, Ne.symm hwr, hpq.symm, hpr.symm, hqr.symm]
        ring)
    (by rw [Finset.sum_insert hw', Finset.sum_insert hp, Finset.sum_insert hq, Finset.sum_singleton]
        simp only [c, if_true, if_neg (Ne.symm hwp), if_neg (Ne.symm hwq), if_neg (Ne.symm hwr),
          if_neg hpq.symm, if_neg hpr.symm, if_neg hqr.symm]
        linear_combination (norm := module) hd)
  have h3 : d.2.2 = 0 := by simpa [c] using key w (by simp)
  have h1 : d.1 = 0 := by simpa [c, Ne.symm hwq, hpq.symm] using key q (by simp)
  have h2 : d.2.1 = 0 := by
    simpa [c, Ne.symm hwr, hpr.symm, hqr.symm] using key r (by simp)
  exact sub_eq_zero.1 (Prod.ext h1 (Prod.ext h2 h3))

/-- Two tetrahedra with a common face and nothing more in common are the injective image of the
double cone. -/
private lemma coneMap_cell (h₀ : Function.Injective (tetMap p q r w₀))
    (h₁ : Function.Injective (tetMap p q r w₁))
    (hmeet : ∀ z ∈ convexHull ℝ ({p, q, r, w₀} : Set E),
      z ∈ convexHull ℝ ({p, q, r, w₁} : Set E) → z ∈ convexHull ℝ ({p, q, r} : Set E)) :
    Continuous (coneMap p q r w₀ w₁) ∧ InjOn (coneMap p q r w₀ w₁) doubleCone ∧
      coneMap p q r w₀ w₁ '' doubleCone =
        convexHull ℝ ({p, q, r, w₀} : Set E) ∪ convexHull ℝ ({p, q, r, w₁} : Set E) := by
  have hup : ∀ v : ℝ × ℝ × ℝ, 0 ≤ v.2.2 → coneMap p q r w₀ w₁ v = tetMap p q r w₀ v := fun v h => by
    simp [coneMap, tetMap, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  have hdn : ∀ v : ℝ × ℝ × ℝ, v.2.2 ≤ 0 →
      coneMap p q r w₀ w₁ v = tetMap p q r w₁ (v.1, v.2.1, -v.2.2) :=
    fun v h => by simp [coneMap, tetMap, max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  have hflip : ∀ v ∈ doubleCone, (v.1, v.2.1, -v.2.2) ∈ doubleCone := fun v hv =>
    ⟨hv.1, hv.2.1, by simpa using hv.2.2⟩
  have hmem₀ : ∀ v ∈ doubleCone, 0 ≤ v.2.2 →
      coneMap p q r w₀ w₁ v ∈ convexHull ℝ ({p, q, r, w₀} : Set E) := fun v hv h =>
    hup v h ▸ tetMap_mem.1 _ hv h
  have hmem₁ : ∀ v ∈ doubleCone, v.2.2 ≤ 0 →
      coneMap p q r w₀ w₁ v ∈ convexHull ℝ ({p, q, r, w₁} : Set E) := fun v hv h =>
    hdn v h ▸ tetMap_mem.1 _ (hflip v hv) (neg_nonneg.2 h)
  have hflat : ∀ v v', v ∈ doubleCone → v' ∈ doubleCone → 0 ≤ v.2.2 → v'.2.2 ≤ 0 →
      coneMap p q r w₀ w₁ v = coneMap p q r w₀ w₁ v' → v = v' := by
    intro v v' hv hv' ht ht' he
    have hz := hmeet _ (hmem₀ v hv ht) (he ▸ hmem₁ v' hv' ht')
    rw [← image_triangleMap] at hz
    obtain ⟨u, -, hu⟩ := hz
    have e₀ : v = (u.1, u.2, 0) := h₀ ((hup v ht).symm.trans (hu.symm.trans (by
      simp [triangleMap, tetMap])))
    have e₁ : (v'.1, v'.2.1, -v'.2.2) = (u.1, u.2, 0) := h₁ ((hdn v' ht').symm.trans
      (he.symm.trans (hu.symm.trans (by simp [triangleMap, tetMap]))))
    simp only [Prod.mk.injEq, neg_eq_zero] at e₁
    exact e₀.trans (Prod.ext e₁.1.symm (Prod.ext e₁.2.1.symm e₁.2.2.symm))
  refine ⟨by unfold coneMap; fun_prop, fun a ha b hb hab => ?_, subset_antisymm ?_ ?_⟩
  · rcases le_total 0 a.2.2 with h | h <;> rcases le_total 0 b.2.2 with h' | h'
    · exact h₀ ((hup a h).symm.trans (hab.trans (hup b h')))
    · exact hflat a b ha hb h h' hab
    · exact (hflat b a hb ha h' h hab.symm).symm
    · have e := h₁ ((hdn a h).symm.trans (hab.trans (hdn b h')))
      simp only [Prod.mk.injEq, neg_inj] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  · rintro _ ⟨v, hv, rfl⟩
    rcases le_total 0 v.2.2 with h | h
    · exact Or.inl (hmem₀ v hv h)
    · exact Or.inr (hmem₁ v hv h)
  · rintro z (hz | hz) <;> obtain ⟨v, hv, h, rfl⟩ := tetMap_mem.2 z hz
    · exact ⟨v, hv, hup v h⟩
    · refine ⟨(v.1, v.2.1, -v.2.2), hflip v hv, ?_⟩
      rw [hdn _ (neg_nonpos.2 h)]
      simp

end Cell

namespace Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {O : Set N}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n j : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ N] in
/-- What holds near a point of the space holds at the preimages of the points near its image. -/
private lemma eventually_preimage (hK : IsMesh K φ) {y : E} (hy : y ∈ K.space) {P : E → Prop}
    (hP : ∀ᶠ z in 𝓝 y, P z) : ∀ᶠ u in 𝓝 (φ y), ∀ z ∈ K.space, φ z = u → P z := by
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.eventually_nhds_iff.1 hP
  have hc : IsCompact (φ '' (K.space \ U)) :=
    (hK.isSmoothComplex.isCompact_space.diff hUo).image_of_continuousOn
      (hK.isSmoothComplex.continuousOn.mono sdiff_subset)
  have hy' : φ y ∉ φ '' (K.space \ U) := fun ⟨z, hz, e⟩ => hz.2 (hK.injOn hz.1 hy e ▸ hyU)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hy'] with u hu z hz e
  exact by_contra fun h' => hu ⟨z, ⟨hz, fun hzU => h' (hU z hzU)⟩, e⟩

/-- With disc pieces every component of the trace of a stage on a triangle meets the sides. -/
theorem IsStageChain.exists_mem_side (hc : IsStageChain O h g n) (hKO : φ '' K.space ⊆ O)
    (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj : j ∈ Finset.Icc 1 n)
    {s : Finset E} (hs : s ∈ K.faces) (h3 : s.card = 3) {x : E}
    (hx : x ∈ {z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) :
    ∃ y ∈ connectedComponentIn ({z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x,
      ∃ p ∈ s, y ∈ convexHull ℝ ((s : Set E) \ {p}) := by
  classical
  by_contra! hoff
  have hjn : j ≤ n := (Finset.mem_Icc.1 hj).2
  have hd := hm.isSmoothNear hc hjn
  have hf := hm.isTransverseTo j hj
  have hcont := hm.isMesh.isSmoothComplex.continuousOn
  set Z : Set E := {z | h j (φ z) = 0}
  set C := connectedComponentIn (Z ∩ convexHull ℝ (s : Set E)) x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCs : C ⊆ Z ∩ convexHull ℝ (s : Set E) := connectedComponentIn_subset _ _
  obtain ⟨⟨ψ⟩, -⟩ : Nonempty (C ≃ₜ Circle) ∧ _ :=
    (hf.component hd hs h3 hx).resolve_left fun ⟨e, he⟩ => by
      obtain ⟨p, hp, hp'⟩ := (he ⟨0, left_mem_Icc.2 zero_le_one⟩).2 (Or.inl rfl)
      exact hoff _ (e _).2 p hp (by simpa only [Finset.coe_erase] using hp')
  set 𝒯 : Set (Finset E) := {T | T ∈ K.faces ∧ s ⊆ T ∧ T.card = 4}
  have hspace : ∀ T ∈ 𝒯, convexHull ℝ (T : Set E) ⊆ K.space := fun T hT =>
    K.convexHull_subset_space hT.1
  -- the faces through the points of the circle
  have hface : ∀ y ∈ C, ∀ t ∈ K.faces, y ∈ convexHull ℝ (t : Set E) → t = s ∨ t ∈ 𝒯 := by
    intro y hy t ht hyt
    have hst : s ⊆ t := fun p hp => by_contra fun hpt => hoff y hy p hp (convexHull_mono
      (show (s : Set E) ∩ t ⊆ (s : Set E) \ {p} from
        fun v hv => ⟨hv.1, by rintro rfl; exact hpt hv.2⟩)
      (K.inter_subset_convexHull hs ht ⟨(hCs hy).2, hyt⟩))
    rcases (show t.card ≤ 3 ∨ t.card = 4 by
      have := hm.isMesh.isSmoothComplex.card_le_four ht; omega) with h | h
    · exact Or.inl (Finset.eq_of_subset_of_card_le hst (h.trans h3.ge)).symm
    · exact Or.inr ⟨ht, hst, h⟩
  -- there is a tetrahedron on the triangle
  obtain ⟨T₀, hT₀⟩ : 𝒯.Nonempty := by
    obtain ⟨t, ht, ht4, z, hz, e⟩ := hm.isMesh.isSmoothComplex.exists_mem_tetrahedron
      (hm.subset_interior hc hjn (show h j (φ x) = 0 from hx.1).ge)
    rw [hm.isMesh.injOn (K.convexHull_subset_space ht hz)
      (K.convexHull_subset_space hs hx.2) e] at hz
    exact ⟨t, (hface x hxC t ht hz).resolve_left fun e => by subst e; omega⟩
  -- the pieces over the circle
  set D : Finset E → Set E := fun T => connectedComponentIn (Z ∩ convexHull ℝ (T : Set E)) x
  have hCD : ∀ T ∈ 𝒯, C ⊆ D T := fun T hT => connectedComponentIn_mono x
    (inter_subset_inter_right _ (convexHull_mono (Finset.coe_subset.2 hT.2.1)))
  have hDT : ∀ T, D T ⊆ Z ∩ convexHull ℝ (T : Set E) := fun T => connectedComponentIn_subset _ _
  have hside : ∀ T ∈ 𝒯, ∃ w ∈ T, T.erase w = s := by
    intro T hT
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1
      (show (T \ s).card = 1 by rw [Finset.card_sdiff_of_subset hT.2.1, hT.2.2, h3])
    have hwT : w ∈ T \ s := hw ▸ Finset.mem_singleton_self w
    refine ⟨w, (Finset.mem_sdiff.1 hwT).1, (Finset.eq_of_subset_of_card_le (fun v hv =>
      Finset.mem_erase.2 ⟨by rintro rfl; exact (Finset.mem_sdiff.1 hwT).2 hv, hT.2.1 hv⟩) ?_).symm⟩
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.1 hwT).1, hT.2.2, h3]
  have hinner : ∀ T ∈ 𝒯, ∀ z ∈ D T, z ∉ C →
      ∀ v ∈ T, z ∉ convexHull ℝ ((T : Set E) \ {v}) := by
    intro T hT z hz hzC v hv hzv
    obtain ⟨e, he⟩ := hD j hj T hT.1 hT.2.2 x (hDT T (hCD T hT hxC))
    let ι : C → D T := fun c => ⟨c, hCD T hT c.2⟩
    have hnorm : ∀ c : C, ‖(e.symm (ι c)).1‖ = 1 := fun c => by
      obtain ⟨w, hw, hws⟩ := hside T hT
      refine (he _).1 ⟨w, hw, ?_⟩
      rw [e.apply_symm_apply, ← Finset.coe_erase, hws]
      exact (hCs c.2).2
    let χ : Circle → Circle := fun u =>
      ⟨(e.symm (ι (ψ.symm u))).1, mem_sphere_zero_iff_norm.2 (hnorm _)⟩
    have hχ : Continuous χ := Continuous.subtype_mk (continuous_subtype_val.comp
      (e.symm.continuous.comp ((continuous_subtype_val.comp ψ.symm.continuous).subtype_mk _))) _
    have hinj : Function.Injective χ := fun u u' huu => ψ.symm.injective (Subtype.ext
      (show (ι (ψ.symm u) : D T).1 = (ι (ψ.symm u')).1 from congrArg Subtype.val
        (e.symm.injective (Subtype.ext (congrArg Subtype.val huu :)))))
    have hzn : ‖(e.symm ⟨z, hz⟩).1‖ = 1 :=
      (he _).1 ⟨v, hv, by rw [e.apply_symm_apply]; exact hzv⟩
    obtain ⟨u, hu⟩ := surjective_of_injective_circle hχ hinj
      ⟨_, mem_sphere_zero_iff_norm.2 hzn⟩
    have h2 : ι (ψ.symm u) = ⟨z, hz⟩ := e.symm.injective (Subtype.ext (congrArg Subtype.val hu :))
    have h' : (ψ.symm u).1 = z := congrArg Subtype.val h2
    exact hzC (h' ▸ (ψ.symm u).2)
  have h𝒯 : 𝒯.Finite := hm.finite.subset fun T hT => hT.1
  set S : Set E := ⋃ T ∈ 𝒯, D T
  have hScl : IsClosed (φ '' S) := by
    have hSK : S ⊆ K.space :=
      iUnion₂_subset fun T hT => ((hDT T).trans inter_subset_right).trans (hspace T hT)
    refine (IsCompact.image_of_continuousOn (h𝒯.isCompact_biUnion fun T hT => ?_)
      (hcont.mono hSK)).isClosed
    obtain ⟨e, -⟩ := hD j hj T hT.1 hT.2.2 x (hDT T (hCD T hT hxC))
    exact isCompact_iff_compactSpace.2 e.compactSpace
  have hopen : ∀ y ∈ S, ∀ᶠ u in 𝓝 (φ y), h j u = 0 → u ∈ φ '' S := by
    intro y hy
    obtain ⟨T, hT, hyT⟩ := mem_iUnion₂.1 hy
    have hyK := hspace T hT (hDT T hyT).2
    have hev : ∀ᶠ z in 𝓝 y, ∀ T' ∈ 𝒯, y ∈ D T' → z ∈ Z ∩ convexHull ℝ (T' : Set E) → z ∈ D T' := by
      refine (eventually_all_finite h𝒯).2 fun T' hT' => ?_
      by_cases hyT' : y ∈ D T'
      · refine (hf.eventually_mem_connectedComponentIn hd hT'.1 (hDT T' hyT')).mono
          fun z hz _ hz' => ?_
        show z ∈ connectedComponentIn _ x
        rw [connectedComponentIn_eq hyT']
        exact hz hz'
      · exact Eventually.of_forall fun z hy' => absurd hy' hyT'
    filter_upwards [hm.eventually_mem_faces hyK
      (hm.subset_interior hc hjn (show h j (φ y) = 0 from (hDT T hyT).1).ge),
      eventually_preimage hm.isMesh hyK hev] with u ⟨t, ht, hyt, z, hzt, hzu⟩ hu h0
    subst hzu
    obtain ⟨T', hT', hyT', hzT'⟩ : ∃ T' ∈ 𝒯, y ∈ D T' ∧ z ∈ convexHull ℝ (T' : Set E) := by
      by_cases hyC : y ∈ C
      · rcases hface y hyC t ht hyt with rfl | ht'
        · exact ⟨T₀, hT₀, hCD T₀ hT₀ hyC, convexHull_mono (Finset.coe_subset.2 hT₀.2.1) hzt⟩
        · exact ⟨t, ht', hCD t ht' hyC, hzt⟩
      · have hTt : T ⊆ t := fun v hv => by_contra fun hvt => hinner T hT y hyT hyC v hv
          (convexHull_mono (show (T : Set E) ∩ t ⊆ (T : Set E) \ {v} from
              fun a ha => ⟨ha.1, by rintro rfl; exact hvt ha.2⟩)
            (K.inter_subset_convexHull hT.1 ht ⟨(hDT T hyT).2, hyt⟩))
        obtain rfl := Finset.eq_of_subset_of_card_le hTt
          ((hm.isMesh.isSmoothComplex.card_le_four ht).trans hT.2.2.ge)
        exact ⟨T, hT, hyT, hzt⟩
    exact mem_image_of_mem φ (mem_iUnion₂.2 ⟨T', hT',
      hu z (K.convexHull_subset_space ht hzt) rfl T' hT' hyT' ⟨h0, hzT'⟩⟩)
  have hxS : φ x ∈ φ '' S := mem_image_of_mem φ (mem_iUnion₂.2 ⟨T₀, hT₀, hCD T₀ hT₀ hxC⟩)
  have hcomp : connectedComponentIn {u | h j u = 0} (φ x) ⊆ φ '' S := by
    intro y hy
    by_contra hyS
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn
      (interior {u | h j u = 0 → u ∈ φ '' S}) (φ '' S)ᶜ isOpen_interior hScl.isOpen_compl
      (fun z hz => by
        by_cases hzS : z ∈ φ '' S
        · obtain ⟨a, ha, rfl⟩ := hzS
          exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen a ha))
        · exact Or.inr hzS)
      ⟨φ x, mem_connectedComponentIn hx.1, mem_interior_iff_mem_nhds.2
        (hopen x (mem_iUnion₂.2 ⟨T₀, hT₀, hCD T₀ hT₀ hxC⟩))⟩ ⟨y, hy, hyS⟩
    exact hz2 ((interior_subset hz1 :) (connectedComponentIn_subset _ (φ x) hz))
  -- one tetrahedron is a cell
  by_cases hone : ∀ T ∈ 𝒯, T = T₀
  · exact hc.not_component_subset_cell hjn hx.1
      (T₀.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
      (hcont.mono (hspace T₀ hT₀)) (hm.isMesh.injOn.mono (hspace T₀ hT₀))
      (fun z hz => hKO (mem_image_of_mem φ (hspace T₀ hT₀ hz)))
      (hcomp.trans (image_mono (iUnion₂_subset fun T hT =>
        hone T hT ▸ (hDT T).trans inter_subset_right)))
  push Not at hone
  obtain ⟨T₁, hT₁, hne⟩ := hone
  choose! w hw hws using hside
  have hmeet : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' →
      convexHull ℝ (T : Set E) ∩ convexHull ℝ T' ⊆ convexHull ℝ (s : Set E) := by
    intro T hT T' hT' hne z hz
    refine convexHull_mono (fun v hv => ?_) (K.inter_subset_convexHull hT.1 hT'.1 hz)
    by_contra hvs
    refine hne (Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [hT.2.2, hT'.2.2]))
    by_cases huw : u = w T
    · obtain rfl : v = w T := by_contra fun hvw =>
        hvs (hws T hT ▸ Finset.mem_erase.2 ⟨hvw, hv.1⟩ : v ∈ s)
      exact huw ▸ hv.2
    · exact hT'.2.1 (hws T hT ▸ Finset.mem_erase.2 ⟨huw, hu⟩)
  obtain ⟨p, q, r, hpq, hpr, hqr, hs'⟩ := Finset.card_eq_three.1 h3
  have hT4 : ∀ T ∈ 𝒯, (T : Set E) = {p, q, r, w T} := by
    intro T hT
    conv_lhs => rw [← Finset.insert_erase (hw T hT), hws T hT, hs']
    simp only [Finset.coe_insert, Finset.coe_singleton]
    ext v
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have hins : ∀ T ∈ 𝒯, insert (w T) ({p, q, r} : Finset E) = T := fun T hT => by
    rw [← hs', ← hws T hT]
    exact Finset.insert_erase (hw T hT)
  have hinj : ∀ T ∈ 𝒯, Function.Injective (tetMap p q r (w T)) := fun T hT =>
    tetMap_injective hpq hpr hqr
      (by rw [← hs', ← hws T hT]; exact Finset.notMem_erase _ _)
      ((hins T hT).symm ▸ K.indep hT.1)
  have hscoe : (s : Set E) = {p, q, r} := by simp [hs']
  obtain ⟨hec, hei, heB⟩ := coneMap_cell (hinj T₀ hT₀) (hinj T₁ hT₁) fun z h₀ h₁ => by
    rw [← hT4 T₀ hT₀] at h₀
    rw [← hT4 T₁ hT₁] at h₁
    exact hscoe ▸ hmeet T₀ hT₀ T₁ hT₁ hne.symm ⟨h₀, h₁⟩
  rw [← hT4 T₀ hT₀, ← hT4 T₁ hT₁] at heB
  set e := coneMap p q r (w T₀) (w T₁)
  have hemaps : MapsTo e doubleCone K.space := fun v hv =>
    union_subset (hspace T₀ hT₀) (hspace T₁ hT₁) (heB.subset (mem_image_of_mem e hv))
  have hFc : ContinuousOn (φ ∘ e) doubleCone := hcont.comp hec.continuousOn hemaps
  have hFi : InjOn (φ ∘ e) doubleCone := hm.isMesh.injOn.comp hei hemaps
  -- about the point of the triangle the two tetrahedra fill the manifold
  have htwo : ∀ T ∈ 𝒯, T = T₀ ∨ T = T₁ := by
    intro T hT
    by_contra! h'
    obtain ⟨u, hu, hux⟩ : x ∈ triangleMap p q r '' stdCorner := by
      rw [image_triangleMap, ← hscoe]
      exact hx.2
    have htri := triangleMap_injective hpq hpr hqr (hs' ▸ K.indep hs)
    have hnot : ∀ c ∈ s, ∀ a b, a ∈ s → b ∈ s → a ≠ c → b ≠ c → x ∉ segment ℝ a b :=
      fun c hc' a b ha hb hac hbc hxab => hoff x hxC c hc'
        (segment_subset_convexHull (show a ∈ (s : Set E) \ {c} from ⟨ha, hac⟩)
          (show b ∈ (s : Set E) \ {c} from ⟨hb, hbc⟩) hxab)
    have hu1 : 0 < u.1 := hu.1.lt_of_ne fun e' => hnot q (by simp [hs']) p r (by simp [hs'])
      (by simp [hs']) hpq hqr.symm (hux ▸ (triangleMap_mem_side_fst htri hu).2 e'.symm)
    have hu2 : 0 < u.2 := hu.2.1.lt_of_ne fun e' => hnot r (by simp [hs']) p q (by simp [hs'])
      (by simp [hs']) hpr hqr (hux ▸ (triangleMap_mem_side_snd htri hu).2 e'.symm)
    have hu3 : u.1 + u.2 < 1 := hu.2.2.lt_of_ne fun e' => hnot p (by simp [hs']) q r
      (by simp [hs']) (by simp [hs']) hpq.symm hpr.symm
      (hux ▸ (triangleMap_mem_side_sum htri hu).2 e')
    set U : Set (ℝ × ℝ × ℝ) := {v | 0 < v.1 ∧ 0 < v.2.1 ∧ v.1 + v.2.1 + |v.2.2| < 1}
    have hUd : U ⊆ doubleCone := fun v hv => ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩
    have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd).abs) continuous_const))
    have hmem : ((u.1, u.2, 0) : ℝ × ℝ × ℝ) ∈ U := ⟨hu1, hu2, by simpa using hu3⟩
    have hex : e (u.1, u.2, 0) = x := by simp [e, coneMap, ← hux, triangleMap]
    have hnhd : φ ∘ e '' U ∈ 𝓝 (φ x) :=
      (isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp) hU (hFc.mono hUd)
        (hFi.mono hUd)).mem_nhds ⟨_, hmem, by rw [Function.comp_apply, hex]⟩
    -- points of the third tetrahedron off the triangle come near the point
    let l : ℝ → E := fun ε => tetMap p q r (w T) ((1 - ε) * u.1, (1 - ε) * u.2, ε)
    have hlT : ∀ ε ∈ Icc (0 : ℝ) 1, l ε ∈ convexHull ℝ (T : Set E) := fun ε hε => by
      rw [hT4 T hT]
      exact tetMap_mem.1 _ ⟨mul_nonneg (sub_nonneg.2 hε.2) hu.1,
        mul_nonneg (sub_nonneg.2 hε.2) hu.2.1, by
          rw [abs_of_nonneg hε.1]
          nlinarith [hu.2.2, hε.1, hε.2]⟩ hε.1
    have hl : ContinuousWithinAt (φ ∘ l) (Icc 0 1) 0 :=
      (hcont.comp (by simp only [l, tetMap]; fun_prop : Continuous l).continuousOn
        fun ε hε => hspace T hT (hlT ε hε)).continuousWithinAt (left_mem_Icc.2 zero_le_one)
    have hl0 : l 0 = x := by simp [l, tetMap, ← hux, triangleMap]
    rw [← hl0] at hnhd
    have hev := (hl.eventually hnhd).filter_mono
      (nhdsWithin_mono _ (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1))
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hev
    obtain ⟨ε, ⟨v, hv, hve⟩, hε0, hε1⟩ := (hev.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, hε1⟩
    have hle : l ε ∈ convexHull ℝ (T₀ : Set E) ∪ convexHull ℝ (T₁ : Set E) := by
      rw [← heB]
      exact ⟨v, hUd hv, hm.isMesh.injOn (hemaps (hUd hv)) (hspace T hT (hlT ε hεI)) hve⟩
    have hls : l ε ∈ convexHull ℝ (s : Set E) := hle.elim
      (fun h0 => hmeet T hT T₀ hT₀ h'.1 ⟨hlT ε hεI, h0⟩)
      fun h1 => hmeet T hT T₁ hT₁ h'.2 ⟨hlT ε hεI, h1⟩
    rw [hscoe, ← image_triangleMap] at hls
    obtain ⟨c, -, hc'⟩ := hls
    have := hinj T hT (show tetMap p q r (w T) (c.1, c.2, 0) = l ε by
      rw [← hc']; simp [triangleMap, tetMap])
    exact hε0.ne' (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) this).symm
  refine hc.not_component_subset_cell hjn hx.1 isCompact_doubleCone convex_doubleCone hFc hFi
    (fun v hv => hKO (mem_image_of_mem φ (hemaps hv))) (hcomp.trans ?_)
  rw [image_comp, heB]
  refine image_mono (iUnion₂_subset fun T hT => ((hDT T).trans inter_subset_right).trans ?_)
  rcases htwo T hT with rfl | rfl
  exacts [subset_union_left, subset_union_right]

end Chartwise

end Canon
