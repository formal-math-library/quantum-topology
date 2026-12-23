import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Traces
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LevelArc

/-!
# An arc of a trace that returns to its side

If two zeros on a side of a triangle of a mesh lie in one component of the trace of a transverse
function, this component is, in the coordinates of the triangle, a smooth arc of the half plane
with its ends on the side, and the rest of the trace is closed.

## Main results

* `Canon.Chartwise.IsTransverseTo.exists_returningArc`
-/

noncomputable section

open Set Metric Topology Geometry
open scoped ContDiff

namespace Canon.Chartwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coordinates of a triangle as a map of the complex plane. -/
def planeMap (p q r : V) (z : ℂ) : V := triangleMap p q r (z.re, z.im)

/-- The standard triangle in the complex plane. -/
def planeCorner : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

variable {p q r : V}

lemma planeMap_eq (z : ℂ) : planeMap p q r z = p + z.re • (q - p) + z.im • (r - p) := rfl

lemma hasFDerivAt_planeMap (z : ℂ) :
    HasFDerivAt (planeMap p q r)
      (Complex.reCLM.smulRight (q - p) + Complex.imCLM.smulRight (r - p)) z := by
  have h := (Complex.reCLM.smulRight (q - p) + Complex.imCLM.smulRight (r - p)).hasFDerivAt
    (x := z) |>.const_add p
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp [planeMap_eq, add_assoc]

lemma contDiff_planeMap : ContDiff ℝ ∞ (planeMap p q r) :=
  (contDiff_const.add (Complex.reCLM.contDiff.smul contDiff_const)).add
    (Complex.imCLM.contDiff.smul contDiff_const)

lemma isCompact_planeCorner : IsCompact planeCorner :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 isCompact_stdCorner

lemma image_planeMap :
    planeMap p q r '' planeCorner = convexHull ℝ ({p, q, r} : Set V) := by
  rw [← image_triangleMap]
  ext w
  exact ⟨fun ⟨z, hz, h⟩ => ⟨(z.re, z.im), hz, h⟩, fun ⟨t, ht, h⟩ => ⟨⟨t.1, t.2⟩, ht, h⟩⟩

lemma planeMap_injective [DecidableEq V] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {K : SimplicialComplex ℝ V} (hs : ({p, q, r} : Finset V) ∈ K.faces) :
    Function.Injective (planeMap p q r) := fun z w h => by
  have := triangleMap_injective hpq hpr hqr (K.indep hs) h
  exact Complex.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

/-- **Returning arcs.** Two zeros on a side in one component of the trace on a triangle are the
ends of a smooth arc of the half plane in coordinates of the triangle; it avoids the other sides,
and the other zeros on the triangle form a closed set. -/
theorem IsTransverseTo.exists_returningArc [FiniteDimensional ℝ V] [DecidableEq V]
    {K : SimplicialComplex ℝ V} {f : V → ℝ} (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : ({p, q, r} : Finset V) ∈ K.faces) {x y : V} (hx : x ∈ segment ℝ p q)
    (hy : y ∈ segment ℝ p q) (hne : x ≠ y) (h0 : f x = 0)
    (hxy : y ∈ connectedComponentIn
      ({z | f z = 0} ∩ convexHull ℝ (↑({p, q, r} : Finset V) : Set V)) x) :
    ∃ u : ℝ → ℂ, PlaneCurves.IsHalfPlaneArc u ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < (u t).re ∧ (u t).re + (u t).im < 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (planeMap p q r (u t)) = 0) ∧
      planeMap p q r (u 0) = x ∧ planeMap p q r (u 1) = y ∧
      IsClosed ({z | z ∈ planeCorner ∧ f (planeMap p q r z) = 0} \ u '' Icc 0 1) := by
  obtain ⟨F, hF, hFf⟩ := hd.exists_contDiff_of_isCompact
    (({p, q, r} : Finset V).finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (K.convexHull_subset_space hs)
  set P := planeMap p q r
  set S : Set V := convexHull ℝ (↑({p, q, r} : Finset V) : Set V)
  set Z : Set V := {z | f z = 0} ∩ S
  have hcard : ({p, q, r} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hinj := triangleMap_injective hpq hpr hqr (K.indep hs)
  have hPinj : Function.Injective P := planeMap_injective hpq hpr hqr hs
  have hPS : P '' planeCorner = S := by simp [P, S, image_planeMap]
  have hFP : ∀ z ∈ planeCorner, F (P z) = f (P z) ∧ fderiv ℝ F (P z) = fderiv ℝ f (P z) :=
    fun z hz => have h := hFf.filter_mono (nhds_le_nhdsSet (hPS ▸ mem_image_of_mem P hz : P z ∈ S))
      ⟨h.self_of_nhds, h.fderiv_eq⟩
  have hside : ∀ z ∈ planeCorner, (P z ∈ segment ℝ q r ↔ z.re + z.im = 1) ∧
      (P z ∈ segment ℝ p r ↔ z.re = 0) ∧ (P z ∈ segment ℝ p q ↔ z.im = 0) := fun z hz =>
    ⟨triangleMap_mem_side_sum hinj hz, triangleMap_mem_side_fst hinj hz,
      triangleMap_mem_side_snd hinj hz⟩
  have hface : ∀ {a b : V}, a ∈ ({p, q, r} : Finset V) → b ∈ ({p, q, r} : Finset V) →
      ({a, b} : Finset V) ∈ K.faces := fun ha hb =>
    K.down_closed hs (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
      (Finset.insert_nonempty _ _)
  have hsideset : ∀ z : V, (∃ v ∈ ({p, q, r} : Finset V),
      z ∈ convexHull ℝ (↑(({p, q, r} : Finset V).erase v) : Set V)) ↔
      z ∈ segment ℝ q r ∨ z ∈ segment ℝ p r ∨ z ∈ segment ℝ p q := fun z => by
    have e₁ : ({p, q, r} : Finset V).erase p = {q, r} := Finset.erase_insert (by simp [hpq, hpr])
    have e₂ : ({p, q, r} : Finset V).erase q = {p, r} := by ext w; simp; grind
    have e₃ : ({p, q, r} : Finset V).erase r = {p, q} := by ext w; simp; grind
    simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or, exists_eq_left,
      e₁, e₂, e₃, Finset.coe_pair, convexHull_pair]
  have hxS : x ∈ S :=
    segment_subset_convexHull (by simp) (by simp) hx
  set C := connectedComponentIn Z x
  have hxC : x ∈ C := mem_connectedComponentIn ⟨h0, hxS⟩
  -- the component is an arc with ends at the two points
  rcases hf.component hd hs hcard (x := x) ⟨h0, hxS⟩ with ⟨e, he⟩ | ⟨-, hcirc⟩
  swap
  · obtain ⟨v, hv, hxv⟩ := (hsideset x).2 (.inr (.inr hx))
    exact absurd hxv (hcirc x hxC v hv)
  have hpar : ∀ z (hz : z ∈ C), z ∈ segment ℝ p q →
      e.symm ⟨z, hz⟩ = (0 : unitInterval) ∨ e.symm ⟨z, hz⟩ = (1 : unitInterval) := fun z hz hzs =>
    ((he _).1 (by rw [e.apply_symm_apply]; exact (hsideset z).2 (.inr (.inr hzs)))).imp
      Subtype.ext Subtype.ext
  obtain ⟨e', he', he0, he1⟩ : ∃ e' : unitInterval ≃ₜ C, (∀ t, (∃ v ∈ ({p, q, r} : Finset V),
      (e' t).1 ∈ convexHull ℝ (↑(({p, q, r} : Finset V).erase v) : Set V)) ↔
        t = 0 ∨ t = 1) ∧ (e' 0).1 = x ∧ (e' 1).1 = y := by
    have hea : ∀ z (hz : z ∈ C) t, e.symm ⟨z, hz⟩ = t → (e t).1 = z := by
      rintro z hz _ rfl
      rw [e.apply_symm_apply]
    have hsame : ∀ t, e.symm ⟨x, hxC⟩ = t → e.symm ⟨y, hxy⟩ = t → False := fun t h1 h2 =>
      hne ((hea x hxC t h1).symm.trans (hea y hxy t h2))
    rcases hpar x hxC hx with ha | ha <;> rcases hpar y hxy hy with hb | hb
    · exact (hsame _ ha hb).elim
    · exact ⟨e, fun t => (he t).trans
        (or_congr Set.Icc.coe_eq_zero Set.Icc.coe_eq_one),
        hea x hxC _ ha, hea y hxy _ hb⟩
    · refine ⟨unitInterval.symmHomeomorph.trans e, fun t => (he _).trans ?_,
        (congrArg (fun t => (e t).1) unitInterval.symm_zero).trans (hea x hxC _ ha),
        (congrArg (fun t => (e t).1) unitInterval.symm_one).trans (hea y hxy _ hb)⟩
      simp only [Subtype.ext_iff]
      show 1 - t.1 = 0 ∨ 1 - t.1 = 1 ↔ t.1 = 0 ∨ t.1 = 1
      constructor <;> rintro (h | h)
      exacts [.inr (by linarith), .inl (by linarith), .inr (by linarith), .inl (by linarith)]
    · exact (hsame _ ha hb).elim
  set σ : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hσc : Continuous σ := continuous_projIcc
  have hσi : InjOn σ (Icc 0 1) := (strictMonoOn_projIcc (h := zero_le_one)).injOn
  have hσ : ∀ t : unitInterval, σ t = t := projIcc_val zero_le_one
  have hσ0 : (e' (σ 0)).1 = x := by rw [show σ 0 = 0 from projIcc_left zero_le_one]; exact he0
  have hσ1 : (e' (σ 1)).1 = y := by rw [show σ 1 = 1 from projIcc_right zero_le_one]; exact he1
  have hσe : ∀ t ∈ Ioo (0 : ℝ) 1, ¬(σ t = 0 ∨ σ t = 1) := fun t ht => by
    rw [show σ t = ⟨t, Ioo_subset_Icc_self ht⟩ from projIcc_of_mem _ _]
    rintro (h | h) <;> [exact ht.1.ne' (congrArg Subtype.val h);
      exact ht.2.ne (congrArg Subtype.val h)]
  -- in coordinates
  have : CompactSpace planeCorner := isCompact_iff_compactSpace.1 isCompact_planeCorner
  have hPc : Continuous P := contDiff_planeMap.continuous
  let Ψ : planeCorner ≃ₜ S := ((hPc.comp continuous_subtype_val).isClosedEmbedding
    (hPinj.comp Subtype.val_injective)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq, hPS]))
  have hΨ : ∀ z, (Ψ z : V) = P z := fun _ => rfl
  have hCS : C ⊆ Z := connectedComponentIn_subset _ _
  let E : ℝ → ℂ := fun t => Ψ.symm ⟨e' (σ t), (hCS (e' (σ t)).2).2⟩
  have hE : ∀ t, E t ∈ planeCorner ∧ P (E t) = e' (σ t) := fun t =>
    ⟨Subtype.coe_prop _, by rw [← hΨ, Ψ.apply_symm_apply]⟩
  have hEzero : ∀ t, f (P (E t)) = 0 := fun t => by rw [(hE t).2]; exact (hCS (e' (σ t)).2).1
  have hEc : Continuous E := continuous_subtype_val.comp (Ψ.symm.continuous.comp
    (((continuous_subtype_val.comp e'.continuous).comp hσc).subtype_mk _))
  have hEi : InjOn E (Icc 0 1) := fun s hs t ht h => hσi hs ht (e'.injective (Subtype.ext (by
    rw [← (hE s).2, ← (hE t).2, h])))
  have hE0 : P (E 0) = x := (hE 0).2.trans hσ0
  have hE1 : P (E 1) = y := (hE 1).2.trans hσ1
  have hEim : (E 0).im = 0 ∧ (E 1).im = 0 :=
    ⟨(hside _ (hE 0).1).2.2.1 (hE0 ▸ hx), (hside _ (hE 1).1).2.2.1 (hE1 ▸ hy)⟩
  have hvert : ∀ t, E t ≠ 0 ∧ E t ≠ 1 := fun t => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact hf.apply_vertex_ne_zero (v := p) (K.down_closed hs (by simp) (by simp))
        (by simpa [P, h, planeMap_eq] using hEzero t)
    · exact hf.apply_vertex_ne_zero (v := q) (K.down_closed hs (by simp) (by simp))
        (by simpa [P, h, planeMap_eq] using hEzero t)
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (E t).re ∧ 0 < (E t).im ∧ (E t).re + (E t).im < 1 := by
    intro t ht
    have hno := fun h => hσe t ht ((he' (σ t)).1 h)
    obtain ⟨h1, h2, h3⟩ := (hE t).1
    refine ⟨h1.lt_of_ne fun h => hno ((hsideset _).2 ?_), h2.lt_of_ne fun h => hno
      ((hsideset _).2 ?_), h3.lt_of_ne fun h => hno ((hsideset _).2 ?_)⟩
    · exact .inr (.inl ((hE t).2 ▸ (hside _ (hE t).1).2.1.2 h.symm))
    · exact .inr (.inr ((hE t).2 ▸ (hside _ (hE t).1).2.2.2 h.symm))
    · exact .inl ((hE t).2 ▸ (hside _ (hE t).1).1.2 h)
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (E t).re ∧ (E t).re + (E t).im < 1 := by
    intro t ht
    by_cases hto : t ∈ Ioo (0 : ℝ) 1
    · exact ⟨(hin t hto).1, (hin t hto).2.2⟩
    have him : (E t).im = 0 := by
      rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      exacts [hEim.1, hEim.2, absurd h hto]
    obtain ⟨h1, -, h3⟩ := (hE t).1
    rw [him, add_zero] at h3 ⊢
    exact ⟨h1.lt_of_ne fun h => (hvert t).1 (Complex.ext (by simp [← h]) (by simp [him])),
      h3.lt_of_ne fun h => (hvert t).2 (Complex.ext (by simp [h]) (by simp [him]))⟩
  -- the other zeros
  have himgE : E '' Icc 0 1 = {z | z ∈ planeCorner ∧ P z ∈ C} := by
    refine subset_antisymm (image_subset_iff.2 fun t _ => ⟨(hE t).1, (hE t).2 ▸ (e' (σ t)).2⟩) ?_
    rintro z ⟨hz, hzC⟩
    exact ⟨e'.symm ⟨P z, hzC⟩, Subtype.coe_prop _,
      hPinj ((hE _).2.trans (by rw [hσ, e'.apply_symm_apply]))⟩
  have hZc : IsClosed Z := by
    rw [show Z = {z | F z = 0} ∩ S from Set.ext fun z => and_congr_left fun hz => by
      simp [hFf.self_of_nhdsSet hz]]
    exact (isClosed_eq hF.continuous continuous_const).inter
      ((Finset.finite_toSet _).isClosed_convexHull (𝕜 := ℝ))
  have hcc : ∀ z, IsClosed (connectedComponentIn Z z) := fun z => by
    by_cases hz : z ∈ Z
    · exact isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
        |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hz))
        (closure_minimal (connectedComponentIn_subset _ _) hZc))
    · rw [connectedComponentIn_eq_empty hz]; exact isClosed_empty
  have hrest : IsClosed (Z \ C) := by
    rw [show Z \ C = ⋃ D ∈ (connectedComponentIn Z '' Z) \ {C}, D from ?_]
    · exact ((hf.finite_components hd hs hcard).subset sdiff_subset).isClosed_biUnion
        (by rintro D ⟨⟨z, -, rfl⟩, -⟩; exact hcc z)
    refine subset_antisymm (fun z hz => mem_biUnion (x := connectedComponentIn Z z) ?_ ?_) ?_
    · exact ⟨mem_image_of_mem _ hz.1, fun h =>
        hz.2 ((h : connectedComponentIn Z z = C) ▸ mem_connectedComponentIn hz.1)⟩
    · exact mem_connectedComponentIn hz.1
    · refine iUnion₂_subset ?_
      rintro D ⟨⟨z, -, rfl⟩, hDC⟩ w hw
      exact ⟨connectedComponentIn_subset _ _ hw, fun hwC => hDC
        ((connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwC).symm)⟩
  set R : Set ℂ := {z | z ∈ planeCorner ∧ f (P z) = 0} \ E '' Icc 0 1
  have hR : IsClosed R := by
    have : R = planeCorner ∩ P ⁻¹' (Z \ C) := by
      simp only [R, himgE]
      ext z
      simp only [Z, mem_sdiff, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, ⟨b, hPS ▸ mem_image_of_mem _ a⟩, fun h => c ⟨a, h⟩⟩,
        fun ⟨a, ⟨b, _⟩, c⟩ => ⟨⟨a, b⟩, fun h => c h.2⟩⟩
    rw [this]
    exact isCompact_planeCorner.isClosed.inter (hrest.preimage hPc)
  -- a smooth parametrisation
  have hgd : ∀ z, HasFDerivAt (fun z => F (P z)) ((fderiv ℝ F (P z)).comp
      (Complex.reCLM.smulRight (q - p) + Complex.imCLM.smulRight (r - p))) z := fun z =>
    ((hF.differentiable (by simp)) (P z)).hasFDerivAt.comp z (hasFDerivAt_planeMap z)
  have hend : ∀ t, P (E t) ∈ segment ℝ p q → fderiv ℝ (fun z => F (P z)) (E t) 1 ≠ 0 :=
    fun t ht => by
    rw [(hgd _).fderiv, (hFP _ (hE t).1).2]
    simpa using hf.fderiv_edge_ne_zero (hface (by simp) (by simp)) ht (hEzero t)
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun z => F (P z)) (E t) ≠ 0 := fun t _ h => by
    obtain ⟨v, hv, hne'⟩ := hf _ hs (P (E t))
      (hPS ▸ mem_image_of_mem P (hE t).1 : P (E t) ∈ S) (hEzero t)
    rw [(hgd _).fderiv, (hFP _ (hE t).1).2] at h
    have h1 := DFunLike.congr_fun h 1
    have hI := DFunLike.congr_fun h Complex.I
    simp at h1 hI
    rw [vectorSpan_eq_span_vsub_set_right ℝ
      (show p ∈ (↑({p, q, r} : Finset V) : Set V) by simp)] at hv
    refine hne' (LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hv :
      v ∈ LinearMap.ker (fderiv ℝ f (P (E t))).toLinearMap))
    rintro _ ⟨w, hw, rfl⟩
    obtain rfl | rfl | rfl : w = p ∨ w = q ∨ w = r := by simpa using hw
    · simp
    · simpa [sub_eq_zero] using h1
    · simpa [sub_eq_zero] using hI
  have hiso : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ z in 𝓝 (E t), F (P z) = 0 → 0 ≤ z.im → z ∈ E '' Icc 0 1 := fun t ht => by
    have hnR : E t ∉ R := fun h => h.2 (mem_image_of_mem E ht)
    filter_upwards [hR.isOpen_compl.mem_nhds hnR,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hW t ht).1,
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const).mem_nhds
        (hW t ht).2] with z hzR hz1 hz2 hz0 hzim
    by_contra hzE
    exact hzR ⟨⟨⟨le_of_lt hz1, hzim, le_of_lt hz2⟩,
      (hFP z ⟨le_of_lt hz1, hzim, le_of_lt hz2⟩).1.symm.trans hz0⟩, hzE⟩
  obtain ⟨u, hu, himg, hu0, hu1⟩ := PlaneCurves.exists_levelArc (hF.comp contDiff_planeMap)
    hEc.continuousOn hEi (fun t ht => (hin t ht).2.1) hEim.1 hEim.2
    (fun t _ => (hFP _ (hE t).1).1.trans (hEzero t))
    hreg (hend 0 (hE0 ▸ hx)) (hend 1 (hE1 ▸ hy)) hiso
  refine ⟨u, hu, fun t ht => ?_, fun t ht => ?_, hu0 ▸ hE0, hu1 ▸ hE1, himg.symm ▸ hR⟩ <;>
    obtain ⟨s, hs, hst⟩ := (himg ▸ mem_image_of_mem u ht : u t ∈ E '' Icc 0 1)
  · rw [← hst]; exact hW s hs
  · rw [← hst]; exact hEzero s

end Canon.Chartwise

end
