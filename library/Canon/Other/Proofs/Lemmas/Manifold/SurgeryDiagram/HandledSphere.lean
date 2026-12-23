import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.MeetsOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Criteria
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleUncap

/-!
# A sphere with handles

A regular zero set in space which is the plane with a handle in finitely many boxes and a sphere
outside them, meeting the boxes in the plane. The meridians and the rims of the handles cross
once each, and off the rims the surface is the sphere less two ovals for each handle, so the rims
are a maximal cut system.

## Main definitions

* `Canon.SurgeryDiagram.HandledSphere`: such a surface;
* `HandledSphere.meridian`, `HandledSphere.rim`: its curves;
* `HandledSphere.rimVertex`: the rims as a maximal cut system.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.SurgeryDiagram

open RegularFunction (unitLoop)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A zero set which is a sphere off `g` boxes and the plane with a handle in each of them. -/
structure HandledSphere (f : RegularFunction) (g : ℕ) where
  /-- The sphere without the handles. -/
  base : Set (EuclideanSpace ℝ (Fin 3))
  /-- It is a sphere. -/
  baseHomeomorph : base ≃ₜ UnitSphere 2
  /-- Handle coordinates. -/
  handle : Fin g → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  contDiff_handle : ∀ t, ContDiff ℝ ∞ (handle t)
  injective_fderiv : ∀ t, ∀ P ∈ handleBox, Injective (fderiv ℝ (handle t) P)
  injOn_handle : ∀ t, InjOn (handle t) handleBox
  disjoint : Pairwise fun t t' => Disjoint (handle t '' handleBox) (handle t' '' handleBox)
  zero_iff_bump : ∀ t, ∀ P ∈ handleBox,
    f.toFun (handle t P) = 0 ↔ bump P.1 P.2.1 P.2.2 = P.2.2
  mem_base_iff : ∀ t, ∀ P ∈ handleBox, handle t P ∈ base ↔ P.2.2 = 0
  zero_iff_base : ∀ p, (∀ t, p ∉ handle t '' handleCore) → (f.toFun p = 0 ↔ p ∈ base)

theorem isCompact_handleBox : IsCompact handleBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem rimDisc_mem_core {z : ℂ} (hz : ‖z‖ ≤ 1) : rimDisc z ∈ handleCore := by
  have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have hi := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [rimDisc] <;> linarith

theorem meridianDisc_mem_core {z : ℂ} (hz : ‖z‖ ≤ 1) : meridianDisc z ∈ handleCore := by
  have h := sq_meridianDisc_le hz
  have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have hy : (meridianDisc z).2.2 + (meridianDisc z).2.1 ^ 2 = (1 + z.re) / 4 := by
    simp [meridianDisc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · norm_num [meridianDisc]
  · norm_num [meridianDisc]
  all_goals nlinarith [sq_nonneg (meridianDisc z).2.1]

/-- A loop with a smooth left inverse moves. -/
theorem deriv_comp_unitLoop_ne_zero {d : ℂ → ℝ × ℝ × ℝ} {G : ℝ × ℝ × ℝ → ℂ}
    (hd : Differentiable ℝ d) (hG : Differentiable ℝ G) (hl : LeftInverse G d) (s : ℝ) :
    deriv (fun s => d (unitLoop s)) s ≠ 0 := fun h1 => by
  have h2 := (hG _).hasFDerivAt.comp_hasDerivAt s
    ((hd.comp (RegularFunction.contDiff_unitLoop.differentiable (by simp))) s).hasDerivAt
  rw [← comp_assoc, hl.comp_eq_id, id_comp] at h2
  have h3 := h2.unique (RegularFunction.hasDerivAt_unitLoop s)
  rw [show deriv (d ∘ unitLoop) s = 0 from h1, map_zero] at h3
  simp [unitLoop, Real.pi_ne_zero] at h3

namespace HandledSphere

variable {f : RegularFunction} {g : ℕ} (D : HandledSphere f g)

theorem eq_of_handle_eq {t t' : Fin g} {P Q : ℝ × ℝ × ℝ} (hP : P ∈ handleBox)
    (hQ : Q ∈ handleBox) (h : D.handle t P = D.handle t' Q) : t = t' ∧ P = Q := by
  obtain rfl : t = t' := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint hne) (mem_image_of_mem _ hP) (h ▸ mem_image_of_mem _ hQ)
  exact ⟨rfl, D.injOn_handle t hP hQ h⟩

theorem isOpen_image_core (t : Fin g) : IsOpen (D.handle t '' handleCore) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨P, hP, rfl⟩
  have hd := ((D.contDiff_handle t).contDiffAt (x := P)).hasStrictFDerivAt (by simp)
  have hs : Surjective (fderiv ℝ (D.handle t) P).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      (D.injective_fderiv t P (handleCore_subset hP))
  rw [← hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hs)]
  exact Filter.image_mem_map ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hP)

/-- Either in a box or outside all of them on the sphere. -/
theorem cases_of_zero {p : E3} (hp : f.toFun p = 0) :
    (∃ t P, P ∈ handleBox ∧ bump P.1 P.2.1 P.2.2 = P.2.2 ∧ D.handle t P = p) ∨
      (∀ t, p ∉ D.handle t '' handleBox) ∧ p ∈ D.base := by
  by_cases h : ∀ t, p ∉ D.handle t '' handleBox
  · exact .inr ⟨h, (D.zero_iff_base p fun t h' => h t (image_mono handleCore_subset h')).1 hp⟩
  · push Not at h
    obtain ⟨t, P, hP, rfl⟩ := h
    exact .inl ⟨t, P, hP, (D.zero_iff_bump t P hP).1 hp, rfl⟩

open Classical in
/-- A map of the boxes applied in each of them. -/
def boxMap (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : E3) : E3 :=
  if h : ∃ t P, P ∈ handleBox ∧ D.handle t P = p then D.handle h.choose (φ h.choose_spec.choose)
  else p

theorem boxMap_handle (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {t : Fin g} {P : ℝ × ℝ × ℝ}
    (hP : P ∈ handleBox) : D.boxMap φ (D.handle t P) = D.handle t (φ P) := by
  have h : ∃ t' P', P' ∈ handleBox ∧ D.handle t' P' = D.handle t P := ⟨t, P, hP, rfl⟩
  rw [boxMap, dif_pos h]
  obtain ⟨e1, e2⟩ := D.eq_of_handle_eq h.choose_spec.choose_spec.1 hP h.choose_spec.choose_spec.2
  rw [e2, e1]

theorem boxMap_of_notMem (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {p : E3}
    (h : ∀ t, p ∉ D.handle t '' handleBox) : D.boxMap φ p = p :=
  dif_neg fun ⟨t, P, hP, e⟩ => h t ⟨P, hP, e⟩

/-- A map of the boxes fixing their boundaries is continuous. -/
theorem continuousOn_boxMap {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {s : Set E3}
    (hφ : ∀ t, ContinuousOn φ (handleBox ∩ D.handle t ⁻¹' s))
    (hfix : ∀ t P, P ∈ handleBox → P ∉ handleCore → D.handle t P ∈ s → φ P = P) :
    ContinuousOn (D.boxMap φ) s := by
  let A : Option (Fin g) → Set E3 :=
    fun o => o.elim (⋃ t, D.handle t '' handleCore)ᶜ fun t => D.handle t '' handleBox
  have hcont : ∀ o, ContinuousOn (D.boxMap φ) (A o ∩ s) := by
    rintro (_ | t)
    · refine continuousOn_id.congr fun p hp => ?_
      by_cases h : ∀ t, p ∉ D.handle t '' handleBox
      · exact D.boxMap_of_notMem φ h
      · push Not at h
        obtain ⟨t, P, hP, rfl⟩ := h
        rw [D.boxMap_handle φ hP,
          hfix t P hP (fun h => hp.1 (mem_iUnion.2 ⟨t, mem_image_of_mem _ h⟩)) hp.2, id]
    · have := isCompact_iff_compactSpace.1 isCompact_handleBox
      let r : handleBox → E3 := handleBox.domRestrict (D.handle t)
      have hr : Topology.IsClosedEmbedding r :=
        ((D.contDiff_handle t).continuous.comp continuous_subtype_val).isClosedEmbedding
          (injOn_iff_injective.1 (D.injOn_handle t))
      have he : A (some t) ∩ s = r '' (r ⁻¹' s) := by
        rw [image_preimage_eq_inter_range, show range r = D.handle t '' handleBox from
          Set.range_domRestrict _ _, inter_comm]
        rfl
      rw [he, hr.isInducing.continuousOn_image_iff]
      exact ((D.contDiff_handle t).continuous.comp_continuousOn ((hφ t).comp
        continuous_subtype_val.continuousOn fun P hP => ⟨P.2, hP⟩)).congr
        fun P _ => D.boxMap_handle φ P.2
  rw [continuousOn_iff_continuous_domRestrict]
  refine (locallyFinite_of_finite fun o => (Subtype.val : s → E3) ⁻¹' A o).continuous
    (eq_univ_of_forall fun p => ?_) (fun o => ?_) fun o => ?_
  · by_cases h : p.1 ∈ ⋃ t, D.handle t '' handleCore
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some t, image_mono handleCore_subset ht⟩
    · exact mem_iUnion.2 ⟨none, h⟩
  · rcases o with _ | t
    · exact (isOpen_iUnion D.isOpen_image_core).isClosed_compl.preimage continuous_subtype_val
    · exact ((isCompact_handleBox.image
        (D.contDiff_handle t).continuous).isClosed).preimage continuous_subtype_val
  · exact (hcont o).comp continuous_subtype_val.continuousOn fun p hp => ⟨hp, p.2⟩

theorem injective_comp_unitLoop {d : ℂ → ℝ × ℝ × ℝ} (hd : Injective d)
    (hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → d z ∈ handleCore) (t : Fin g) (a b : ℝ)
    (h : D.handle t (d (unitLoop a)) = D.handle t (d (unitLoop b))) : ∃ n : ℤ, b = a + n :=
  RegularFunction.unitLoop_injective_mod (hd (D.injOn_handle t
    (handleCore_subset (hmem _ (norm_unitLoop a).le))
    (handleCore_subset (hmem _ (norm_unitLoop b).le)) h))

/-- The rim of a disc in handle coordinates, as a curve on the surface. -/
def boxCurve (t : Fin g) (d : ℂ → ℝ × ℝ × ℝ) (G : ℝ × ℝ × ℝ → ℂ) (hd : ContDiff ℝ ∞ d)
    (hG : Differentiable ℝ G) (hl : LeftInverse G d)
    (hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → d z ∈ handleCore)
    (h0 : ∀ z : ℂ, ‖z‖ = 1 → bump (d z).1 (d z).2.1 (d z).2.2 = (d z).2.2) :
    SimpleClosedCurve (𝓡 2) f.ZeroSet :=
  f.curveOfSpace (fun s => D.handle t (d (unitLoop s)))
    ((D.contDiff_handle t).comp (hd.comp RegularFunction.contDiff_unitLoop))
    (fun s => by simp [RegularFunction.periodic_unitLoop s])
    (D.injective_comp_unitLoop hl.injective hmem t)
    (fun s h => by
      have h2 := ((D.contDiff_handle t).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        ((hd.comp RegularFunction.contDiff_unitLoop).differentiable (by simp) s).hasDerivAt
      simp only [comp_def] at h2
      rw [h2.deriv, ← map_zero (fderiv ℝ (D.handle t) (d (unitLoop s)))] at h
      exact deriv_comp_unitLoop_ne_zero (hd.differentiable (by simp)) hG hl s
        (D.injective_fderiv t _ (handleCore_subset (hmem _ (norm_unitLoop s).le)) h))
    fun s => (D.zero_iff_bump t _ (handleCore_subset (hmem _ (norm_unitLoop s).le))).2
      (h0 _ (norm_unitLoop s))

/-- The rim of a hole. -/
def rim (t : Fin g) : SimpleClosedCurve (𝓡 2) f.ZeroSet :=
  D.boxCurve t rimDisc (fun P => (2 * P.1 : ℝ) + (2 * (P.2.2 - 1) : ℝ) * Complex.I)
    contDiff_rimDisc (by fun_prop)
    (fun z => by apply Complex.ext <;> simp [rimDisc] <;> ring)
    (fun _ => rimDisc_mem_core) fun _ => bump_rimDisc_rim

/-- The meridian of a handle. -/
def meridian (t : Fin g) : SimpleClosedCurve (𝓡 2) f.ZeroSet :=
  D.boxCurve t meridianDisc (fun P => (4 * (P.2.2 + P.2.1 ^ 2) - 1 : ℝ) +
      (-(4 * P.2.1) / √(meridianFactor (P.2.2 + P.2.1 ^ 2)) : ℝ) * Complex.I)
    contDiff_meridianDisc
    (by
      have hK := (contDiff_meridianFactor.comp (show ContDiff ℝ ∞
        fun P : ℝ × ℝ × ℝ =>
          P.2.2 + P.2.1 ^ 2 by fun_prop)).sqrt fun _ => (meridianFactor_pos _).ne'
      have hn : Differentiable ℝ fun P : ℝ × ℝ × ℝ => -(4 * P.2.1) := by fun_prop
      have hk : Differentiable ℝ fun P : ℝ × ℝ × ℝ =>
          √(meridianFactor (P.2.2 + P.2.1 ^ 2)) := hK.differentiable (by simp)
      have h : Differentiable ℝ fun P : ℝ × ℝ × ℝ =>
          -(4 * P.2.1) / √(meridianFactor (P.2.2 + P.2.1 ^ 2)) :=
        fun P => by
          simp only [div_eq_mul_inv]
          exact (hn P).fun_mul ((hk P).fun_inv (Real.sqrt_pos.2 (meridianFactor_pos _)).ne')
      exact (Complex.ofRealCLM.differentiable.comp (show Differentiable ℝ
          fun P : ℝ × ℝ × ℝ => 4 * (P.2.2 + P.2.1 ^ 2) - 1 by fun_prop)).add
        ((Complex.ofRealCLM.differentiable.comp h).mul_const _))
    (fun z => by
      have hk := (Real.sqrt_pos.2 (meridianFactor_pos ((1 + z.re) / 4))).ne'
      apply Complex.ext <;> simp [meridianDisc] <;> field_simp; ring)
    (fun _ => meridianDisc_mem_core) fun _ => bump_meridianDisc_rim

theorem incl_meridian (t : Fin g) (s : ℝ) :
    RegularFunction.incl (D.meridian t s) = D.handle t (meridianDisc (unitLoop s)) := rfl

theorem mem_range_rim_iff {t : Fin g} {p : f.ZeroSet} : p ∈ (D.rim t).range ↔
    ∃ z, ‖z‖ = 1 ∧ D.handle t (rimDisc z) = RegularFunction.incl p := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, norm_unitLoop s, rfl⟩
  · rintro ⟨z, hz, h⟩
    obtain ⟨s, rfl⟩ : z ∈ range unitLoop := by simpa [RegularFunction.range_unitLoop] using hz
    exact ⟨s, RegularFunction.isEmbedding_incl.injective h⟩

/-- Curves of different handles are apart. -/
theorem disjoint_of_ne {i j : Fin g} (hij : i ≠ j) {γ δ : SimpleClosedCurve (𝓡 2) f.ZeroSet}
    (hγ : ∀ s, RegularFunction.incl (γ s) ∈ D.handle i '' handleBox)
    (hδ : ∀ s, RegularFunction.incl (δ s) ∈ D.handle j '' handleBox) :
    Disjoint γ.range δ.range := disjoint_left.2 fun p hp hp' => by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, hb⟩ := hp'
  exact disjoint_left.1 (D.disjoint hij) (hγ a) (hb ▸ hδ b)

theorem incl_rim_mem (t : Fin g) (s : ℝ) :
    RegularFunction.incl (D.rim t s) ∈ D.handle t '' handleBox :=
  ⟨_, handleCore_subset (rimDisc_mem_core (norm_unitLoop s).le), rfl⟩

theorem incl_meridian_mem (t : Fin g) (s : ℝ) :
    RegularFunction.incl (D.meridian t s) ∈ D.handle t '' handleBox :=
  ⟨_, handleCore_subset (meridianDisc_mem_core (norm_unitLoop s).le), rfl⟩

/-- The meridian crosses the rim of its handle once. -/
theorem meetsOnce_meridian_rim (t : Fin g) : (D.meridian t).MeetsOnce (D.rim t) := by
  have key : ∀ a b, D.meridian t a = D.rim t b →
      unitLoop a = 1 ∧ unitLoop b = -Complex.I := fun a b h =>
    (meridianDisc_eq_rimDisc_iff (norm_unitLoop a) (norm_unitLoop b)).1 (D.injOn_handle t
      (handleCore_subset (meridianDisc_mem_core (norm_unitLoop a).le))
      (handleCore_subset (rimDisc_mem_core (norm_unitLoop b).le)) (congrArg RegularFunction.incl h))
  refine ⟨fun a b h => RegularFunction.span_velocity_eq_top h ?_, ?_⟩
  · obtain ⟨ha, -⟩ := key a b h
    obtain ⟨n, rfl⟩ := RegularFunction.unitLoop_injective_mod
      (ha.trans (show (1 : ℂ) = unitLoop 0 by simp [unitLoop])).symm
    set m := fun u => meridianDisc (unitLoop u) with hm
    set r := fun u => rimDisc (unitLoop u) with hr
    have hmd : Differentiable ℝ m :=
      (contDiff_meridianDisc.comp RegularFunction.contDiff_unitLoop).differentiable (by simp)
    have hrd : Differentiable ℝ r :=
      (contDiff_rimDisc.comp RegularFunction.contDiff_unitLoop).differentiable (by simp)
    set A := fderiv ℝ (D.handle t) (m (0 + n)) with hA
    have hmem : m (0 + n) ∈ handleBox := handleCore_subset (meridianDisc_mem_core
      (norm_unitLoop _).le)
    have hmr : m (0 + n) = r b :=
      D.injOn_handle t hmem (handleCore_subset (rimDisc_mem_core (norm_unitLoop _).le))
        (congrArg RegularFunction.incl h)
    have hH := ((D.contDiff_handle t).differentiable (by simp) (m (0 + n))).hasFDerivAt
    have e1 : deriv (fun u => RegularFunction.incl (D.meridian t u)) (0 + n) =
        A (deriv m (0 + n)) := (hH.comp_hasDerivAt _ (hmd _).hasDerivAt).deriv
    have e2 : deriv (fun u => RegularFunction.incl (D.rim t u)) b = A (deriv r b) :=
      (((hmr ▸ hH : HasFDerivAt (D.handle t) A (r b))).comp_hasDerivAt _ (hrd b).hasDerivAt).deriv
    rw [e1, e2, linearIndependent_fin2]
    have hAinj : Injective A := D.injective_fderiv t _ hmem
    refine ⟨fun h0 => deriv_comp_unitLoop_ne_zero (contDiff_rimDisc.differentiable (by simp))
      (show Differentiable ℝ fun P : ℝ × ℝ × ℝ =>
        (2 * P.1 : ℝ) + (2 * (P.2.2 - 1) : ℝ) * Complex.I by fun_prop)
      (fun z => by apply Complex.ext <;> simp [rimDisc] <;> ring) b
      (hAinj (h0.trans (map_zero A).symm)), fun c hc => ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← map_smul] at hc
    have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) (hAinj hc)
    have hr0 : (deriv r b).2.1 = 0 :=
      (hasDerivAt_components (hrd b).hasDerivAt).2.1.unique (hasDerivAt_const b 0)
    have hper : Periodic m 1 := fun u => by simp [hm, RegularFunction.periodic_unitLoop u]
    have hd0 : deriv m (0 + n) = deriv m 0 := by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · 0) (funext fun u => by simpa using hper.int_mul n u)
    simp only [Prod.smul_snd, Prod.smul_fst, hr0, smul_zero, hd0] at h1
    exact deriv_meridian_zero h1.symm
  · rw [ncard_eq_one]
    refine ⟨D.meridian t 0, eq_singleton_iff_unique_mem.2 ⟨⟨mem_range_self 0,
      D.mem_range_rim_iff.2 ⟨-Complex.I, by simp, ?_⟩⟩, ?_⟩⟩
    · rw [D.incl_meridian, show unitLoop 0 = 1 by simp [unitLoop]]
      exact congrArg _ ((meridianDisc_eq_rimDisc_iff (by simp) (by simp)).2 ⟨rfl, rfl⟩).symm
    · rintro p ⟨⟨a, rfl⟩, b, hb⟩
      refine RegularFunction.isEmbedding_incl.injective ?_
      show D.handle t _ = D.handle t _
      rw [(key a b hb.symm).1, show unitLoop 0 = 1 by simp [unitLoop]]

theorem isCutSystem_rim [ConnectedSpace f.ZeroSet] (o : ManifoldOrientation (𝓡 2) f.ZeroSet) :
    IsCutSystem D.rim :=
  isCutSystem_of_meetsOnce o
    (fun i j h => D.disjoint_of_ne h (D.incl_rim_mem i) (D.incl_rim_mem j))
    (fun k => (D.meetsOnce_meridian_rim k).symm)
    fun i j h => D.disjoint_of_ne h (D.incl_rim_mem i) (D.incl_meridian_mem j)

/-- The map to the plane, in the box. -/
def flatLift (P : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := ((flatten P).1, (flatten P).2, 0)

/-- The map from the plane, in the box. -/
def capLift (P : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := uncap (P.1, P.2.1)

/-- The surface off the rims, in space. -/
def offRims : Set E3 :=
  {p | f.toFun p = 0 ∧ ∀ t, p ∉ D.handle t '' (rimDisc '' Metric.sphere 0 1)}

/-- The sphere off the ovals. -/
def offOvals : Set E3 :=
  {p | p ∈ D.base ∧ ∀ t, ∀ q : ℝ × ℝ, p = D.handle t (q.1, q.2, 0) →
    (q.1, q.2, (0 : ℝ)) ∈ handleBox → 1 / 4 < holeDist q.1 (q.2 ^ 2)}

theorem eq_or_mem_core {P : ℝ × ℝ × ℝ} (e : bump P.1 P.2.1 P.2.2 = P.2.2)
    (h : 1 / 4 < holeDist P.1 (P.2.2 + P.2.1 ^ 2)) :
    (P.2.2 = 0 ∧ flatten P = (P.1, P.2.1)) ∨
      (P ∈ handleCore ∧ flatLift P ∈ handleCore) := by
  by_cases hd : 3 / 8 ≤ holeDist P.1 (P.2.2 + P.2.1 ^ 2)
  · have hz := bump_eq_iff.1 e
    rw [potential_eq_self hd] at hz
    exact .inl ⟨by linarith, flatten_eq_self hd⟩
  · have hq : holeDist (flatten P).1 ((flatten P).2 ^ 2) ≤ 3 / 8 := by
      rw [sq_flatten e h]
      exact (not_le.1 hd).le
    refine .inr ⟨?_, holeDist_le_mem_core hq⟩
    have hm := uncap_mem_core hq (by rw [sq_flatten e h]; exact h.le)
    rwa [Prod.mk.eta, uncap_flatten e h] at hm

theorem offRims_cases {p : E3} (hp : p ∈ D.offRims) :
    (∃ t P, P ∈ handleBox ∧ bump P.1 P.2.1 P.2.2 = P.2.2 ∧
        1 / 4 < holeDist P.1 (P.2.2 + P.2.1 ^ 2) ∧ D.handle t P = p) ∨
      (∀ t, p ∉ D.handle t '' handleBox) ∧ p ∈ D.base := by
  refine (D.cases_of_zero hp.1).imp (fun ⟨t, P, hP, e, h⟩ => ⟨t, P, hP, e, ?_, h⟩) id
  refine lt_holeDist_of_bump_eq e (or_iff_not_imp_left.2 fun hw hd => hp.2 t ?_)
  rw [not_not] at hw
  refine ⟨P, ⟨⟨2 * P.1, 2 * (P.2.2 - 1)⟩, ?_, ?_⟩, h⟩
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_mk]
    simp only [holeDist] at hd
    linarith
  · refine Prod.ext (by simp [rimDisc]) (Prod.ext (by simp [rimDisc, hw]) ?_)
    simp [rimDisc]

theorem offOvals_cases {p : E3} (hp : p ∈ D.offOvals) :
    (∃ t x u, (x, u, (0 : ℝ)) ∈ handleBox ∧ 1 / 4 < holeDist x (u ^ 2) ∧
        D.handle t (x, u, 0) = p) ∨
      (∀ t, p ∉ D.handle t '' handleBox) ∧ p ∈ D.base := by
  by_cases h : ∀ t, p ∉ D.handle t '' handleBox
  · exact .inr ⟨h, hp.1⟩
  · push Not at h
    obtain ⟨t, ⟨x, u, z⟩, hP, rfl⟩ := h
    obtain rfl : z = 0 := (D.mem_base_iff t _ hP).1 hp.1
    exact .inl ⟨t, x, u, hP, hp.2 t (x, u) rfl hP, rfl⟩

theorem handle_mem_offRims {t : Fin g} {P : ℝ × ℝ × ℝ} (hP : P ∈ handleBox)
    (e : bump P.1 P.2.1 P.2.2 = P.2.2) (h : 1 / 4 < holeDist P.1 (P.2.2 + P.2.1 ^ 2)) :
    D.handle t P ∈ D.offRims := by
  refine ⟨(D.zero_iff_bump t P hP).2 e, ?_⟩
  rintro t' ⟨_, ⟨z, hz, rfl⟩, he⟩
  rw [mem_sphere_zero_iff_norm] at hz
  obtain ⟨-, rfl⟩ := D.eq_of_handle_eq (handleCore_subset (rimDisc_mem_core hz.le)) hP he
  rw [show (rimDisc z).2.1 = 0 from rfl, zero_pow two_ne_zero, add_zero, holeDist_rimDisc,
    hz] at h
  norm_num at h

theorem handle_mem_offOvals {t : Fin g} {x u : ℝ} (hP : (x, u, (0 : ℝ)) ∈ handleBox)
    (h : 1 / 4 < holeDist x (u ^ 2)) : D.handle t (x, u, 0) ∈ D.offOvals := by
  refine ⟨(D.mem_base_iff t _ hP).2 rfl, fun t' q hq hq' => ?_⟩
  obtain ⟨-, e⟩ := D.eq_of_handle_eq hP hq' hq
  simp only [Prod.mk.injEq] at e
  rwa [← e.1, ← e.2.1]

theorem mapsTo_flat : MapsTo (D.boxMap flatLift) D.offRims D.offOvals := fun p hp => by
  rcases D.offRims_cases hp with ⟨t, P, hP, e, h, rfl⟩ | ⟨h, hb⟩
  · rw [D.boxMap_handle _ hP]
    refine D.handle_mem_offOvals ?_ (by rwa [sq_flatten e h])
    rcases eq_or_mem_core e h with ⟨h0, hf⟩ | ⟨-, hc⟩
    · rw [hf]
      exact ⟨hP.1, hP.2.1, by norm_num, by norm_num⟩
    · exact handleCore_subset hc
  · rw [D.boxMap_of_notMem _ h]
    exact ⟨hb, fun t q hq hq' => absurd ⟨_, hq', hq.symm⟩ (h t)⟩

theorem mapsTo_cap : MapsTo (D.boxMap capLift) D.offOvals D.offRims := fun p hp => by
  rcases D.offOvals_cases hp with ⟨t, x, u, hP, h, rfl⟩ | ⟨h, hb⟩
  · rw [D.boxMap_handle _ hP, capLift]
    refine D.handle_mem_offRims ?_ (bump_uncap h.le) (by rwa [uncap_add_sq h.le])
    rcases le_total (3 / 8) (holeDist x (u ^ 2)) with hd | hd
    · rwa [uncap_eq_self hd]
    · exact handleCore_subset (uncap_mem_core hd h.le)
  · rw [D.boxMap_of_notMem _ h]
    refine ⟨(D.zero_iff_base p fun t h' => h t (image_mono handleCore_subset h')).2 hb, ?_⟩
    rintro t ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact h t ⟨_, handleCore_subset (rimDisc_mem_core (mem_sphere_zero_iff_norm.1 hz).le), rfl⟩

theorem leftInvOn_cap : LeftInvOn (D.boxMap capLift) (D.boxMap flatLift) D.offRims := fun p hp => by
  rcases D.offRims_cases hp with ⟨t, P, hP, e, h, rfl⟩ | ⟨h, -⟩
  · have hm : flatLift P ∈ handleBox := by
      rcases eq_or_mem_core e h with ⟨h0, hf⟩ | ⟨-, hc⟩
      · rw [flatLift, hf]
        exact ⟨hP.1, hP.2.1, by norm_num, by norm_num⟩
      · exact handleCore_subset hc
    rw [D.boxMap_handle _ hP, D.boxMap_handle _ hm, capLift, flatLift, Prod.mk.eta,
      uncap_flatten e h]
  · rw [D.boxMap_of_notMem _ h, D.boxMap_of_notMem _ h]

theorem leftInvOn_flat : LeftInvOn (D.boxMap flatLift) (D.boxMap capLift) D.offOvals :=
  fun p hp => by
  rcases D.offOvals_cases hp with ⟨t, x, u, hP, h, rfl⟩ | ⟨h, -⟩
  · have hm : uncap (x, u) ∈ handleBox := by
      rcases le_total (3 / 8) (holeDist x (u ^ 2)) with hd | hd
      · rwa [uncap_eq_self hd]
      · exact handleCore_subset (uncap_mem_core hd h.le)
    rw [D.boxMap_handle _ hP, capLift, D.boxMap_handle _ hm, flatLift, flatten_uncap h]
  · rw [D.boxMap_of_notMem _ h, D.boxMap_of_notMem _ h]

theorem continuousOn_flat : ContinuousOn (D.boxMap flatLift) D.offRims := by
  have hlt : ∀ t, ∀ P ∈ handleBox, D.handle t P ∈ D.offRims →
      bump P.1 P.2.1 P.2.2 = P.2.2 ∧ 1 / 4 < holeDist P.1 (P.2.2 + P.2.1 ^ 2) := by
    intro t P hP hp
    rcases D.offRims_cases hp with ⟨t', Q, hQ, e, h, hh⟩ | ⟨h, -⟩
    · obtain ⟨-, rfl⟩ := D.eq_of_handle_eq hQ hP hh
      exact ⟨e, h⟩
    · exact absurd (mem_image_of_mem _ hP) (h t)
  refine D.continuousOn_boxMap (fun t => ?_) fun t P hP hc hp => ?_
  · have h : ContinuousOn flatten (handleBox ∩ D.handle t ⁻¹' D.offRims) :=
      continuousOn_flatten.mono fun P hP => (hlt t P hP.1 hP.2).2
    exact h.fst.prodMk (h.snd.prodMk continuousOn_const)
  · obtain ⟨e, h⟩ := hlt t P hP hp
    rcases eq_or_mem_core e h with ⟨h0, hf⟩ | ⟨hc', -⟩
    · simp [flatLift, hf, ← h0]
    · exact absurd hc' hc

theorem continuousOn_cap : ContinuousOn (D.boxMap capLift) D.offOvals := by
  refine D.continuousOn_boxMap (fun t => (continuous_uncap.comp (by fun_prop)).continuousOn)
    fun t P hP hc hp => ?_
  have hd : 3 / 8 ≤ holeDist P.1 (P.2.1 ^ 2) := by
    by_contra! hd
    have h0 := (D.mem_base_iff t P hP).1 hp.1
    exact hc (by simpa [← h0] using holeDist_le_mem_core hd.le)
  rw [capLift, uncap_eq_self hd, (D.mem_base_iff t P hP).1 hp.1 |>.symm]

/-- Off the rims the surface is the sphere less the ovals. -/
def flatHomeomorph : D.offRims ≃ₜ D.offOvals where
  toFun := D.mapsTo_flat.restrict
  invFun := D.mapsTo_cap.restrict
  left_inv p := Subtype.ext (D.leftInvOn_cap p.2)
  right_inv p := Subtype.ext (D.leftInvOn_flat p.2)
  continuous_toFun := D.continuousOn_flat.mapsToRestrict D.mapsTo_flat
  continuous_invFun := D.continuousOn_cap.mapsToRestrict D.mapsTo_cap

/-- An oval on the sphere. -/
def ovalOnSphere (k : Fin g × ℤˣ) : Set (UnitSphere 2) :=
  D.baseHomeomorph '' {b | ∃ q ∈ oval ((k.2 : ℤ) : ℝ), b.1 = D.handle k.1 (q.1, q.2, 0)}

/-- The map to the sphere. -/
def toSphere (p : D.offRims) : UnitSphere 2 :=
  D.baseHomeomorph ⟨(D.flatHomeomorph p).1, (D.flatHomeomorph p).2.1⟩

theorem isEmbedding_toSphere : Topology.IsEmbedding D.toSphere :=
  D.baseHomeomorph.isEmbedding.comp
    ((Topology.IsEmbedding.inclusion fun _ h => h.1).comp D.flatHomeomorph.isEmbedding)

theorem oval_mem_core {σ : ℝ} {q : ℝ × ℝ} (hq : q ∈ oval σ) : (q.1, q.2, (0 : ℝ)) ∈ handleCore :=
  holeDist_le_mem_core (hq.1.trans (by norm_num))

theorem range_toSphere : range D.toSphere = D.baseHomeomorph '' {b | b.1 ∈ D.offOvals} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (D.flatHomeomorph p).2, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨D.flatHomeomorph.symm ⟨b, hb⟩, by simp [toSphere]⟩

theorem compl_range_toSphere : (range D.toSphere)ᶜ = ⋃ k, D.ovalOnSphere k := by
  rw [D.range_toSphere, ← image_compl_eq D.baseHomeomorph.bijective]
  unfold ovalOnSphere
  rw [← image_iUnion]
  congr 1
  ext b
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, offOvals, b.2, true_and, not_forall]
  constructor
  · rintro ⟨t, q, hq, hm, hd⟩
    rw [lt_holeDist_iff, not_and_or, not_not, not_not] at hd
    rcases hd with hd | hd
    · exact ⟨(t, 1), q, by simpa using hd, hq⟩
    · exact ⟨(t, -1), q, by simpa using hd, hq⟩
  · rintro ⟨⟨t, σ⟩, q, hq, hb⟩
    exact ⟨t, q, hb, handleCore_subset (oval_mem_core hq), fun h =>
      absurd hq.1 (not_le.2 h)⟩

theorem units_cast_eq (σ : ℤˣ) : ((σ : ℤ) : ℝ) = 1 ∨ ((σ : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num

theorem isPreconnected_ovalOnSphere (k : Fin g × ℤˣ) : IsPreconnected (D.ovalOnSphere k) := by
  refine IsPreconnected.image ?_ _ D.baseHomeomorph.continuous.continuousOn
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have he : Subtype.val '' {b : D.base | ∃ q ∈ oval ((k.2 : ℤ) : ℝ),
      b.1 = D.handle k.1 (q.1, q.2, 0)} =
      (fun q : ℝ × ℝ => D.handle k.1 (q.1, q.2, 0)) '' oval ((k.2 : ℤ) : ℝ) := by
    ext p
    constructor
    · rintro ⟨b, ⟨q, hq, hb⟩, rfl⟩
      exact ⟨q, hq, hb.symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨_, (D.mem_base_iff _ _ (handleCore_subset (oval_mem_core hq))).2 rfl⟩,
        ⟨q, hq, rfl⟩, rfl⟩
  rw [he]
  exact (isPreconnected_oval (units_cast_eq k.2)).image _
    ((D.contDiff_handle k.1).continuous.comp (by fun_prop)).continuousOn

theorem ovalOnSphere_inter_closure (k : Fin g × ℤˣ) :
    (D.ovalOnSphere k ∩ closure (range D.toSphere)).Nonempty := by
  obtain ⟨hq, hcl⟩ := mem_oval_inter_closure (units_cast_eq k.2)
  set q₀ : ℝ × ℝ := (0, ((k.2 : ℤ) : ℝ) * √(1 / 2))
  have hb := (D.mem_base_iff k.1 _ (handleCore_subset (oval_mem_core hq))).2 rfl
  refine ⟨D.baseHomeomorph ⟨_, hb⟩, ⟨_, ⟨q₀, hq, rfl⟩, rfl⟩, ?_⟩
  rw [D.range_toSphere, ← D.baseHomeomorph.image_closure]
  refine mem_image_of_mem _ ?_
  rw [closure_subtype]
  have ho : IsOpen {q : ℝ × ℝ | (q.1, q.2, (0 : ℝ)) ∈ handleCore} :=
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage (by fun_prop)
  refine map_mem_closure (f := fun q : ℝ × ℝ => D.handle k.1 (q.1, q.2, 0))
    ((D.contDiff_handle k.1).continuous.comp (by fun_prop))
    (ho.inter_closure ⟨oval_mem_core hq, hcl⟩) fun q hq' => ?_
  have hm := D.handle_mem_offOvals (t := k.1) (handleCore_subset hq'.1) hq'.2
  exact ⟨⟨_, hm.1⟩, hm, rfl⟩

theorem incl_mem_offRims_iff {p : f.ZeroSet} :
    RegularFunction.incl p ∈ D.offRims ↔ p ∈ (⋃ t, (D.rim t).range)ᶜ := by
  simp only [offRims, mem_ofPred_eq, RegularFunction.toFun_incl, true_and, mem_compl_iff,
    mem_iUnion, not_exists, D.mem_range_rim_iff, ← image_comp, mem_image,
    mem_sphere_zero_iff_norm, comp_apply]

/-- No further curve fits beside the rims. -/
theorem not_isPreconnected_rim [ConnectedSpace f.ZeroSet]
    (o : ManifoldOrientation (𝓡 2) f.ZeroSet) (γ : SimpleClosedCurve (𝓡 2) f.ZeroSet)
    (hγ : ∀ t, Disjoint (D.rim t).range γ.range) :
    ¬ IsPreconnected ((⋃ t, (D.rim t).range)ᶜ \ γ.range) := fun hpre => by
  set U := (⋃ t, (D.rim t).range)ᶜ
  have hne : (U \ γ.range).Nonempty := by
    refine sdiff_nonempty.2 fun hsub => ?_
    have hint : interior γ.range = ∅ :=
      interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun _ : Unit => γ.toFun)
        (s := fun _ => univ) (by simp) (fun _ t _ => (γ.contMDiff_toFun t).of_le (by simp))
        fun z ⟨t, ht⟩ => mem_iUnion.2 ⟨(), t, trivial, ht⟩
    obtain ⟨z, hz⟩ := (D.isCutSystem_rim o).2.nonempty
    exact hint.le (interior_maximal hsub
      (isClosed_iUnion_of_finite fun t => (D.rim t).isCompact_range.isClosed).isOpen_compl hz)
  obtain ⟨c, hc, hci, hcr⟩ := γ.exists_circleMap
  have hmem : ∀ z, c z ∈ U := fun z hz => by
    obtain ⟨t, ht⟩ := mem_iUnion.1 hz
    exact disjoint_left.1 (hγ t) ht (hcr ▸ mem_range_self z)
  let j : U → D.offRims :=
    fun p => ⟨RegularFunction.incl p.1, D.incl_mem_offRims_iff.2 p.2⟩
  have hj : Bijective j := by
    refine ⟨fun p q h => Subtype.ext (RegularFunction.isEmbedding_incl.injective
      (congrArg Subtype.val h :)), fun p => ⟨⟨⟨p.1, p.2.1⟩, ?_⟩, rfl⟩⟩
    exact D.incl_mem_offRims_iff.1 p.2
  have hje : Topology.IsEmbedding j :=
    (RegularFunction.isEmbedding_incl.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
  refine not_isConnected_compl_range_of_planar_holes (D.isEmbedding_toSphere.comp hje)
    (by rw [hj.surjective.range_comp]; exact D.compl_range_toSphere) D.isPreconnected_ovalOnSphere
    (fun k => by rw [hj.surjective.range_comp]; exact D.ovalOnSphere_inter_closure k)
    (f := fun z => (⟨c z, hmem z⟩ : U)) (hc.subtype_mk _)
    (fun z z' h => hci (congrArg Subtype.val h)) ?_
  have himg : Subtype.val '' (range fun z => (⟨c z, hmem z⟩ : U))ᶜ = U \ γ.range := by
    ext w
    constructor
    · rintro ⟨⟨w, hw⟩, hne', rfl⟩
      exact ⟨hw, fun h => hne' (by rw [← hcr] at h; obtain ⟨z, rfl⟩ := h; exact ⟨z, rfl⟩)⟩
    · rintro ⟨hw, hne'⟩
      exact ⟨⟨w, hw⟩, fun ⟨z, hz⟩ => hne' (hcr ▸ ⟨z, congrArg Subtype.val hz⟩), rfl⟩
  rw [← himg] at hne hpre
  exact ⟨image_nonempty.1 hne, Topology.IsInducing.subtypeVal.isPreconnected_image.1 hpre⟩

/-- The rims as a maximal cut system. -/
def rimVertex [ConnectedSpace f.ZeroSet] (o : ManifoldOrientation (𝓡 2) f.ZeroSet) :
    CutVertex g f.ZeroSet :=
  ⟨D.rim, D.isCutSystem_rim o, D.not_isPreconnected_rim o⟩

/-- What is left of a preconnected space when open sets are taken out of disjoint closed sets
with preconnected rest is preconnected. -/
theorem _root_.Canon.SurgeryDiagram.isPreconnected_compl_iUnion {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {ι : Type*} [Finite ι] {K U : ι → Set X} (hK : ∀ i, IsClosed (K i))
    (hU : ∀ i, IsOpen (U i)) (hUK : ∀ i, U i ⊆ K i)
    (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (hpre : ∀ i, IsPreconnected (K i \ U i)) : IsPreconnected (⋃ i, U i)ᶜ := by
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcov hAne hBne
  by_contra hne
  set Y := (⋃ i, U i)ᶜ
  have hY : IsClosed Y := (isOpen_iUnion hU).isClosed_compl
  have hrest : ∀ i, K i \ U i ⊆ Y := fun i x hx hxU => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxU
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (hd hji) (hUK j hj) hx.1
    exact hx.2 hj
  have hside : ∀ i, K i \ U i ⊆ A ∨ K i \ U i ⊆ B := fun i => by
    by_contra hc
    rw [not_or, not_subset, not_subset] at hc
    obtain ⟨⟨a, ha, haA⟩, b, hb, hbB⟩ := hc
    obtain ⟨z, hz, hzAB⟩ := isPreconnected_closed_iff.1 (hpre i) A B hA hB
      ((hrest i).trans hcov) ⟨b, hb, (hcov (hrest i hb)).resolve_right hbB⟩
      ⟨a, ha, (hcov (hrest i ha)).resolve_left haA⟩
    exact hne ⟨z, hrest i hz, hzAB⟩
  set A' := (A ∩ Y) ∪ ⋃ i ∈ {i | K i \ U i ⊆ A}, K i
  set B' := (B ∩ Y) ∪ ⋃ i ∈ {i | ¬ K i \ U i ⊆ A}, K i
  have hA' : IsClosed A' :=
    (hA.inter hY).union ((toFinite _).isClosed_biUnion fun i _ => hK i)
  have hB' : IsClosed B' :=
    (hB.inter hY).union ((toFinite _).isClosed_biUnion fun i _ => hK i)
  have hcov' : univ ⊆ A' ∪ B' := fun x _ => by
    by_cases hx : x ∈ Y
    · exact (hcov hx).imp (fun h => .inl ⟨h, hx⟩) fun h => .inl ⟨h, hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hx)
      by_cases hs : K i \ U i ⊆ A
      · exact .inl (.inr (mem_biUnion (x := i) hs (hUK i hi)))
      · exact .inr (.inr (mem_biUnion (x := i) hs (hUK i hi)))
  obtain ⟨a, haY, haA⟩ := hAne
  obtain ⟨b, hbY, hbB⟩ := hBne
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 isPreconnected_univ A' B' hA' hB' hcov'
    ⟨a, mem_univ _, .inl ⟨haA, haY⟩⟩ ⟨b, mem_univ _, .inl ⟨hbB, hbY⟩⟩
  simp only [A', B', mem_union, mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_prop] at hxA hxB
  have hnU : ∀ i, x ∈ Y → x ∉ U i := fun i hx h => hx (mem_iUnion.2 ⟨i, h⟩)
  rcases hxA with ⟨hxA, hx⟩ | ⟨i, hi, hxi⟩ <;> rcases hxB with ⟨hxB, hx'⟩ | ⟨j, hj, hxj⟩
  · exact hne ⟨x, hx, hxA, hxB⟩
  · exact hne ⟨x, hx, hxA, (hside j).resolve_left hj ⟨hxj, hnU j hx⟩⟩
  · exact hne ⟨x, hx', hi ⟨hxi, hnU i hx'⟩, hxB⟩
  · obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) hxi hxj
    exact hj hi

/-- The frontier of the square under a box is connected. -/
theorem _root_.Canon.SurgeryDiagram.isPreconnected_squareRim :
    IsPreconnected {q : ℝ × ℝ | (q.1, q.2, (0 : ℝ)) ∈ handleBox \ handleCore} := by
  have h := (isPreconnected_sphere (E := ℝ × ℝ) (by simp; norm_num) 0 1).image
    (fun p : ℝ × ℝ => (p.1, 2 * p.2)) (by fun_prop)
  convert h using 1
  ext ⟨x, u⟩
  simp only [handleBox, handleCore, mem_sdiff, mem_prod, mem_Icc, mem_Ioo, mem_ofPred_eq,
    mem_image, mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨⟨hx, hu, -⟩, hn⟩
    refine ⟨x, u / 2, ?_, rfl, by ring⟩
    refine le_antisymm (max_le (abs_le.2 hx) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      (le_of_not_gt fun hlt => hn ?_)
    rw [max_lt_iff, abs_lt, abs_lt] at hlt
    exact ⟨hlt.1, ⟨by linarith [hlt.2.1], by linarith [hlt.2.2]⟩, by norm_num, by norm_num⟩
  · rintro ⟨a, b, h, rfl, rfl⟩
    have h1 := abs_le.1 (le_of_max_le_left h.le)
    have h2 := abs_le.1 (le_of_max_le_right h.le)
    refine ⟨⟨h1, ⟨by linarith [h2.1], by linarith [h2.2]⟩, by norm_num, by norm_num⟩,
      fun ⟨hx, hu, _⟩ => h.not_lt (max_lt (abs_lt.2 hx) (abs_lt.2 ⟨?_, ?_⟩))⟩ <;>
      linarith [hu.1, hu.2]

/-- The surface is connected. -/
theorem connectedSpace (D : HandledSphere f g) : ConnectedSpace f.ZeroSet := by
  have : PreconnectedSpace (UnitSphere 2) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  have := D.baseHomeomorph.symm.surjective.denseRange.preconnectedSpace
    D.baseHomeomorph.symm.continuous
  set Z : Set E3 := {p | f.toFun p = 0}
  set O : Set E3 := {p | p ∈ D.base ∧ ∀ t, p ∉ D.handle t '' handleCore}
  have hOZ : O ⊆ Z := fun p hp => (D.zero_iff_base p hp.2).2 hp.1
  have hinc : ∀ t, Continuous fun q : ℝ × ℝ => D.handle t (q.1, q.2, 0) := fun t =>
    (D.contDiff_handle t).continuous.comp (by fun_prop)
  have hO : IsPreconnected O := by
    have h := isPreconnected_compl_iUnion (X := D.base) (K := fun t => Subtype.val ⁻¹'
      (D.handle t '' handleBox)) (U := fun t => Subtype.val ⁻¹' (D.handle t '' handleCore))
      (fun t => ((isCompact_handleBox.image (D.contDiff_handle t).continuous).isClosed).preimage
        continuous_subtype_val)
      (fun t => (D.isOpen_image_core t).preimage continuous_subtype_val)
      (fun t => preimage_mono (image_mono handleCore_subset))
      (fun t t' h => (D.disjoint h).preimage _) fun t => by
        rw [← preimage_sdiff, ← (D.injOn_handle t).image_sdiff_subset handleCore_subset,
          ← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range,
          Subtype.range_coe]
        convert isPreconnected_squareRim.image _ (hinc t).continuousOn using 1
        ext p
        constructor
        · rintro ⟨⟨⟨x, u, h⟩, hP, rfl⟩, hb⟩
          obtain rfl : h = 0 := (D.mem_base_iff t _ hP.1).1 hb
          exact ⟨(x, u), hP, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨⟨_, hq, rfl⟩, (D.mem_base_iff t _ hq.1).2 rfl⟩
    convert h.image _ continuous_subtype_val.continuousOn using 1
    ext p
    simp [O, and_comm]
  have hmem : ∀ t x u, (x, u, (0 : ℝ)) ∈ handleBox → (x, u, (0 : ℝ)) ∉ handleCore →
      D.handle t (x, u, 0) ∈ O := fun t x u hb hc => by
    refine ⟨(D.mem_base_iff t _ hb).2 rfl, fun t' ⟨Q, hQ, e⟩ => hc ?_⟩
    obtain ⟨-, rfl⟩ := D.eq_of_handle_eq (handleCore_subset hQ) hb e
    exact hQ
  obtain ⟨b₀⟩ : Nonempty D.base := ⟨D.baseHomeomorph.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hOne : O.Nonempty := by
    by_cases h : ∀ t, b₀.1 ∉ D.handle t '' handleCore
    · exact ⟨b₀, b₀.2, h⟩
    · push Not at h
      obtain ⟨t, -⟩ := h
      exact ⟨_, hmem t 1 0 (by simp [handleBox]) (by simp [handleCore])⟩
  have hcases : ∀ p ∈ Z, ∃ s, IsPreconnected s ∧ s ⊆ Z ∧ p ∈ s ∧ (s ∩ O).Nonempty := by
    intro p hp
    by_cases hc : ∀ t, p ∉ D.handle t '' handleCore
    · exact ⟨{p}, isPreconnected_singleton, singleton_subset_iff.2 hp, rfl,
        p, rfl, (D.zero_iff_base p hc).1 hp, hc⟩
    push Not at hc
    obtain ⟨t, ⟨x, w, h⟩, hP, rfl⟩ := hc
    have e := (D.zero_iff_bump t _ (handleCore_subset hP)).1 hp
    obtain ⟨u, hu, hup, hu2⟩ : ∃ u, uncap (x, u) = (x, w, h) ∧ 1 / 4 ≤ holeDist x (u ^ 2) ∧
        |u| ≤ 2 := by
      by_cases hd : 1 / 4 < holeDist x (h + w ^ 2)
      · refine ⟨(flatten (x, w, h)).2, uncap_flatten (P := (x, w, h)) e hd, ?_, ?_⟩
        · rw [sq_flatten (P := (x, w, h)) e hd]; exact hd.le
        · rcases eq_or_mem_core e hd with ⟨-, hf⟩ | ⟨-, hm⟩
          · rw [hf]; exact abs_le.2 ⟨hP.2.1.1.le, hP.2.1.2.le⟩
          · exact abs_le.2 ⟨hm.2.1.1.le, hm.2.1.2.le⟩
      · have hz := bump_eq_iff.1 e
        have hd' := (potential_nonneg_iff.1 (hz ▸ sq_nonneg w)).2
        have hy : holeDist x (h + w ^ 2) = 1 / 4 := le_antisymm (not_lt.1 hd) hd'
        rw [potential, hy, weight_rim, mul_zero, pow_eq_zero_iff two_ne_zero] at hz
        subst hz
        rw [zero_pow two_ne_zero, add_zero] at hy
        have hy' := (abs_lt.1 (holeDist_le_imp (hy.trans_le (by norm_num))).2)
        have hh : 0 ≤ h := by linarith [hy'.1]
        refine ⟨√h, ?_, by rw [Real.sq_sqrt hh]; exact hy.ge, ?_⟩
        · simp only [uncap, Real.sq_sqrt hh, hy, weight_rim, Real.sqrt_zero, mul_zero, sub_zero,
            mul_one]
        · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          nlinarith [Real.sq_sqrt hh, Real.sqrt_nonneg h]
    set e₁ : ℝ := if 0 ≤ x then 1 else -1
    have hseg : ∀ l ∈ Icc (0 : ℝ) 1, (x + l * (e₁ - x)) ^ 2 ≥ x ^ 2 ∧
        x + l * (e₁ - x) ∈ Icc (-1 : ℝ) 1 := fun l hl => by
      have hx := hP.1
      simp only [mem_Ioo] at hx
      unfold e₁
      split_ifs with h0
      · constructor
        · nlinarith [mul_nonneg hl.1 (sub_nonneg.2 hx.2.le)]
        · constructor <;> nlinarith [hl.1, hl.2]
      · constructor
        · nlinarith [mul_nonneg hl.1 (show 0 ≤ x + 1 by linarith)]
        · constructor <;> nlinarith [hl.1, hl.2]
    refine ⟨(fun l : ℝ => D.handle t (uncap (x + l * (e₁ - x), u))) '' Icc 0 1,
      isPreconnected_Icc.image _ ((D.contDiff_handle t).continuous.comp
        (continuous_uncap.comp (by fun_prop))).continuousOn, ?_, ⟨0, by simp, by simp [hu]⟩,
      _, ⟨1, by simp, rfl⟩, ?_⟩
    · rintro _ ⟨l, hl, rfl⟩
      have hd : 1 / 4 ≤ holeDist (x + l * (e₁ - x)) (u ^ 2) := by
        have := (hseg l hl).1
        simp only [holeDist] at hup ⊢
        linarith
      refine (D.zero_iff_bump t _ ?_).2 (bump_uncap (q := (_, u)) hd)
      rcases le_total (3 / 8) (holeDist (x + l * (e₁ - x)) (u ^ 2)) with h8 | h8
      · rw [uncap_eq_self h8]
        exact ⟨(hseg l hl).2, abs_le.1 hu2, by norm_num, by norm_num⟩
      · exact handleCore_subset (uncap_mem_core h8 hd)
    · have he : e₁ = 1 ∨ e₁ = -1 := by unfold e₁; split_ifs <;> simp
      simp only [one_mul, add_sub_cancel]
      rw [uncap_eq_self (by
        rcases he with he | he <;> rw [he, holeDist] <;> nlinarith [sq_nonneg (u ^ 2 - 1)])]
      refine hmem t _ _ ⟨?_, abs_le.1 hu2, by norm_num, by norm_num⟩ fun hm => ?_
      · rcases he with he | he <;> simp [he]
      · have := hm.1
        rcases he with he | he <;> simp [he] at this
  obtain ⟨o₀, ho₀⟩ := hOne
  have hZ : IsPreconnected Z := isPreconnected_of_forall o₀ fun p hp => by
    obtain ⟨s, hs, hsZ, hps, q, hqs, hqO⟩ := hcases p hp
    exact ⟨s ∪ O, union_subset hsZ hOZ, .inr ho₀, .inl hps, hs.union q hqs hqO hO⟩
  have hr : range (RegularFunction.incl (f := f)) = Z :=
    Subset.antisymm (range_subset_iff.2 RegularFunction.toFun_incl) fun p hp => ⟨⟨p, hp⟩, rfl⟩
  refine connectedSpace_iff_univ.2 ⟨⟨⟨o₀, hOZ ho₀⟩, mem_univ _⟩, ?_⟩
  rwa [← RegularFunction.isEmbedding_incl.isInducing.isPreconnected_image, image_univ, hr]

end HandledSphere

end Canon.SurgeryDiagram
