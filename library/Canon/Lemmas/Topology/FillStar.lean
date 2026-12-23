/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EilenbergMacLane.Filling

/-!
# Extension of maps over star-shaped sets

A star-shaped set in a chart is removed from a space.  If the homotopy groups of a second space in
the dimension below vanish, then every map from the complement to this space is homotopic to one
that extends over the star-shaped set.  The homotopy is constant off a neighbourhood of the set.

## Main results

* `ContinuousMap.exists_homotopicRel_comp_of_starConvex`
-/

open Set Topology unitInterval

noncomputable section

namespace ContinuousMap

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {c : E}

/-- A convex set with the centre moved to the origin. -/
private def centred (K : Set E) (c : E) : Set E :=
  (fun q => c + q) ⁻¹' K

/-- The factor by which the point `p` is moved away from the centre `c` at the time `t`. -/
private def factor (K : Set E) (c : E) (t : I) (p : E) : ℝ :=
  1 - t + t * max 1 (gauge (centred K c) (p - c))⁻¹

/-- The points of the convex set `K` move away from the centre `c`, up to the frontier. -/
private def push (K : Set E) (c : E) (t : I) (p : E) : E :=
  c + factor K c t p • (p - c)

/-- The moved set is convex. -/
private theorem convex_centred (hK : Convex ℝ K) : Convex ℝ (centred K c) :=
  hK.translate_preimage_right c

omit [NormedSpace ℝ E] in
/-- The moved set is a neighbourhood of the origin. -/
private theorem centred_mem_nhds (hc : c ∈ interior K) : centred K c ∈ 𝓝 0 :=
  (continuous_const_add c).continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.1 hc)

/-- The gauge from the centre tells the inner points. -/
private theorem gauge_lt_one (hK : Convex ℝ K) (hc : c ∈ interior K) {p : E} :
    gauge (centred K c) (p - c) < 1 ↔ p ∈ interior K := by
  rw [gauge_lt_one_iff_mem_interior (convex_centred hK) (centred_mem_nhds hc)]
  have : interior (centred K c) = (fun q => c + q) ⁻¹' interior K :=
    ((Homeomorph.addLeft c).preimage_interior K).symm
  rw [this]
  simp

/-- The gauge from the centre tells the points. -/
private theorem gauge_le_one (hK : Convex ℝ K) (hK' : IsClosed K) (hc : c ∈ interior K) {p : E} :
    gauge (centred K c) (p - c) ≤ 1 ↔ p ∈ K := by
  have h : IsClosed (centred K c) := hK'.preimage (continuous_const_add c)
  rw [gauge_le_one_iff_mem_closure (convex_centred hK) (centred_mem_nhds hc), h.closure_eq]
  simp [centred]

/-- The gauge is positive off the centre. -/
private theorem gauge_pos' (hK : IsCompact K) (hc : c ∈ interior K) {p : E} (hp : p ≠ c) :
    0 < gauge (centred K c) (p - c) := by
  refine (gauge_pos (absorbent_nhds_zero (centred_mem_nhds hc)) ?_).2 (sub_ne_zero.2 hp)
  have : IsCompact (centred K c) := (Homeomorph.addLeft c).isCompact_preimage.2 hK
  exact this.isVonNBounded ℝ

/-- Points do not move towards the centre. -/
private theorem one_le_factor (t : I) (p : E) : 1 ≤ factor K c t p := by
  have h := mul_le_mul_of_nonneg_left (le_max_left 1 (gauge (centred K c) (p - c))⁻¹) t.2.1
  unfold factor
  linarith

/-- Points that are not inner ones do not move. -/
private theorem push_of_notMem (hK : Convex ℝ K) (hc : c ∈ interior K) (t : I) {p : E}
    (hp : p ∉ interior K) : push K c t p = p := by
  have h : 1 ≤ gauge (centred K c) (p - c) := not_lt.1 fun h => hp ((gauge_lt_one hK hc).1 h)
  rw [push, factor, max_eq_left (inv_le_one_of_one_le₀ h)]
  simp

/-- Points stay in the convex set. -/
private theorem push_mem (hK : Convex ℝ K) (hK' : IsCompact K) (hc : c ∈ interior K) (t : I)
    {p : E} (hp : p ∈ K) (hpc : p ≠ c) : push K c t p ∈ K := by
  have h := (gauge_le_one hK hK'.isClosed hc).2 hp
  have h₀ := gauge_pos' hK' hc hpc
  rw [← gauge_le_one hK hK'.isClosed hc, push, add_sub_cancel_left,
    gauge_smul_of_nonneg (zero_le_one.trans (one_le_factor t p)), smul_eq_mul, factor,
    max_eq_right ((one_le_inv₀ h₀).2 h), add_mul, mul_assoc, inv_mul_cancel₀ h₀.ne', mul_one]
  nlinarith [t.2.1, t.2.2]

/-- In the end all points are at the frontier or outside. -/
private theorem push_one_notMem (hK : Convex ℝ K) (hK' : IsCompact K) (hc : c ∈ interior K) {p : E}
    (hpc : p ≠ c) : push K c 1 p ∉ interior K := by
  have h₀ := gauge_pos' hK' hc hpc
  rw [← gauge_lt_one hK hc, push, add_sub_cancel_left,
    gauge_smul_of_nonneg (zero_le_one.trans (one_le_factor 1 p)), smul_eq_mul, factor, not_lt,
    Icc.coe_one, sub_self, one_mul, zero_add, ← inv_mul_cancel₀ h₀.ne']
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) h₀.le

/-- Points do not enter a star-shaped set. -/
private theorem push_notMem {S : Set E} (hS : StarConvex ℝ c S) (t : I) {p : E} (hp : p ∉ S) :
    push K c t p ∉ S := by
  intro h
  have h₁ := one_le_factor (K := K) (c := c) t p
  have h₀ := zero_lt_one.trans_le h₁
  refine hp ?_
  have := hS h (a := 1 - (factor K c t p)⁻¹) (b := (factor K c t p)⁻¹)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ h₁)) (inv_nonneg.2 h₀.le) (by ring)
  rwa [push, smul_add, smul_smul, inv_mul_cancel₀ h₀.ne', one_smul, ← add_assoc, ← add_smul,
    sub_add_cancel, one_smul, add_sub_cancel] at this

/-- The motion is continuous off the centre. -/
private theorem continuousOn_push (hK : Convex ℝ K) (hK' : IsCompact K) (hc : c ∈ interior K) :
    ContinuousOn (fun q : I × E => push K c q.1 q.2) {q | q.2 ≠ c} := by
  have hg : Continuous fun q : I × E => gauge (centred K c) (q.2 - c) :=
    (continuous_gauge (convex_centred hK) (centred_mem_nhds hc)).comp (by fun_prop)
  have hi : ContinuousOn (fun q : I × E => (gauge (centred K c) (q.2 - c))⁻¹) {q | q.2 ≠ c} :=
    hg.continuousOn.inv₀ fun q hq => (gauge_pos' hK' hc hq).ne'
  unfold push factor
  fun_prop

end Push

/-- Relative homotopies are carried to other spaces over the source. -/
theorem HomotopicRel.comp_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f₀ f₁ : C(X, Z)} {S : Set X} (h : f₀.HomotopicRel f₁ S) (j : C(Y, X)) :
    (f₀.comp j).HomotopicRel (f₁.comp j) (j ⁻¹' S) :=
  h.map fun F => ⟨F.toHomotopy.compContinuousMap j, fun t x hx => F.prop t (j x) hx⟩

/-- A homotopy that is constant at the ends of a path gives a homotopy of its images. -/
theorem HomotopicRel.path_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(X, Y)} {S : Set X} (h : f₀.HomotopicRel f₁ S) {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (p : Path a b) : (p.map f₀.continuous).Homotopic
      ((p.map f₁.continuous).cast (h.fst_eq_snd ha) (h.fst_eq_snd hb)) :=
  (h.comp_right p.toContinuousMap).map fun F => ⟨F.toHomotopy, fun t x hx => F.prop t x <| by
    rcases hx with rfl | rfl
    · exact (p.source.symm ▸ ha : p 0 ∈ S)
    · exact (p.target.symm ▸ hb : p 1 ∈ S)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] {D K S : Set E} {c : E} {e : E → Y} {i : Y → E} {O : Set Y}

/-- **Off a star-shaped set in a chart** everything can be moved out of a convex neighbourhood. -/
theorem exists_homotopicRel_id_of_starConvex (he : ContinuousOn e D) (hO : IsOpen (e '' D))
    (hi : ContinuousOn i (e '' D)) (hie : ∀ p ∈ D, i (e p) = p) (hKD : K ⊆ D) (hK : Convex ℝ K)
    (hK' : IsCompact K) (hcS : c ∈ S) (hS : StarConvex ℝ c S) (hSK : S ⊆ interior K)
    (hKO : e '' K ⊆ O) :
    ∃ P : C(↥(O \ e '' S), ↥(O \ e '' S)),
      (ContinuousMap.id _).HomotopicRel P {w | ↑w ∉ e '' interior K} ∧
        ∀ w, ↑(P w) ∉ e '' interior K := by
  classical
  have hc := hSK hcS
  have hKc : IsClosed (e '' K) := (hK'.image_of_continuousOn (he.mono hKD)).isClosed
  let Q : I × ↥(O \ e '' S) → Y := fun q =>
    if (q.2 : Y) ∈ e '' D then e (push K c q.1 (i q.2)) else q.2
  have hne : ∀ w : ↥(O \ e '' S), (w : Y) ∈ e '' D → i w ≠ c := by
    rintro ⟨_, hw⟩ ⟨p, hp, rfl⟩ h
    rw [hie p hp] at h
    exact hw.2 (h ▸ mem_image_of_mem e hcS)
  have hD : ∀ t, ∀ p ∈ D, p ≠ c → push K c t p ∈ D := fun t p hp hpc => by
    by_cases h : p ∈ interior K
    · exact hKD (push_mem hK hK' hc t (interior_subset h) hpc)
    · rwa [push_of_notMem hK hc t h]
  have hfix : ∀ t (w : ↥(O \ e '' S)), (w : Y) ∉ e '' interior K → Q (t, w) = w := by
    rintro t ⟨w, hw⟩ h
    by_cases hwD : w ∈ e '' D
    · obtain ⟨p, hp, rfl⟩ := hwD
      simp only [Q, mem_image_of_mem e hp, if_true, hie p hp]
      rw [push_of_notMem hK hc t fun h' => h (mem_image_of_mem e h')]
    · exact if_neg hwD
  have hQ : Continuous Q := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hv : Continuous fun q : I × ↥(O \ e '' S) => (q.2 : Y) := by fun_prop
    by_cases hq : (q.2 : Y) ∈ e '' D
    · have h : ContinuousOn (fun q => e (push K c q.1 (i q.2)))
          {q : I × ↥(O \ e '' S) | (q.2 : Y) ∈ e '' D} := by
        refine he.comp ((continuousOn_push hK hK' hc).comp (continuousOn_fst.prodMk
          (hi.comp hv.continuousOn fun _ h => h)) fun q h => hne q.2 h) fun q h => ?_
        refine hD _ _ ?_ (hne q.2 h)
        obtain ⟨p, hp, e'⟩ := h
        rwa [← e', hie p hp]
      refine (h.congr fun q h => if_pos h).continuousAt ((hO.preimage hv).mem_nhds hq)
    · have hq' : (q.2 : Y) ∉ e '' K := fun h => hq (image_mono hKD h)
      refine hv.continuousAt.congr ?_
      filter_upwards [(hKc.isOpen_compl.preimage hv).mem_nhds hq'] with q h
      exact (hfix q.1 q.2 fun h' => h (image_mono interior_subset h')).symm
  have hQO : ∀ q, Q q ∈ O \ e '' S := by
    rintro ⟨t, w⟩
    by_cases h : (w : Y) ∈ e '' interior K
    · obtain ⟨p, hp, e'⟩ := h
      have hpK := interior_subset hp
      have hpD := hKD hpK
      have hpc : p ≠ c := hie p hpD ▸ e' ▸ hne w (e' ▸ mem_image_of_mem e hpD)
      have hQ : Q (t, w) = e (push K c t p) := by
        simp only [Q, ← e', mem_image_of_mem e hpD, if_true, hie p hpD]
      rw [hQ]
      refine ⟨hKO (mem_image_of_mem e (push_mem hK hK' hc t hpK hpc)), ?_⟩
      rintro ⟨s, hs, h⟩
      have h := congrArg i h
      rw [hie s (hKD (interior_subset (hSK hs))), hie _ (hD t p hpD hpc)] at h
      exact push_notMem hS t (fun h' => w.2.2 (e' ▸ mem_image_of_mem e h')) (h ▸ hs)
    · rw [hfix t w h]
      exact w.2
  refine ⟨⟨fun w => ⟨Q (1, w), hQO _⟩, by fun_prop⟩, ⟨⟨⟨⟨fun q => ⟨Q q, hQO q⟩, by fun_prop⟩,
    fun w => Subtype.ext ?_, fun w => rfl⟩, fun t w hw => Subtype.ext (hfix t w hw)⟩⟩, fun w => ?_⟩
  · change Q (0, w) = w
    by_cases h : (w : Y) ∈ e '' D
    · obtain ⟨p, hp, h'⟩ := h
      simp [Q, ← h', hie p hp, push, factor]
    · exact if_neg h
  · change Q (1, w) ∉ e '' interior K
    by_cases h : (w : Y) ∈ e '' D
    · obtain ⟨p, hp, h'⟩ := h
      have hpc : p ≠ c := hie p hp ▸ h' ▸ hne w (h' ▸ mem_image_of_mem e hp)
      simp only [Q, ← h', mem_image_of_mem e hp, if_true, hie p hp]
      rintro ⟨q, hq, h⟩
      have h := congrArg i h
      rw [hie q (hKD (interior_subset hq)), hie _ (hD 1 p hp hpc)] at h
      exact push_one_notMem hK hK' hc hpc (h ▸ hq)
    · rw [show Q (1, w) = w from if_neg h]
      exact fun h' => h (image_mono (interior_subset.trans hKD) h')

/-- **Extension of maps over star-shaped sets.**  In a space with trivial `k`-th homotopy groups,
`k ≥ 1`, a map from the complement of a star-shaped set in a chart of dimension `k + 1` is homotopic
to one that extends over the set.  The homotopy is constant off a given convex neighbourhood. -/
theorem exists_homotopicRel_comp_of_starConvex [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    (hE : Module.finrank ℝ E = k + 1) {X : Type*} [TopologicalSpace X]
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)) (he : ContinuousOn e D)
    (hO : IsOpen (e '' D)) (hi : ContinuousOn i (e '' D)) (hie : ∀ p ∈ D, i (e p) = p)
    (hKD : K ⊆ D) (hK : Convex ℝ K) (hK' : IsCompact K) (hcS : c ∈ S) (hS : StarConvex ℝ c S)
    (hSK : S ⊆ interior K) (hKO : e '' K ⊆ O) (g : C(↥(O \ e '' S), X)) :
    ∃ g' : C(O, X), g.HomotopicRel
      (g'.comp ⟨inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩)
        {w | ↑w ∉ e '' interior K} := by
  classical
  obtain ⟨P, hP, hPK⟩ :=
    exists_homotopicRel_id_of_starConvex he hO hi hie hKD hK hK' hcS hS hSK hKO
  have hinj : ∀ p ∈ D, ∀ q ∈ D, e p = e q → p = q := fun p hp q hq h => by
    rw [← hie p hp, h, hie q hq]
  have hint : ∀ p ∈ K, e p ∈ e '' interior K → p ∈ interior K := by
    rintro p hp ⟨q, hq, h⟩
    exact hinj q (hKD (interior_subset hq)) p (hKD hp) h ▸ hq
  -- off the interior of the convex set there is no change
  have hoff : ∀ w : O, (w : Y) ∉ e '' interior K → (w : Y) ∈ O \ e '' S :=
    fun w hw => ⟨w.2, fun h => hw (image_mono hSK h)⟩
  let f : C({p : K | (p : E) ∈ frontier K}, X) :=
    ⟨fun p => g ⟨e p, hoff ⟨e p, hKO (mem_image_of_mem e p.1.2)⟩ fun h => p.2.2 (hint p p.1.2 h)⟩,
      g.continuous.comp ((he.comp_continuous (by fun_prop) fun p => hKD p.1.2).subtype_mk _)⟩
  obtain ⟨h, hh⟩ := exists_extend_of_convex_body hk hE hπ hK hK' ⟨c, hSK hcS⟩ (.refl K) _
    (fun _ => Iff.rfl) f
  have hiK : ∀ w ∈ e '' K, i w ∈ K := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [hie p (hKD hp)]
  let F : O → X := fun w => if hw : (w : Y) ∈ e '' interior K then
    h ⟨i w, hiK w (image_mono interior_subset hw)⟩ else g ⟨w, hoff w hw⟩
  have hF₂ : ∀ (w : O) (hw : (w : Y) ∉ e '' interior K), F w = g ⟨w, hoff w hw⟩ :=
    fun w hw => dif_neg hw
  have hF₁ : ∀ (w : O) (hw : (w : Y) ∈ e '' K), F w = h ⟨i w, hiK w hw⟩ := by
    intro w hw
    by_cases hwi : (w : Y) ∈ e '' interior K
    · exact dif_pos hwi
    obtain ⟨p, hp, e'⟩ := hw
    have := hh ⟨⟨p, hp⟩, ⟨subset_closure hp, fun h => hwi (e' ▸ mem_image_of_mem e h)⟩⟩
    rw [hF₂ w hwi]
    refine Eq.trans (congrArg g (Subtype.ext e'.symm)) (this.symm.trans (congrArg h ?_))
    exact Subtype.ext ((hie p (hKD hp)).symm.trans (congrArg i e'))
  have hF : Continuous F := by
    have hKc : IsClosed (e '' K) := (hK'.image_of_continuousOn (he.mono hKD)).isClosed
    have hKo : IsOpen (e '' interior K) := by
      have : e '' interior K = e '' D ∩ i ⁻¹' interior K := by
        ext w
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hpD := hKD (interior_subset hp)
          exact ⟨mem_image_of_mem e hpD, by rwa [mem_preimage, hie p hpD]⟩
        · rintro ⟨⟨p, hp, rfl⟩, h⟩
          rw [mem_preimage, hie p hp] at h
          exact mem_image_of_mem e h
      exact this ▸ hi.isOpen_inter_preimage hO isOpen_interior
    have h₁ : ContinuousOn F {w | (w : Y) ∈ e '' K} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (h.continuous.comp ((hi.comp_continuous (f := fun w : {w : O | (w : Y) ∈ e '' K} =>
        (w.1 : Y)) (by fun_prop) fun w => image_mono hKD w.2).subtype_mk fun w =>
          hiK _ w.2)).congr fun w => (hF₁ w.1 w.2).symm
    have h₂ : ContinuousOn F {w | (w : Y) ∉ e '' interior K} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (g.continuous.comp (Continuous.subtype_mk (f := fun w :
        {w : O | (w : Y) ∉ e '' interior K} => (w.1 : Y)) (by fun_prop) fun w =>
          hoff w.1 w.2)).congr fun w => (hF₂ w.1 w.2).symm
    rw [← continuousOn_univ]
    refine (h₁.union_of_isClosed h₂ (hKc.preimage continuous_subtype_val)
      (hKo.isClosed_compl.preimage continuous_subtype_val)).mono fun w _ => ?_
    by_cases hw : (w : Y) ∈ e '' interior K
    exacts [Or.inl (image_mono interior_subset hw), Or.inr hw]
  refine ⟨⟨F, hF⟩, ?_⟩
  set r : C(↥(O \ e '' S), O) := ⟨inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩
  have key : g.comp P = ((⟨F, hF⟩ : C(O, X)).comp r).comp P := by
    ext w
    exact (hF₂ (r (P w)) (hPK w)).symm
  have h₁ := hP.comp_continuousMap g
  rw [key] at h₁
  exact h₁.trans (hP.comp_continuousMap _).symm

end ContinuousMap
