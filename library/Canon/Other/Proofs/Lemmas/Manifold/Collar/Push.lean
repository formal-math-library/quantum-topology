import Canon.Other.Proofs.Lemmas.Manifold.Open.CollarExtension
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Perturb
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.Support

/-!
# Pushing a manifold out along an attached collar

In the manifold with an open collar attached, a chart extended over the collar moves the graph of
a height over the boundary up by any amount supported in the chart, by sliding along the first
coordinate. This is the elementary step of Brown's collaring theorem in Connelly's proof.

## Main definitions

* `Canon.OpenCollarExtension.below f`: the manifold with the collar up to the height `f`;
* `Canon.OpenCollarExtension.slide`: the piecewise linear slide of an interval.

## Main results

* `Canon.OpenCollarExtension.exists_push_step`: the elementary step.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.OpenCollarExtension

/-- The piecewise linear map of the line that is the identity outside `(r, a)` and takes `p` to
`q`. -/
def slide (r a p q t : ℝ) : ℝ :=
  t + (q - p) * max 0 (min ((t - r) / (p - r)) ((a - t) / (a - p)))

variable {r a p q t : ℝ}

theorem slide_of_notMem (hp : p ∈ Ioo r a) (ht : t ≤ r ∨ a ≤ t) : slide r a p q t = t := by
  have hle : min ((t - r) / (p - r)) ((a - t) / (a - p)) ≤ 0 := by
    rcases ht with ht | ht
    · exact (min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 hp.1.le))
    · exact (min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 hp.2.le))
  simp [slide, max_eq_left hle]

theorem slide_of_le (hp : p ∈ Ioo r a) (ht₁ : r ≤ t) (ht₂ : t ≤ p) :
    slide r a p q t = r + (t - r) * (q - r) / (p - r) := by
  have h1 : 0 < p - r := sub_pos.2 hp.1
  have h2 : 0 < a - p := sub_pos.2 hp.2
  have hmin : (t - r) / (p - r) ≤ (a - t) / (a - p) :=
    ((div_le_one h1).2 (by linarith)).trans ((one_le_div h2).2 (by linarith))
  rw [slide, min_eq_left hmin, max_eq_right (div_nonneg (by linarith) h1.le)]
  field_simp
  ring

theorem slide_of_ge (hp : p ∈ Ioo r a) (ht₁ : p ≤ t) (ht₂ : t ≤ a) :
    slide r a p q t = a - (a - t) * (a - q) / (a - p) := by
  have h1 : 0 < p - r := sub_pos.2 hp.1
  have h2 : 0 < a - p := sub_pos.2 hp.2
  have hmin : (a - t) / (a - p) ≤ (t - r) / (p - r) :=
    ((div_le_one h2).2 (by linarith)).trans ((one_le_div h1).2 (by linarith))
  rw [slide, min_eq_right hmin, max_eq_right (div_nonneg (by linarith) h2.le)]
  field_simp
  ring

theorem slide_self : slide r a p p t = t := by simp [slide]

theorem slide_le_of_le (hp : p ∈ Ioo r a) (hq : q ∈ Ioo r a) (ht : t ≤ p) :
    slide r a p q t ≤ q := by
  rcases le_total t r with htr | htr
  · rw [slide_of_notMem hp (Or.inl htr)]
    linarith [hq.1]
  · rw [slide_of_le hp htr ht]
    have h1 : 0 < p - r := sub_pos.2 hp.1
    have : (t - r) * (q - r) / (p - r) ≤ q - r := by
      rw [div_le_iff₀ h1]
      nlinarith [hq.1]
    linarith

theorem le_slide_of_ge (hp : p ∈ Ioo r a) (hq : q ∈ Ioo r a) (ht : p ≤ t) :
    q ≤ slide r a p q t := by
  rcases le_total a t with hta | hta
  · rw [slide_of_notMem hp (Or.inr hta)]
    linarith [hq.2]
  · rw [slide_of_ge hp ht hta]
    have h2 : 0 < a - p := sub_pos.2 hp.2
    have : (a - t) * (a - q) / (a - p) ≤ a - q := by
      rw [div_le_iff₀ h2]
      nlinarith [hq.2]
    linarith

/-- The slide back undoes the slide. -/
theorem slide_slide (hp : p ∈ Ioo r a) (hq : q ∈ Ioo r a) :
    slide r a q p (slide r a p q t) = t := by
  have h1 : 0 < p - r := sub_pos.2 hp.1
  have h2 : 0 < a - p := sub_pos.2 hp.2
  have h3 : 0 < q - r := sub_pos.2 hq.1
  have h4 : 0 < a - q := sub_pos.2 hq.2
  by_cases ht : t ≤ r ∨ a ≤ t
  · rw [slide_of_notMem hp ht, slide_of_notMem hq ht]
  rw [not_or, not_le, not_le] at ht
  rcases le_total t p with htp | htp
  · have hle := slide_le_of_le hp hq htp
    rw [slide_of_le hp ht.1.le htp] at hle ⊢
    rw [slide_of_le hq (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by linarith) h3.le) h1.le)) hle]
    field_simp
    ring
  · have hge := le_slide_of_ge hp hq htp
    rw [slide_of_ge hp htp ht.2.le] at hge ⊢
    rw [slide_of_ge hq hge (sub_le_self a
      (div_nonneg (mul_nonneg (by linarith) h4.le) h2.le))]
    field_simp
    ring

theorem le_slide_iff (hp : p ∈ Ioo r a) (hq : q ∈ Ioo r a) :
    q ≤ slide r a p q t ↔ p ≤ t := by
  refine ⟨fun h ↦ ?_, le_slide_of_ge hp hq⟩
  have := le_slide_of_ge hq hp h
  rwa [slide_slide hp hq] at this

theorem continuous_slide {X : Type*} [TopologicalSpace X] {P Q T : X → ℝ} (hP : Continuous P)
    (hQ : Continuous Q) (hT : Continuous T) (hp : ∀ x, P x ∈ Ioo r a) :
    Continuous fun x ↦ slide r a (P x) (Q x) (T x) := by
  have h1 : Continuous fun x ↦ (T x - r) / (P x - r) :=
    (hT.sub continuous_const).div (hP.sub continuous_const) fun x ↦ (sub_pos.2 (hp x).1).ne'
  have h2 : Continuous fun x ↦ (a - T x) / (a - P x) :=
    (continuous_const.sub hT).div (continuous_const.sub hP) fun x ↦ (sub_pos.2 (hp x).2).ne'
  unfold slide
  fun_prop

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- The manifold together with the collar up to height `f`. -/
def below (n : ℕ) {M : Type*} [TopologicalSpace M] (f : M → ℝ) : Set (OpenCollarExtension n M) :=
  {p | p.1.2 ≤ f p.1.1}

omit [NeZero n] in
theorem range_incl : range (incl n M) = below n (fun _ : M ↦ (0 : ℝ)) := by
  ext z
  refine ⟨?_, fun h ↦ ⟨z.1.1, Subtype.ext (Prod.ext rfl ?_)⟩⟩
  · rintro ⟨x, rfl⟩
    exact le_refl (0 : ℝ)
  · rcases z.2 with h0 | ⟨-, h0⟩
    · exact h0.symm
    · exact le_antisymm h0 h

omit [NeZero n] in
theorem isClosed_below {f : M → ℝ} (hf : Continuous f) : IsClosed (below n f) :=
  isClosed_le (continuous_snd.comp continuous_subtype_val)
    (hf.comp (continuous_fst.comp continuous_subtype_val))

/-- The projection of the space to the bounding hyperplane of the half-space. -/
def flat (n : ℕ) [NeZero n] : C(EuclideanSpace ℝ (Fin n), EuclideanHalfSpace n) :=
  ⟨fun v ↦ ⟨v - v 0 • EuclideanSpace.single (0 : Fin n) (1 : ℝ), by simp⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

open Classical in
/-- A function of the manifold read along the bounding hyperplane in a chart, zero outside it. -/
def edgeValue (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (f : M → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if flat n v ∈ e.target then f (e.symm (flat n v)) else 0

theorem flat_add_smul (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    flat n (v + s • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = flat n v := by
  refine Subtype.ext ?_
  simp [flat, add_smul]

theorem edgeValue_add_smul (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (f : M → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    edgeValue e f (v + s • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = edgeValue e f v := by
  classical
  exact if_congr (by rw [flat_add_smul]) (by rw [flat_add_smul]) rfl

theorem edgeValue_nonneg (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {f : M → ℝ}
    (hf : ∀ x, 0 ≤ f x) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ edgeValue e f v := by
  unfold edgeValue
  split_ifs
  exacts [hf _, le_rfl]

/-- A continuous function with compact support in the chart is continuous read along the edge. -/
theorem continuous_edgeValue [T2Space M] (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    {f : M → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfe : tsupport f ⊆ e.source) :
    Continuous (edgeValue e f) := by
  classical
  have : T2Space (EuclideanHalfSpace n) := Topology.IsEmbedding.subtypeVal.t2Space
  have hL : IsCompact (e '' tsupport f) :=
    hfc.isCompact.image_of_continuousOn (e.continuousOn.mono hfe)
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  by_cases hv : flat n v ∈ e.target
  · have hU : (flat n) ⁻¹' e.target ∈ 𝓝 v := (e.open_target.preimage
      (flat n).continuous).mem_nhds hv
    exact (((hf.comp_continuousOn e.continuousOn_symm).comp (flat n).continuous.continuousOn
      fun w hw ↦ hw).continuousAt hU).congr (eventually_of_mem hU fun w hw ↦ by
        simp only [edgeValue, if_pos (show flat n w ∈ e.target from hw)]; rfl)
  · have hU : (flat n) ⁻¹' (e '' tsupport f)ᶜ ∈ 𝓝 v :=
      (hL.isClosed.isOpen_compl.preimage (flat n).continuous).mem_nhds fun ⟨x, hx, hxv⟩ ↦
        hv (hxv ▸ e.map_source (hfe hx))
    refine (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem hU fun w hw ↦ ?_)
    unfold edgeValue
    split_ifs with hwt
    · exact (image_eq_zero_of_notMem_tsupport fun hx ↦
        hw ⟨_, hx, e.right_inv hwt⟩).symm
    · rfl

/-- Being below a height, in an extended chart. -/
theorem mem_below_iff (h : IsTopologicalManifoldWithBoundary n M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (p₀ : OpenCollarExtension n M)
    {f : M → ℝ} (hf : ∀ x, 0 ≤ f x) {z : OpenCollarExtension n M} (hz : z.1.1 ∈ e.source) :
    z ∈ below n f ↔
      0 ≤ (chart h e p₀ z) 0 ∨ -((chart h e p₀ z) 0) ≤ edgeValue e f (chart h e p₀ z) := by
  have hv : chart h e p₀ z = (e z.1.1).val - z.1.2 • EuclideanSpace.single (0 : Fin n) (1 : ℝ) :=
    rfl
  rcases z.2 with ht | ⟨hb, ht⟩
  · refine iff_of_true ?_ (Or.inl ?_)
    · show z.1.2 ≤ f z.1.1
      rw [ht]
      exact hf _
    · simpa [hv, ht] using (e z.1.1).2
  · have h0 := chart_apply_zero e hz hb
    have hflat : flat n (chart h e p₀ z) = e z.1.1 := Subtype.ext (by simp [flat, hv, h0])
    have hv0 : (chart h e p₀ z) 0 = -z.1.2 := by simp [hv, h0]
    have hval : edgeValue e f (chart h e p₀ z) = f z.1.1 := by
      simp [edgeValue, hflat, e.map_source hz, e.left_inv hz]
    rw [hv0, hval, neg_neg]
    refine ⟨fun hzf ↦ Or.inr hzf, ?_⟩
    rintro (h' | h')
    · exact le_trans (by linarith) (hf _)
    · exact h'

/-- **The elementary push.** A height supported in a chart is added to the height of a graph over
the boundary by a homeomorphism of the extension supported in a compact set. -/
theorem exists_push_step [T2Space M] [LocallyCompactSpace M]
    (h : IsTopologicalManifoldWithBoundary n M) {σ τ : M → ℝ} (hσ : Continuous σ)
    (hσ0 : ∀ x, 0 ≤ σ x) (hτ : Continuous τ) (hτ0 : ∀ x, 0 ≤ τ x) (hτc : HasCompactSupport τ)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)} (hτe : tsupport τ ⊆ e.source) :
    ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
      (∃ K, IsCompact K ∧ ∀ z ∉ K, Ψ z = z) ∧
        (∀ z, z.1.1 ∈ manifoldBoundary n M → z.1.2 = σ z.1.1 →
          (Ψ z).1 = (z.1.1, σ z.1.1 + τ z.1.1)) ∧
        ∀ z, Ψ z ∈ below n (fun x ↦ σ x + τ x) ↔ z ∈ below n σ := by
  classical
  rcases e.source.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · have h0 : ∀ x, τ x = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport fun hx ↦ by simpa [he] using hτe hx
    exact ⟨Homeomorph.refl _, ⟨∅, isCompact_empty, fun _ _ ↦ rfl⟩,
      fun z _ hz ↦ Prod.ext rfl (by simp [hz, h0]), fun z ↦ by simp [below, h0]⟩
  have p₀ : OpenCollarExtension n M := incl n M x₀
  set c := chart h e p₀
  set u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  -- the height, cut off outside the chart
  obtain ⟨k, hk, hτk, hke⟩ := exists_compact_between hτc.isCompact e.open_source hτe
  obtain ⟨χ, hχ1, hχ0, -, hχ01⟩ := exists_continuous_one_zero_of_isCompact hτc.isCompact
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hτk)
  have hsupp : tsupport (fun x ↦ σ x * χ x) ⊆ k := by
    refine closure_minimal (fun x hx ↦ ?_) hk.isClosed
    by_contra hxk
    exact hx (by simp [hχ0 (show x ∈ (interior k)ᶜ from fun h' ↦ hxk (interior_subset h'))])
  set S := edgeValue e fun x ↦ σ x * χ x with hSdef
  set T := edgeValue e τ with hTdef
  have hScont : Continuous S := continuous_edgeValue e (hσ.mul χ.continuous)
    (hk.of_isClosed_subset (isClosed_tsupport _) hsupp) (hsupp.trans hke)
  have hTcont : Continuous T := continuous_edgeValue e hτ hτc hτe
  -- a depth and a height within which the slide takes place
  obtain ⟨B, hB⟩ := hk.bddAbove_image (hσ.continuousOn (s := k))
  obtain ⟨C, hC⟩ := hτc.isCompact.bddAbove_image (hτ.continuousOn (s := tsupport τ))
  set R : ℝ := max B 0 + max C 0 + 1 with hR
  have hS0 : ∀ v, 0 ≤ S v := edgeValue_nonneg e fun x ↦ mul_nonneg (hσ0 x) (hχ01 x).1
  have hT0 : ∀ v, 0 ≤ T v := edgeValue_nonneg e hτ0
  have hSR : ∀ v, S v ≤ max B 0 := fun v ↦ by
    simp only [hSdef, edgeValue]
    split_ifs
    · by_cases hx : e.symm (flat n v) ∈ k
      · exact ((mul_le_of_le_one_right (hσ0 _) (hχ01 _).2).trans
          (hB (mem_image_of_mem σ hx))).trans (le_max_left _ _)
      · simp [hχ0 (show e.symm (flat n v) ∈ (interior k)ᶜ from fun h' ↦ hx (interior_subset h'))]
    · exact le_max_right _ _
  have hTR : ∀ v, T v ≤ max C 0 := fun v ↦ by
    simp only [hTdef, edgeValue]
    split_ifs
    · by_cases hx : e.symm (flat n v) ∈ tsupport τ
      · exact (hC (mem_image_of_mem τ hx)).trans (le_max_left _ _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · exact le_max_right _ _
  have hT : ∀ v, T v ≠ 0 → ∃ x ∈ tsupport τ, e x = flat n v := fun v hv ↦ by
    simp only [hTdef, edgeValue] at hv
    split_ifs at hv with hvt
    · exact ⟨_, subset_tsupport τ hv, e.right_inv hvt⟩
    · exact absurd rfl hv
  set L₀ := e '' tsupport τ with hL₀
  have hL₀c : IsCompact L₀ := hτc.isCompact.image_of_continuousOn (e.continuousOn.mono hτe)
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 e.open_target
  obtain ⟨a, ha, hat⟩ := (hL₀c.image continuous_subtype_val).exists_cthickening_subset_open hW
    (image_subset_iff.2 <| image_subset_iff.2 fun x hx ↦ hWe.symm.subset (e.map_source (hτe hx)))
  have hP : ∀ v, -S v ∈ Ioo (-R) a := fun v ↦
    ⟨by linarith [hSR v, le_max_right C 0], by linarith [hS0 v]⟩
  have hQ : ∀ v, -(S v + T v) ∈ Ioo (-R) a := fun v ↦
    ⟨by linarith [hSR v, hTR v], by linarith [hS0 v, hT0 v]⟩
  -- the slide of the coordinates
  let g : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun P Q v ↦ v + (slide (-R) a (P v) (Q v) (v 0) - v 0) • u
  have hu : u 0 = 1 := by simp [u]
  have hg0 : ∀ P Q v, g P Q v 0 = slide (-R) a (P v) (Q v) (v 0) := fun P Q v ↦ by
    simp [g, hu]
  have hgS : ∀ P Q v, S (g P Q v) = S v := fun P Q v ↦ edgeValue_add_smul e _ v _
  have hgT : ∀ P Q v, T (g P Q v) = T v := fun P Q v ↦ edgeValue_add_smul e _ v _
  have hgc : ∀ P Q : EuclideanSpace ℝ (Fin n) → ℝ, Continuous P → Continuous Q →
      (∀ v, P v ∈ Ioo (-R) a) → Continuous (g P Q) := fun P Q hPc hQc hPm ↦
    continuous_id.add (((continuous_slide hPc hQc (PiLp.continuous_apply 2 _ 0) hPm).sub
      (PiLp.continuous_apply 2 _ 0)).smul continuous_const)
  let P : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ -S v
  let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ -(S v + T v)
  have hinv : ∀ v, g Q P (g P Q v) = v := fun v ↦ by
    show g P Q v + (slide (-R) a (-(S (g P Q v) + T (g P Q v))) (-S (g P Q v)) (g P Q v 0) -
      g P Q v 0) • u = v
    rw [hgS, hgT, hg0, slide_slide (hP v) (hQ v)]
    simp [g, P, Q, add_assoc, ← add_smul]
  have hinv' : ∀ v, g P Q (g Q P v) = v := fun v ↦ by
    show g Q P v + (slide (-R) a (-S (g Q P v)) (-(S (g Q P v) + T (g Q P v))) (g Q P v 0) -
      g Q P v 0) • u = v
    rw [hgS, hgT, hg0, slide_slide (hQ v) (hP v)]
    simp [g, P, Q, add_assoc, ← add_smul]
  let G : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    ⟨⟨g P Q, g Q P, hinv, hinv'⟩, hgc P Q hScont.neg (hScont.add hTcont).neg hP,
      hgc Q P (hScont.add hTcont).neg hScont.neg hQ⟩
  set A := (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ w.1 + w.2 • u) ''
    ((Subtype.val '' (L₀ ∩ {w | w.val 0 = 0})) ×ˢ Icc (-R) a) with hA
  have hAc : IsCompact A := (((hL₀c.inter_right (isClosed_eq
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) continuous_const)).image
      continuous_subtype_val).prod isCompact_Icc).image (by fun_prop)
  have hGA : ∀ v ∉ A, G v = v := fun v hv ↦ by
    show g P Q v = v
    by_cases hTv : T v = 0
    · simp [g, P, Q, hTv, slide_self]
    by_cases hv0 : v 0 ≤ -R ∨ a ≤ v 0
    · simp [g, slide_of_notMem (p := P v) (hP v) hv0]
    rw [not_or, not_le, not_le] at hv0
    obtain ⟨x, hx, hxe⟩ := hT v hTv
    refine absurd ⟨((flat n v).val, v 0), ⟨⟨_, ⟨⟨x, hx, hxe⟩, ?_⟩, rfl⟩, hv0.1.le, hv0.2.le⟩, ?_⟩ hv
    · simp [flat]
    · simp [flat, u]
  have hAt : A ⊆ c.target := by
    rintro - ⟨⟨w, s⟩, ⟨⟨z, ⟨hz, hz0⟩, rfl⟩, hs⟩, rfl⟩
    change z.val 0 = 0 at hz0
    show clamp n (z.val + s • u) ∈ e.target
    refine hWe.subset
      (hat (Metric.mem_cthickening_of_dist_le _ z.val a _ (mem_image_of_mem _ hz) ?_))
    have hval : (clamp n (z.val + s • u)).val = z.val + max s 0 • u := by
      rcases le_total s 0 with hs0 | hs0
      · simp [clamp, depth, hz0, u, hs0]
      · simp [clamp, depth, hz0, u, hs0]
    rw [hval, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [u, abs_of_nonneg (le_max_right s 0), hs.2, ha.le]
  obtain ⟨Ψ, hΨs, hΨfix⟩ := exists_homeomorph_extend_chart c hAc hAt G hGA
  refine ⟨Ψ, ⟨c.symm '' A, hAc.image_of_continuousOn (c.continuousOn_symm.mono hAt), hΨfix⟩,
    fun z hzb hzt ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z.1.1 ∈ e.source
    · obtain ⟨hz', hc⟩ := hΨs z hz
      have h0 := chart_apply_zero e hz hzb
      have hflat : flat n (c z) = e z.1.1 :=
        Subtype.ext (by simp [flat, c, chart, h0])
      have hcz0 : (c z) 0 = -σ z.1.1 := by simp [c, chart, h0, hzt]
      have hTz : T (c z) = τ z.1.1 := by
        simp [hTdef, edgeValue, hflat, e.map_source hz, e.left_inv hz]
      by_cases hτz : τ z.1.1 = 0
      · have : c (Ψ z) = c z := by
          rw [hc]
          show g P Q (c z) = c z
          simp [g, P, Q, hTz, hτz, slide_self]
        rw [c.injOn hz' hz this, hτz, add_zero, ← hzt]
      have hSz : S (c z) = σ z.1.1 := by
        simp [hSdef, edgeValue, hflat, e.map_source hz, e.left_inv hz,
          hχ1 (subset_tsupport τ hτz)]
      have hnew : (Ψ z).1.1 ∈ e.source := hz'
      have hval : c (Ψ z) = (e z.1.1).val - (σ z.1.1 + τ z.1.1) • u := by
        rw [hc]
        show g P Q (c z) = _
        have : slide (-R) a (P (c z)) (Q (c z)) ((c z) 0) = Q (c z) := by
          have hp := hP (c z)
          rw [show (c z) 0 = P (c z) by simp [P, hSz, hcz0],
            slide_of_le hp hp.1.le le_rfl, mul_div_cancel_left₀ _ (sub_pos.2 hp.1).ne']
          ring
        show c z + (slide (-R) a (P (c z)) (Q (c z)) ((c z) 0) - (c z) 0) • u = _
        rw [this]
        simp only [Q, hSz, hTz, hcz0]
        simp [c, chart, u, hzt]
        module
      have hmem : (σ z.1.1 + τ z.1.1) = 0 ∨
          z.1.1 ∈ manifoldBoundary n M ∧ 0 ≤ σ z.1.1 + τ z.1.1 :=
        Or.inr ⟨hzb, add_nonneg (hσ0 _) (hτ0 _)⟩
      have : Ψ z = ⟨(z.1.1, σ z.1.1 + τ z.1.1), hmem⟩ := c.injOn hz' hz (hval.trans rfl)
      rw [this]
    · have hzA : z ∉ c.symm '' A := fun ⟨v, hv, hvz⟩ ↦ hz (hvz ▸ c.map_target (hAt hv))
      have hτz : τ z.1.1 = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hz (hτe hx)
      rw [hΨfix z hzA, hτz, add_zero, ← hzt]
  · by_cases hz : z.1.1 ∈ e.source
    · obtain ⟨hz', hc⟩ := hΨs z hz
      rw [mem_below_iff h e p₀ (fun x ↦ add_nonneg (hσ0 x) (hτ0 x)) hz',
        mem_below_iff h e p₀ hσ0 hz]
      show 0 ≤ c (Ψ z) 0 ∨ _ ↔ 0 ≤ c z 0 ∨ _
      rw [hc]
      show 0 ≤ g P Q (c z) 0 ∨ -(g P Q (c z) 0) ≤ edgeValue e _ (g P Q (c z)) ↔ _
      rw [hg0, show edgeValue e (fun x ↦ σ x + τ x) (g P Q (c z)) =
        edgeValue e σ (c z) + T (c z) by
          rw [show g P Q (c z) = c z + _ • u from rfl, edgeValue_add_smul]
          simp only [hTdef, edgeValue]; split_ifs <;> simp]
      by_cases hTz : T (c z) = 0
      · simp [P, Q, hTz, slide_self, c]
      obtain ⟨x, hx, hxe⟩ := hT _ hTz
      have hSσ : edgeValue e σ (c z) = S (c z) := by
        simp [hSdef, edgeValue, ← hxe, e.map_source (hτe hx), e.left_inv (hτe hx), hχ1 hx]
      rw [hSσ]
      have key := le_slide_iff (t := (c z) 0) (hP (c z)) (hQ (c z))
      have h1 : ∀ t, (0 ≤ t ∨ -t ≤ S (c z)) ↔ -S (c z) ≤ t := fun t ↦
        ⟨fun h' ↦ by rcases h' with h' | h' <;> linarith [hS0 (c z)],
          fun h' ↦ Or.inr (by linarith)⟩
      have h2 : ∀ t, (0 ≤ t ∨ -t ≤ S (c z) + T (c z)) ↔ -(S (c z) + T (c z)) ≤ t := fun t ↦
        ⟨fun h' ↦ by rcases h' with h' | h' <;> linarith [hS0 (c z), hT0 (c z)],
          fun h' ↦ Or.inr (by linarith)⟩
      rw [h1, h2]
      exact key
    · have hzA : z ∉ c.symm '' A := fun ⟨v, hv, hvz⟩ ↦ hz (hvz ▸ c.map_target (hAt hv))
      have hτz : τ z.1.1 = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hz (hτe hx)
      simp [below, hΨfix z hzA, hτz]

end Canon.OpenCollarExtension

end
