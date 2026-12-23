/-
The directions of the fields that follow a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinGuide

/-!
# Directions of guided fields

In the set in which nothing moves, the surface of a holomorphic disc consists of parts of the axes
of the handles. The moving field that follows the disc has zeros there only, so its direction is
that of a unit field on the whole manifold, which comes to rest at both ends.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eq_of_mem`: the surface in this set.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isFilled`: the moving unit field.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The length of the field. -/
private theorem ExactField.IsFilled.sqrt_dotProduct_self {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {V : Set M} {n : M → Fin 3 → ℝ}
    {m : M → ℝ} (h : G.IsFilled V n m) (x : M) : √((m x • n x) ⬝ᵥ (m x • n x)) = m x := by
  rw [smul_dotProduct, dotProduct_smul, h.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one,
    Real.sqrt_mul_self (h.pos x).le]

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ X) {κ' r r' : ℝ}
  {V : Set M} {U : Set S} (hV : N.IsOutside κ' η r r' V U)

include h

/-- Behind the pages a guided field is nearly as long as the lines. -/
private theorem IsGuided.le_dotProduct_self (j : Fin g ⊕ Fin g) (s : ℝ) {p : ℂ × ℝ}
    (hp : p ∈ N.strip η j) :
    (15 / 16) ^ 2 ≤ (G s).field (N.line j p) ⬝ᵥ (G s).field (N.line j p) := by
  have hν := h.im_turn_pos j p hp
  rw [(h.isLineMap j p hp).dotProduct_eq_turnSq (h.frame_eq s)
    (by cases j <;> simp [zeroSign]) hν (h.vector_field j s p hp), turnSq_eq hν.ne']
  have h1 := (h.isGuide j).stripNorm_sub_le s p hp
  have h2 : |(X j (s, p)).2 - 1| ≤ 1 / 16 := le_trans (le_add_of_nonneg_left (by positivity)) h1
  have h3 : 15 / 16 ≤ (X j (s, p)).2 := by linarith [(abs_le.1 h2).1]
  refine (pow_le_pow_left₀ (by norm_num) h3 2).trans (le_add_of_nonneg_left ?_)
  positivity

include hV

/-- Outside the pages the one-forms of a guided field do not move. -/
private theorem IsGuided.form_eq_of_mem (s : ℝ) {x : M} (hx : x ∈ V) : (G s).form x = N.form x :=
  h.form_eq s x fun j p hp ht hpx => hV.line_notMem j p
    ⟨by linarith [hp.1.1, ht.1], ht.2.le⟩ hp.2.le (hpx ▸ subset_closure hx)

/-- Outside the pages a guided field does not move. -/
private theorem IsGuided.field_eq_of_mem (s : ℝ) {x : M} (hx : x ∈ V) :
    (G s).field x = N.field x :=
  ExactField.field_eq_of_eventually
    (mem_of_superset (hV.isOpen.mem_nhds hx) fun _ hy => h.form_eq_of_mem hV s hy)
    fun k => by rw [h.frame_eq s]

/-- Outside the pages, and on lines that the disc does not meet, a field that follows a disc does
not move, and the surface of the disc consists of the axes of the handles. -/
theorem IsGuided.eq_of_mem_of_notMem (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hr' : r' ≤ H.radius 0) (hB : H.radius 1 + 1 ≤ B)
    (hq : ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ), p ∉ U)
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → P j z ∉ U) (s : ℝ) (x : M) (hx : x ∈ V) :
    (G s).form x = N.form x ∧ (G s).field x = N.field x ∧
      ((s, x) ∈ N.surface q ξ ↔ ∃ j, ∃ t ∈ Ico 0 r', N.handle j (spacePoint (t, 0)) = x) := by
  refine ⟨h.form_eq_of_mem hV s hx, h.field_eq_of_mem hV s hx, ?_, ?_⟩
  swap
  · rintro ⟨j, t, ht, rfl⟩
    exact .inr ⟨j, t, ⟨ht.1, ht.2.le.trans hr'⟩, rfl⟩
  have hR := H.strictMono_radius one_pos
  have h1 (j : Fin g ⊕ Fin g) (t : ℝ) (ht : t ≤ H.radius 1)
      (htx : N.handle j (spacePoint (t, 0)) = x) : t < r' :=
    not_le.1 fun h1 => hV.axis_notMem j t ⟨h1, ht⟩ (htx ▸ subset_closure hx)
  have h2 (y : S × ℝ) (hy : y ∈ F.page.source) (hyx : F.page y = x) (hyU : y.1 ∉ U) :
      y.2 ∉ Icc (1 + ε - μ / 32) (2 - ε + μ / 32) := fun ht => by
    obtain ⟨q', hq', hqU, hqx⟩ := hV.exists_page_eq x (subset_closure hx) _
      (hyx ▸ F.winding_page y hy) (by simpa using ht)
    exact hyU (F.page.injOn hq' hy (hqx.trans hyx.symm) ▸ hqU)
  rintro ((⟨ζ, hζ, p, hpq, hp, hpx⟩ | ⟨j, t, ht, hpx⟩) | ⟨j, t, ht, hpx⟩)
  · exact absurd ⟨by linarith [hζ.2], by linarith [hζ.1]⟩ (h2 (p, 2 - ζ.re)
      (PlugField.mem_page_source_of_mem_Ioo hp
        ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩) (congrArg Prod.snd hpx)
        (hq ζ hζ p hpq))
  · exfalso
    obtain ⟨h3, h4⟩ := h.curve_mem j hμ s ht
    rcases le_or_gt (μ / 32) t with ht1 | ht1
    · rcases le_or_gt t (N.delay j - μ) with ht2 | ht2
      · exact hV.line_notMem j (_, t) ⟨ht1, ht2⟩ h3.le
          (subset_closure (Eq.mpr (congrArg (· ∈ V) hpx) hx))
      · have h5 : N.line j (ξ j (s, t), t) = x := hpx
        rw [(h.isGuide j).curve_eq_zero s t ⟨ht2.le, ht.2⟩,
          N.line_eq_axis j hμ (by linarith) ⟨ht2.le, ht.2⟩] at h5
        have h6 : 0 < (N.delay j - t) / μ := div_pos (sub_pos.2 ht.2) hμ
        have h7 : (N.delay j - t) / μ ≤ 1 := (div_le_one hμ).2 (by linarith)
        exact (h1 j _ (H.strictMono_radius.monotone h7) h5).not_ge
          (hr'.trans (H.strictMono_radius h6).le)
    · have h5 : |(ξ j (s, t)).im| < δ := h4.2.trans_le (mul_le_of_le_one_right hδ.le
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) hμ.le)))
      have h6 : t ∈ Ioo (-δ) (μ / 16) := ⟨by linarith [ht.1], by linarith⟩
      refine h2 _ (N.page_mem j _ t h5 h6) ((N.line_eq_page j _ t h5 h6).symm.trans hpx)
        (hP j _ h5) ?_
      have h7 := ht.1
      have h8 := hε.2
      cases j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] <;> constructor <;> linarith
  · exact ⟨j, t, ⟨ht.1, h1 j t (ht.2.trans hR.le) hpx⟩, hpx⟩

omit hV in
/-- **Outside the pages** a field that follows a disc does not move, and the surface of the disc
consists of the axes of the handles. -/
theorem IsGuided.eq_of_mem (hV : N.IsOutside κ' η r r' V) (hμ : 0 < μ) (hδ : 0 < δ)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hr' : r' ≤ H.radius 0) (hB : H.radius 1 + 1 ≤ B) (s : ℝ) (x : M)
    (hx : x ∈ V) :
    (G s).form x = N.form x ∧ (G s).field x = N.field x ∧
      ((s, x) ∈ N.surface q ξ ↔ ∃ j, ∃ t ∈ Ico 0 r', N.handle j (spacePoint (t, 0)) = x) :=
  h.eq_of_mem_of_notMem hV hμ hδ hε hr' hB (fun _ _ p _ => notMem_empty p)
    (fun _ _ _ => notMem_empty _) s x hx

/-- **The moving unit field**: a field that follows a disc is a positive multiple of a unit field
that comes to rest at both ends. -/
theorem IsGuided.exists_isFilled [T2Space M] [CompactSpace M] {A' : Set M} {G₁ G₂ : ExactField o}
    (hG : IsMovingField G A' G₁ G₂) {V₀ : Set M} {n : M → Fin 3 → ℝ} {m : M → ℝ}
    (hn : N.IsFilled V₀ n m) (hV₀ : V₀ ⊆ V) :
    ∃ (v : ℝ → M → Fin 3 → ℝ) (l : ℝ → M → ℝ), IsSteady N.frame v ∧ IsSteady N.frame l ∧
      (∃ c > 0, ∀ t x, c ≤ l t x) ∧ (∀ t, (G t).IsFilled V₀ (v t) (l t)) ∧
      (∀ t, ∀ x ∈ V, v t x = n x ∧ l t x = m x) ∧
      (∀ v₁ l₁, G₁.IsFilled V₀ v₁ l₁ → (∀ x ∈ V, v₁ x = n x) →
        ∀ x, Tendsto (fun t => v t x) atBot (𝓝 (v₁ x))) ∧
      ∀ v₂ l₂, G₂.IsFilled V₀ v₂ l₂ → (∀ x ∈ V, v₂ x = n x) →
        ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (v₂ x)) := by
  obtain ⟨hGs, hGl⟩ := hG.isSteady
  rw [show G₁.frame = N.frame from (hG.frame_eq 0).symm.trans (h.frame_eq 0)] at hGs
  -- a field without zeros
  let u (t : ℝ) (x : M) : Fin 3 → ℝ := (G t).field x + (m x • n x - N.field x)
  have hu : IsSteady N.frame u := hGs.add N.isFrame
    (.const N.isFrame ((hn.contMDiff_length.smul hn.contMDiff_unit).sub N.contMDiff))
  have hu1 (t : ℝ) {x : M} (hx : x ∈ V) : u t x = m x • n x := by
    simp only [u, h.field_eq_of_mem hV t hx, add_sub_cancel]
  have hu2 (t : ℝ) {x : M} (hx : x ∉ V₀) : u t x = (G t).field x := by
    simp only [u, hn.field_eq x hx, sub_self, add_zero]
  have hd : ContDiff ℝ ∞ fun v : Fin 3 → ℝ => v ⬝ᵥ v := by
    simp only [dotProduct]
    fun_prop
  obtain ⟨k, hk, hkm⟩ := isCompact_univ.exists_forall_le'
    hn.contMDiff_length.continuous.continuousOn fun x _ => hn.pos x
  have hk0 : 0 < min k (15 / 16) := lt_min hk (by norm_num)
  have hku (t : ℝ) (x : M) : min k (15 / 16) ≤ √(u t x ⬝ᵥ u t x) := by
    have h1 (h1 : u t x = m x • n x) : min k (15 / 16) ≤ √(u t x ⬝ᵥ u t x) := by
      rw [h1, hn.sqrt_dotProduct_self]
      exact (min_le_left _ _).trans (hkm x trivial)
    by_cases hx : x ∈ V
    · exact h1 (hu1 t hx)
    have hx0 : x ∉ V₀ := fun h2 => hx (hV₀ h2)
    by_cases hxE : x ∈ closure {y | ∃ j, ∃ p ∈ N.strip η j, N.line j p = y}
    · rw [hu2 t hx0]
      refine (min_le_right _ _).trans (Real.le_sqrt_of_sq_le ?_)
      refine closure_minimal ?_ (isClosed_le (f := fun _ => (15 / 16 : ℝ) ^ 2) continuous_const
        (hd.continuous.comp (G t).contMDiff.continuous)) hxE
      rintro _ ⟨j, p, hp, rfl⟩
      exact h.le_dotProduct_self j t hp
    · refine h1 ?_
      rw [hu2 t hx0, ← hn.field_eq x hx0]
      refine ExactField.field_eq_of_eventually ?_ fun k => by rw [h.frame_eq t]
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxE] with y hy
      exact h.form_eq t y fun j p hp _ hpy => hy (subset_closure ⟨j, p, hp, hpy⟩)
  -- its length and its direction are smooth functions of it
  obtain ⟨C, hC⟩ := hu.exists_norm_le []
  set O : Set (Fin 3 → ℝ) := {v | 0 < v ⬝ᵥ v}
  have hO : IsOpen O := isOpen_lt continuous_const hd.continuous
  have hK : IsCompact (closedBall (0 : Fin 3 → ℝ) C ∩ {v | min k (15 / 16) ≤ √(v ⬝ᵥ v)}) :=
    (isCompact_closedBall 0 C).inter_right (isClosed_le continuous_const hd.continuous.sqrt)
  have hKO : closedBall (0 : Fin 3 → ℝ) C ∩ {v | min k (15 / 16) ≤ √(v ⬝ᵥ v)} ⊆ O := fun v hv =>
    Real.sqrt_pos.1 (hk0.trans_le hv.2)
  have huK (t : ℝ) (x : M) :
      u t x ∈ closedBall (0 : Fin 3 → ℝ) C ∩ {v | min k (15 / 16) ≤ √(v ⬝ᵥ v)} :=
    ⟨mem_closedBall_zero_iff.2 (hC t x), hku t x⟩
  have hl : ContDiffOn ℝ ∞ (fun v : Fin 3 → ℝ => √(v ⬝ᵥ v)) O :=
    hd.contDiffOn.sqrt fun v hv => (show 0 < v ⬝ᵥ v from hv).ne'
  have hv : ContDiffOn ℝ ∞ (fun v : Fin 3 → ℝ => (√(v ⬝ᵥ v))⁻¹ • v) O :=
    (hl.inv fun v hv => (Real.sqrt_pos.2 hv).ne').smul contDiffOn_id
  have hus := hu.comp N.isFrame hO hv hK hKO huK
  have hls := hu.comp N.isFrame hO hl hK hKO huK
  have hlim {l : Filter ℝ} {G' : ExactField o}
      (hl : ∀ x, Tendsto (fun t => (G t).field x) l (𝓝 (G'.field x))) (v₁ : M → Fin 3 → ℝ)
      (l₁ : M → ℝ) (h1 : G'.IsFilled V₀ v₁ l₁) (h2 : ∀ x ∈ V, v₁ x = n x) (x : M) :
      Tendsto (fun t => (√(u t x ⬝ᵥ u t x))⁻¹ • u t x) l (𝓝 (v₁ x)) := by
    by_cases hx : x ∈ V
    · simp only [hu1 _ hx, hn.sqrt_dotProduct_self, inv_smul_smul₀ (hn.pos x).ne', h2 x hx]
      exact tendsto_const_nhds
    have hx0 : x ∉ V₀ := fun h3 => hx (hV₀ h3)
    have h3 := h1.sqrt_dotProduct_self x
    have h4 : l₁ x • v₁ x ∈ O := Real.sqrt_pos.1 (h3.symm ▸ h1.pos x)
    have h5 := (hv.contDiffAt (hO.mem_nhds h4)).continuousAt.tendsto
    rw [h3, inv_smul_smul₀ (h1.pos x).ne', ← h1.field_eq x hx0] at h5
    simp only [hu2 _ hx0]
    exact h5.comp (hl x)
  refine ⟨_, _, hus, hls, ⟨_, hk0, hku⟩, fun t => ?_, fun t x hx => ?_,
    hlim fun x => (hGl x).1, hlim fun x => (hGl x).2⟩
  · have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun x : M => (t, x) :=
      contMDiff_const.prodMk contMDiff_id
    have h2 (x : M) := hk0.trans_le (hku t x)
    refine ⟨hn.isClosed, hus.contMDiff.comp h1, hls.contMDiff.comp h1, fun x => ?_, h2,
      fun x hx => ?_⟩
    · have h3 := Real.sqrt_pos.1 (h2 x)
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt h3.le, inv_mul_cancel₀ h3.ne']
    · rw [smul_inv_smul₀ (h2 x).ne', hu2 t hx]
  · rw [hu1 t hx, hn.sqrt_dotProduct_self, inv_smul_smul₀ (hn.pos x).ne']
    exact ⟨rfl, rfl⟩

end AlignedField

end SeibergWitten.HeegaardPlug
