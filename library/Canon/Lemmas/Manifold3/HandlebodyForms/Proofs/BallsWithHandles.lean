/-
Three-manifolds made of balls and one-handles.
-/
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.SlabbedBody

/-!
# Balls with one-handles

A one-handle is a product of a disc and an interval.  Its two feet, the discs over the ends of the
interval, are attached to the spheres of balls.
-/

noncomputable section

open Set Metric Function Topology

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Handle : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {X : Type*} [TopologicalSpace X]

/-- A vector moved radially into the disc. -/
def clip (z : E2) : closedBall (0 : E2) 1 :=
  ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩

theorem continuous_clip : Continuous clip :=
  (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_id).subtype_mk _

theorem clip_of_norm_le {z : E2} (hz : ‖z‖ ≤ 1) : (clip z : E2) = z := by
  simp [clip, max_eq_left hz]

/-- The open foot of a handle on a ball consists of interior points. -/
theorem mem_manifoldInterior_of_foot (hX : Canon.IsTopologicalManifoldWithBoundary 3 X)
    {β : closedBall (0 : E3) 1 → X} (hβ : IsEmbedding β) {k : Handle → X} (hk : IsEmbedding k)
    (h1 : ∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧ β x = k (z, Canon.faceLevel true))
    (h2 : ∀ x w, β x = k w → |(w.2 : ℝ)| = 1) {z₀ : closedBall (0 : E2) 1}
    (hz₀ : ‖(z₀ : E2)‖ < 1) : k (z₀, Canon.faceLevel true) ∈ Canon.manifoldInterior 3 X := by
  choose q hq hqk using h1
  have hqc : Continuous q := hβ.continuous_iff.2 <| by
    rw [show β ∘ q = fun z => k (z, _) from funext hqk]
    exact hk.continuous.comp (by fun_prop)
  have hclip := continuous_clip
  let c : ℝ → ℝ := fun t => max 0 (min 1 ((3 - t) / 2))
  have hc0 : ∀ t, 0 ≤ c t := fun t => le_max_left _ _
  let r : E2 × ℝ → closedBall (0 : E3) 1 := fun p => ⟨c p.2 • (q (clip p.1) : E3), by
    rw [mem_closedBall_zero_iff, norm_smul, hq, mul_one, Real.norm_of_nonneg (hc0 _)]
    exact max_le zero_le_one (min_le_left _ _)⟩
  let f : E2 × ℝ → X := fun p =>
    if p.2 ≤ 1 then k (clip p.1, projIcc (-1) 1 (by norm_num) p.2) else β (r p)
  have hone : projIcc (-1 : ℝ) 1 (by norm_num) 1 = Canon.faceLevel true :=
    Subtype.ext (by simp [Canon.faceLevel, projIcc])
  have hf : Continuous f := by
    refine Continuous.if_le (hk.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
      continuous_snd continuous_const fun p hp => ?_
    rw [hp, hone, ← hqk]
    exact congrArg β (Subtype.ext (by simp only [r, c, hp]; norm_num))
  let L : E3 ≃L[ℝ] E2 × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let U : Set (E2 × ℝ) := {p | ‖p.1‖ < 1} ∩ Prod.snd ⁻¹' Ioo (-1 : ℝ) 3
  have hU : IsOpen U := (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hz : ∀ {p}, p ∈ U → (clip p.1 : E2) = p.1 := fun hp => clip_of_norm_le (le_of_lt hp.1)
  have hc : ∀ {t : ℝ}, 1 < t → t < 3 → c t = (3 - t) / 2 := fun {t} h h' => by
    rw [show c t = max 0 (min 1 ((3 - t) / 2)) from rfl, min_eq_right (by linarith),
      max_eq_right (by linarith)]
  have hr : ∀ p, ‖(r p : E3)‖ = c p.2 := fun p => by
    rw [show (r p : E3) = c p.2 • (q (clip p.1) : E3) from rfl, norm_smul, hq, mul_one,
      Real.norm_of_nonneg (hc0 _)]
  have hne : ∀ p ∈ U, ∀ p' ∈ U, p.2 ≤ 1 → 1 < p'.2 →
      k (clip p.1, projIcc (-1) 1 (by norm_num) p.2) ≠ β (r p') := fun p hp p' hp' h h' he => by
    have h3 := h2 _ _ he.symm
    have h4 : projIcc (-1 : ℝ) 1 (by norm_num) p.2 = Canon.faceLevel true := by
      rw [← hone]
      congr 1
      rw [projIcc_of_mem _ ⟨hp.2.1.le, h⟩] at h3
      rcases (abs_eq zero_le_one).1 h3 with h3 | h3
      exacts [h3, absurd h3 hp.2.1.ne']
    rw [h4, ← hqk] at he
    have h5 := hr p'
    rw [← hβ.injective he, hq, hc h' hp'.2.2] at h5
    linarith
  have hinj : InjOn f U := by
    intro p hp p' hp' he
    rcases le_or_gt p.2 1 with h | h <;> rcases le_or_gt p'.2 1 with h' | h'
    · rw [show f p = _ from if_pos h, show f p' = _ from if_pos h'] at he
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hk.injective he)
      rw [projIcc_of_mem _ ⟨hp.2.1.le, h⟩, projIcc_of_mem _ ⟨hp'.2.1.le, h'⟩] at e2
      exact Prod.ext (by rw [← hz hp, ← hz hp', e1]) (congrArg Subtype.val e2)
    · rw [show f p = _ from if_pos h, show f p' = _ from if_neg h'.not_ge] at he
      exact absurd he (hne p hp p' hp' h h')
    · rw [show f p = _ from if_neg h.not_ge, show f p' = _ from if_pos h'] at he
      exact absurd he.symm (hne p' hp' p hp h' h)
    · rw [show f p = _ from if_neg h.not_ge, show f p' = _ from if_neg h'.not_ge] at he
      have e1 := hβ.injective he
      have e2 : c p.2 = c p'.2 := by rw [← hr, ← hr, e1]
      have e3 : (q (clip p.1) : E3) = q (clip p'.1) := by
        have e4 : c p.2 • (q (clip p.1) : E3) = c p'.2 • (q (clip p'.1) : E3) :=
          congrArg Subtype.val e1
        rw [e2] at e4
        exact smul_right_injective _ (show c p'.2 ≠ 0 by
          rw [hc h' hp'.2.2]; linarith [hp'.2.2]) e4
      rw [hc h hp.2.2, hc h' hp'.2.2] at e2
      have e5 := hk.injective ((hqk _).symm.trans ((congrArg β (Subtype.ext e3)).trans (hqk _)))
      exact Prod.ext (by rw [← hz hp, ← hz hp', (Prod.mk_inj.1 e5).1]) (by linarith)
  have h := (Canon.isOpen_image_and_subset_manifoldInterior hX (hU.preimage L.continuous)
    (f := f ∘ L) (hf.comp L.continuous).continuousOn
    fun x hx y hy hxy => L.injective (hinj hx hy hxy)).2
  refine h ⟨L.symm (z₀, 1), ?_, ?_⟩
  · rw [mem_preimage, L.apply_symm_apply]
    exact ⟨hz₀, by norm_num⟩
  · rw [comp_apply, L.apply_symm_apply, show f (z₀, 1) = _ from if_pos le_rfl, hone]
    exact congrArg (fun z => k (z, _)) (Subtype.ext (clip_of_norm_le hz₀.le))

/-- The space `X` is made of the disjoint balls `b v` and of the disjoint one-handles `h e`, which
meet the balls in their feet alone, and these lie in the spheres of the balls. -/
structure IsBallsWithHandles {V E : Type*} (b : V → closedBall (0 : E3) 1 → X)
    (h : E → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → X) : Prop where
  /-- The balls are embedded. -/
  isEmbedding_ball : ∀ v, IsEmbedding (b v)
  /-- The handles are embedded. -/
  isEmbedding_handle : ∀ e, IsEmbedding (h e)
  /-- The balls are disjoint. -/
  disjoint_ball : Pairwise (Disjoint on fun v => range (b v))
  /-- The handles are disjoint. -/
  disjoint_handle : Pairwise (Disjoint on fun e => range (h e))
  /-- The feet of the handles lie in the spheres of the balls. -/
  exists_foot : ∀ e w, |(w.2 : ℝ)| = 1 →
    ∃ v, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧ b v x = h e w
  /-- Only the feet meet the balls. -/
  abs_eq_one : ∀ {v x e w}, b v x = h e w → |(w.2 : ℝ)| = 1
  /-- The balls and the handles are everything. -/
  cover : ∀ y, (∃ v x, b v x = y) ∨ ∃ e w, h e w = y

namespace IsBallsWithHandles

variable {V E : Type*} {b : V → closedBall (0 : E3) 1 → X}
  {h : E → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → X} (H : IsBallsWithHandles b h)

include H

theorem ball_inj {v v' : V} {x x' : closedBall (0 : E3) 1} (hx : b v x = b v' x') :
    v = v' ∧ x = x' := by
  obtain rfl : v = v' := by
    by_contra hne
    exact disjoint_left.1 (H.disjoint_ball hne) (mem_range_self x) (hx ▸ mem_range_self x')
  exact ⟨rfl, (H.isEmbedding_ball v).injective hx⟩

theorem handle_inj {e e' : E} {w w' : Handle} (hw : h e w = h e' w') : e = e' ∧ w = w' := by
  obtain rfl : e = e' := by
    by_contra hne
    exact disjoint_left.1 (H.disjoint_handle hne) (mem_range_self w) (hw ▸ mem_range_self w')
  exact ⟨rfl, (H.isEmbedding_handle e).injective hw⟩

/-- A point of a ball in a handle lies in the sphere. -/
theorem norm_eq_one {v : V} {x : closedBall (0 : E3) 1} {e : E} {w : Handle}
    (hx : b v x = h e w) : ‖(x : E3)‖ = 1 := by
  obtain ⟨v', x', hx', he⟩ := H.exists_foot e w (H.abs_eq_one hx)
  rw [(H.ball_inj (hx.trans he.symm)).2]
  exact hx'

/-- Without its feet a handle is open. -/
theorem isOpen_image [T2Space X] [Finite V] [Finite E] (e : E) :
    IsOpen (h e '' {w | |(w.2 : ℝ)| < 1}) := by
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have h1 : h e '' {w | |(w.2 : ℝ)| < 1} =
      ((⋃ v, range (b v)) ∪ ⋃ e' : {e' // e' ≠ e}, range (h e'))ᶜ := by
    ext y
    rw [mem_compl_iff, mem_union, mem_iUnion, mem_iUnion]
    constructor
    · rintro ⟨w, hw, rfl⟩ (⟨v, x, hx⟩ | ⟨e', w', hw'⟩)
      · exact hw.ne (H.abs_eq_one hx)
      · exact e'.2 (H.handle_inj hw').1
    · intro hy
      rw [not_or] at hy
      rcases H.cover y with ⟨v, x, rfl⟩ | ⟨e', w, rfl⟩
      · exact absurd ⟨v, x, rfl⟩ hy.1
      · obtain rfl : e' = e := by_contra fun hne => hy.2 ⟨⟨e', hne⟩, w, rfl⟩
        refine ⟨w, lt_of_le_of_ne (abs_le.2 w.2.2) fun hw => hy.1 ?_, rfl⟩
        obtain ⟨v, x, -, hx⟩ := H.exists_foot e' w hw
        exact ⟨v, x, hx⟩
  rw [h1]
  exact ((isClosed_iUnion_of_finite fun v => (isCompact_range
    (H.isEmbedding_ball v).continuous).isClosed).union (isClosed_iUnion_of_finite fun e' =>
      (isCompact_range (H.isEmbedding_handle _).continuous).isClosed)).isOpen_compl

/-- The boundary of the manifold meets a handle over the circle. -/
theorem mem_manifoldBoundary_iff [Subsingleton V] [Finite E]
    (hX : Canon.IsTopologicalManifoldWithBoundary 3 X) (e : E) (w : Handle) :
    h e w ∈ Canon.manifoldBoundary 3 X ↔ ‖(w.1 : E2)‖ = 1 := by
  have := hX.t2Space
  let ρ := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let i : ℝ → Icc (-1 : ℝ) 1 := fun t => ⟨ρ t, Ioo_subset_Icc_self (ρ t).2⟩
  have hi : IsEmbedding i := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
    (IsEmbedding.subtypeVal.comp ρ.isEmbedding :)
  let j : closedBall (0 : E2) 1 × ℝ → Handle := Prod.map id i
  have hj : IsEmbedding j := IsEmbedding.id.prodMap hi
  have hjr : range j = {w | |(w.2 : ℝ)| < 1} := by
    ext w
    refine ⟨fun ⟨p, hp⟩ => hp ▸ abs_lt.2 (ρ p.2).2, fun hw => ?_⟩
    obtain ⟨t, ht⟩ := ρ.surjective ⟨w.2, abs_lt.1 hw⟩
    exact ⟨(w.1, t), Prod.ext rfl (Subtype.ext (congrArg Subtype.val ht :))⟩
  have hg : IsOpenEmbedding (h e ∘ j) := ⟨(H.isEmbedding_handle e).comp hj, by
    rw [range_comp, hjr]
    exact H.isOpen_image e⟩
  have key : ∀ w : Handle, |(w.2 : ℝ)| < 1 →
      (h e w ∈ Canon.manifoldBoundary 3 X ↔ ‖(w.1 : E2)‖ = 1) := fun w hw => by
    obtain ⟨p, rfl⟩ := hjr.ge hw
    have : Nonempty (closedBall (0 : E2) 1 × ℝ) := ⟨p⟩
    show _ ↔ ‖(p.1 : E2)‖ = 1
    rw [← Canon.mem_manifoldBoundary_closedBall_iff,
      ← Canon.isTopologicalManifoldWithBoundary_closedBall.mem_manifoldBoundary_prod_real_iff,
      Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (hg.toOpenPartialHomeomorph _)
        (mem_univ p)]
    rfl
  rcases (abs_le.2 w.2.2).lt_or_eq with hw | hw
  · exact key w hw
  obtain ⟨s, hs⟩ := Canon.exists_eq_faceLevel hw
  refine ⟨fun hb => ?_, fun hz => ?_⟩
  · -- near a point of the open foot the ball continues the handle
    by_contra hne
    have hlt := (mem_closedBall_zero_iff.1 w.1.2).lt_of_ne hne
    obtain ⟨v, -⟩ := H.exists_foot e w hw
    let m : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t => ⟨(Canon.faceLevel s : ℝ) * t, abs_le.1 (by
      rw [abs_mul, Canon.abs_faceLevel, one_mul]
      exact abs_le.2 t.2)⟩
    have hm : ∀ t, m (m t) = t := fun t => Subtype.ext (by
      simp only [m, ← mul_assoc, Canon.faceLevel_mul_self, one_mul])
    have hmc : Continuous m := by fun_prop
    have hm1 : m (Canon.faceLevel true) = Canon.faceLevel s :=
      Subtype.ext (by simp [m, Canon.faceLevel])
    have hms : ∀ t, |(m t : ℝ)| = |(t : ℝ)| := fun t => by
      simp only [m, abs_mul, Canon.abs_faceLevel, one_mul]
    let μ : Icc (-1 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1 := ⟨⟨m, m, hm, hm⟩, hmc, hmc⟩
    have hint := mem_manifoldInterior_of_foot hX (H.isEmbedding_ball v)
      ((H.isEmbedding_handle e).comp ((Homeomorph.refl _).prodCongr μ).isEmbedding) (z₀ := w.1)
      (fun z => by
        obtain ⟨v', x, hx, he⟩ := H.exists_foot e (z, Canon.faceLevel s) (Canon.abs_faceLevel s)
        obtain rfl := Subsingleton.elim v v'
        exact ⟨x, hx, he.trans (congrArg (fun t => h e (z, t)) hm1.symm)⟩)
      (fun x w hx => (hms w.2).symm.trans (H.abs_eq_one hx)) hlt
    refine hb ?_
    convert hint using 1
    exact congrArg (h e) (Prod.ext rfl (hs.trans hm1.symm))
  · -- the circle of the foot is approached from the handle
    let c : ℝ → Handle := fun t => (w.1, projIcc (-1) 1 (by norm_num) (t * (w.2 : ℝ)))
    have hc : Continuous c := by fun_prop
    have hc1 : c 1 = w := Prod.ext rfl (by simp [c])
    have hct : ∀ t ∈ Ioo (0 : ℝ) 1, |((c t).2 : ℝ)| < 1 := fun t ht => by
      have h1 : |t * (w.2 : ℝ)| < 1 := by
        rw [abs_mul, hw, mul_one, abs_of_pos ht.1]
        exact ht.2
      simpa only [c, projIcc_of_mem _ (abs_le.1 h1.le)] using h1
    rw [← hc1]
    refine Canon.isClosed_manifoldBoundary.mem_of_tendsto (b := 𝓝[<] 1)
      ((((H.isEmbedding_handle e).continuous.comp hc).tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact (key _ (hct t ht)).2 hz

/-- The space is compact. -/
theorem compactSpace [Finite V] [Finite E] : CompactSpace X := by
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have h1 : (⋃ v, range (b v)) ∪ ⋃ e, range (h e) = univ := eq_univ_of_forall fun y =>
    (H.cover y).imp (fun ⟨v, x, hx⟩ => mem_iUnion.2 ⟨v, x, hx⟩)
      fun ⟨e, w, hw⟩ => mem_iUnion.2 ⟨e, w, hw⟩
  exact ⟨h1 ▸ (isCompact_iUnion fun v => isCompact_range (H.isEmbedding_ball v).continuous).union
    (isCompact_iUnion fun e => isCompact_range (H.isEmbedding_handle e).continuous)⟩

/-- **One ball with `g` one-handles is the handlebody of genus `g`**, if it is orientable. -/
theorem nonempty_homeomorph_handlebody_of_subsingleton [Subsingleton V] [Finite E]
    (hX : Canon.IsOrientableManifold 3 X) (v : V) :
    Nonempty (X ≃ₜ handlebody (Nat.card E)) := by
  have := hX.1.t2Space
  have := H.compactSpace
  let σ := (Finite.equivFin E).symm
  let u := Homeomorph.Set.univ X
  have hs : Canon.SlabsInBody (fun i => h (σ i)) univ (Canon.manifoldBoundary 3 X) :=
    { isManifold := hX.1.of_isOpenEmbedding u.isOpenEmbedding
      isCompact := isCompact_univ
      boundary_eq := Canon.image_manifoldBoundary u
      isEmbedding := fun i => H.isEmbedding_handle _
      range_subset := fun i => subset_univ _
      mem_iff := fun i w => H.mem_manifoldBoundary_iff hX.1 _ w
      disjoint := fun i j hij => H.disjoint_handle (σ.injective.ne hij) }
  have hc : Canon.slabComplement (fun i => h (σ i)) univ = range (b v) := by
    ext y
    refine ⟨fun ⟨_, hy⟩ => ?_, ?_⟩
    · rcases H.cover y with ⟨v', x, rfl⟩ | ⟨e, w, rfl⟩
      · exact ⟨x, by rw [Subsingleton.elim v v']⟩
      · obtain ⟨v', x, -, hx⟩ := H.exists_foot e w <| (abs_le.2 w.2.2).eq_of_not_lt fun hw =>
          hy (mem_iUnion.2 ⟨σ.symm e, w, hw, by simp⟩)
        exact ⟨x, by rw [Subsingleton.elim v v', hx]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨trivial, fun hy => ?_⟩
      obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hy
      exact (show |(w.2 : ℝ)| < 1 from hw).ne (H.abs_eq_one he.symm)
  have ho : Canon.IsOrientableManifold 3 (univ : Set X) :=
    Published2.Links.Manifold.isOrientableManifold_of_homeomorph u.symm hX
  obtain ⟨Φ, -⟩ := exists_homeomorph_handlebody_of_slabs hs ho
    ((Homeomorph.setCongr hc).trans (H.isEmbedding_ball v).toHomeomorph.symm)
  exact ⟨u.symm.trans Φ⟩

end IsBallsWithHandles

end Manifold3
