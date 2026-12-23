import Canon.Other.Proofs.Lemmas.Manifold.OpenPush
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocalAtTarget

/-!
# The height of the trace of a surgery sphere and the signs of the marks

The trace of a surgery sphere in the complement of the knot is the zero set of the collar
coordinate on an open set, and it is locally connected. At each mark the core of the new solid
torus crosses the sphere with a sign, and so does every meridian of the knot.

## Main definitions

* `Canon.PropertyR.SurgerySphere.collarDomain`, `Canon.PropertyR.SurgerySphere.collarHeight`
* `Canon.PropertyR.SurgerySphere.markSign`

## Main results

* `Canon.PropertyR.SurgerySphere.eventually_meridian_sign`
* `Canon.PropertyR.SurgerySphere.locallyConnectedSpace_planar`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- Where the collar of the sphere is seen in the complement of the knot. -/
def collarDomain : Set SphereThree := (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' range S.collar

/-- The height in the collar of the sphere, zero off the collar. -/
def collarHeight (x : SphereThree) : ℝ := Function.extend S.collar Prod.snd 0 (S.map x)

theorem collarHeight_eq {x : SphereThree} {q} (h : S.map x = S.collar q) :
    S.collarHeight x = q.2 := by
  rw [collarHeight, h, S.collar_isOpenEmbedding.injective.extend_apply]

theorem isOpen_collarDomain : IsOpen S.collarDomain := by
  have := S.gluing.contMDiffOn.continuousOn
  rw [iUnion_const] at this
  exact this.isOpen_inter_preimage S.isOpen_compl_core S.collar_isOpenEmbedding.isOpen_range

theorem continuousOn_collarHeight : ContinuousOn S.collarHeight S.collarDomain := by
  have hmap := S.gluing.contMDiffOn.continuousOn
  rw [iUnion_const] at hmap
  rintro x ⟨hx, q, hq⟩
  have hh : ContinuousAt (Function.extend S.collar Prod.snd 0) (S.map x) := by
    rw [← hq, S.collar_isOpenEmbedding.continuousAt_iff.symm]
    rw [Function.extend_comp S.collar_isOpenEmbedding.injective]
    exact continuous_snd.continuousAt
  exact (hh.comp (hmap.continuousAt (S.isOpen_compl_core.mem_nhds hx))).continuousWithinAt

/-- The trace is the zero set of the height. -/
theorem planar_eq : S.planar = S.collarDomain ∩ S.collarHeight ⁻¹' {0} := by
  ext x
  constructor
  · rintro ⟨hx, u, hu⟩
    exact ⟨⟨hx, _, hu⟩, S.collarHeight_eq hu.symm⟩
  · rintro ⟨⟨hx, ⟨u, t⟩, ht⟩, h0⟩
    obtain rfl : t = 0 := (S.collarHeight_eq ht.symm).symm.trans h0
    exact ⟨hx, u, ht⟩

/-- The trace is closed off the knot. -/
theorem isClosed_planar_union : IsClosed (S.planar ∪ coreCircle S.tube) := by
  have hcl : IsClosed S.carrier :=
    (isCompact_range (S.collar_isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
  have hmap := S.gluing.contMDiffOn.continuousOn
  rw [iUnion_const] at hmap
  have : (S.planar ∪ coreCircle S.tube)ᶜ = (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' S.carrierᶜ := by
    ext x
    simp only [planar, mem_compl_iff, mem_union, mem_inter_iff, mem_preimage]
    tauto
  rw [← isOpen_compl_iff, this]
  exact hmap.isOpen_inter_preimage S.isOpen_compl_core hcl.isOpen_compl

/-- The trace is an open piece of the sphere, so it is locally connected. -/
theorem locallyConnectedSpace_planar : LocallyConnectedSpace S.planar := by
  have : LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hsub : S.collarDomain ⊆ (⋃ _ : Unit, coreCircle S.tube)ᶜ := fun x hx => by
    rw [iUnion_const]; exact hx.1
  have hdom : IsOpenEmbedding (Set.inclusion hsub) :=
    IsOpenEmbedding.inclusion _ (S.isOpen_collarDomain.preimage continuous_subtype_val)
  choose g hg using fun x : S.collarDomain => x.2.2
  have hgo : IsOpenEmbedding g :=
    IsOpenEmbedding.of_comp g S.collar_isOpenEmbedding (by
      rw [show S.collar ∘ g = _ from funext hg]
      exact S.gluing.isOpenPush.isOpenEmbedding.comp hdom)
  -- the trace is the preimage of the level zero, a copy of the sphere
  let Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := univ ×ˢ {0}
  have hZ : LocallyConnectedSpace Z :=
    ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))
      |>.trans (Homeomorph.prodUnique _ _)).locallyConnectedSpace
  have hmem : ∀ x : S.collarDomain, (x : SphereThree) ∈ S.planar ↔ g x ∈ Z := fun x => by
    have hh := S.collarHeight_eq (hg x).symm
    simp only [S.planar_eq, Z, mem_inter_iff, x.2, true_and, mem_preimage, mem_prod, mem_univ,
      mem_singleton_iff, hh]
  have hres := hgo.restrictPreimage Z
  have := hres.isOpen_range.locallyConnectedSpace
  have hpre : LocallyConnectedSpace (g ⁻¹' Z) := hres.isEmbedding.toHomeomorph.locallyConnectedSpace
  have h : Subtype.val '' (g ⁻¹' Z) = S.planar := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem y).2 hy
    · intro hx
      exact ⟨⟨x, (S.planar_eq.subset hx).1⟩, (hmem _).1 hx, rfl⟩
  exact (((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr h)).symm).locallyConnectedSpace

/-- The height along the new core near a mark, by a nearby angle, and whether it is positive. -/
private def corePositive (u : Circle) : Prop :=
  ∀ᶠ θ in 𝓝[>] Complex.arg u, 0 < Function.extend S.collar Prod.snd 0 (S.newTube (Circle.exp θ, 0))

open Classical in
/-- The sign with which the new core crosses the sphere at a mark, in the direction of growing
angle. -/
def markSign (u : Circle) : ℤˣ := if S.corePositive u then 1 else -1

/-- A local box at a mark: beside the mark the height has constant and opposite signs. -/
private theorem exists_box {u : Circle} (hu : u ∈ S.marks) {a : ℝ} (ha : Circle.exp a = u)
    (w₀ : ℂ) : ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ e : ℤˣ, ∀ θ ∈ Ioo (a - ε) (a + ε),
      ∀ w ∈ ball w₀ ρ, S.newTube (Circle.exp θ, w) ∈ range S.collar ∧
        (0 < Function.extend S.collar Prod.snd 0 (S.newTube (Circle.exp θ, w)) ↔
          0 < ((e : ℤ) : ℝ) * (θ - a)) := by
  classical
  let F : ℝ × ℂ → S.surgered.carrier := fun p => S.newTube (Circle.exp p.1, p.2)
  let h : ℝ × ℂ → ℝ := fun p => Function.extend S.collar Prod.snd 0 (F p)
  have hexp : IsLocalHomeomorph fun p : ℝ × ℂ => (Circle.exp p.1, p.2) := fun p => by
    obtain ⟨Q, hQ, hQe⟩ := isLocalHomeomorph_circleExp p.1
    exact ⟨Q.prod (OpenPartialHomeomorph.refl ℂ), ⟨hQ, mem_univ _⟩, by rw [hQe]; rfl⟩
  have hF : IsLocalHomeomorph F :=
    (S.gluing.newTube_isOpenEmbedding ()).isLocalHomeomorph.comp hexp
  have hon : ∀ w, F (a, w) ∈ S.carrier := fun w => by
    simp only [F, ha]; exact (S.newTube_mem_iff u w).2 hu
  obtain ⟨x₀, hx₀⟩ := hon w₀
  -- a box on which the map is an embedding into the collar and misses the other marks
  have hopen : IsOpen (F ⁻¹' range S.collar) :=
    S.collar_isOpenEmbedding.isOpen_range.preimage hF.continuous
  obtain ⟨P, hP, hPF⟩ := hF (a, w₀)
  have hother : ∀ᶠ θ in 𝓝 a, Circle.exp θ ∈ S.marks → θ = a := by
    have h1 : ∀ᶠ θ in 𝓝 a, Circle.exp θ ∈ S.marks → Circle.exp θ = u := by
      filter_upwards [Circle.exp.continuous.continuousAt.eventually
        (((S.marks.erase u).finite_toSet.isClosed.isOpen_compl).mem_nhds
          (show Circle.exp a ∉ (↑(S.marks.erase u) : Set Circle) by simp [ha]))] with θ hθ hm
      by_contra hne
      exact hθ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hm⟩))
    obtain ⟨Q, hQ, hQe⟩ := isLocalHomeomorph_circleExp a
    filter_upwards [h1, Q.open_source.mem_nhds hQ] with θ hθ hQθ hm
    exact Q.injOn hQθ hQ (hQe ▸ (hθ hm).trans ha.symm)
  have hev : ∀ᶠ p in 𝓝 (a, w₀), p ∈ P.source ∩ F ⁻¹' range S.collar :=
    (P.open_source.inter hopen).mem_nhds ⟨hP, (x₀, 0), hx₀⟩
  obtain ⟨ε, hε, hbox⟩ := Metric.eventually_nhds_iff.1
    (hev.and ((continuous_fst.tendsto (a, w₀)).eventually hother))
  refine ⟨ε, hε, ε, hε, ?_⟩
  let B : Set (ℝ × ℂ) := Ioo (a - ε) (a + ε) ×ˢ ball w₀ ε
  have hB : ∀ p ∈ B, (p ∈ P.source ∩ F ⁻¹' range S.collar) ∧
      (Circle.exp p.1 ∈ S.marks → p.1 = a) := fun p hp => hbox <| by
    show dist p (a, w₀) < ε
    rw [Prod.dist_eq]
    refine max_lt ?_ (mem_ball.1 hp.2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2]
  have hzero : ∀ p ∈ B, h p = 0 → p.1 = a := fun p hp h0 => by
    obtain ⟨⟨x, t⟩, hq⟩ := (hB p hp).1.2
    have ht : t = 0 := by
      simpa [h, ← hq, S.collar_isOpenEmbedding.injective.extend_apply] using h0
    exact (hB p hp).2 ((S.newTube_mem_iff _ p.2).1 ⟨x, ht ▸ hq⟩)
  have hcont : ContinuousOn h B := fun p hp => by
    obtain ⟨q, hq⟩ := (hB p hp).1.2
    show ContinuousWithinAt (Function.extend S.collar Prod.snd 0 ∘ F) B p
    refine (ContinuousAt.comp ?_ hF.continuous.continuousAt).continuousWithinAt
    rw [← hq, S.collar_isOpenEmbedding.continuousAt_iff.symm,
      Function.extend_comp S.collar_isOpenEmbedding.injective]
    exact continuous_snd.continuousAt
  have hsign : ∀ D ⊆ B, IsPreconnected D → a ∉ Prod.fst '' D →
      (∀ p ∈ D, 0 < h p) ∨ ∀ p ∈ D, h p < 0 := fun D hD hpre haD => by
    by_contra! hno
    obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hno
    obtain ⟨r, hr, hr0⟩ := hpre.intermediate_value hp hq (hcont.mono hD)
      (show (0 : ℝ) ∈ Icc (h p) (h q) from ⟨hp', hq'⟩)
    exact haD ⟨r, hr, hzero r (hD hr) hr0⟩
  have hr := hsign (Ioo a (a + ε) ×ˢ ball w₀ ε) (prod_mono (Ioo_subset_Ioo (by linarith) le_rfl)
    subset_rfl) (isPreconnected_Ioo.prod (convex_ball _ _).isPreconnected)
    (fun ⟨p, hp, e⟩ => (hp.1.1).ne' e)
  have hl := hsign (Ioo (a - ε) a ×ˢ ball w₀ ε) (prod_mono (Ioo_subset_Ioo le_rfl (by linarith))
    subset_rfl) (isPreconnected_Ioo.prod (convex_ball _ _).isPreconnected)
    (fun ⟨p, hp, e⟩ => (hp.1.2).ne e)
  -- near the middle both sides of the sphere are reached
  have hboth : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ p ∈ B, p.1 ≠ a ∧ 0 < s * h p := by
    intro s hs
    have hmem : (a, w₀) ∈ B := ⟨⟨by linarith, by linarith⟩, mem_ball_self hε⟩
    have hnhds : F '' B ∈ 𝓝 (S.collar (x₀, 0)) := by
      rw [show S.collar (x₀, 0) = F (a, w₀) from hx₀]
      exact hF.isOpenMap.image_mem_nhds ((isOpen_Ioo.prod isOpen_ball).mem_nhds hmem)
    have hcurve : Tendsto (fun t : ℝ => S.collar (x₀, s * t)) (𝓝[>] 0) (𝓝 (S.collar (x₀, 0))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (S.collar_isOpenEmbedding.continuous.comp (by fun_prop)).tendsto' _ _ (by simp)
    obtain ⟨t, ⟨p, hp, hpt⟩, ht⟩ :=
      ((hcurve.eventually_mem hnhds).and self_mem_nhdsWithin).exists
    have hval : h p = s * t := by
      simp only [h, hpt, S.collar_isOpenEmbedding.injective.extend_apply]
    have ht' : (0 : ℝ) < t := ht
    refine ⟨p, hp, fun e => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hon p.2
      have : S.collar (x, 0) = S.collar (x₀, s * t) :=
        hx.trans (by rw [← e]; exact hpt)
      have := congrArg Prod.snd (S.collar_isOpenEmbedding.injective this)
      rcases hs with rfl | rfl <;> simp at this <;> linarith
    · rw [hval]; rcases hs with rfl | rfl <;> simpa using ht'
  have hside : ∀ p ∈ B, p.1 ≠ a → p ∈ Ioo a (a + ε) ×ˢ ball w₀ ε ∨
      p ∈ Ioo (a - ε) a ×ˢ ball w₀ ε := fun p hp hne =>
    hne.lt_or_gt.elim (fun h => Or.inr ⟨⟨hp.1.1, h⟩, hp.2⟩) fun h => Or.inl ⟨⟨h, hp.1.2⟩, hp.2⟩
  obtain ⟨p₁, hp₁, hn₁, h₁⟩ := hboth 1 (Or.inl rfl)
  obtain ⟨p₂, hp₂, hn₂, h₂⟩ := hboth (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul, Left.neg_pos_iff] at h₁ h₂
  refine ⟨if ∀ p ∈ Ioo a (a + ε) ×ˢ ball w₀ ε, 0 < h p then 1 else -1, fun θ hθ w hw => ?_⟩
  have hmid : ∀ w ∈ ball w₀ ε, h (a, w) = 0 := fun w _ => by
    obtain ⟨x, hx⟩ := hon w
    simp [h, ← hx, S.collar_isOpenEmbedding.injective.extend_apply]
  refine ⟨(hB (θ, w) ⟨hθ, hw⟩).1.2, ?_⟩
  show 0 < h (θ, w) ↔ _
  rcases hr with hr | hr
  · rw [if_pos hr]
    have hl' : ∀ p ∈ Ioo (a - ε) a ×ˢ ball w₀ ε, h p < 0 := hl.resolve_left fun hl =>
      h₂.not_gt ((hside p₂ hp₂ hn₂).elim (hr p₂) (hl p₂))
    rcases lt_trichotomy θ a with hlt | rfl | hgt
    · simp [(hl' (θ, w) ⟨⟨hθ.1, hlt⟩, hw⟩).not_gt, hlt.le]
    · simp [hmid w hw]
    · simp [hr (θ, w) ⟨⟨hgt, hθ.2⟩, hw⟩, hgt]
  · rw [if_neg fun hh => by
      have hmem : (a + ε / 2, w₀) ∈ Ioo a (a + ε) ×ˢ ball w₀ ε :=
        ⟨⟨by linarith, by linarith⟩, mem_ball_self hε⟩
      exact (hh _ hmem).not_gt (hr _ hmem)]
    have hl' : ∀ p ∈ Ioo (a - ε) a ×ˢ ball w₀ ε, 0 < h p := hl.resolve_right fun hl =>
      h₁.not_gt ((hside p₁ hp₁ hn₁).elim (hr p₁) (hl p₁))
    rcases lt_trichotomy θ a with hlt | rfl | hgt
    · simp [hl' (θ, w) ⟨⟨hθ.1, hlt⟩, hw⟩, hlt]
    · simp [hmid w hw]
    · simp [(hr (θ, w) ⟨⟨hgt, hθ.2⟩, hw⟩).not_gt, hgt.le]

/-- The predicate of a sign at one point of the disc over a mark. -/
private def HasSign (a : ℝ) (w : ℂ) (e : ℤˣ) : Prop :=
  ∀ᶠ θ in 𝓝 a, S.newTube (Circle.exp θ, w) ∈ range S.collar ∧
    (0 < Function.extend S.collar Prod.snd 0 (S.newTube (Circle.exp θ, w)) ↔
      0 < ((e : ℤ) : ℝ) * (θ - a))

private theorem HasSign.unique {a : ℝ} {w : ℂ} {e e' : ℤˣ} (h : S.HasSign a w e)
    (h' : S.HasSign a w e') : e = e' := by
  obtain ⟨θ, ⟨hθ, hθ'⟩, hgt⟩ :=
    (((h.and h').filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi a))).exists
  have hgt' : a < θ := hgt
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    simp [hgt'] at hθ hθ' ⊢
  · linarith [hθ'.2.1 hθ.2]
  · linarith [hθ.2.1 hθ'.2]

/-- Every disc over a mark crosses with the sign of the mark. -/
theorem eventually_newTube_sign {u : Circle} (hu : u ∈ S.marks) {a : ℝ} (ha : Circle.exp a = u)
    (w : ℂ) : ∀ᶠ θ in 𝓝 a, S.newTube (Circle.exp θ, w) ∈ range S.collar ∧
      (0 < Function.extend S.collar Prod.snd 0 (S.newTube (Circle.exp θ, w)) ↔
        0 < ((S.markSign u : ℤ) : ℝ) * (θ - a)) := by
  suffices h : ∀ w, S.HasSign a w (S.markSign u) from h w
  clear w
  -- the sign is locally constant in the point of the disc
  have hloc : ∀ w₀, ∃ e, ∀ᶠ w in 𝓝 w₀, S.HasSign a w e := fun w₀ => by
    obtain ⟨ε, hε, ρ, hρ, e, he⟩ := S.exists_box hu ha w₀
    exact ⟨e, mem_of_superset (ball_mem_nhds w₀ hρ) fun w hw => mem_of_superset
      (Ioo_mem_nhds (by linarith) (by linarith)) fun θ hθ => he θ hθ w hw⟩
  choose s hs using hloc
  have hs' : ∀ w, S.HasSign a w (s w) := fun w => (hs w).self_of_nhds
  have hconst : IsLocallyConstant s := (IsLocallyConstant.iff_eventually_eq s).2 fun w₀ =>
    (hs w₀).mono fun w hw => HasSign.unique S (hs' w) hw
  intro w
  -- at the centre it is the sign of the mark, the base angle not mattering
  suffices h0 : s 0 = S.markSign u by
    rw [← h0, hconst.apply_eq_of_preconnectedSpace 0 w]; exact hs' w
  obtain ⟨n, hn⟩ : ∃ n : ℤ, a = Complex.arg u + n * (2 * π) :=
    Circle.exp_eq_exp.1 (ha.trans (Circle.exp_arg u).symm)
  have htr : S.HasSign (Complex.arg u) 0 (s 0) := by
    have hc : Tendsto (fun θ : ℝ => θ + n * (2 * π)) (𝓝 (Complex.arg u)) (𝓝 a) := by
      rw [hn]; exact (continuous_id.add continuous_const).tendsto _
    filter_upwards [hc.eventually (hs' 0)] with θ hθ
    rwa [Circle.exp_add, show Circle.exp (n * (2 * π)) = 1 from Circle.exp_int_mul_two_pi n,
      mul_one, hn, add_sub_add_right_eq_sub] at hθ
  have hpos : ∀ᶠ θ in 𝓝[>] Complex.arg u, Complex.arg u < θ := self_mem_nhdsWithin
  unfold markSign
  rcases Int.units_eq_one_or (s 0) with he | he
  · rw [if_pos]
    · exact he
    · filter_upwards [htr.filter_mono nhdsWithin_le_nhds, hpos] with θ hθ hgt
      exact hθ.2.2 (by simp [he, hgt])
  · rw [if_neg]
    · exact he
    · intro hc
      obtain ⟨θ, ⟨hθ, h1⟩, hgt⟩ :=
        (((htr.filter_mono nhdsWithin_le_nhds).and hc).and hpos).exists
      have := hθ.2.1 h1
      simp [he] at this
      linarith

/-- Every meridian of the knot crosses the trace at a mark with the sign of the mark. -/
theorem eventually_meridian_sign {u : Circle} (hu : u ∈ S.marks) {a : ℝ}
    (ha : Circle.exp a = u) (z : Circle) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ θ in 𝓝 a, S.tube (z, (r : ℂ) * Circle.exp θ) ∈ S.collarDomain ∧
      (0 < S.collarHeight (S.tube (z, (r : ℂ) * Circle.exp θ)) ↔
        0 < ((S.markSign u : ℤ) : ℝ) * (θ - a)) := by
  filter_upwards [S.eventually_newTube_sign hu ha ((r : ℂ) * z)] with θ hθ
  have hne : (r : ℂ) * Circle.exp θ ≠ 0 := mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero _)
  have hmap : S.map (S.tube (z, (r : ℂ) * Circle.exp θ)) =
      S.newTube (Circle.exp θ, (r : ℂ) * z) :=
    (S.gluing.gluing () z _ hne).trans (congrArg S.newTube (by
      simp [exchangeCircles, Complex.arg_real_mul _ hr, Circle.exp_arg, abs_of_pos hr,
        Circle.norm_coe, -Circle.coe_exp]))
  simp only [collarDomain, collarHeight, mem_inter_iff, mem_compl_iff, mem_preimage, hmap]
  refine ⟨⟨?_, hθ.1⟩, hθ.2⟩
  rintro ⟨w, hw⟩
  exact hne (congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective hw)).symm

end Canon.PropertyR.SurgerySphere
