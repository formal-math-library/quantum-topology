/-
The pieces of a manifold that is cut along spheres and capped.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Decomposition
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Punctured
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The pieces of a cut and capped manifold

Let a manifold `A` be made from `M` by cutting along the middle spheres of finitely many shells
and capping, as by `Manifold.exists_cutCapped`.  Then `M` is covered by punctured models: the
components of `A`, and for every shell a closed band with the three-sphere as its model.

* `NecksCaps.isPuncturedAt_band`: a closed band is a twice punctured three-sphere.
* `NecksCaps.isPieceFamily_of_cut`: the family.
-/

open Set Metric Topology Function
open scoped Manifold

noncomputable section

namespace NecksCaps

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem norm_inversion (x : E3) :
    ‖EuclideanGeometry.inversion (0 : E3) 1 x‖ = ‖x‖⁻¹ := by
  simpa using EuclideanGeometry.dist_inversion_center (0 : E3) x 1

private theorem image_inversion_sphere {r : ℝ} :
    EuclideanGeometry.inversion (0 : E3) 1 '' sphere 0 r = sphere 0 r⁻¹ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hy ⊢
    rw [norm_inversion, hy]
  · intro hx
    refine ⟨EuclideanGeometry.inversion 0 1 x, ?_,
      EuclideanGeometry.inversion_inversion 0 one_ne_zero x⟩
    rw [mem_sphere_zero_iff_norm] at hx ⊢
    rw [norm_inversion, hx, inv_inv]

open Canon Canon.SphereThree in
/-- A closed band in a space is a piece whose model is the three-sphere, with two ends. -/
theorem isPuncturedAt_band {X : Type*} [TopologicalSpace X] [T2Space X] {S : Type*}
    [TopologicalSpace S] (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {c : E3 → X} {r : ℝ}
    (hr : 1 < r) (hc : ContinuousOn c {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r})
    (hci : InjOn c {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r}) :
    IsPuncturedAt S E3 (c '' {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r})
      {c '' sphere 0 r⁻¹, c '' sphere 0 r} := by
  have hr0 : 0 < r := one_pos.trans hr
  set T : Set E3 := {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r}
  let p : E3 → S := fun x => e.symm (toSphereThree x)
  have hp : IsOpenEmbedding p := e.symm.isOpenEmbedding.comp isOpenEmbedding_toSphereThree
  let s : E3 ≃ₜ E3 := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr0.ne')
  let i : Fin 2 → E3 → S := ![p ∘ s, fun x => e.symm (inversionDisc r x)]
  have hi : ∀ k, IsOpenEmbedding (i k) := Fin.forall_fin_two.2
    ⟨hp.comp s.isOpenEmbedding,
      e.symm.isOpenEmbedding.comp (isOpenEmbedding_inversionDisc hr0.ne')⟩
  have hsn : ∀ x : E3, ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hr0).le]
  have hscale : ∀ x : E3, r⁻¹ * ‖x‖ = r⁻¹ ↔ ‖x‖ = 1 := fun x => by
    rw [mul_right_eq_self₀]; simp [hr0.ne']
  -- the second ball is what lies outside a large ball
  have houter : ∀ x : E3, ‖x‖ = 1 → i 1 x = p (r • x) := fun x hx => by
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    show e.symm (inversionDisc r x) = e.symm (toSphereThree (r • x))
    rw [inversionDisc_apply hr0.ne' hx0, hx, one_pow, div_one]
  have hball₁ : ∀ x : E3, p x ∈ i 1 '' ball 0 1 ↔ r < ‖x‖ := fun x => by
    constructor
    · rintro ⟨v, hv, hvx⟩
      by_contra h
      have := (KneserMilnor.image_inversionDisc_ball hr0).subset ⟨v, hv, rfl⟩
      exact this ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 h),
        (e.symm.injective hvx).symm⟩
    · intro hx
      obtain ⟨v, hv, hvx⟩ := (KneserMilnor.image_inversionDisc_ball hr0).symm.subset
        (show toSphereThree x ∈ (toSphereThree '' closedBall 0 r)ᶜ from fun ⟨y, hy, hyx⟩ =>
          (mem_closedBall_zero_iff.1 hy).not_gt (by rw [toSphereThree_injective hyx]; exact hx))
      exact ⟨v, hv, congrArg e.symm hvx⟩
  have hball₀ : ∀ x : E3, p x ∈ i 0 '' ball 0 1 ↔ ‖x‖ < r⁻¹ := fun x => by
    constructor
    · rintro ⟨v, hv, hvx⟩
      rw [← hp.injective hvx]
      show ‖r⁻¹ • v‖ < r⁻¹
      rw [hsn]
      exact mul_lt_of_lt_one_right (inv_pos.2 hr0) (mem_ball_zero_iff.1 hv)
    · intro hx
      refine ⟨r • x, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
        calc r * ‖x‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hx hr0
          _ = 1 := mul_inv_cancel₀ hr0.ne'
      · show p (r⁻¹ • r • x) = p x
        rw [inv_smul_smul₀ hr0.ne']
  -- the band is the sphere less the two balls
  have hband : ∀ x ∈ T, p x ∈ ⋂ k, (i k '' ball 0 1)ᶜ := fun x hx => mem_iInter.2 <|
    Fin.forall_fin_two.2 ⟨fun h => ((hball₀ x).1 h).not_ge hx.1,
      fun h => ((hball₁ x).1 h).not_ge hx.2⟩
  let b : T → (⋂ k, (i k '' ball 0 1)ᶜ : Set S) := fun x => ⟨p x, hband x x.2⟩
  have hbs : Surjective b := by
    rintro ⟨q, hq⟩
    have hqN : e q ≠ northPole := fun h => by
      refine mem_iInter.1 hq 1 ⟨0, mem_ball_self one_pos, ?_⟩
      show e.symm (inversionDisc r 0) = q
      rw [inversionDisc_zero, ← h, e.symm_apply_apply]
    obtain ⟨x, hx⟩ := range_toSphereThree.ge hqN
    have hxq : p x = q := by
      show e.symm (toSphereThree x) = q
      rw [hx, e.symm_apply_apply]
    exact ⟨⟨x, not_lt.1 fun h => mem_iInter.1 hq 0 (hxq ▸ (hball₀ x).2 h),
      not_lt.1 fun h => mem_iInter.1 hq 1 (hxq ▸ (hball₁ x).2 h)⟩, Subtype.ext hxq⟩
  have hbc : Continuous b := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hTc : CompactSpace T := isCompact_iff_compactSpace.1
    ((isCompact_closedBall (0 : E3) r).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => mem_closedBall_zero_iff.2 hx.2)
  have : T2Space S := e.symm.t2Space
  let b' : T ≃ₜ (⋂ k, (i k '' ball 0 1)ᶜ : Set S) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b
      ⟨fun x y h => Subtype.ext (hp.injective (congrArg Subtype.val h)), hbs⟩) hbc
  have hb' : ∀ x, (b' x : S) = p x := fun x => rfl
  let f : (⋂ k, (i k '' ball 0 1)ᶜ : Set S) → X := fun q => c (b'.symm q)
  refine ⟨2, i, f, hi, ?_, ?_, ?_, ?_⟩
  · have h01 : Disjoint (i 0 '' closedBall 0 1) (i 1 '' closedBall 0 1) := by
      rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
      have hv' : ‖r⁻¹ • v‖ ≤ r⁻¹ := by
        rw [hsn]; exact mul_le_of_le_one_right (inv_pos.2 hr0).le (mem_closedBall_zero_iff.1 hv)
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw | hw
      · have := (hball₁ (r⁻¹ • v)).1 ⟨w, mem_ball_zero_iff.2 hw, hwv⟩
        linarith [inv_lt_one_of_one_lt₀ hr]
      · rw [houter w hw] at hwv
        have := congrArg norm (hp.injective hwv)
        change ‖r • w‖ = ‖r⁻¹ • v‖ at this
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hw, mul_one] at this
        linarith [inv_lt_one_of_one_lt₀ hr]
    intro k l hkl
    fin_cases k <;> fin_cases l
    exacts [absurd rfl hkl, h01, h01.symm, absurd rfl hkl]
  · have hfc : IsEmbedding fun x : T => c x :=
      ((continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding
        (injOn_iff_injective.1 hci)).isEmbedding
    exact hfc.comp b'.symm.isEmbedding
  · show range ((fun x : T => c x) ∘ b'.symm) = c '' T
    rw [b'.symm.surjective.range_comp, image_eq_range]
  · have key : ∀ (k : Fin 2) (ρ : ℝ), (∀ x ∈ T, p x ∈ i k '' sphere 0 1 ↔ ‖x‖ = ρ) →
        ρ ∈ Icc r⁻¹ r → f '' {q | (q : S) ∈ i k '' sphere 0 1} = c '' sphere 0 ρ := by
      intro k ρ hk hρ
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨x, rfl⟩ := b'.surjective q
        refine ⟨x, mem_sphere_zero_iff_norm.2 ((hk x x.2).1 (hb' x ▸ hq)), ?_⟩
        simp only [f, b'.symm_apply_apply]
      · rintro ⟨x, hx, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hx
        have hxT : x ∈ T := ⟨hx ▸ hρ.1, hx ▸ hρ.2⟩
        refine ⟨b' ⟨x, hxT⟩, (hk x hxT).2 hx, ?_⟩
        simp only [f, b'.symm_apply_apply]
    have h0 : ∀ x ∈ T, p x ∈ i 0 '' sphere 0 1 ↔ ‖x‖ = r⁻¹ := fun x _ => by
      constructor
      · rintro ⟨v, hv, hvx⟩
        rw [← hp.injective hvx]
        exact (hsn v).trans ((hscale v).2 (mem_sphere_zero_iff_norm.1 hv))
      · intro hx
        refine ⟨r • x, ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr0.le, hx,
            mul_inv_cancel₀ hr0.ne']
        · show p (r⁻¹ • r • x) = p x
          rw [inv_smul_smul₀ hr0.ne']
    have h1 : ∀ x ∈ T, p x ∈ i 1 '' sphere 0 1 ↔ ‖x‖ = r := fun x _ => by
      constructor
      · rintro ⟨v, hv, hvx⟩
        rw [houter v (mem_sphere_zero_iff_norm.1 hv)] at hvx
        rw [← hp.injective hvx, norm_smul, Real.norm_of_nonneg hr0.le,
          mem_sphere_zero_iff_norm.1 hv, mul_one]
      · intro hx
        have hv : ‖r⁻¹ • x‖ = 1 := by rw [hsn, hx, inv_mul_cancel₀ hr0.ne']
        exact ⟨r⁻¹ • x, mem_sphere_zero_iff_norm.2 hv,
          (houter _ hv).trans (congrArg p (smul_inv_smul₀ hr0.ne' x))⟩
    have hrr : r⁻¹ ≤ r := (inv_lt_one_of_one_lt₀ hr).le.trans hr.le
    have hz := key 0 r⁻¹ h0 ⟨le_rfl, hrr⟩
    have ho := key 1 r h1 ⟨hrr, le_rfl⟩
    ext B
    simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two, hz, ho]
    tauto

variable {A M : Type*} [TopologicalSpace A] [TopologicalSpace M] [CompactSpace A]
  [LocallyConnectedSpace A] [T2Space M] {ι : Type*} [Fintype ι] {φ : ι → E3 → M} {R r : ℝ}
  {j : A → M} {i : ι × Bool → E3 → A}
  {S : Type*} [TopologicalSpace S]

/-- **The pieces of a cut and capped manifold.**  The components of the capped manifold less the
caps of radius `r`, and the closed bands `r⁻¹ ≤ ‖x‖ ≤ r`, cover `M` as punctured models. -/
theorem isPieceFamily_of_cut
    [Fintype (ConnectedComponents A)] (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hr : 1 < r) (hrR : r < R) (hφc : ∀ a, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ : InjOn (fun p : ι × E3 => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hio : ∀ k, IsOpenEmbedding fun x : ball (0 : E3) R => i k x)
    (hi : InjOn (fun p : (ι × Bool) × E3 => i p.1 p.2) (univ ×ˢ ball 0 R))
    (hjc : ContinuousOn j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hj : InjOn j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hjS : j '' (⋃ k, i k '' closedBall 0 1)ᶜ = (⋃ a, φ a '' sphere 0 1)ᶜ)
    (hjt : ∀ a x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, true) x) = φ a x)
    (hjf : ∀ a x, 1 < ‖x‖ → ‖x‖ < R →
      j (i (a, false) x) = φ a (EuclideanGeometry.inversion 0 1 x)) :
    IsPieceFamily
      (Sum.elim
        (fun C : ConnectedComponents A =>
          IsPuncturedAt (ConnectedComponents.mk ⁻¹' {C} : Set A) E3)
        fun _ : ι => IsPuncturedAt S E3)
      Finset.univ
      (Sum.elim (fun C => j '' (ConnectedComponents.mk ⁻¹' {C} \ ⋃ k, i k '' ball 0 r))
        fun a => φ a '' {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r})
      (Sum.elim (fun C => (fun k => j '' (i k '' sphere 0 r)) ''
        {k | ConnectedComponents.mk (i k 0) = C})
        fun a => {j '' (i (a, false) '' sphere 0 r), j '' (i (a, true) '' sphere 0 r)}) := by
  classical
  have hr0 : 0 < r := one_pos.trans hr
  have hR0 : 0 < R := hr0.trans hrR
  have hbandR : ∀ {x : E3}, r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r → R⁻¹ < ‖x‖ ∧ ‖x‖ < R := fun hx =>
    ⟨(inv_strictAnti₀ hr0 hrR).trans_le hx.1, hx.2.trans_lt hrR⟩
  set K : Set A := ⋃ k, i k '' closedBall 0 1 with hK
  set Kr : Set A := ⋃ k, i k '' ball 0 r with hKr
  have hKK : K ⊆ Kr := iUnion_mono fun k => image_mono (closedBall_subset_ball hr)
  have hiinj : ∀ {k l : ι × Bool} {x y : E3}, ‖x‖ < R → ‖y‖ < R → i k x = i l y → k = l ∧ x = y :=
    fun {k l x y} hx hy h => Prod.mk.inj (hi (x₁ := (k, x)) (x₂ := (l, y))
      ⟨trivial, mem_ball_zero_iff.2 hx⟩ ⟨trivial, mem_ball_zero_iff.2 hy⟩ h)
  have hout : ∀ k x, r ≤ ‖x‖ → ‖x‖ < R → i k x ∉ Kr := fun k x hx hx' hmem => by
    obtain ⟨l, y, hy, hyx⟩ := mem_iUnion.1 hmem
    rw [mem_ball_zero_iff] at hy
    obtain ⟨-, rfl⟩ := hiinj (hy.trans hrR) hx' hyx
    exact hy.not_ge hx
  -- each ball lies in the component of its centre
  have hcomp : ∀ k x, ‖x‖ < R →
      ConnectedComponents.mk (i k x) = ConnectedComponents.mk (i k 0) := fun k x hx => by
    have hpre : IsPreconnected (i k '' ball 0 R) := (convex_ball (0 : E3) R).isPreconnected.image _
      (continuousOn_iff_continuous_domRestrict.2 (hio k).continuous)
    exact ConnectedComponents.coe_eq_coe'.2 (hpre.subset_connectedComponent
      ⟨0, mem_ball_self hR0, rfl⟩ ⟨x, mem_ball_zero_iff.2 hx, rfl⟩)
  -- the two ends at a band
  have hend : ∀ a, j '' (i (a, true) '' sphere 0 r) = φ a '' sphere 0 r ∧
      j '' (i (a, false) '' sphere 0 r) = φ a '' sphere 0 r⁻¹ := fun a => by
    constructor
    · rw [image_image]
      exact image_congr fun x hx => by
        rw [mem_sphere_zero_iff_norm] at hx
        exact hjt a x (hx ▸ hr) (hx ▸ hrR)
    · rw [image_image, ← image_inversion_sphere, image_image]
      exact image_congr fun x hx => by
        rw [mem_sphere_zero_iff_norm] at hx
        exact hjf a x (hx ▸ hr) (hx ▸ hrR)
  have hne : ∀ k, (j '' (i k '' sphere 0 r)).Nonempty := fun k =>
    ((NormedSpace.sphere_nonempty.2 hr0.le).image _).image _
  have hendinj : ∀ {k l : ι × Bool}, j '' (i k '' sphere 0 r) = j '' (i l '' sphere 0 r) →
      k = l := fun {k l} h => by
    obtain ⟨_, ⟨x, hx, rfl⟩, -⟩ := (hne k).choose_spec
    obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := h.subset ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx hy
    have hxk : i k x ∈ Kᶜ := fun h => hout k x hx.ge (hx ▸ hrR) (hKK h)
    have hyl : i l y ∈ Kᶜ := fun h => hout l y hy.ge (hy ▸ hrR) (hKK h)
    exact (hiinj (hy ▸ hrR) (hx ▸ hrR) (hj hyl hxk hyx)).1.symm
  -- a point of a component which lies in a band lies on one of its ends
  have hmeet : ∀ a x, r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r → ∀ z ∉ Kr, j z = φ a x →
      ∃ b y, ‖y‖ = r ∧ z = i (a, b) y := by
    intro a x hx z hz hzx
    have hzK : z ∈ Kᶜ := fun h => hz (hKK h)
    have key : ∀ b y, 1 < ‖y‖ → ‖y‖ ≤ r → j (i (a, b) y) = φ a x →
        ∃ b y, ‖y‖ = r ∧ z = i (a, b) y := fun b y hy hy' hjy => by
      have hyR := hy'.trans_lt hrR
      have hyK : i (a, b) y ∈ Kᶜ := fun hmem => by
        obtain ⟨l, w, hw, hwy⟩ := mem_iUnion.1 hmem
        rw [mem_closedBall_zero_iff] at hw
        obtain ⟨-, rfl⟩ := hiinj (hw.trans_lt (hr.trans hrR)) hyR hwy
        exact hy.not_ge hw
      obtain rfl := hj hzK hyK (hzx.trans hjy.symm)
      exact ⟨b, y, le_antisymm hy' (not_lt.1 fun h =>
        hz (mem_iUnion.2 ⟨_, y, mem_ball_zero_iff.2 h, rfl⟩)), rfl⟩
    rcases lt_trichotomy ‖x‖ 1 with h | h | h
    · have hx0 : 0 < ‖x‖ := (inv_pos.2 hr0).trans_le hx.1
      refine key false (EuclideanGeometry.inversion 0 1 x) ?_ ?_ ?_
      · rw [norm_inversion]; exact (one_lt_inv₀ hx0).2 h
      · rw [norm_inversion]; exact inv_le_of_inv_le₀ hr0 hx.1
      · rw [hjf a _ (by rw [norm_inversion]; exact (one_lt_inv₀ hx0).2 h)
          (by rw [norm_inversion]; exact (inv_le_of_inv_le₀ hr0 hx.1).trans_lt hrR),
          EuclideanGeometry.inversion_inversion (0 : E3) one_ne_zero]
    · have hmem : φ a x ∈ ⋃ a', φ a' '' sphere 0 1 :=
        mem_iUnion.2 ⟨a, x, mem_sphere_zero_iff_norm.2 h, rfl⟩
      exact absurd hmem (hjS.subset ⟨z, hzK, hzx⟩)
    · exact key true x h hx.2 (hjt a x h (hx.2.trans_lt hrR))
  refine ⟨?_, fun p => ?_, ?_, ?_⟩
  · rintro (C | a) -
    · -- a component less its caps
      have hopen : IsOpen (ConnectedComponents.mk ⁻¹' {C} : Set A) := by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
        rw [connectedComponents_preimage_singleton]
        exact isOpen_connectedComponent
      have hclosed : IsClosed (ConnectedComponents.mk ⁻¹' {C} : Set A) := by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
        rw [connectedComponents_preimage_singleton]
        exact isClosed_connectedComponent
      -- a chart which carries the closed unit ball onto the closed ball of radius `r`
      obtain ⟨χ, hχ, hχR, hχr⟩ : ∃ χ : E3 → E3, IsOpenEmbedding χ ∧
          range χ = ball 0 R ∧ ∀ v, (‖χ v‖ < r ↔ ‖v‖ < 1) ∧ (‖χ v‖ = r ↔ ‖v‖ = 1) := by
        set t := r / √(R ^ 2 - r ^ 2) with ht
        have hd : 0 < R ^ 2 - r ^ 2 := by nlinarith
        have ht0 : 0 < t := by positivity
        refine ⟨fun v => R • OpenPartialHomeomorph.univUnitBall (t • v), ?_, ?_, fun v => ?_⟩
        · exact ((Homeomorph.smulOfNeZero R hR0.ne').isOpenEmbedding.comp
            (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl)).comp
              (Homeomorph.smulOfNeZero t ht0.ne').isOpenEmbedding
        · ext w
          constructor
          · rintro ⟨v, rfl⟩
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR0.le]
            exact mul_lt_of_lt_one_right hR0 (mem_ball_zero_iff.1
              (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)))
          · intro hw
            have hw' : R⁻¹ • w ∈ ball (0 : E3) 1 := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hR0).le,
                ← div_eq_inv_mul, div_lt_one hR0]
              exact mem_ball_zero_iff.1 hw
            refine ⟨t⁻¹ • OpenPartialHomeomorph.univUnitBall.symm (R⁻¹ • w), ?_⟩
            simp only
            rw [smul_inv_smul₀ ht0.ne', OpenPartialHomeomorph.right_inv _ hw',
              smul_inv_smul₀ hR0.ne']
        · have hnorm : ‖R • OpenPartialHomeomorph.univUnitBall (t • v)‖ =
              R * (t * ‖v‖) / √(1 + (t * ‖v‖) ^ 2) := by
            rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul, norm_smul,
              Real.norm_of_nonneg hR0.le, Real.norm_of_nonneg ht0.le,
              Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
            ring
          have hpos : 0 < √(1 + (t * ‖v‖) ^ 2) := Real.sqrt_pos.2 (by positivity)
          have hsq : (R * (t * ‖v‖)) ^ 2 - (r * √(1 + (t * ‖v‖) ^ 2)) ^ 2 =
              r ^ 2 * (‖v‖ ^ 2 - 1) := by
            rw [mul_pow r, Real.sq_sqrt (by positivity), ht]
            field_simp
            rw [Real.sq_sqrt hd.le]
            ring
          have hl : 0 ≤ R * (t * ‖v‖) := by positivity
          have hrr : 0 ≤ r * √(1 + (t * ‖v‖) ^ 2) := by positivity
          show (‖R • OpenPartialHomeomorph.univUnitBall (t • v)‖ < r ↔ _) ∧
            (‖R • OpenPartialHomeomorph.univUnitBall (t • v)‖ = r ↔ _)
          rw [hnorm, div_lt_iff₀ hpos, div_eq_iff hpos.ne', ← sq_lt_sq₀ hl hrr,
            ← sq_eq_sq₀ hl hrr, ← sq_lt_one_iff₀ (norm_nonneg v), ← pow_eq_one_iff_of_nonneg
              (norm_nonneg v) two_ne_zero]
          have hr2 : 0 < r ^ 2 := by positivity
          constructor <;> constructor <;> intro h <;> nlinarith [hsq]
      have hχmem : ∀ v, ‖χ v‖ < R := fun v =>
        mem_ball_zero_iff.1 (hχR.subset (mem_range_self v))
      have hχ' :
          IsOpenEmbedding fun v => (⟨χ v, mem_ball_zero_iff.2 (hχmem v)⟩ : ball (0 : E3) R) :=
        IsOpenEmbedding.of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal hχ
      set N := {k : ι × Bool // ConnectedComponents.mk (i k 0) = C}
      obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin N
      let ch : Fin n → E3 → (ConnectedComponents.mk ⁻¹' {C} : Set A) := fun l v =>
        ⟨i (num.symm l).1 (χ v), ((hcomp _ _ (hχmem v)).trans (num.symm l).2)⟩
      have hch : ∀ l, IsOpenEmbedding (ch l) := fun l =>
        IsOpenEmbedding.of_comp _ hopen.isOpenEmbedding_subtypeVal ((hio _).comp hχ')
      have himg : ∀ l (T : Set E3) (T' : Set E3), (∀ v, χ v ∈ T' ↔ v ∈ T) → T' ⊆ ball 0 R →
          ∀ q : (ConnectedComponents.mk ⁻¹' {C} : Set A),
            q ∈ ch l '' T ↔ (q : A) ∈ i (num.symm l).1 '' T' := by
        intro l T T' hT hT' q
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨χ v, (hT v).2 hv, rfl⟩
        · rintro ⟨w, hw, hwq⟩
          obtain ⟨v, rfl⟩ := hχR.symm.subset (hT' hw)
          exact ⟨v, (hT v).1 hw, Subtype.ext hwq⟩
      have hball := fun l => himg l (ball 0 1) (ball 0 r)
        (fun v => by rw [mem_ball_zero_iff, mem_ball_zero_iff]; exact (hχr v).1)
        (ball_subset_ball hrR.le)
      have hsphere := fun l => himg l (sphere 0 1) (sphere 0 r)
        (fun v => by rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]; exact (hχr v).2)
        (sphere_subset_closedBall.trans (closedBall_subset_ball hrR))
      let W : Set (ConnectedComponents.mk ⁻¹' {C} : Set A) := ⋂ l, (ch l '' ball 0 1)ᶜ
      have hW : ∀ q : (ConnectedComponents.mk ⁻¹' {C} : Set A), q ∈ W ↔ (q : A) ∉ Kr := by
        intro q
        simp only [W, mem_iInter, mem_compl_iff, hball]
        constructor
        · intro h hq
          obtain ⟨k, x, hx, hxq⟩ := mem_iUnion.1 hq
          have hkC : ConnectedComponents.mk (i k 0) = C := by
            rw [← hcomp k x ((mem_ball_zero_iff.1 hx).trans hrR), hxq]; exact q.2
          exact h (num ⟨k, hkC⟩) (by rw [num.symm_apply_apply]; exact ⟨x, hx, hxq⟩)
        · exact fun hq l h => hq (mem_iUnion.2 ⟨_, h⟩)
      let f : W → M := fun q => j (q : A)
      have hfK : ∀ q : W, ((q : (ConnectedComponents.mk ⁻¹' {C} : Set A)) : A) ∈ Kᶜ := fun q h =>
        (hW q).1 q.2 (hKK h)
      have : CompactSpace (ConnectedComponents.mk ⁻¹' {C} : Set A) :=
        isCompact_iff_compactSpace.1 hclosed.isCompact
      have : CompactSpace W := isCompact_iff_compactSpace.1
        (isClosed_iInter fun l => ((hch l).isOpenMap _ isOpen_ball).isClosed_compl).isCompact
      have hfe : IsEmbedding f := ((hjc.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) hfK).isClosedEmbedding
          fun q q' h => Subtype.ext (Subtype.ext (hj (hfK q) (hfK q') h))).isEmbedding
      refine ⟨n, ch, f, hch, fun l l' hll => ?_, hfe, ?_, ?_⟩
      · show Disjoint _ _
        rw [disjoint_left]
        rintro _ ⟨v, -, rfl⟩ ⟨w, -, hwv⟩
        exact hll (num.symm.injective (Subtype.ext
          (hiinj (hχmem w) (hχmem v) (congrArg Subtype.val hwv)).1.symm))
      · ext y
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨_, ⟨q.1.2, (hW q).1 q.2⟩, rfl⟩
        · rintro ⟨z, ⟨hzC, hz⟩, rfl⟩
          exact ⟨⟨⟨z, hzC⟩, (hW _).2 hz⟩, rfl⟩
      · have hset : ∀ l,
            f '' {q | (q : (ConnectedComponents.mk ⁻¹' {C} : Set A)) ∈ ch l '' sphere 0 1}
            = j '' (i (num.symm l).1 '' sphere 0 r) := fun l => by
          ext y
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨_, (hsphere l _).1 hq, rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            have hxr := mem_sphere_zero_iff_norm.1 hx
            let q : (ConnectedComponents.mk ⁻¹' {C} : Set A) := ⟨i (num.symm l).1 x,
              (hcomp _ x (hxr ▸ hrR)).trans (num.symm l).2⟩
            exact ⟨⟨q, (hW q).2 (hout _ x hxr.ge (hxr ▸ hrR))⟩, (hsphere l q).2 ⟨x, hx, rfl⟩, rfl⟩
        ext B
        simp only [Sum.elim_inl, mem_image, mem_ofPred_eq, mem_range]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨num ⟨k, hk⟩, (hset _).trans (by rw [num.symm_apply_apply])⟩
        · rintro ⟨l, rfl⟩
          exact ⟨_, (num.symm l).2, (hset l).symm⟩
    · -- a band
      simp only [Sum.elim_inr]
      rw [(hend a).1, (hend a).2]
      exact isPuncturedAt_band e hr ((hφc a).mono fun x hx => hbandR hx) fun x hx y hy h =>
        (Prod.mk.inj
          (hφ (x₁ := (a, x)) (x₂ := (a, y)) ⟨trivial, hbandR hx⟩ ⟨trivial, hbandR hy⟩ h)).2
  · by_cases hp : p ∈ ⋃ a, φ a '' {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r}
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hp
      exact ⟨.inr a, Finset.mem_univ _, ha⟩
    · have hpS : p ∈ (⋃ a, φ a '' sphere 0 1)ᶜ := fun h => hp (iUnion_mono (fun a =>
        image_mono fun x hx => by
          rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
          exact ⟨(inv_lt_one_of_one_lt₀ hr).le, hr.le⟩) h)
      obtain ⟨z, hzK, rfl⟩ := hjS.symm.subset hpS
      refine ⟨.inl (ConnectedComponents.mk z), Finset.mem_univ _, z, ⟨rfl, fun hz => hp ?_⟩, rfl⟩
      obtain ⟨⟨a, b⟩, x, hx, rfl⟩ := mem_iUnion.1 hz
      rw [mem_ball_zero_iff] at hx
      have hx1 : 1 < ‖x‖ := not_le.1 fun h => hzK
        (mem_iUnion.2 ⟨_, x, mem_closedBall_zero_iff.2 h, rfl⟩)
      refine mem_iUnion.2 ⟨a, ?_⟩
      cases b
      · refine ⟨_, ⟨?_, ?_⟩, (hjf a x hx1 (hx.trans hrR)).symm⟩ <;> rw [norm_inversion]
        exacts [inv_anti₀ (one_pos.trans hx1) hx.le, (inv_lt_one_of_one_lt₀ hx1).le.trans hr.le]
      · exact ⟨x, ⟨(inv_lt_one_of_one_lt₀ hr).le.trans hx1.le, hx.le⟩,
          (hjt a x hx1 (hx.trans hrR)).symm⟩
  · -- two pieces meet in their common ends
    have hCa : ∀ C a, j '' (ConnectedComponents.mk ⁻¹' {C} \ Kr) ∩
        φ a '' {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r} =
        ⋃₀ (((fun k => j '' (i k '' sphere 0 r)) '' {k | ConnectedComponents.mk (i k 0) = C}) ∩
          {j '' (i (a, false) '' sphere 0 r), j '' (i (a, true) '' sphere 0 r)}) := by
      intro C a
      ext y
      constructor
      · rintro ⟨⟨z, ⟨hzC, hz⟩, rfl⟩, x, hx, hxz⟩
        obtain ⟨b, w, hw, rfl⟩ := hmeet a x hx z hz hxz.symm
        refine ⟨_, ⟨⟨(a, b), (hcomp _ w (hw ▸ hrR)).symm.trans hzC, rfl⟩, ?_⟩,
          _, ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩, rfl⟩
        cases b <;> simp
      · rintro ⟨B, ⟨⟨⟨a', b⟩, hk, rfl⟩, hB⟩, hy⟩
        obtain rfl : a' = a := by
          rcases hB with hB | hB <;> exact congrArg Prod.fst (hendinj hB)
        refine ⟨?_, ?_⟩
        · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
          have hxr := mem_sphere_zero_iff_norm.1 hx
          exact ⟨_, ⟨(hcomp _ x (hxr ▸ hrR)).trans hk, hout _ x hxr.ge (hxr ▸ hrR)⟩, rfl⟩
        · have hrr : r⁻¹ ≤ r := (inv_lt_one_of_one_lt₀ hr).le.trans hr.le
          cases b
          · simp only [(hend a').2] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            rw [mem_sphere_zero_iff_norm] at hx
            exact ⟨x, ⟨hx.ge, hx ▸ hrr⟩, rfl⟩
          · simp only [(hend a').1] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            rw [mem_sphere_zero_iff_norm] at hx
            exact ⟨x, ⟨hx ▸ hrr, hx.le⟩, rfl⟩
    rintro (C | a) - (D | b) - hne
    · simp only [Sum.elim_inl]
      have hdisj : j '' (ConnectedComponents.mk ⁻¹' {C} \ Kr) ∩
          j '' (ConnectedComponents.mk ⁻¹' {D} \ Kr) = ∅ := by
        rw [← disjoint_iff_inter_eq_empty, disjoint_left]
        rintro _ ⟨z, ⟨hzC, hz⟩, rfl⟩ ⟨w, ⟨hwD, hw⟩, hwz⟩
        obtain rfl := hj (fun h => hw (hKK h)) (fun h => hz (hKK h)) hwz
        exact hne (congrArg Sum.inl (hzC.symm.trans hwD))
      rw [hdisj]
      refine (sUnion_eq_empty.2 ?_).symm
      rintro _ ⟨⟨k, hk, rfl⟩, l, hl, hlk⟩
      obtain rfl := hendinj hlk
      exact absurd (congrArg Sum.inl (hk.symm.trans hl)) hne
    · exact hCa C b
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [inter_comm, hCa D a, inter_comm]
    · simp only [Sum.elim_inr]
      have hab : a ≠ b := fun h => hne (congrArg Sum.inr h)
      have hdisj : φ a '' {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r} ∩ φ b '' {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r} = ∅ := by
        rw [← disjoint_iff_inter_eq_empty, disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        exact hab (Prod.mk.inj (hφ (x₁ := (b, y)) (x₂ := (a, x)) ⟨trivial, hbandR hy⟩
          ⟨trivial, hbandR hx⟩ hyx)).1.symm
      rw [hdisj]
      refine (sUnion_eq_empty.2 ?_).symm
      rintro B ⟨hBa, hBb⟩
      exfalso
      rcases hBa with rfl | rfl <;> rcases hBb with h | h <;>
        exact hab (congrArg Prod.fst (hendinj h))
  · -- every end belongs to one other piece
    rintro (C | a) - B hB
    · obtain ⟨⟨a, b⟩, hk, rfl⟩ := hB
      refine ⟨.inr a, ⟨Finset.mem_univ _, Sum.inr_ne_inl, by cases b <;> simp⟩, ?_⟩
      rintro (D | a') ⟨-, hne, hD⟩
      · obtain ⟨l, hl, hlk⟩ := hD
        obtain rfl := hendinj hlk
        exact absurd (congrArg Sum.inl (hl.symm.trans hk)) hne
      · rcases hD with h | h <;>
          exact congrArg Sum.inr (congrArg Prod.fst (hendinj h)).symm
    · obtain ⟨k, hka, rfl⟩ : ∃ k : ι × Bool, k.1 = a ∧ B = j '' (i k '' sphere 0 r) := by
        rcases hB with rfl | rfl
        exacts [⟨(a, false), rfl, rfl⟩, ⟨(a, true), rfl, rfl⟩]
      refine ⟨.inl (ConnectedComponents.mk (i k 0)),
        ⟨Finset.mem_univ _, Sum.inl_ne_inr, k, rfl, rfl⟩, ?_⟩
      rintro (D | a') ⟨-, hne, hD⟩
      · obtain ⟨l, hl, hlk⟩ := hD
        obtain rfl := hendinj hlk
        exact congrArg Sum.inl hl.symm
      · refine absurd (congrArg Sum.inr ?_) hne
        rcases hD with h | h <;> rw [← hka, congrArg Prod.fst (hendinj h)]

end NecksCaps

end
