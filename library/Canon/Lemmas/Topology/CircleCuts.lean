/-
Cutting circles between finitely many points.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Cuts between finitely many points of circles

Finitely many points of the unit circle are separated by finitely many cuts: the points with two
nearest members, together with the antipodes that are nearest to their member.  Each arc between
two cuts contains exactly one of the points.  The same holds in a space whose components are
circles, with cuts only on the components with points.

## Main statements

* `Topology.exists_circle_cuts`: the cuts of one circle.
* `Topology.exists_cuts_of_circle_components`: the cuts of a space whose components are circles.
-/

open Set Function

noncomputable section

namespace Topology

/-- The real inner product of two points of the circle. -/
private def cosine (z b : Circle) : ℝ :=
  (z : ℂ).re * (b : ℂ).re + (z : ℂ).im * (b : ℂ).im

/-- The inner product of a point of the circle with itself. -/
private theorem cosine_self (b : Circle) : cosine b b = 1 := by
  have h := Complex.normSq_apply (b : ℂ)
  rw [Circle.normSq_coe] at h
  exact h.symm

/-- The inner product of two different points of the circle is less than one. -/
private theorem cosine_lt_one {z b : Circle} (h : z ≠ b) : cosine z b < 1 := by
  have hz := cosine_self z
  have hb := cosine_self b
  unfold cosine at *
  have hne : (z : ℂ).re ≠ (b : ℂ).re ∨ (z : ℂ).im ≠ (b : ℂ).im := by
    by_contra h'
    push Not at h'
    exact h (Circle.ext (Complex.ext h'.1 h'.2))
  rcases hne with h' | h' <;> nlinarith [sub_ne_zero.2 h', mul_self_pos.2 (sub_ne_zero.2 h'),
    mul_self_nonneg ((z : ℂ).re - (b : ℂ).re), mul_self_nonneg ((z : ℂ).im - (b : ℂ).im)]

/-- The inner product is continuous. -/
private theorem continuous_cosine (b : Circle) : Continuous fun z => cosine z b := by
  unfold cosine
  fun_prop

/-- **The cuts of a circle.**  For a nonempty finite set `P` of points of the circle there is a
nonempty finite set `M` off `P` such that every arc of the complement of `M` contains exactly one
point of `P`. -/
theorem exists_circle_cuts {P : Set Circle} (hP : P.Finite) (hne : P.Nonempty) :
    ∃ M : Set Circle, M.Finite ∧ M.Nonempty ∧ Disjoint P M ∧
      ∀ z, z ∉ M → ∃! b, b ∈ P ∧ b ∈ connectedComponentIn Mᶜ z := by
  classical
  let arc : Circle → Set Circle := fun b =>
    {z | (z : ℂ) ≠ -(b : ℂ) ∧ ∀ b' ∈ P, b' ≠ b → cosine z b' < cosine z b}
  have hopen : ∀ b, IsOpen (arc b) := fun b => by
    have : arc b = {z : Circle | (z : ℂ) ≠ -(b : ℂ)} ∩
        ⋂ b' ∈ P \ {b}, {z | cosine z b' < cosine z b} := by
      ext z
      simp [arc]
    rw [this]
    exact (isOpen_ne_fun continuous_subtype_val continuous_const).inter
      ((hP.sdiff).isOpen_biInter fun b' _ => isOpen_lt (continuous_cosine b') (continuous_cosine b))
  have hself : ∀ b, b ∈ arc b := fun b =>
    ⟨fun h => (Circle.coe_ne_zero b) (self_eq_neg.1 h), fun b' _ hne' => by
      have hc := cosine_lt_one hne'.symm
      rw [cosine_self]
      exact hc⟩
  have heq : ∀ b ∈ P, ∀ b' ∈ P, ∀ z ∈ arc b, z ∈ arc b' → b = b' := fun b hb b' hb' z h h' => by
    by_contra hbb
    exact lt_asymm (h.2 b' hb' (Ne.symm hbb)) (h'.2 b hb hbb)
  have hconn : ∀ b, IsPreconnected (arc b) := fun b => by
    refine isPreconnected_of_forall b fun z hz => ?_
    -- the normalised segment from `b` to `z`
    let w : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z
    have hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ≠ 0 := fun s hs h0 => by
      have hn : ((1 - s : ℝ) : ℂ) * b = -((s : ℂ) * z) := eq_neg_of_add_eq_zero_left h0
      have hs2 : 1 - s = s := by
        have := congrArg (fun x : ℂ => ‖x‖) hn
        simp only [norm_neg, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2), mul_one] at this
        exact this
      rw [hs2, ← mul_neg] at hn
      have hs0 : (s : ℂ) ≠ 0 := by
        exact_mod_cast (show s ≠ 0 by linarith)
      exact hz.1 (by rw [mul_left_cancel₀ hs0 hn, neg_neg])
    have hwn : ∀ s : Icc (0 : ℝ) 1, w s * ((‖w s‖⁻¹ : ℝ) : ℂ) ∈ Submonoid.unitSphere ℂ :=
      fun s => by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
          norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_norm]
        exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (hw s s.2))
    let γ : Icc (0 : ℝ) 1 → Circle := fun s => ⟨w s * ((‖w s‖⁻¹ : ℝ) : ℂ), hwn s⟩
    have hγc : Continuous γ := by
      have hwc : Continuous fun s : Icc (0 : ℝ) 1 => w s := by fun_prop
      exact (hwc.mul (Complex.continuous_ofReal.comp
        (hwc.norm.inv₀ fun s => norm_ne_zero_iff.2 (hw s s.2)))).subtype_mk _
    have hcos : ∀ (s : Icc (0 : ℝ) 1) (c : Circle), cosine (γ s) c =
        ((1 - s) * cosine b c + s * cosine z c) * ‖w s‖⁻¹ := fun s c => by
      simp only [cosine, γ, w, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    refine ⟨range γ, ?_, ⟨⟨0, by simp⟩, ?_⟩, ⟨⟨1, by simp⟩, ?_⟩, isPreconnected_range hγc⟩
    · rintro _ ⟨s, rfl⟩
      have hpos : 0 < ‖w s‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hw s s.2))
      refine ⟨fun h => ?_, fun b' hb' hbb => ?_⟩
      · have hn : w s = -((‖w s‖ : ℂ) * b) := by
          have hne' : (‖w s‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw s s.2))
          have h' : w s * ((‖w s‖⁻¹ : ℝ) : ℂ) = -(b : ℂ) := h
          rw [Complex.ofReal_inv, mul_inv_eq_iff_eq_mul₀ hne'] at h'
          exact h'.trans (by ring)
        have he : ((s : ℝ) : ℂ) * z = -(((‖w s‖ + (1 - s) : ℝ) : ℂ) * b) := by
          calc ((s : ℝ) : ℂ) * z = w s - ((1 - s : ℝ) : ℂ) * b := (add_sub_cancel_left _ _).symm
            _ = _ := by conv_lhs => rw [hn]
                        push_cast; ring
        have hs' : (s : ℝ) = ‖w s‖ + (1 - s) := by
          have := congrArg (fun x : ℂ => ‖x‖) he
          simp only [norm_neg, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg s.2.1, abs_of_nonneg (add_nonneg (norm_nonneg (w s))
              (sub_nonneg.2 s.2.2)), mul_one] at this
          exact this
        rw [← hs', ← mul_neg] at he
        refine hz.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 fun h0 => ?_) he)
        rw [h0] at hs'
        linarith [norm_nonneg (w 0)]
      · rw [hcos, hcos, cosine_self]
        refine mul_lt_mul_of_pos_right ?_ hpos
        rcases s.2.1.eq_or_lt with hs | hs
        · rw [← hs]
          simpa using cosine_lt_one hbb.symm
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (cosine_lt_one hbb.symm).le
            (sub_nonneg.2 s.2.2) |>.trans (by rw [mul_one]))
            (mul_lt_mul_of_pos_left (hz.2 b' hb' hbb) hs)
    · refine Circle.ext ?_
      simp [γ, w, Circle.norm_coe]
    · refine Circle.ext ?_
      simp [γ, w, Circle.norm_coe]
  have hcover : ∀ z, z ∉ (⋃ b ∈ P, arc b)ᶜ → ∃ b ∈ P, z ∈ arc b := fun z hz => by
    simpa using hz
  refine ⟨(⋃ b ∈ P, arc b)ᶜ, ?_, ?_, ?_, fun z hz => ?_⟩
  · -- a cut is an antipode or has two nearest points
    have htie : ∀ b b' : Circle, b' ≠ b → {z | cosine z b' = cosine z b}.Finite :=
        fun b b' hbb => by
      set v : ℂ := (b' : ℂ) - b
      have hv : v ≠ 0 := sub_ne_zero.2 fun h => hbb (Circle.ext h)
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(v / starRingEnd ℂ v)) two_pos
      refine (((toFinite {u, -u}).preimage Subtype.val_injective.injOn).subset
        fun z hz => ?_)
      have hre : (z : ℂ).re * v.re + (z : ℂ).im * v.im = 0 := by
        change cosine z b' = cosine z b at hz
        simp only [cosine] at hz
        simp only [v, Complex.sub_re, Complex.sub_im]
        linarith
      have h1 := cosine_self z
      have hz2 : (z : ℂ) ^ 2 * starRingEnd ℂ v = -v := by
        simp only [cosine] at h1
        refine Complex.ext ?_ ?_
        · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.neg_re]
          linear_combination (2 * (z : ℂ).re) * hre - v.re * h1
        · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.neg_im]
          linear_combination (2 * (z : ℂ).im) * hre - v.im * h1
      have hz3 : (z : ℂ) ^ 2 = u ^ 2 := by
        rw [hu, ← neg_div, eq_div_iff ((map_ne_zero (starRingEnd ℂ)).2 hv), hz2]
      exact sq_eq_sq_iff_eq_or_eq_neg.1 hz3
    refine ((hP.biUnion fun b _ => (hP.sdiff (t := {b})).biUnion fun b' hb' =>
      htie b b' hb'.2).union
      (hP.image fun b => -b)).subset fun z hz => ?_
    obtain ⟨b, hb, hmax⟩ := hP.exists_maximalFor (cosine z) P hne
    have hb' : z ∉ arc b := fun h => hz (mem_iUnion₂.2 ⟨b, hb, h⟩)
    by_cases hant : (z : ℂ) = -(b : ℂ)
    · exact Or.inr ⟨b, hb, Circle.ext (by simp [hant])⟩
    · obtain ⟨b', hb'P, hbb, hle⟩ : ∃ b' ∈ P, b' ≠ b ∧ cosine z b ≤ cosine z b' := by
        by_contra h
        push Not at h
        exact hb' ⟨hant, h⟩
      exact Or.inl (mem_iUnion₂.2 ⟨b, hb, mem_iUnion₂.2 ⟨b', ⟨hb'P, hbb⟩,
        le_antisymm (hmax hb'P hle) hle⟩⟩)
  · -- the arcs do not cover the circle
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    obtain ⟨b, hb⟩ := hne
    have hclosed : IsClosed (arc b) := by
      have he : arc b = (⋃ b' ∈ P \ {b}, arc b')ᶜ := by
        refine subset_antisymm (fun z hz hz' => ?_) fun z hz => ?_
        · obtain ⟨b', hb', hzb⟩ := mem_iUnion₂.1 hz'
          exact hb'.2 (heq b' hb'.1 b hb z hzb hz)
        · obtain ⟨b', hb', hzb⟩ := mem_iUnion₂.1 (h.ge (mem_univ z))
          by_cases hbb : b' = b
          · exact hbb ▸ hzb
          · exact absurd (mem_iUnion₂.2 ⟨b', ⟨hb', hbb⟩, hzb⟩) hz
      rw [he]
      exact (isOpen_biUnion fun b' _ => hopen b').isClosed_compl
    have huniv : arc b = univ := IsClopen.eq_univ ⟨hclosed, hopen b⟩ ⟨b, hself b⟩
    exact (huniv.ge (mem_univ (-b))).1 (by simp)
  · exact disjoint_left.2 fun b hb h => h (mem_iUnion₂.2 ⟨b, hb, hself b⟩)
  · obtain ⟨b, hb, hzb⟩ := hcover z hz
    have hsub : arc b ⊆ (⋃ b ∈ P, arc b)ᶜᶜ := fun y hy => by
      rw [compl_compl]
      exact mem_iUnion₂.2 ⟨b, hb, hy⟩
    refine ⟨b, ⟨hb, (hconn b).subset_connectedComponentIn hzb hsub (hself b)⟩,
      fun b' ⟨hb', hmem⟩ => by_contra fun hbb => ?_⟩
    have hpre := isPreconnected_connectedComponentIn (F := (⋃ b ∈ P, arc b)ᶜᶜ) (x := z)
    obtain ⟨y, -, hy1, hy2⟩ := hpre (arc b) (⋃ c ∈ P \ {b}, arc c) (hopen b)
      (isOpen_biUnion fun c _ => hopen c)
      (fun y hy => by
        obtain ⟨c, hc, hyc⟩ := hcover y (connectedComponentIn_subset _ _ hy)
        by_cases hcb : c = b
        · exact Or.inl (hcb ▸ hyc)
        · exact Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, hcb⟩, hyc⟩))
      ⟨z, mem_connectedComponentIn hz, hzb⟩
      ⟨b', hmem, mem_iUnion₂.2 ⟨b', ⟨hb', hbb⟩, hself b'⟩⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy2
    exact hc.2 (heq c hc.1 b hb y hyc hy1)

/-- **The cuts of a space whose components are circles.**  The cuts lie on the components with
points, and on such a component every arc between cuts contains exactly one point. -/
theorem exists_cuts_of_circle_components {X : Type*} [TopologicalSpace X]
    (hX : ∀ x : X, Nonempty (connectedComponent x ≃ₜ Circle)) {P : Set X} (hP : P.Finite) :
    ∃ M : Set X, M.Finite ∧ Disjoint P M ∧
      (∀ b ∈ P, ∃ m ∈ M, m ∈ connectedComponent b) ∧
      ∀ x, x ∉ M → (∃ m ∈ M, m ∈ connectedComponent x) →
        ∃! b, b ∈ P ∧ b ∈ connectedComponentIn Mᶜ x := by
  classical
  let 𝒞 : Set (Set X) := connectedComponent '' P
  have hcomp : ∀ C ∈ 𝒞, ∃ M : Set X, M ⊆ C ∧ M.Finite ∧ M.Nonempty ∧ Disjoint P M ∧
      ∀ x ∈ C, x ∉ M → ∃! b, b ∈ P ∧ b ∈ connectedComponentIn (C \ M) x := by
    rintro _ ⟨b₀, hb₀, rfl⟩
    obtain ⟨e⟩ := hX b₀
    let g : Circle → X := fun z => (e.symm z : X)
    have hg : Injective g := Subtype.val_injective.comp e.symm.injective
    have hgc : Continuous g := continuous_subtype_val.comp e.symm.continuous
    have hrange : range g = connectedComponent b₀ := by
      rw [show g = Subtype.val ∘ e.symm from rfl, range_comp, e.symm.surjective.range_eq,
        image_univ, Subtype.range_coe]
    obtain ⟨M, hMf, hMne, hdisj, huniq⟩ := exists_circle_cuts
      (hP.preimage hg.injOn) ⟨e ⟨b₀, mem_connectedComponent⟩, by simp [g, hb₀]⟩
    refine ⟨g '' M, (image_subset_range _ _).trans hrange.le, hMf.image g, hMne.image g,
      disjoint_left.2 ?_, fun x hx hxM => ?_⟩
    · rintro _ hb ⟨z, hz, rfl⟩
      exact disjoint_left.1 hdisj hb hz
    obtain ⟨z, rfl⟩ := hrange.ge hx
    have hdiff : connectedComponent b₀ \ g '' M = g '' Mᶜ := by
      rw [← hrange, ← image_univ, ← image_sdiff hg, compl_eq_univ_sdiff]
    have hzM : z ∉ M := fun h => hxM ⟨z, h, rfl⟩
    have himg : connectedComponentIn (connectedComponent b₀ \ g '' M) (g z) =
        g '' connectedComponentIn Mᶜ z := by
      rw [hdiff]
      have hemb : IsInducing g := IsEmbedding.subtypeVal.isInducing.comp e.symm.isInducing
      refine subset_antisymm ?_ ?_
      · have hsub := connectedComponentIn_subset (g '' Mᶜ) (g z)
        rw [← image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
        refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
          (mem_connectedComponentIn ⟨z, hzM, rfl⟩) fun y hy => ?_)
        · rw [← hemb.isPreconnected_image,
            image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
          exact isPreconnected_connectedComponentIn
        · obtain ⟨y', hy', h⟩ := hsub hy
          exact hg h ▸ hy'
      · exact (isPreconnected_connectedComponentIn.image g
          hgc.continuousOn).subset_connectedComponentIn
          ⟨z, mem_connectedComponentIn hzM, rfl⟩ (image_mono (connectedComponentIn_subset _ _))
    obtain ⟨b, ⟨hb, hbz⟩, hu⟩ := huniq z hzM
    refine ⟨g b, ⟨hb, himg ▸ ⟨b, hbz, rfl⟩⟩, fun y ⟨hy, hyx⟩ => ?_⟩
    rw [himg] at hyx
    obtain ⟨c, hc, rfl⟩ := hyx
    rw [hu c ⟨hy, hc⟩]
  choose! N hsub hfin hne hdisj huniq using hcomp
  refine ⟨⋃ C ∈ 𝒞, N C, (hP.image _).biUnion hfin,
    disjoint_iUnion₂_right.2 hdisj, fun b hb => ?_, fun x hx ⟨m, hm, hmx⟩ => ?_⟩
  · obtain ⟨m, hm⟩ := hne _ (mem_image_of_mem _ hb)
    exact ⟨m, mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hb, hm⟩, hsub _ (mem_image_of_mem _ hb) hm⟩
  obtain ⟨C, hC, hmC⟩ := mem_iUnion₂.1 hm
  have hCx : C = connectedComponent x := by
    obtain ⟨b₀, hb₀, rfl⟩ := hC
    exact (connectedComponent_eq (hsub _ ⟨b₀, hb₀, rfl⟩ hmC)).trans (connectedComponent_eq hmx).symm
  have hxC : x ∈ C := hCx ▸ mem_connectedComponent
  have hxN : x ∉ N C := fun h => hx (mem_iUnion₂.2 ⟨C, hC, h⟩)
  have hrest : C \ N C ⊆ (⋃ D ∈ 𝒞, N D)ᶜ := fun y hy hy' => by
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 hy'
    obtain ⟨b₀, hb₀, rfl⟩ := hC
    obtain ⟨b₁, hb₁, rfl⟩ := hD
    exact hy.2 ((connectedComponent_eq hy.1).trans
      (connectedComponent_eq (hsub _ ⟨b₁, hb₁, rfl⟩ hyD)).symm ▸ hyD)
  have he : connectedComponentIn (⋃ D ∈ 𝒞, N D)ᶜ x = connectedComponentIn (C \ N C) x :=
    subset_antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) fun y hy =>
        ⟨hCx ▸ isPreconnected_connectedComponentIn.subset_connectedComponent
            (mem_connectedComponentIn hx) hy,
          fun h => connectedComponentIn_subset _ _ hy (mem_iUnion₂.2 ⟨C, hC, h⟩)⟩)
      (connectedComponentIn_mono x hrest)
  rw [he]
  exact huniq C hC x hxC hxN

end Topology
