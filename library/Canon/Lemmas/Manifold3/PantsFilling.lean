/-
Dehn fillings of the annulus with one hole times the circle along two of its boundary tori.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.AnnulusOuterFilling
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The annulus with one hole: an integral slope on the inner circle

Let `P` be the annulus `1/4 ≤ |x| ≤ 2` of the complex plane with the open disc of radius `1/4`
about `3/4` removed. The product `P × S¹` has three boundary tori. Filling the torus over the
inner circle `|x| = 1/4` with an integral slope `l` and the torus over the outer circle `|x| = 2`
with any slope `α/β` gives the solid torus `D² × S¹`.

The filling is made in two stages. Filling the inner torus with the integral slope gives the
product of the disc with one hole and the circle, and the outer slope becomes `α/β - l`. A slide
of the plane, the identity outside the disc of radius `2`, moves the hole to the centre, and the
filling of the outer torus of the annulus times the circle is known.

* `Manifold3.IsDehnFillingGluing.stage`: filling in two stages.
* `Manifold3.PantsFilling.slideHomeomorph`: the slide, from the disc with the hole about `3/4`
  onto the annulus.
* `Manifold3.PantsFilling.isTopologicalManifold_pants_prod_circle`,
  `Manifold3.PantsFilling.boundary_pants_prod_circle`: `P × S¹` is a three-manifold whose boundary
  consists of the three tori.
* `Manifold3.PantsFilling.isDehnFilling_pants`: the solid torus is the filling of `P × S¹`.
* `Manifold3.PantsFilling.isDehnFilling_pants_iff`: the fillings of `P × S¹` with these slopes are
  the spaces homeomorphic to the solid torus.
-/

namespace Manifold3

open Set Metric Topology

section Stage

variable {ι κ : Type*} [Finite ι] [Finite κ] {N N' X : Type*} [TopologicalSpace N]
  [TopologicalSpace N'] [TopologicalSpace X]

/-- Dehn fillings do not depend on the names of the tori: gluing maps stay gluing maps when the
index type is changed along a bijection. -/
theorem IsDehnFillingGluing.comp_equiv (e : κ ≃ ι) {j : N → X}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → X} {T : ι → Set N} {c : ι → Circle → N}
    (h : IsDehnFillingGluing j g T c) :
    IsDehnFillingGluing j (fun k => g (e k)) (fun k => T (e k)) (fun k => c (e k)) := by
  obtain ⟨hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  refine ⟨hj, fun k => hg (e k), fun k k' hne => hdis _ _ fun h => hne (e.injective h), ?_,
    fun k => hint (e k), fun k => hbd (e k), fun k u => hmer (e k) u⟩
  rw [← hcov]
  congr 1
  exact e.surjective.iUnion_comp fun i => range (g i)

/-- Filling in two stages. If `N'` is obtained from `N` by attaching solid tori along the tori
`T i`, by the gluing maps `j` and `g i`, and `X` is obtained from `N'` by attaching solid tori
along the images `j (T' k)` of further tori of `N`, disjoint from the former, then `X` is
obtained from `N` by attaching solid tori along all the tori `T i` and `T' k`. -/
theorem IsDehnFillingGluing.stage {j : N → N'} {g : ι → closedBall (0 : ℂ) 1 × Circle → N'}
    {T : ι → Set N} {c : ι → Circle → N} (h : IsDehnFillingGluing j g T c)
    {j' : N' → X} {g' : κ → closedBall (0 : ℂ) 1 × Circle → X} {T' : κ → Set N}
    {c' : κ → Circle → N}
    (h' : IsDehnFillingGluing j' g' (fun k => j '' T' k) (fun k u => j (c' k u)))
    (hd : ∀ i k, Disjoint (T i) (T' k)) :
    IsDehnFillingGluing (j' ∘ j) (Sum.elim (fun i => j' ∘ g i) g') (Sum.elim T T')
      (Sum.elim c c') := by
  obtain ⟨hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  obtain ⟨hj', hg', hdis', hcov', hint', hbd', hmer'⟩ := h'
  have key : ∀ i k, Disjoint (range (j' ∘ g i)) (range (g' k)) := by
    intro i k
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ hy
    have h1 : j' (g i y) ∈ range j' ∩ range (g' k) := ⟨mem_range_self _, hy⟩
    rw [hint' k] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := h1
    have h2 : j x = g i y := hj'.injective hx'
    have h3 : j x ∈ range j ∩ range (g i) := ⟨mem_range_self _, h2 ▸ mem_range_self _⟩
    rw [hint i] at h3
    obtain ⟨x', hx'T, hx'x⟩ := h3
    obtain rfl : x' = x := hj.injective hx'x
    exact Set.disjoint_left.1 (hd i k) hx'T hx
  refine ⟨hj'.comp hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | k)
    · exact hj'.comp (hg i)
    · exact hg' k
  · rintro (i | k) (i' | k') hne
    · have hii : i ≠ i' := fun h => hne (by rw [h])
      show Disjoint (range (j' ∘ g i)) (range (j' ∘ g i'))
      rw [range_comp, range_comp]
      exact (Set.disjoint_image_iff hj'.injective).2 (hdis i i' hii)
    · exact key i k'
    · exact (key i' k).symm
    · exact hdis' k k' fun h => hne (by rw [h])
  · rw [eq_univ_iff_forall]
    intro x
    rcases eq_univ_iff_forall.1 hcov' x with ⟨y, rfl⟩ | hx
    · rcases eq_univ_iff_forall.1 hcov y with ⟨z, rfl⟩ | hy
      · exact Or.inl ⟨z, rfl⟩
      · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨Sum.inl i, w, rfl⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨Sum.inr k, hk⟩)
  · rintro (i | k)
    · show range (j' ∘ j) ∩ range (j' ∘ g i) = (j' ∘ j) '' T i
      rw [range_comp, range_comp, ← image_inter hj'.injective, hint i, image_image]
      rfl
    · show range (j' ∘ j) ∩ range (g' k) = (j' ∘ j) '' T' k
      apply subset_antisymm
      · rintro x ⟨⟨y, rfl⟩, hx⟩
        have h1 : j' (j y) ∈ range j' ∩ range (g' k) := ⟨mem_range_self _, hx⟩
        rw [hint' k] at h1
        obtain ⟨_, ⟨x', hx', rfl⟩, h2⟩ := h1
        exact ⟨x', hx', h2⟩
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨y, rfl⟩, ?_⟩
        have h1 : j' (j y) ∈ j' '' (j '' T' k) := ⟨j y, ⟨y, hy, rfl⟩, rfl⟩
        rw [← hint' k] at h1
        exact h1.2
  · rintro (i | k)
    · show (j' ∘ g i) '' {x | ‖(x.1 : ℂ)‖ = 1} = (j' ∘ j) '' T i
      rw [image_comp, hbd i, image_image]
      rfl
    · show g' k '' {x | ‖(x.1 : ℂ)‖ = 1} = (j' ∘ j) '' T' k
      rw [hbd' k, image_image]
      rfl
  · rintro (i | k) u
    · show j' (g i (solidTorusMeridian u)) = j' (j (c i u))
      rw [hmer i u]
    · exact hmer' k u

end Stage

namespace PantsFilling

open AnnulusOuterFilling

/-! ### Products twisted along the circle -/

section Twist

variable {A B : Type*}

/-- The map `(x, z) ↦ (a x, z · h x)` from `A × S¹` to `B × S¹`. -/
noncomputable def tw (a : A → B) (h : A → Circle) (p : A × Circle) : B × Circle :=
  (a p.1, p.2 * h p.1)

/-- For a compact space `A`, a Hausdorff space `B`, a continuous injective map `a` and a continuous
map `h`, the map `tw a h` is a closed embedding. -/
theorem isClosedEmbedding_tw [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B]
    [T2Space B] {a : A → B} {h : A → Circle}
    (ha : Continuous a) (hi : Function.Injective a) (hh : Continuous h) :
    IsClosedEmbedding (tw a h) := by
  refine Continuous.isClosedEmbedding
    ((ha.comp continuous_fst).prodMk (continuous_snd.mul (hh.comp continuous_fst))) ?_
  rintro ⟨x, z⟩ ⟨x', z'⟩ hp
  have h1 : a x = a x' := congrArg Prod.fst hp
  have h2 : z * h x = z' * h x' := congrArg Prod.snd hp
  obtain rfl := hi h1
  rw [mul_right_cancel h2]

/-- The map `tw a h` carries the part of `A × S¹` over a set `S` onto the part of `B × S¹` over the
image `a '' S`. -/
theorem image_tw (a : A → B) (h : A → Circle) (S : Set A) :
    tw a h '' {p | p.1 ∈ S} = {y | y.1 ∈ a '' S} := by
  ext ⟨y, z⟩
  constructor
  · rintro ⟨⟨x, z'⟩, hx, hp⟩
    exact ⟨x, hx, congrArg Prod.fst hp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, z * (h x)⁻¹), hx, Prod.ext rfl (inv_mul_cancel_right z (h x))⟩

/-- The image of `tw a h` is the part of `B × S¹` over the image of `a`. -/
theorem range_tw (a : A → B) (h : A → Circle) : range (tw a h) = {y | y.1 ∈ range a} := by
  have := image_tw a h univ
  simpa using this

end Twist

/-! ### Sliding the hole to the centre -/

/-- The ramp: `1` up to `1`, then `2 - r` up to `2`, then `0`. -/
noncomputable def ramp (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

/-- The ramp is `1` at every `r ≤ 1`. -/
theorem ramp_of_le_one {r : ℝ} (h : r ≤ 1) : ramp r = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The ramp is `0` at every `r ≥ 2`. -/
theorem ramp_of_two_le {r : ℝ} (h : 2 ≤ r) : ramp r = 0 := by
  rw [ramp, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The ramp is `2 - r` at every `r` between `1` and `2`. -/
theorem ramp_of_mem {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) : ramp r = 2 - r := by
  rw [ramp, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The ramp does not increase distances: `|ramp r - ramp s| ≤ |r - s|`. -/
theorem abs_ramp_sub_le (r s : ℝ) : |ramp r - ramp s| ≤ |r - s| := by
  have h1 : |max 0 (min 1 (2 - r)) - max 0 (min 1 (2 - s))| ≤
      |min 1 (2 - r) - min 1 (2 - s)| := by
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min 1 (2 - r) - min 1 (2 - s)| ≤ |(2 - r) - (2 - s)| := by
    have h := abs_min_sub_min_le_max 1 (2 - r) 1 (2 - s)
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h
  have h3 : |(2 - r) - (2 - s)| = |r - s| := by
    rw [show (2 - r) - (2 - s) = -(r - s) by ring, abs_neg]
  unfold ramp
  linarith

/-- The ramp is continuous. -/
theorem continuous_ramp : Continuous ramp :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

/-- The slide `x ↦ x - (3/4) ramp |x|`: the translation by `-3/4` on the unit disc and the
identity outside the disc of radius `2`. -/
noncomputable def slide (x : ℂ) : ℂ := x - ((3 / 4 * ramp ‖x‖ : ℝ) : ℂ)

/-- The slide is continuous. -/
theorem continuous_slide : Continuous slide :=
  continuous_id.sub (Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_ramp.comp continuous_norm)))

/-- On the closed unit disc the slide is the translation by `-3/4`. -/
theorem slide_of_norm_le_one {x : ℂ} (h : ‖x‖ ≤ 1) : slide x = x - 3 / 4 := by
  rw [slide, ramp_of_le_one h]
  push_cast
  ring

/-- The slide fixes every point `x` with `|x| ≥ 2`. -/
theorem slide_of_two_le_norm {x : ℂ} (h : 2 ≤ ‖x‖) : slide x = x := by
  rw [slide, ramp_of_two_le h]
  simp

/-- The displacements `(3/4) ramp |x|` and `(3/4) ramp |y|` of the slide at two points differ by at
most `(3/4) |x - y|`. -/
theorem norm_slide_sub_le (x y : ℂ) :
    ‖((3 / 4 * ramp ‖x‖ : ℝ) : ℂ) - ((3 / 4 * ramp ‖y‖ : ℝ) : ℂ)‖ ≤ 3 / 4 * ‖x - y‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have h1 := abs_ramp_sub_le ‖x‖ ‖y‖
  have h2 := abs_norm_sub_norm_le x y
  nlinarith

/-- The slide is injective. -/
theorem slide_injective : Function.Injective slide := by
  intro x y h
  have h1 : x - y = ((3 / 4 * ramp ‖x‖ : ℝ) : ℂ) - ((3 / 4 * ramp ‖y‖ : ℝ) : ℂ) := by
    unfold slide at h
    linear_combination h
  have h2 := norm_slide_sub_le x y
  rw [← h1] at h2
  have h3 : ‖x - y‖ = 0 := by
    have := norm_nonneg (x - y)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- The slide is surjective. -/
theorem slide_surjective : Function.Surjective slide := by
  intro y
  have hc : ContractingWith (3 / 4 : NNReal) fun x : ℂ => y + ((3 / 4 * ramp ‖x‖ : ℝ) : ℂ) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    exact_mod_cast norm_slide_sub_le x x'
  have h : y + ((3 / 4 * ramp ‖ContractingWith.fixedPoint _ hc‖ : ℝ) : ℂ) =
      ContractingWith.fixedPoint _ hc := ContractingWith.fixedPoint_isFixedPt hc
  refine ⟨ContractingWith.fixedPoint _ hc, ?_⟩
  unfold slide
  linear_combination -h

/-- The disc of radius `2` with the hole of radius `1/4` about `3/4`. -/
abbrev OffAnn : Set ℂ := closedBall (0 : ℂ) 2 \ ball (3 / 4 : ℂ) (1 / 4)

/-- A point `x` lies in `OffAnn` exactly when `|x| ≤ 2` and `x` is at distance at least `1/4` from
`3/4`. -/
theorem mem_offAnn {x : ℂ} : x ∈ OffAnn ↔ ‖x‖ ≤ 2 ∧ 1 / 4 ≤ ‖x - 3 / 4‖ := by
  simp only [OffAnn, mem_sdiff, mem_closedBall_zero_iff, mem_ball, dist_eq_norm, not_lt]

/-- A point `x` lies in the annulus `Ann` exactly when `1/4 ≤ |x| ≤ 2`. -/
theorem mem_ann {x : ℂ} : x ∈ Ann ↔ ‖x‖ ≤ 2 ∧ 1 / 4 ≤ ‖x‖ := by
  simp only [Ann, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]

/-- The slide carries a point `x` into the annulus `Ann` exactly when `x` lies in the disc with the
hole about `3/4`. -/
theorem slide_mem_ann_iff {x : ℂ} : slide x ∈ Ann ↔ x ∈ OffAnn := by
  rw [mem_ann, mem_offAnn]
  rcases le_total ‖x‖ 1 with h1 | h1
  · rw [slide_of_norm_le_one h1]
    have h2 := norm_sub_le x (3 / 4)
    have h3 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    rw [h3] at h2
    constructor
    · rintro ⟨-, h⟩
      exact ⟨by linarith, h⟩
    · rintro ⟨-, h⟩
      exact ⟨by linarith, h⟩
  rcases le_total ‖x‖ 2 with h2 | h2
  · have hr := ramp_of_mem h1 h2
    have e : slide x = x - ((3 / 4 * (2 - ‖x‖) : ℝ) : ℂ) := by rw [slide, hr]
    have hn : ‖((3 / 4 * (2 - ‖x‖) : ℝ) : ℂ)‖ = 3 / 4 * (2 - ‖x‖) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    have h3 := norm_sub_le x ((3 / 4 * (2 - ‖x‖) : ℝ) : ℂ)
    have h4 := norm_sub_norm_le x ((3 / 4 * (2 - ‖x‖) : ℝ) : ℂ)
    rw [hn] at h3 h4
    have h5 : 1 / 4 ≤ ‖x - 3 / 4‖ := by
      have h6 := norm_sub_norm_le x (3 / 4)
      have h7 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
      rw [h7] at h6
      linarith
    rw [e]
    exact ⟨fun _ => ⟨h2, h5⟩, fun _ => ⟨by linarith, by linarith⟩⟩
  · rw [slide_of_two_le_norm h2]
    have h5 : 1 / 4 ≤ ‖x - 3 / 4‖ := by
      have h6 := norm_sub_norm_le x (3 / 4)
      have h7 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
      rw [h7] at h6
      linarith
    exact ⟨fun h => ⟨h.1, h5⟩, fun h => ⟨h.1, by linarith⟩⟩

/-- The disc with the hole about `3/4` is compact. -/
instance : CompactSpace OffAnn :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball)

/-- The slide as a homeomorphism from the disc with the hole about `3/4` onto the annulus. -/
noncomputable def slideHomeomorph : OffAnn ≃ₜ Ann :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x : OffAnn => (⟨slide x, slide_mem_ann_iff.2 x.2⟩ : Ann))
      ⟨fun x y h => Subtype.ext (slide_injective (congrArg Subtype.val h)), fun y => by
        obtain ⟨x, hx⟩ := slide_surjective y
        exact ⟨⟨x, slide_mem_ann_iff.1 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩)
    ((continuous_slide.comp continuous_subtype_val).subtype_mk _)

/-- The homeomorphism `slideHomeomorph` is the slide on the underlying complex numbers. -/
theorem coe_slideHomeomorph (x : OffAnn) : (slideHomeomorph x : ℂ) = slide x := rfl

/-! ### Filling the outer torus of the disc with a hole -/

/-- The solid torus `D² × S¹` is the Dehn filling of the product of the disc with the hole about
`3/4` and the circle along its outer boundary torus `|x| = 2`, with slope a curve `γ` with the
coordinates `t ↦ (2 t ^ β, t ^ α)`, for coprime `α` and `β`. -/
theorem isDehnFilling_offAnn_outer {a c α β : ℤ} (h : a * β + c * α = 1)
    (γ : Circle → OffAnn × Circle)
    (hγ : ∀ t, ((γ t).1 : ℂ) = 2 * ((t ^ β : Circle) : ℂ) ∧ (γ t).2 = t ^ α) :
    IsDehnFilling (OffAnn × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 2}) (fun _ => γ)
      (closedBall (0 : ℂ) 1 × Circle) := by
  have hfix : ∀ x : OffAnn, ‖(x : ℂ)‖ = 2 → (slideHomeomorph x : ℂ) = x := fun x hx => by
    rw [coe_slideHomeomorph, slide_of_two_le_norm hx.ge]
  have hn : ∀ t, ‖((γ t).1 : ℂ)‖ = 2 := fun t => by
    rw [(hγ t).1, norm_mul, Circle.norm_coe]
    norm_num
  have h1 := isDehnFilling_outer h
    (fun t => (slideHomeomorph.prodCongr (Homeomorph.refl Circle)) (γ t))
    (fun t => ⟨(hfix _ (hn t)).trans (hγ t).1, (hγ t).2⟩)
  have h2 := h1.of_homeomorph (slideHomeomorph.prodCongr (Homeomorph.refl Circle)).symm
  have eT : (fun _ : Fin 1 => (slideHomeomorph.prodCongr (Homeomorph.refl Circle)).symm ''
      {x : Ann × Circle | ‖(x.1 : ℂ)‖ = 2}) =
      fun _ : Fin 1 => {x : OffAnn × Circle | ‖(x.1 : ℂ)‖ = 2} := by
    funext _
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : ‖(y.1 : ℂ)‖ = 2 := hy
      obtain ⟨x', hx'⟩ := slideHomeomorph.surjective y.1
      have e1 : (slideHomeomorph.prodCongr (Homeomorph.refl Circle)).symm y = (x', y.2) := by
        rw [Homeomorph.symm_apply_eq]
        exact Prod.ext hx'.symm rfl
      rw [e1]
      show ‖(x' : ℂ)‖ = 2
      have e2 : slide x' = y.1 := congrArg Subtype.val hx'
      have e3 : slide x' ∈ Ann := slide_mem_ann_iff.2 x'.2
      by_contra hne
      have hlt : ‖(x' : ℂ)‖ < 2 := lt_of_le_of_ne (mem_offAnn.1 x'.2).1 hne
      -- the slide moves the open disc of radius `2` into itself
      have e4 : slide (2 * (y.1 : ℂ) / 2) = y.1 := by
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0), slide_of_two_le_norm hy'.ge]
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at e4
      have e5 : (x' : ℂ) = y.1 := slide_injective (e2.trans e4.symm)
      rw [e5, hy'] at hlt
      exact lt_irrefl _ hlt
    · intro hx
      have hx' : ‖(x.1 : ℂ)‖ = 2 := hx
      refine ⟨(slideHomeomorph.prodCongr (Homeomorph.refl Circle)) x, ?_,
        Homeomorph.symm_apply_apply _ _⟩
      show ‖(slideHomeomorph x.1 : ℂ)‖ = 2
      rw [hfix _ hx', hx']
  have ec : (fun (_ : Fin 1) (u : Circle) =>
      (slideHomeomorph.prodCongr (Homeomorph.refl Circle)).symm
        ((slideHomeomorph.prodCongr (Homeomorph.refl Circle)) (γ u))) = fun _ => γ := by
    funext _ u
    exact Homeomorph.symm_apply_apply _ _
  rw [eT, ec] at h2
  exact h2

/-! ### Filling the inner torus with an integral slope -/

/-- The annulus `1/4 ≤ |x| ≤ 2` with the open disc of radius `1/4` about `3/4` removed. -/
abbrev Pants : Set ℂ := (closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) \ ball (3 / 4 : ℂ) (1 / 4)

/-- A point `x` lies in `Pants` exactly when `1/4 ≤ |x| ≤ 2` and `x` is at distance at least `1/4`
from `3/4`. -/
theorem mem_pants {x : ℂ} : x ∈ Pants ↔ ‖x‖ ≤ 2 ∧ 1 / 4 ≤ ‖x‖ ∧ 1 / 4 ≤ ‖x - 3 / 4‖ := by
  simp only [Pants, mem_sdiff, mem_closedBall_zero_iff, mem_ball, dist_eq_norm, not_lt, and_assoc,
    sub_zero]

/-- The annulus with one hole is compact. -/
instance : CompactSpace Pants :=
  isCompact_iff_compactSpace.mp
    (((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball).diff isOpen_ball)

/-- The annulus with one hole as the closed disc of radius `2` with two round holes of radius
`1/4`, about `0` and about `3/4`. -/
theorem mem_pants_iff (z : ℂ) :
    z ∈ Pants ↔ ‖z - 0‖ ≤ 2 ∧ ∀ j : Bool, (1 / 4 : ℝ) ≤ ‖z - bif j then (3 / 4 : ℂ) else 0‖ := by
  rw [mem_pants, Bool.forall_bool]
  simp

/-- The closed discs of the two holes of the annulus with one hole lie in the open disc of radius
`2`. -/
theorem norm_hole_sub_add_lt_two (j : Bool) :
    ‖(bif j then (3 / 4 : ℂ) else 0) - 0‖ + (1 / 4 : ℝ) < 2 := by
  cases j <;> norm_num

/-- The closed discs of the two holes of the annulus with one hole are disjoint. -/
theorem quarter_add_quarter_lt_norm_hole_sub (j k : Bool) (hjk : j ≠ k) :
    (1 / 4 : ℝ) + 1 / 4 < ‖(bif j then (3 / 4 : ℂ) else 0) - bif k then (3 / 4 : ℂ) else 0‖ := by
  cases j <;> cases k <;> first | exact absurd rfl hjk | norm_num

/-- The annulus with one hole times the circle is a three-manifold with boundary. -/
theorem isTopologicalManifold_pants_prod_circle :
    TopManifold.IsTopologicalManifold 3 (Pants × Circle) :=
  TopManifold.isTopologicalManifold_prod_circle_of_roundHoles
    (b := fun j : Bool => bif j then (3 / 4 : ℂ) else 0) (r := fun _ => 1 / 4) two_pos
    (fun _ => by norm_num) mem_pants_iff norm_hole_sub_add_lt_two
    quarter_add_quarter_lt_norm_hole_sub

/-- The boundary of the annulus with one hole times the circle consists of the tori over the outer
circle `|x| = 2`, over the inner circle `|x| = 1/4` and over the circle of the hole. -/
theorem boundary_pants_prod_circle :
    TopManifold.boundary 3 (Pants × Circle) =
      {x | ‖(x.1 : ℂ)‖ = 2 ∨ ‖(x.1 : ℂ)‖ = 1 / 4 ∨ ‖(x.1 : ℂ) - 3 / 4‖ = 1 / 4} := by
  rw [TopManifold.boundary_prod_circle_of_roundHoles
    (b := fun j : Bool => bif j then (3 / 4 : ℂ) else 0) (r := fun _ => 1 / 4) two_pos
    (fun _ => by norm_num) mem_pants_iff norm_hole_sub_add_lt_two
    quarter_add_quarter_lt_norm_hole_sub]
  ext x
  simp

/-- A point of the annulus with one hole is not `0`. -/
theorem ne_zero_of_mem_pants {x : ℂ} (hx : x ∈ Pants) : x ≠ 0 := by
  rintro rfl
  have := (mem_pants.1 hx).2.1
  norm_num at this

/-- The inclusion of the annulus with one hole into the disc with one hole. -/
def incl (x : Pants) : OffAnn :=
  ⟨x, mem_offAnn.2 ⟨(mem_pants.1 x.2).1, (mem_pants.1 x.2).2.2⟩⟩

/-- The inclusion of the annulus with one hole into the disc with one hole is continuous. -/
theorem continuous_incl : Continuous incl :=
  continuous_subtype_val.subtype_mk _

/-- The inclusion of the annulus with one hole into the disc with one hole is injective. -/
theorem incl_injective : Function.Injective incl := fun _ _ h =>
  Subtype.ext (congrArg (fun y : OffAnn => (y : ℂ)) h)

/-- The disc of radius `1/4` about `0`, which fills the inner hole. -/
noncomputable def disc (w : closedBall (0 : ℂ) 1) : OffAnn :=
  ⟨(w : ℂ) / 4, by
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have hn : ‖(w : ℂ) / 4‖ = ‖(w : ℂ)‖ / 4 := by
      rw [norm_div]
      norm_num
    have h := norm_sub_norm_le (3 / 4 : ℂ) ((w : ℂ) / 4)
    have h3 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    rw [h3, hn, norm_sub_rev] at h
    exact mem_offAnn.2 ⟨by rw [hn]; linarith, by linarith⟩⟩

/-- The disc that fills the inner hole is continuous. -/
theorem continuous_disc : Continuous disc :=
  (continuous_subtype_val.div_const 4).subtype_mk _

/-- The disc that fills the inner hole is injective. -/
theorem disc_injective : Function.Injective disc := by
  intro w w' h
  have h1 : (w : ℂ) / 4 = (w' : ℂ) / 4 := congrArg (fun y : OffAnn => (y : ℂ)) h
  exact Subtype.ext (by linear_combination 4 * h1)

/-- The twist over the annulus with one hole, of degree `-l` on the inner and on the outer
circle. -/
noncomputable def hA (l : ℤ) (x : Pants) : Circle := dir (x : ℂ) ^ (-l)

/-- The twist `hA l` over the annulus with one hole is continuous. -/
theorem continuous_hA (l : ℤ) : Continuous (hA l) :=
  (continuous_dir_comp continuous_subtype_val fun x => ne_zero_of_mem_pants x.2).zpow _

/-- The annulus with one hole and the disc that fills the inner hole cover the disc with one hole.
-/
theorem range_incl_union_range_disc : range incl ∪ range disc = univ := by
  rw [eq_univ_iff_forall]
  intro y
  rcases le_or_gt (1 / 4) ‖(y : ℂ)‖ with h | h
  · exact Or.inl ⟨⟨y, mem_pants.2 ⟨(mem_offAnn.1 y.2).1, h, (mem_offAnn.1 y.2).2⟩⟩, rfl⟩
  · have hn : ‖4 * (y : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]
      linarith
    refine Or.inr ⟨⟨4 * (y : ℂ), mem_closedBall_zero_iff.2 hn⟩, Subtype.ext ?_⟩
    show 4 * (y : ℂ) / 4 = y
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0)]

/-- The disc that fills the inner hole carries the unit circle onto the inner circle `|x| = 1/4` of
the annulus with one hole. -/
theorem image_disc_sphere :
    disc '' {w | ‖(w : ℂ)‖ = 1} = incl '' {x | ‖(x : ℂ)‖ = 1 / 4} := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ)‖ = 1 := hw
    have hn : ‖(w : ℂ) / 4‖ = 1 / 4 := by
      rw [norm_div, hw']
      norm_num
    have hmem : (w : ℂ) / 4 ∈ Pants :=
      mem_pants.2 ⟨(mem_offAnn.1 (disc w).2).1, hn.ge, (mem_offAnn.1 (disc w).2).2⟩
    exact ⟨⟨_, hmem⟩, hn, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖(x : ℂ)‖ = 1 / 4 := hx
    have hn : ‖4 * (x : ℂ)‖ = 1 := by
      rw [norm_mul, hx']
      norm_num
    refine ⟨⟨4 * (x : ℂ), mem_closedBall_zero_iff.2 hn.le⟩, hn, Subtype.ext ?_⟩
    show 4 * (x : ℂ) / 4 = x
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0)]

/-- The annulus with one hole meets the disc that fills the inner hole exactly in the inner circle
`|x| = 1/4`. -/
theorem range_incl_inter_range_disc :
    range incl ∩ range disc = incl '' {x | ‖(x : ℂ)‖ = 1 / 4} := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨image_subset_range _ _ hy, ?_⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨w, hw⟩⟩
    refine ⟨x, ?_, rfl⟩
    have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have e : (w : ℂ) / 4 = x := congrArg (fun y : OffAnn => (y : ℂ)) hw
    have hn : ‖(x : ℂ)‖ = ‖(w : ℂ)‖ / 4 := by
      rw [← e, norm_div]
      norm_num
    have h1 := (mem_pants.1 x.2).2.1
    show ‖(x : ℂ)‖ = 1 / 4
    linarith
  · rw [← image_disc_sphere] at hy
    exact image_subset_range _ _ hy

/-- The first stage: the product of the disc with the hole about `3/4` and the circle is obtained
from the product of the annulus with one hole and the circle by attaching a solid torus along the
inner torus `|x| = 1/4`, with slope a curve `γ` with the coordinates `t ↦ (t / 4, t ^ l)`. -/
theorem isDehnFillingGluing_inner (l : ℤ) (γ : Circle → Pants × Circle)
    (hγ : ∀ t, ((γ t).1 : ℂ) = 1 / 4 * (t : ℂ) ∧ (γ t).2 = t ^ l) :
    IsDehnFillingGluing (tw incl (hA l)) (fun _ : Fin 1 => tw disc fun _ => 1)
      (fun _ : Fin 1 => {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 1 / 4}) (fun _ => γ) := by
  refine ⟨isClosedEmbedding_tw continuous_incl incl_injective (continuous_hA l),
    fun _ => isClosedEmbedding_tw continuous_disc disc_injective continuous_const,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_, fun _ u => ?_⟩
  · rw [iUnion_const, range_tw, range_tw, eq_univ_iff_forall]
    intro y
    exact eq_univ_iff_forall.1 range_incl_union_range_disc y.1
  · show range (tw incl (hA l)) ∩ range (tw disc fun _ => 1) =
      tw incl (hA l) '' {p | p.1 ∈ {x : Pants | ‖(x : ℂ)‖ = 1 / 4}}
    rw [image_tw, range_tw, range_tw, ← range_incl_inter_range_disc]
    rfl
  · show tw disc (fun _ => 1) '' {p | p.1 ∈ {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1}} =
      tw incl (hA l) '' {p | p.1 ∈ {x : Pants | ‖(x : ℂ)‖ = 1 / 4}}
    rw [image_tw, image_tw, image_disc_sphere]
  · obtain ⟨h1, h2⟩ := hγ u
    have e1 : ((γ u).1 : ℂ) = (((1 / 4 : ℝ) : ℝ) : ℂ) * (u : ℂ) := by
      rw [h1]
      push_cast
      ring
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (u : ℂ) / 4 = ((γ u).1 : ℂ)
      rw [h1]
      ring
    · show (1 : Circle) * 1 = (γ u).2 * dir ((γ u).1 : ℂ) ^ (-l)
      rw [e1, dir_mul_coe (by norm_num) u, h2, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

/-! ### The two stages together -/

/-- **The annulus with one hole.** The solid torus `D² × S¹` is the Dehn filling of the product of
the annulus with one hole and the circle along the outer torus `|x| = 2`, with slope a curve with
the coordinates `t ↦ (2 t ^ β, t ^ α)` for coprime `α` and `β`, and along the inner torus
`|x| = 1/4`, with slope a curve with the coordinates `t ↦ (t / 4, t ^ l)`. -/
theorem isDehnFilling_pants (l : ℤ) {a c α β : ℤ} (h : a * β + c * α = 1)
    {T : Fin 2 → Set (Pants × Circle)} {γ : Fin 2 → Circle → Pants × Circle}
    (hT₀ : T 0 = {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hγ₀ : ∀ t, ((γ 0 t).1 : ℂ) = 2 * ((t ^ β : Circle) : ℂ) ∧ (γ 0 t).2 = t ^ α)
    (hγ₁ : ∀ t, ((γ 1 t).1 : ℂ) = 1 / 4 * (t : ℂ) ∧ (γ 1 t).2 = t ^ l) :
    IsDehnFilling (Pants × Circle) T γ (closedBall (0 : ℂ) 1 × Circle) := by
  have hA1 := isDehnFillingGluing_inner l (γ 1) hγ₁
  -- the outer slope in the disc with one hole
  have h' : (a + c * l) * β + c * (α - β * l) = 1 := by linear_combination h
  have hB := isDehnFilling_offAnn_outer h' (fun t => tw incl (hA l) (γ 0 t)) (fun t => by
    obtain ⟨h1, h2⟩ := hγ₀ t
    refine ⟨h1, ?_⟩
    show (γ 0 t).2 * dir ((γ 0 t).1 : ℂ) ^ (-l) = t ^ (α - β * l)
    have e1 : ((γ 0 t).1 : ℂ) = (((2 : ℝ) : ℝ) : ℂ) * ((t ^ β : Circle) : ℂ) := by
      rw [h1]
      push_cast
      ring
    rw [e1, dir_mul_coe (by norm_num) (t ^ β), h2, ← zpow_mul, ← zpow_add]
    congr 1
    ring)
  obtain ⟨j', g', hg'⟩ := hB.exists_via
  have eT : (fun _ : Fin 1 => {x : OffAnn × Circle | ‖(x.1 : ℂ)‖ = 2}) =
      fun _ : Fin 1 => tw incl (hA l) '' {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 2} := by
    funext _
    have e : {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 2} =
        {p | p.1 ∈ {x : Pants | ‖(x : ℂ)‖ = 2}} := rfl
    rw [e, image_tw]
    ext y
    constructor
    · intro hy
      have hy' : ‖(y.1 : ℂ)‖ = 2 := hy
      exact ⟨⟨y.1, mem_pants.2 ⟨hy'.le, by rw [hy']; norm_num, (mem_offAnn.1 y.1.2).2⟩⟩, hy', rfl⟩
    · rintro ⟨x, hx, hxy⟩
      have hx' : ‖(x : ℂ)‖ = 2 := hx
      show ‖(y.1 : ℂ)‖ = 2
      rw [← hxy]
      exact hx'
  rw [eT] at hg'
  have hd : ∀ (i k : Fin 1), Disjoint {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 1 / 4}
      {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 2} := by
    intro _ _
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : ‖(x.1 : ℂ)‖ = 1 / 4 := hx
    have h2 : ‖(x.1 : ℂ)‖ = 2 := hx'
    rw [h1] at h2
    norm_num at h2
  have h2 := (hA1.stage hg' hd).comp_equiv
    ((finSumFinEquiv (m := 1) (n := 1)).symm.trans (Equiv.sumComm (Fin 1) (Fin 1)))
  have hT : T = fun k : Fin 2 => Sum.elim
      (fun _ : Fin 1 => {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 1 / 4})
      (fun _ : Fin 1 => {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 2})
      (((finSumFinEquiv (m := 1) (n := 1)).symm.trans (Equiv.sumComm (Fin 1) (Fin 1))) k) := by
    funext k
    fin_cases k
    · exact hT₀
    · exact hT₁
  have hc : γ = fun k : Fin 2 => Sum.elim (fun _ : Fin 1 => γ 1) (fun _ : Fin 1 => γ 0)
      (((finSumFinEquiv (m := 1) (n := 1)).symm.trans (Equiv.sumComm (Fin 1) (Fin 1))) k) := by
    funext k
    fin_cases k <;> rfl
  have h3 : IsDehnFillingVia (j' ∘ tw incl (hA l)) T γ := by
    rw [hT, hc]
    exact ⟨_, h2⟩
  refine h3.isDehnFilling_of_subset_boundary isTopologicalManifold_pants_prod_circle
    (fun i x hx => ?_)
  rw [boundary_pants_prod_circle]
  fin_cases i
  · have hx' : x ∈ T 0 := hx
    rw [hT₀] at hx'
    exact Or.inl hx'
  · have hx' : x ∈ T 1 := hx
    rw [hT₁] at hx'
    exact Or.inr (Or.inl hx')

/-- The fillings of the product of the annulus with one hole and the circle along the outer torus
with the slope `α/β` and along the inner torus with the integral slope `l` are the spaces
homeomorphic to the solid torus `D² × S¹`. -/
theorem isDehnFilling_pants_iff (l : ℤ) {a c α β : ℤ} (h : a * β + c * α = 1)
    {T : Fin 2 → Set (Pants × Circle)} {γ : Fin 2 → Circle → Pants × Circle}
    (hT₀ : T 0 = {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hγ₀ : ∀ t, ((γ 0 t).1 : ℂ) = 2 * ((t ^ β : Circle) : ℂ) ∧ (γ 0 t).2 = t ^ α)
    (hγ₁ : ∀ t, ((γ 1 t).1 : ℂ) = 1 / 4 * (t : ℂ) ∧ (γ 1 t).2 = t ^ l)
    (X : Type*) [TopologicalSpace X] :
    IsDehnFilling (Pants × Circle) T γ X ↔ Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ X) :=
  ⟨fun hX => (isDehnFilling_pants l h hT₀ hT₁ hγ₀ hγ₁).nonempty_homeomorph hX,
    fun ⟨e⟩ => (isDehnFilling_pants l h hT₀ hT₁ hγ₀ hγ₁).of_homeomorph_right e⟩

end PantsFilling

end Manifold3
