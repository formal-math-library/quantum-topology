/-
Pointed Heegaard diagrams of genus one with two basepoints on the product of the 2-sphere and
the circle.
-/
import Canon.Lemmas.Manifold3.SphereCirclePants
import Canon.Lemmas.Manifold3.SphereHandleslide

/-!
# Pointed Heegaard diagrams with two basepoints on the product of the 2-sphere and the circle

On the Heegaard torus of the product of the 2-sphere and the circle, an equator over a point of
the left half of the circle and the small circle `hole r` cut the torus into two pieces: the
disc inside the small circle, and the rest, a torus with two holes.  With one basepoint in
either piece, two such pairs of circles form a pointed Heegaard diagram of genus one with two
basepoints, in which no lower circle meets an upper circle.

## Main definitions and results

* `Manifold3.SphereCircle.isPreconnected_norm_mem_inter`: an annulus about `0` without a disc
  about `1` is connected.
* `Manifold3.SphereCircle.pantsBasepoints`: the two basepoints.
* `Manifold3.SphereCircle.components_equator_hole`: every piece of the torus cut along an
  equator and a small circle holds exactly one basepoint.
* `Manifold3.SphereCircle.exists_disc_hole`: the small circle bounds a disc in either solid
  torus.
* `Manifold3.SphereCircle.isPointedHeegaardDiagram_equator_hole`: the pointed Heegaard diagrams;
  `Manifold3.SphereCircle.isPointedHeegaardDiagram_pants` and
  `Manifold3.SphereCircle.isPointedHeegaardDiagram_pants'` are the two diagrams whose lower
  equators are the two boundary equators of the pair of pants
  `Manifold3.SphereCircle.torusPants`.
-/

noncomputable section

namespace Manifold3

namespace SphereCircle

open Set Metric Topology

/-! ### Connected subsets of the annulus and of the torus -/

/-- The complex numbers whose norm lies in a connected set of non-negative numbers and whose
distance from `1` is more than `r < 1` form a connected set: an annulus about `0` without a disc
about `1`. -/
theorem isPreconnected_norm_mem_inter {s : Set ℝ} (hs : IsPreconnected s) (h0 : ∀ t ∈ s, 0 ≤ t)
    {r : ℝ} (hr : r < 1) : IsPreconnected {z : ℂ | ‖z‖ ∈ s ∧ r < ‖z - 1‖} := by
  -- polar coordinates about `0`, with the angle measured from the negative real axis
  set G : ℝ × ℝ → ℂ := fun q => -((q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) with hG
  have hGc : Continuous G := by fun_prop
  have hsq : ∀ t θ : ℝ, ‖G (t, θ) - 1‖ ^ 2 = t ^ 2 + 2 * t * Real.cos θ + 1 := by
    intro t θ
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hG, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, Complex.one_re, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.one_im,
      add_zero]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  set W : Set (ℝ × ℝ) := {q | q.1 ∈ s ∧ q.2 ∈ Icc (-Real.pi) Real.pi ∧ r < ‖G q - 1‖} with hW
  have hset : {z : ℂ | ‖z‖ ∈ s ∧ r < ‖z - 1‖} = G '' W := by
    ext z
    constructor
    · rintro ⟨hz, hzr⟩
      have hz' : G (‖z‖, Complex.arg (-z)) = z := by
        have h := Complex.norm_mul_exp_arg_mul_I (-z)
        rw [norm_neg] at h
        simp only [hG]
        rw [h, neg_neg]
      refine ⟨(‖z‖, Complex.arg (-z)),
        ⟨hz, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩, hz'⟩
      rw [hz']
      exact hzr
    · rintro ⟨⟨t, θ⟩, ⟨ht, -, hzr⟩, rfl⟩
      refine ⟨?_, hzr⟩
      have h : ‖G (t, θ)‖ = t := by
        simp only [hG]
        rw [norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (h0 t ht)]
      rw [h]
      exact ht
  rw [hset]
  refine IsPreconnected.image ?_ _ hGc.continuousOn
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · have h : W = ∅ := by
      ext q
      simp [hW]
    rw [h]
    exact isPreconnected_empty
  -- the core: the points on the negative real axis
  set C : Set (ℝ × ℝ) := (fun t : ℝ => (t, (0 : ℝ))) '' s with hC
  have hCc : IsPreconnected C :=
    hs.image _ (by fun_prop : Continuous fun t : ℝ => (t, (0 : ℝ))).continuousOn
  have hCW : C ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨ht, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, hr.trans_le ?_⟩
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsq, Real.cos_zero]
    nlinarith [h0 t ht]
  -- the arc from a point to the negative real axis
  set S : ℝ × ℝ → Set (ℝ × ℝ) := fun q => (fun l : ℝ => (q.1, l * q.2)) '' Icc 0 1 with hS
  have hSc : ∀ q, IsPreconnected (S q) := fun q =>
    isPreconnected_Icc.image _ (by fun_prop : Continuous fun l : ℝ => (q.1, l * q.2)).continuousOn
  have hSW : ∀ q ∈ W, S q ⊆ W := by
    rintro ⟨t, θ⟩ ⟨ht, hθ, hzr⟩ _ ⟨l, hl, rfl⟩
    have hθ' : |θ| ≤ Real.pi := abs_le.2 hθ
    have hlθ : |l * θ| ≤ |θ| := by
      rw [abs_mul, abs_of_nonneg hl.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hl.2
    refine ⟨ht, abs_le.1 (hlθ.trans hθ'), hzr.trans_le ?_⟩
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsq, hsq]
    have hcos : Real.cos θ ≤ Real.cos (l * θ) := by
      rw [← Real.cos_abs θ, ← Real.cos_abs (l * θ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ' hlθ
    nlinarith [h0 t ht]
  have hU : W = ⋃ q : W, S q ∪ C := by
    refine Subset.antisymm (fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩,
      by simp⟩⟩) (iUnion_subset fun q => union_subset (hSW q q.2) hCW)
  rw [hU]
  refine isPreconnected_iUnion ⟨(t₀, 0), mem_iInter.2 fun q => Or.inr ⟨t₀, ht₀, rfl⟩⟩ fun q => ?_
  exact IsPreconnected.union' ⟨(q.1.1, 0), ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩,
    ⟨q.1.1, q.2.1, rfl⟩⟩ (hSc q) hCc


/-- The image under the annulus map of an annulus about `0` without a disc about `1` is
connected. -/
theorem isPreconnected_annulusMap_image {s : Set ℝ} (hs : IsPreconnected s)
    (h0 : ∀ t ∈ s, 1 / 4 ≤ t) {r : ℝ} (hr : r < 1) :
    IsPreconnected (annulusMap '' {z : ℂ | ‖z‖ ∈ s ∧ r < ‖z - 1‖}) := by
  refine (isPreconnected_norm_mem_inter hs (fun t ht => by linarith [h0 t ht]) hr).image _
    (continuousOn_annulusMap.mono fun z hz h => ?_)
  have h1 := h0 _ hz.1
  rw [mem_singleton_iff.1 h, norm_zero] at h1
  norm_num at h1

/-- The reflected image under the annulus map of an annulus about `0` is connected. -/
theorem isPreconnected_mirror_annulusMap_image {s : Set ℝ} (hs : IsPreconnected s)
    (h0 : ∀ t ∈ s, 1 / 4 ≤ t) :
    IsPreconnected ((fun z => mirror (annulusMap z)) '' {z : ℂ | ‖z‖ ∈ s}) := by
  refine (SphereSlide.isPreconnected_norm_mem hs (fun t ht => by linarith [h0 t ht])).image _
    (continuous_mirror.comp_continuousOn (continuousOn_annulusMap.mono fun z hz h => ?_))
  have h1 : (1 / 4 : ℝ) ≤ ‖z‖ := h0 _ hz
  rw [mem_singleton_iff.1 h, norm_zero] at h1
  norm_num at h1

/-- The distance from `1` of a real number, as a complex number. -/
theorem norm_ofReal_sub_one (t : ℝ) : ‖(t : ℂ) - 1‖ = |t - 1| := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The real part of the point of the circle under a point of the annulus. -/
theorem re_annulusMap_snd (z : ℂ) : ((annulusMap z).2 : ℂ).re = √(1 - height ‖z‖ ^ 2) := by
  rw [annulusMap_snd, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]

/-- The reflection fixes the points over the points `i` and `-i` of the circle. -/
theorem mirror_eq_self {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (h : (p.2 : ℂ).re = 0) : mirror p = p :=
  Prod.ext rfl (Circle.ext (Complex.ext (by rw [re_mirror_snd, h, neg_zero]) (im_mirror_snd p)))

/-- The reflection fixes the image of the point `1 / 4` of the annulus. -/
theorem mirror_annulusMap_quarter :
    mirror (annulusMap ((1 / 4 : ℝ) : ℂ)) = annulusMap ((1 / 4 : ℝ) : ℂ) := by
  refine mirror_eq_self ?_
  rw [re_annulusMap_snd, Complex.norm_of_nonneg (by norm_num),
    (height_eq_neg_one_iff le_rfl).2 rfl]
  norm_num

/-- The reflection fixes the image of the point `3` of the annulus. -/
theorem mirror_annulusMap_three :
    mirror (annulusMap ((3 : ℝ) : ℂ)) = annulusMap ((3 : ℝ) : ℂ) := by
  refine mirror_eq_self ?_
  rw [re_annulusMap_snd, Complex.norm_of_nonneg (by norm_num),
    (height_eq_one_iff (by norm_num)).2 rfl]
  norm_num

/-- A point of the torus whose point of the circle is not `a`, but lies on the same side as
`a`, is not sent by the inverse of the annulus map to the norm that belongs to the height of
`a`. -/
theorem norm_annulusInv_ne_of_ne {a : Circle}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle} (hp : p ∈ lower ∩ upper)
    (hs : 0 ≤ (p.2 : ℂ).re * (a : ℂ).re) (hne : p.2 ≠ a) :
    ‖annulusInv p‖ ≠ radius (a : ℂ).im := by
  intro h
  have hy := Complex.abs_im_le_norm (p.2 : ℂ)
  rw [Circle.norm_coe, abs_le] at hy
  have hya := Complex.abs_im_le_norm (a : ℂ)
  rw [Circle.norm_coe, abs_le] at hya
  rw [norm_annulusInv hp] at h
  have him : (p.2 : ℂ).im = (a : ℂ).im := by
    rw [← height_radius hy.1, h, height_radius hya.1]
  have h1 := Circle.normSq_coe p.2
  have h2 := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h1 h2
  rw [him] at h1
  have h3 : ((p.2 : ℂ).re - (a : ℂ).re) * ((p.2 : ℂ).re + (a : ℂ).re) = 0 := by linarith
  have hre : (p.2 : ℂ).re = (a : ℂ).re := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · have h5 : (p.2 : ℂ).re = -(a : ℂ).re := by linarith
      rw [h5] at hs
      have h6 : (a : ℂ).re = 0 := by nlinarith
      rw [h5, h6, neg_zero]
  exact hne (Circle.ext (Complex.ext hre him))

/-! ### One basepoint in every piece -/

/-- The two basepoints: the images of the points `41 / 20` and `1` of the annulus. -/
def pantsBasepoints : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  ![annulusMap (41 / 20), annulusMap 1]

/-- The inverse of the annulus map at the first basepoint. -/
theorem annulusInv_annulusMap_basepoint : annulusInv (annulusMap (41 / 20)) = 41 / 20 :=
  annulusInv_annulusMap (by rw [norm_basepoint]; norm_num) (by rw [norm_basepoint]; norm_num)

/-- The inverse of the annulus map at the second basepoint. -/
theorem annulusInv_annulusMap_one : annulusInv (annulusMap 1) = 1 :=
  annulusInv_annulusMap (by rw [norm_one]; norm_num) (by rw [norm_one]; norm_num)

/-- The two basepoints are distinct. -/
theorem pantsBasepoints_injective : Function.Injective pantsBasepoints := by
  have h01 : annulusMap (41 / 20) ≠ annulusMap 1 := fun h => by
    have h1 := congrArg (fun p => ‖annulusInv p‖) h
    simp only [annulusInv_annulusMap_basepoint, annulusInv_annulusMap_one, norm_basepoint,
      norm_one] at h1
    norm_num at h1
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd h h01
      | exact absurd h.symm h01

/-- A criterion for the condition on the basepoints, for the torus cut along a set `C` and the
small circle of radius `r`: the disc inside the small circle is one piece, and a connected set
`T` that contains the first basepoint and all points off `C` outside the small circle is the
other one. -/
theorem existsUnique_pantsBasepoints
    {C T : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)} {r : ℝ} (hr : 0 < r)
    (hr' : r < 3 / 4) (hT : IsPreconnected T)
    (hTF : T ⊆ (lower ∩ upper) \ (C ∪ range (hole r)))
    (hFT : ∀ p ∈ (lower ∩ upper) \ C, (p.2 : ℂ).re < 0 ∨ r < ‖annulusInv p - 1‖ → p ∈ T)
    (hw : annulusMap (41 / 20) ∈ T) (hC : ∀ z : ℂ, ‖z - 1‖ < r → annulusMap z ∉ C) :
    (∀ i, pantsBasepoints i ∈ (lower ∩ upper) \ (C ∪ range (hole r))) ∧
      ∀ x ∈ (lower ∩ upper) \ (C ∪ range (hole r)), ∃! i, pantsBasepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ (C ∪ range (hole r))) x := by
  have h2 : ∀ P : Fin 2 → Prop, P 0 → P 1 → ∀ i, P i := by
    intro P h0 h1 i
    fin_cases i <;> assumption
  set O₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    {p | (p.2 : ℂ).re < 0} ∪ {p | r < ‖annulusInv p - 1‖} with hO₀
  set O₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    {p | 0 < (p.2 : ℂ).re} ∩ {p | ‖annulusInv p - 1‖ < r} with hO₁
  have hre : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      (p.2 : ℂ).re := Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have hn : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      ‖annulusInv p - 1‖ := (continuous_annulusInv.sub continuous_const).norm
  have hO₀o : IsOpen O₀ :=
    (isOpen_lt hre continuous_const).union (isOpen_lt continuous_const hn)
  have hO₁o : IsOpen O₁ :=
    (isOpen_lt continuous_const hre).inter (isOpen_lt hn continuous_const)
  -- the disc inside the small circle
  have hball : ∀ z : ℂ, ‖z - 1‖ < r → 1 / 4 < ‖z‖ ∧ ‖z‖ < 3 := fun z hz => by
    have h := norm_mem_Icc_of_norm_sub_one_le hz.le
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hT₁ : IsPreconnected (annulusMap '' ball 1 r) := by
    refine (convex_ball (1 : ℂ) r).isPreconnected.image _
      (continuousOn_annulusMap.mono fun z hz h => ?_)
    rw [mem_ball_iff_norm] at hz
    have h1 := (hball z hz).1
    rw [mem_singleton_iff.1 h, norm_zero] at h1
    norm_num at h1
  have hT₁F : annulusMap '' ball 1 r ⊆ (lower ∩ upper) \ (C ∪ range (hole r)) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_iff_norm] at hz
    refine ⟨annulusMap_mem z, ?_⟩
    rintro (h | h)
    · exact hC z hz h
    · exact hz.ne ((annulusMap_mem_range_hole_iff hr.le hr' (hball z hz).1.le
        (hball z hz).2.le).1 h)
  have hw₁ : annulusMap 1 ∈ annulusMap '' ball 1 r := ⟨1, mem_ball_self hr, rfl⟩
  have hd : (lower ∩ upper) \ (C ∪ range (hole r)) ∩ (O₀ ∩ O₁) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨-, h0 | h0, h1, h1'⟩
    · exact lt_asymm (show (p.2 : ℂ).re < 0 from h0) h1
    · exact lt_asymm (show r < ‖annulusInv p - 1‖ from h0) h1'
  refine ⟨h2 _ (hTF hw) (hT₁F hw₁),
    SphereSlide.existsUnique_mem_connectedComponentIn ![O₀, O₁] ![T, annulusMap '' ball 1 r]
      (h2 _ hO₀o hO₁o) ?_ ?_ (h2 _ hT hT₁) (h2 _ ?_ ?_) (h2 _ hTF hT₁F) (h2 _ hw hw₁)
      (h2 _ ?_ ?_)⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hd | exact absurd hij (by decide)
  · intro p hp
    by_cases h0 : (p.2 : ℂ).re < 0
    · exact mem_iUnion.2 ⟨0, Or.inl h0⟩
    · by_cases h1 : r < ‖annulusInv p - 1‖
      · exact mem_iUnion.2 ⟨0, Or.inr h1⟩
      · have h0' := not_lt.1 h0
        have h1' := not_lt.1 h1
        have hpos : 0 < (p.2 : ℂ).re := by
          have h := norm_mem_Icc_of_norm_sub_one_le h1'
          have h3 := re_annulusMap_snd_pos (z := annulusInv p) (by linarith [h.1])
            (by linarith [h.2])
          rwa [annulusMap_annulusInv hp.1 h0'] at h3
        refine mem_iUnion.2 ⟨1, hpos, lt_of_le_of_ne h1' fun h => hp.2 (Or.inr ?_)⟩
        exact (mem_range_hole_iff hr.le hr' hp.1).2 ⟨hpos, h⟩
  · rintro p ⟨hp, h⟩
    exact hFT p ⟨hp.1, fun hc => hp.2 (Or.inl hc)⟩ h
  · rintro p ⟨hp, h0, h1⟩
    exact ⟨annulusInv p, mem_ball_iff_norm.2 h1, annulusMap_annulusInv hp.1 (le_of_lt h0)⟩
  · refine Or.inr ?_
    change r < ‖annulusInv (annulusMap (41 / 20)) - 1‖
    rw [annulusInv_annulusMap_basepoint, norm_basepoint_sub_one]
    linarith
  · refine ⟨re_annulusMap_snd_pos (by rw [norm_one]; norm_num) (by rw [norm_one]; norm_num), ?_⟩
    change ‖annulusInv (annulusMap 1) - 1‖ < r
    rw [annulusInv_annulusMap_one, sub_self, norm_zero]
    exact hr

/-- Every piece of the Heegaard torus cut along the equator over a point `a` of the closed left
half of the circle and along the small circle of radius `r` holds exactly one basepoint. -/
theorem components_equator_hole {a : Circle} (ha : (a : ℂ).re ≤ 0) {r : ℝ} (hr : 0 < r)
    (hr' : r < 3 / 4) :
    (∀ i, pantsBasepoints i ∈ (lower ∩ upper) \ circleSet ![equator a, hole r]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![equator a, hole r], ∃! i, pantsBasepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![equator a, hole r]) x := by
  rw [SphereSlide.circleSet_pair]
  have hya := Complex.abs_im_le_norm (a : ℂ)
  rw [Circle.norm_coe, abs_le] at hya
  have hta := radius_mem_Icc hya.1 hya.2
  -- the norm that belongs to the height of `a` is an end of the annulus if `a` is `i` or `-i`
  have hend : (a : ℂ).re = 0 → radius (a : ℂ).im = 1 / 4 ∨ radius (a : ℂ).im = 3 := by
    intro h0
    have h2 := Circle.normSq_coe a
    rw [Complex.normSq_apply, h0] at h2
    have h3 : ((a : ℂ).im - 1) * ((a : ℂ).im + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · right
      rw [show (a : ℂ).im = 1 by linarith]
      norm_num [radius]
    · left
      rw [show (a : ℂ).im = -1 by linarith]
      norm_num [radius]
  -- the norms of the points of the right half of the torus off the equator
  set s : Set ℝ := {t | t ∈ Icc (1 / 4 : ℝ) 3 ∧ ((a : ℂ).re = 0 → t ≠ radius (a : ℂ).im)} with hs
  have hsc : IsPreconnected s := by
    refine Set.OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1,
      hz.2.trans hy.1.2⟩, fun h0 hzt => ?_⟩⟩
    rcases hend h0 with h | h
    · exact hx.2 h0 (le_antisymm (by linarith [hz.1]) (by linarith [hx.1.1]))
    · exact hy.2 h0 (le_antisymm (by linarith [hy.1.2]) (by linarith [hz.2]))
  set R : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    annulusMap '' {z : ℂ | ‖z‖ ∈ s ∧ r < ‖z - 1‖} with hR
  set L₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    (fun z => mirror (annulusMap z)) '' {z : ℂ | ‖z‖ ∈ Ico (1 / 4 : ℝ) (radius (a : ℂ).im)}
    with hL₁
  set L₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    (fun z => mirror (annulusMap z)) '' {z : ℂ | ‖z‖ ∈ Ioc (radius (a : ℂ).im) (3 : ℝ)}
    with hL₂
  have hRc : IsPreconnected R :=
    isPreconnected_annulusMap_image hsc (fun t ht => ht.1.1) (by linarith)
  have hL₁c : IsPreconnected L₁ :=
    isPreconnected_mirror_annulusMap_image isPreconnected_Ico fun t ht => ht.1
  have hL₂c : IsPreconnected L₂ :=
    isPreconnected_mirror_annulusMap_image isPreconnected_Ioc fun t ht => by
      linarith [ht.1, hta.1]
  have hquarter : 1 / 4 < radius (a : ℂ).im → annulusMap ((1 / 4 : ℝ) : ℂ) ∈ R ∩ L₁ := by
    intro hlt
    have hn : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := Complex.norm_of_nonneg (by norm_num)
    refine ⟨⟨_, ⟨?_, ?_⟩, rfl⟩, ⟨_, ?_, mirror_annulusMap_quarter⟩⟩
    · rw [hn]
      exact ⟨⟨le_rfl, by norm_num⟩, fun _ h => hlt.ne h⟩
    · rw [norm_ofReal_sub_one]
      norm_num
      linarith
    · change ‖((1 / 4 : ℝ) : ℂ)‖ ∈ Ico (1 / 4 : ℝ) (radius (a : ℂ).im)
      rw [hn]
      exact ⟨le_rfl, hlt⟩
  have hthree : radius (a : ℂ).im < 3 → annulusMap ((3 : ℝ) : ℂ) ∈ R ∩ L₂ := by
    intro hlt
    have hn : ‖((3 : ℝ) : ℂ)‖ = 3 := Complex.norm_of_nonneg (by norm_num)
    refine ⟨⟨_, ⟨?_, ?_⟩, rfl⟩, ⟨_, ?_, mirror_annulusMap_three⟩⟩
    · rw [hn]
      exact ⟨⟨by norm_num, le_rfl⟩, fun _ h => hlt.ne' h⟩
    · rw [norm_ofReal_sub_one]
      norm_num
      linarith
    · change ‖((3 : ℝ) : ℂ)‖ ∈ Ioc (radius (a : ℂ).im) (3 : ℝ)
      rw [hn]
      exact ⟨hlt, le_rfl⟩
  have hTc : IsPreconnected (R ∪ L₁ ∪ L₂) := by
    have h1 : IsPreconnected (R ∪ L₁) := by
      rcases L₁.eq_empty_or_nonempty with h | ⟨_, z, hz, -⟩
      · rw [h, union_empty]
        exact hRc
      · have h := hquarter (lt_of_le_of_lt hz.1 hz.2)
        exact IsPreconnected.union _ h.1 h.2 hRc hL₁c
    rcases L₂.eq_empty_or_nonempty with h | ⟨_, z, hz, -⟩
    · rw [h, union_empty]
      exact h1
    · have h := hthree (lt_of_lt_of_le hz.1 hz.2)
      exact IsPreconnected.union _ (Or.inl h.1) h.2 h1 hL₂c
  refine existsUnique_pantsBasepoints hr hr' hTc ?_ ?_ ?_ ?_
  · -- the set lies off the two circles
    rintro p ((⟨z, ⟨hzs, hzr⟩, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    · refine ⟨annulusMap_mem z, ?_⟩
      rintro (h | h)
      · have h1 := (mem_range_equator_iff.1 h).2
        have h0 : (a : ℂ).re = 0 := le_antisymm ha (h1 ▸ re_annulusMap_snd_nonneg z)
        refine hzs.2 h0 ?_
        rw [← h1, im_annulusMap_snd hzs.1.1 hzs.1.2, radius_height hzs.1.1]
      · exact hzr.ne' ((annulusMap_mem_range_hole_iff hr.le hr' hzs.1.1 hzs.1.2).1 h)
    · have hz' : ‖z‖ ∈ Ico (1 / 4 : ℝ) (radius (a : ℂ).im) := hz
      refine ⟨mirror_mem (annulusMap_mem z), ?_⟩
      rintro (h | h)
      · have h1 := (mem_range_equator_iff.1 h).2
        refine hz'.2.ne ?_
        rw [← h1, im_mirror_snd, im_annulusMap_snd hz'.1 (by linarith [hz'.2, hta.2]),
          radius_height hz'.1]
      · have h1 := ((mem_range_hole_iff hr.le hr' (mirror_mem (annulusMap_mem z))).1 h).1
        rw [re_mirror_snd] at h1
        linarith [re_annulusMap_snd_nonneg z]
    · have hz' : ‖z‖ ∈ Ioc (radius (a : ℂ).im) (3 : ℝ) := hz
      have hz1 : 1 / 4 ≤ ‖z‖ := by linarith [hz'.1, hta.1]
      refine ⟨mirror_mem (annulusMap_mem z), ?_⟩
      rintro (h | h)
      · have h1 := (mem_range_equator_iff.1 h).2
        refine hz'.1.ne' ?_
        rw [← h1, im_mirror_snd, im_annulusMap_snd hz1 hz'.2, radius_height hz1]
      · have h1 := ((mem_range_hole_iff hr.le hr' (mirror_mem (annulusMap_mem z))).1 h).1
        rw [re_mirror_snd] at h1
        linarith [re_annulusMap_snd_nonneg z]
  · -- the set contains the points off the equator outside the small circle
    rintro p ⟨hp, hpa⟩ h
    have hne : p.2 ≠ a := fun h' => hpa (mem_range_equator_iff.2 ⟨hp, h'⟩)
    have hI := norm_annulusInv_mem_Icc hp
    rcases le_or_gt (p.2 : ℂ).re 0 with h0 | h0
    · have hne' := norm_annulusInv_ne_of_ne hp (mul_nonneg_of_nonpos_of_nonpos h0 ha) hne
      rcases lt_or_gt_of_ne hne' with h1 | h1
      · exact Or.inl (Or.inr ⟨annulusInv p, ⟨hI.1, h1⟩, mirror_annulusMap_annulusInv hp h0⟩)
      · exact Or.inr ⟨annulusInv p, ⟨h1, hI.2⟩, mirror_annulusMap_annulusInv hp h0⟩
    · have hr1 : r < ‖annulusInv p - 1‖ := h.resolve_left (not_lt.2 h0.le)
      refine Or.inl (Or.inl ⟨annulusInv p, ⟨⟨hI, fun ha0 => ?_⟩, hr1⟩,
        annulusMap_annulusInv hp h0.le⟩)
      exact norm_annulusInv_ne_of_ne hp (by rw [ha0, mul_zero]) hne
  · -- the first basepoint
    refine Or.inl (Or.inl ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · rw [norm_basepoint]
      refine ⟨⟨by norm_num, by norm_num⟩, fun h0 h => ?_⟩
      rcases hend h0 with h' | h' <;> rw [h'] at h <;> norm_num at h
    · rw [norm_basepoint_sub_one]
      linarith
  · -- the disc inside the small circle lies off the equator
    intro z hz h
    have hI := norm_mem_Icc_of_norm_sub_one_le hz.le
    have h1 := (mem_range_equator_iff.1 h).2
    have h2 := re_annulusMap_snd_pos (z := z) (by linarith [hI.1]) (by linarith [hI.2])
    rw [h1] at h2
    linarith

/-! ### The circles and their discs -/

/-- The equator over a point of the closed left half of the circle does not meet the small
circle. -/
theorem disjoint_range_equator_hole {a : Circle} (ha : (a : ℂ).re ≤ 0) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < 3 / 4) : Disjoint (range (equator a)) (range (hole r)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ h
  have h1 := ((mem_range_hole_iff hr hr' (equator_mem a u)).1 h).1
  rw [equator_snd] at h1
  linarith

/-- Small circles of different radii do not meet. -/
theorem disjoint_range_hole {r r' : ℝ} (hr : 0 ≤ r) (hr3 : r < 3 / 4) (hr' : 0 ≤ r')
    (hr3' : r' < 3 / 4) (h : r ≠ r') : Disjoint (range (hole r)) (range (hole r')) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ h'
  have h1 := ((mem_range_hole_iff hr' hr3' (hole_mem r u)).1 h').2
  rw [annulusInv_hole hr hr3, norm_one_add_mul_coe_sub_one hr] at h1
  exact h h1

/-- The equator over a point of the circle bounds a disc in the solid torus over the lower
hemisphere. -/
theorem exists_disc_equator_lower (a : Circle) :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      IsEmbedding F ∧ range F ⊆ lower ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ upper ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = equator a u :=
  (isAttachingCircles_sphereCircle (σ := -1) (by norm_num) a (H := lower) (H' := upper)
    (fun p => by simp [lower]) (fun p => by simp [upper]) (γ := fun _ : Fin 1 => equator a)
    (fun _ _ => rfl) fun _ _ => rfl).2.2.2.1 0

/-- The equator over a point of the circle bounds a disc in the solid torus over the upper
hemisphere. -/
theorem exists_disc_equator_upper (a : Circle) :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      IsEmbedding F ∧ range F ⊆ upper ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ lower ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = equator a u :=
  (isAttachingCircles_sphereCircle (σ := 1) (by norm_num) a (H := upper) (H' := lower)
    (fun p => by simp [upper]) (fun p => by simp [lower]) (γ := fun _ : Fin 1 => equator a)
    (fun _ _ => rfl) fun _ _ => rfl).2.2.2.1 0

/-- The point of the closed unit disc under the point of parameter `z` of the cap over the small
circle of radius `r`: the direction of `1 + r z`, scaled by `(1 + ‖z‖²) / 2`. -/
def capBase (r : ℝ) (z : ℂ) : ℂ :=
  (((1 + ‖z‖ ^ 2) / 2 : ℝ) : ℂ) * (dir (1 + (r : ℂ) * z) : ℂ)

/-- The norm of the point under a point of the cap. -/
theorem norm_capBase (r : ℝ) (z : ℂ) : ‖capBase r z‖ = (1 + ‖z‖ ^ 2) / 2 := by
  rw [capBase, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (by positivity)]

/-- The small circle bounds a disc in the solid torus over either hemisphere, the one where the
third coordinate has the sign `σ`: the cap over the disc that the small circle bounds on the
torus, pushed into the solid torus. -/
theorem exists_disc_hole {σ : ℝ} (hσ : σ ^ 2 = 1)
    {H H' : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)}
    (hH : ∀ p, p ∈ H ↔ 0 ≤ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2)
    (hH' : ∀ p, p ∈ H' ↔ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) {r : ℝ} (hr : 0 < r)
    (hr' : r < 3 / 4) :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      IsEmbedding F ∧ range F ⊆ H ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ H' ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = hole r u := by
  have hz1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hb : ∀ z : closedBall (0 : ℂ) 1, ‖capBase r z‖ ≤ 1 := fun z => by
    rw [norm_capBase]
    nlinarith [hz1 z, norm_nonneg (z : ℂ)]
  -- the point `1 + r z` stays in the open annulus
  have hw : ∀ z : closedBall (0 : ℂ) 1,
      1 / 4 < ‖(1 : ℂ) + (r : ℂ) * z‖ ∧ ‖(1 : ℂ) + (r : ℂ) * z‖ < 3 := fun z => by
    have h : ‖(1 : ℂ) + (r : ℂ) * z - 1‖ ≤ r := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (hz1 z)
    have h' := norm_mem_Icc_of_norm_sub_one_le h
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hw0 : ∀ z : closedBall (0 : ℂ) 1, (1 : ℂ) + (r : ℂ) * z ≠ 0 := fun z h => by
    have h1 := (hw z).1
    rw [h, norm_zero] at h1
    norm_num at h1
  have hthird : ∀ z : closedBall (0 : ℂ) 1,
      σ * (σ * √(1 - ‖capBase r z‖ ^ 2)) = √(1 - ‖capBase r z‖ ^ 2) := fun z => by
    rw [← mul_assoc, ← sq, hσ, one_mul]
  refine ⟨fun z => (⟨!₂[(capBase r z).re, (capBase r z).im, σ * √(1 - ‖capBase r z‖ ^ 2)],
    capPoint_mem_sphere hσ (hb z)⟩, (annulusMap (1 + (r : ℂ) * z)).2), ?_, ?_, fun z => ?_,
    fun z u hzu => ?_⟩
  · -- the cap is embedded
    have hcb : Continuous fun z : closedBall (0 : ℂ) 1 => capBase r z := by
      have hd : Continuous fun z : closedBall (0 : ℂ) 1 => dir (1 + (r : ℂ) * z) :=
        continuousOn_dir.comp_continuous (by fun_prop) hw0
      exact (by fun_prop : Continuous fun z : closedBall (0 : ℂ) 1 =>
        (((1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ)).mul (continuous_subtype_val.comp hd)
    have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
        (((⟨!₂[(capBase r z).re, (capBase r z).im, σ * √(1 - ‖capBase r z‖ ^ 2)],
          capPoint_mem_sphere hσ (hb z)⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
            (annulusMap (1 + (r : ℂ) * z)).2) :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
        (continuous_snd.comp (continuous_annulusMap_comp (by fun_prop) hw0))
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact Complex.continuous_re.comp hcb
      · exact Complex.continuous_im.comp hcb
      · exact continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_const.sub (hcb.norm.pow 2)))
    refine (hcont.isClosedEmbedding fun z z' h => ?_).isEmbedding
    have h1 : (!₂[(capBase r z).re, (capBase r z).im, σ * √(1 - ‖capBase r z‖ ^ 2)] :
        EuclideanSpace ℝ (Fin 3)) =
        !₂[(capBase r z').re, (capBase r z').im, σ * √(1 - ‖capBase r z'‖ ^ 2)] :=
      congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
        (p.1 : EuclideanSpace ℝ (Fin 3))) h
    have h0 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) h1) 0
    have h1' := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) h1) 1
    have hcap : capBase r z = capBase r z' := Complex.ext h0 h1'
    have hψ : (annulusMap (1 + (r : ℂ) * z)).2 = (annulusMap (1 + (r : ℂ) * z')).2 :=
      (Prod.ext_iff.1 h).2
    have hn := congrArg norm hcap
    rw [norm_capBase, norm_capBase] at hn
    have hdir : dir (1 + (r : ℂ) * z) = dir (1 + (r : ℂ) * z') := by
      refine Circle.ext ?_
      have h3 := hcap
      rw [capBase, capBase, hn] at h3
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h3
    have hA : annulusMap (1 + (r : ℂ) * z) = annulusMap (1 + (r : ℂ) * z') := by
      change equator (annulusMap (1 + (r : ℂ) * z)).2 (dir (1 + (r : ℂ) * z)) =
        equator (annulusMap (1 + (r : ℂ) * z')).2 (dir (1 + (r : ℂ) * z'))
      rw [hψ, hdir]
    have h4 := annulusMap_injOn ⟨(hw z).1.le, (hw z).2.le⟩ ⟨(hw z').1.le, (hw z').2.le⟩ hA
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel h4))
  · -- it lies in the solid torus
    rintro _ ⟨z, rfl⟩
    refine (hH _).2 ?_
    change 0 ≤ σ * (σ * √(1 - ‖capBase r z‖ ^ 2))
    rw [hthird]
    exact Real.sqrt_nonneg _
  · -- it meets the torus along its boundary
    rw [hH']
    change σ * (σ * √(1 - ‖capBase r z‖ ^ 2)) ≤ 0 ↔ _
    rw [hthird, norm_capBase]
    constructor
    · intro h
      have h2 : 1 - ((1 + ‖(z : ℂ)‖ ^ 2) / 2) ^ 2 ≤ 0 :=
        Real.sqrt_eq_zero'.1 (le_antisymm h (Real.sqrt_nonneg _))
      have hc : 1 ≤ (1 + ‖(z : ℂ)‖ ^ 2) / 2 := by
        by_contra hlt
        have h3 := mul_pos (sub_pos.2 (not_le.1 hlt))
          (by positivity : 0 < 1 + (1 + ‖(z : ℂ)‖ ^ 2) / 2)
        nlinarith
      refine le_antisymm (hz1 z) ?_
      by_contra hlt
      nlinarith [norm_nonneg (z : ℂ), not_le.1 hlt]
    · intro h
      rw [h]
      norm_num
  · -- its boundary is the small circle
    have hn : ‖(z : ℂ)‖ = 1 := by rw [hzu, Circle.norm_coe]
    have hc : capBase r z = (dir (1 + (r : ℂ) * u) : ℂ) := by
      rw [capBase, hn, hzu]
      norm_num
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (!₂[(capBase r z).re, (capBase r z).im, σ * √(1 - ‖capBase r z‖ ^ 2)] :
        EuclideanSpace ℝ (Fin 3)) = ((hole r u).1 : EuclideanSpace ℝ (Fin 3))
      rw [hole, annulusMap, coe_equator_fst, hc, Circle.norm_coe]
      norm_num
    · change (annulusMap (1 + (r : ℂ) * z)).2 = (hole r u).2
      rw [hzu]
      rfl

/-! ### The pointed Heegaard diagrams -/

/-- The equator over `a` and the small circle of radius `r` as lower circles, the equator over
`b` and the small circle of radius `r'` as upper circles, with the two basepoints, form a
pointed Heegaard diagram of genus one with two basepoints, for two different points `a` and `b`
of the closed left half of the circle and two different radii.  No lower circle meets an upper
circle. -/
theorem isPointedHeegaardDiagram_equator_hole {a b : Circle} (ha : (a : ℂ).re ≤ 0)
    (hb : (b : ℂ).re ≤ 0) (hab : a ≠ b) {r r' : ℝ} (hr : 0 < r) (hr3 : r < 3 / 4) (hr' : 0 < r')
    (hr3' : r' < 3 / 4) (hrr : r ≠ r') :
    IsPointedHeegaardDiagram 1 2 lower upper ![equator a, hole r] ![equator b, hole r']
      pantsBasepoints := by
  have h2 : ∀ P : Fin 2 → Prop, P 0 → P 1 → ∀ i, P i := by
    intro P h0 h1 i
    fin_cases i <;> assumption
  have hpw : ∀ R : Fin 2 → Fin 2 → Prop, R 0 1 → R 1 0 → Pairwise R := by
    intro R h01 h10 i j hij
    fin_cases i <;> fin_cases j <;> first | exact h01 | exact h10 | exact absurd rfl hij
  have hlow := components_equator_hole ha hr hr3
  have hup := components_equator_hole hb hr' hr3'
  exact
    { isHeegaardSplitting := isHeegaardSplitting_sphereCircle
      lower_isEmbedding := h2 _ (isEmbedding_equator a) (isEmbedding_hole hr hr3)
      upper_isEmbedding := h2 _ (isEmbedding_equator b) (isEmbedding_hole hr' hr3')
      lower_subset := h2 _ (range_subset_iff.2 (equator_mem a)) (range_subset_iff.2 (hole_mem r))
      upper_subset := h2 _ (range_subset_iff.2 (equator_mem b))
        (range_subset_iff.2 (hole_mem r'))
      lower_disjoint := hpw _ (disjoint_range_equator_hole ha hr.le hr3)
        (disjoint_range_equator_hole ha hr.le hr3).symm
      upper_disjoint := hpw _ (disjoint_range_equator_hole hb hr'.le hr3')
        (disjoint_range_equator_hole hb hr'.le hr3').symm
      lower_bounds := h2 _ (exists_disc_equator_lower a)
        (exists_disc_hole (σ := -1) (by norm_num) (fun p => by simp [lower])
          (fun p => by simp [upper]) hr hr3)
      upper_bounds := h2 _ (exists_disc_equator_upper b)
        (exists_disc_hole (σ := 1) (by norm_num) (fun p => by simp [upper])
          (fun p => by simp [lower]) hr' hr3')
      transverse := by
        rintro p ⟨hp, hp'⟩
        exfalso
        rw [SphereSlide.circleSet_pair] at hp hp'
        rcases hp with hp | hp <;> rcases hp' with hp' | hp'
        · exact (disjoint_range_equator hab).le_bot ⟨hp, hp'⟩
        · exact (disjoint_range_equator_hole ha hr'.le hr3').le_bot ⟨hp, hp'⟩
        · exact (disjoint_range_equator_hole hb hr.le hr3).le_bot ⟨hp', hp⟩
        · exact (disjoint_range_hole hr.le hr3 hr'.le hr3' hrr).le_bot ⟨hp, hp'⟩
      basepoint_pos := by norm_num
      basepoint_injective := pantsBasepoints_injective
      basepoint_mem := fun i => ⟨(hlow.1 i).1, fun h => h.elim (hlow.1 i).2 (hup.1 i).2⟩
      lower_component := hlow.2
      upper_component := hup.2 }

/-- The real part of the point `-i` of the circle. -/
theorem re_exp_neg_pi_div_two : ((Circle.exp (-(Real.pi / 2)) : Circle) : ℂ).re = 0 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_two]

/-- The real part of the point `i` of the circle. -/
theorem re_exp_pi_div_two : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).re = 0 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]

/-- The first diagram: the lower circles are the equator over the point `-i` of the circle and
the small circle of radius `1 / 4`, the upper circles the equator over `-1` and the small circle
of radius `1 / 8`. -/
theorem isPointedHeegaardDiagram_pants :
    IsPointedHeegaardDiagram 1 2 lower upper
      ![equator (Circle.exp (-(Real.pi / 2))), hole (1 / 4)] ![equator (-1), hole (1 / 8)]
      ![annulusMap (41 / 20), annulusMap 1] := by
  refine isPointedHeegaardDiagram_equator_hole re_exp_neg_pi_div_two.le (by simp)
    (fun h => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := congrArg (fun u : Circle => (u : ℂ).re) h
  simp only [re_exp_neg_pi_div_two] at h1
  norm_num at h1

/-- The second diagram, with the equator over the point `i` of the circle instead of the one
over `-i`: the lower circles are this equator and the small circle of radius `1 / 4`, the upper
circles the equator over `-1` and the small circle of radius `1 / 8`. -/
theorem isPointedHeegaardDiagram_pants' :
    IsPointedHeegaardDiagram 1 2 lower upper
      ![equator (Circle.exp (Real.pi / 2)), hole (1 / 4)] ![equator (-1), hole (1 / 8)]
      ![annulusMap (41 / 20), annulusMap 1] := by
  refine isPointedHeegaardDiagram_equator_hole re_exp_pi_div_two.le (by simp)
    (fun h => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := congrArg (fun u : Circle => (u : ℂ).re) h
  simp only [re_exp_pi_div_two] at h1
  norm_num at h1

end SphereCircle

end Manifold3
