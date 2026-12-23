import Canon.Lemmas.Links5.Proofs.RibbonRelation.FrontFunction
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFigure
import Canon.Lemmas.RibbonGraph.Tail.FollowSmooth

/-!
# Isotopies of ribbon diagrams by diffeomorphisms of space

The maps of an isotopy of ribbon diagrams over the square need not be invertible away from the
diagram.  They are changed off the diagram, without changing the ribbons, their framings and the
coupons, into maps with a positive determinant along the diagram, and such a motion of a
neighbourhood of the diagram extends to diffeomorphisms of space that fix the complement of the
open cube.

## Main definitions

* `Links5.RibbonRelation.cofactor`: the map of normals that belongs to a linear map of space.

## Main results

* `Links5.RibbonRelation.exists_family_of_isIsotopy`: one isotopy.
* `Links5.RibbonRelation.exists_family_of_eqvGen`: a succession of isotopies that deform space.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB RibbonGraphB.Diagram
open FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

noncomputable section

namespace Links5.RibbonRelation

/-- The map of normals that belongs to a linear map of space: it carries the vector product of two
vectors to the vector product of their images. -/
def cofactor (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  w.1 • cross3 (L (0, 1, 0)) (L (0, 0, 1)) + w.2.1 • cross3 (L (0, 0, 1)) (L (1, 0, 0)) +
    w.2.2 • cross3 (L (1, 0, 0)) (L (0, 1, 0))

/-- The map of normals carries vector products to vector products of the images. -/
theorem cofactor_cross3 (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (a b : ℝ × ℝ × ℝ) :
    cofactor L (cross3 a b) = cross3 (L a) (L b) := by
  have key : ∀ u : ℝ × ℝ × ℝ,
      L u = u.1 • L (1, 0, 0) + u.2.1 • L (0, 1, 0) + u.2.2 • L (0, 0, 1) := by
    intro u
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  rw [key a, key b, cofactor]
  ext <;> simp only [cross3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

/-- The map of normals is homogeneous. -/
theorem cofactor_smul (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (t : ℝ) (w : ℝ × ℝ × ℝ) :
    cofactor L (t • w) = t • cofactor L w := by
  ext <;> simp only [cofactor, cross3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

/-- Adding to a linear map a multiple of the moved normal, in the direction of the normal, adds a
multiple of a square to the determinant. -/
theorem det3_add_cofactor (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (w : ℝ × ℝ × ℝ) (k : ℝ) :
    det3 (L (1, 0, 0) + (k * w.1) • cofactor L w) (L (0, 1, 0) + (k * w.2.1) • cofactor L w)
        (L (0, 0, 1) + (k * w.2.2) • cofactor L w) =
      det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) + k * dot3 (cofactor L w) (cofactor L w) := by
  simp only [cofactor, det3, dot3, cross3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- A vector orthogonal to two independent vectors is a multiple of their vector product. -/
theorem smul_eq_smul_cross3 {p q w : ℝ × ℝ × ℝ} (hp : dot3 w p = 0) (hq : dot3 w q = 0) :
    dot3 (cross3 p q) (cross3 p q) • w = dot3 w (cross3 p q) • cross3 p q := by
  have h : ∀ k : ℝ × ℝ × ℝ → ℝ, (∀ x y, k (x + y) = k x + k y) →
      (∀ (c : ℝ) x, k (c • x) = c * k x) →
      dot3 (cross3 p q) (cross3 p q) * k w - dot3 w (cross3 p q) * k (cross3 p q) =
        dot3 w q * k (cross3 (cross3 p q) p) - dot3 w p * k (cross3 (cross3 p q) q) := by
    intro k ha hm
    rw [← hm, ← hm, ← hm, ← hm, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, ← ha,
      ← ha]
    congr 1
    ext <;> simp only [dot3, cross3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  simp only [hp, hq, zero_mul, sub_zero] at h
  ext
  · exact sub_eq_zero.1 (h (fun x => x.1) (fun _ _ => rfl) fun _ _ => rfl)
  · exact sub_eq_zero.1 (h (fun x => x.2.1) (fun _ _ => rfl) fun _ _ => rfl)
  · exact sub_eq_zero.1 (h (fun x => x.2.2) (fun _ _ => rfl) fun _ _ => rfl)

/-- The map of normals does not vanish on a covector that kills two vectors with independent images
and is positive on their vector product. -/
theorem dot3_cofactor_pos {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {p q w : ℝ × ℝ × ℝ} (hp : dot3 w p = 0)
    (hq : dot3 w q = 0) (hw : 0 < dot3 w (cross3 p q)) (hL : LinearIndependent ℝ ![L p, L q]) :
    0 < dot3 (cofactor L w) (cofactor L w) := by
  refine dot3_self_pos fun h0 => ?_
  have e := congrArg (cofactor L) (smul_eq_smul_cross3 hp hq)
  rw [cofactor_smul, cofactor_smul, h0, smul_zero, cofactor_cross3] at e
  exact (smul_ne_zero hw.ne' (cross3_ne_zero hL)) e.symm

/-- The gradient of a function of space. -/
def gradient3 (u : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (fderiv ℝ u x (1, 0, 0), fderiv ℝ u x (0, 1, 0), fderiv ℝ u x (0, 0, 1))

/-- The gradient represents the derivative. -/
theorem dot3_gradient3 (u : ℝ × ℝ × ℝ → ℝ) (x w : ℝ × ℝ × ℝ) :
    dot3 (gradient3 u x) w = fderiv ℝ u x w := by
  have key : w = w.1 • (1, 0, 0) + w.2.1 • (0, 1, 0) + w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  conv_rhs => rw [key]
  simp only [map_add, map_smul, smul_eq_mul, dot3, gradient3]
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D D' : Diagram A B}

/-- **One isotopy of diagrams is realised by diffeomorphisms of space** that fix the complement of
the open cube. -/
theorem exists_family_of_isIsotopy {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : IsIsotopy H D D') :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily univ Θ ∧
      (∀ t, ∀ x ∉ openCube, Θ t x = x) ∧
      forgetParameters D'.figure = forgetParameters (D.figure.map (Θ 1)) := by
  obtain ⟨hs, h0, ⟨K, -, hK, hfix⟩, hmid, hend⟩ := hH
  replace hfix : ∀ t, ∀ p ∉ openCube, H t p = p := fun t p hp =>
    hfix t p fun hq => hp (interior_cube_subset_openCube (interior_mono hK hq))
  have hHs : ∀ t, ContDiff ℝ ∞ (H t) := contDiff_slice hs
  choose hinj E hE using hmid
  have hcov : ∀ x ∈ D.support, (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = x) ∨
      ∃ c, ∃ q ∈ unitSquare, D.plaque c q = x := by
    rintro x (hx | hx)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact .inl ⟨r, s, hs, rfl⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact .inr ⟨c, q, hq, rfl⟩
  -- the determinant of the derivative
  let a : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun z => det3 (fderiv ℝ (H z.1) z.2 (1, 0, 0))
    (fderiv ℝ (H z.1) z.2 (0, 1, 0)) (fderiv ℝ (H z.1) z.2 (0, 0, 1))
  have hpush : ∀ w : ℝ × ℝ × ℝ, ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ × ℝ) => fderiv ℝ (H z.1) z.2 w :=
    fun w => FramedTangleB.contDiff_fderiv_stage hs contDiff_fst contDiff_snd contDiff_const
  have ha : Continuous a := contDiff_det3.continuous.comp ((hpush _).continuous.prodMk
    ((hpush _).continuous.prodMk (hpush _).continuous))
  -- the points at which a stage turns the orientation
  have hsupp : IsCompact D.support := D.isCompact_support
  set Q : Set (ℝ × (ℝ × ℝ × ℝ)) := (Icc 0 1 ×ˢ D.support) ∩ {z | a z ≤ 0} with hQdef
  have hQ : IsCompact Q :=
    (isCompact_Icc.prod hsupp).inter_right (isClosed_le ha continuous_const)
  have hone : ∀ z, fderiv ℝ (H z.1) z.2 = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) → z ∉ Q := by
    intro z e hz
    have : a z = 1 := by simp [a, e, det3]
    exact absurd hz.2 (by simp [this])
  have hZc : Prod.snd '' Q ⊆ openCube := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hc
    obtain ⟨hsq, -⟩ := D.mem_openSquare_and_mem_Icc_of_mem_support hz.1.2
    have hface : z.2.2.2 ≤ 0 ∨ 1 ≤ z.2.2.2 := by
      by_contra hn
      push Not at hn
      exact hc ⟨hsq, hn⟩
    exact hone z (fderiv_eq_id_of_face (hHs z.1) (hfix z.1) hface) hz
  obtain ⟨u, hu⟩ := exists_isFrontSum (D := D) (hQ.image continuous_snd)
    (by rintro _ ⟨z, hz, rfl⟩; exact hz.1.2) hZc (by
      rintro r c s hs q hq h ⟨z, hz, he⟩
      have hp := FurtherNotions.SmoothJoints.det3_fderiv_pos_of_strand_eq_plaque
        ((hHs z.1).differentiable (by simp)) (hE z.1 hz.1.1) hs hq h
      rw [← he] at hp
      exact absurd hz.2 (not_le.2 hp))
  -- the moved gradient
  let N : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun z => cofactor (fderiv ℝ (H z.1) z.2) (gradient3 u z.2)
  have hN : ContDiff ℝ ∞ N := by
    have hg : ∀ w : ℝ × ℝ × ℝ, ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ × ℝ) => fderiv ℝ u z.2 w := fun w =>
      ((hu.contDiff.fderiv_right (m := ∞) (by simp)).comp contDiff_snd).clm_apply contDiff_const
    exact (((hg _).smul ((hpush _).cross3 (hpush _))).add ((hg _).smul
      ((hpush _).cross3 (hpush _)))).add ((hg _).smul ((hpush _).cross3 (hpush _)))
  have hdot : Continuous fun z => dot3 (N z) (N z) := by
    have := hN.continuous
    unfold dot3
    fun_prop
  have hNpos : ∀ z ∈ Q, 0 < z.1 * dot3 (N z) (N z) := by
    intro z hz
    refine mul_pos ?_ ?_
    · rcases hz.1.1.1.eq_or_lt with h | h
      · refine (hone z ?_ hz).elim
        rw [← h, show H 0 = id from funext h0, fderiv_id]
      · exact h
    rcases hcov z.2 hz.1.2 with ⟨r, s, hs, e⟩ | ⟨c, q, hq, e⟩
    · obtain ⟨h1, h2, -, h3⟩ := hu.strand r s hs
      show 0 < dot3 (cofactor (fderiv ℝ (H z.1) z.2) (gradient3 u z.2))
        (cofactor (fderiv ℝ (H z.1) z.2) (gradient3 u z.2))
      rw [← e]
      refine dot3_cofactor_pos (p := deriv (D.strand r) s) (q := D.framing r s) ?_ ?_ ?_
        (linearIndependent_fderiv_of_figure_eq_map (hE z.1 hz.1.1) r hs) <;> rw [dot3_gradient3]
      exacts [h1, h2, h3 (e ▸ mem_image_of_mem _ hz)]
    · obtain ⟨h1, -, h3⟩ := hu.plaque c q hq
      show 0 < dot3 (cofactor (fderiv ℝ (H z.1) z.2) (gradient3 u z.2))
        (cofactor (fderiv ℝ (H z.1) z.2) (gradient3 u z.2))
      rw [← e]
      obtain ⟨c', hc', -⟩ := exists_plaque_eq_of_figure_eq_map (hE z.1 hz.1.1) c
      have hi := linearIndependent_partials ((E z.1 hz.1.1).plaque_immersion c' q hq)
      rw [fderiv_plaque_eq_of_eqOn ((hHs z.1).differentiable (by simp)) hc' hq,
        fderiv_comp_space ((hHs z.1).differentiable (by simp) _)
          ((D.plaque_contDiff c).differentiable (by simp) _),
        fderiv_comp_space ((hHs z.1).differentiable (by simp) _)
          ((D.plaque_contDiff c).differentiable (by simp) _)] at hi
      refine dot3_cofactor_pos (p := fderiv ℝ (D.plaque c) q (1, 0))
        (q := fderiv ℝ (D.plaque c) q (0, 1)) ?_ ?_ ?_ hi <;> rw [dot3_gradient3]
      exacts [h1 _, h1 _, h3 (e ▸ mem_image_of_mem _ hz)]
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.support,
      0 < a (t, x) + k * t * dot3 (N (t, x)) (N (t, x)) := by
    rcases Q.eq_empty_or_nonempty with hQe | hne
    · refine ⟨0, fun t ht x hx => ?_⟩
      have : ¬ a (t, x) ≤ 0 := fun h => (hQe.subset (show (t, x) ∈ Q from ⟨⟨ht, hx⟩, h⟩)).elim
      simpa using this
    obtain ⟨z₁, hz₁, hmin⟩ := hQ.exists_isMinOn hne (continuous_fst.mul hdot).continuousOn
    obtain ⟨z₂, hz₂, hmin'⟩ := hQ.exists_isMinOn hne ha.continuousOn
    have hm := hNpos z₁ hz₁
    have hk0 : 0 < (1 - a z₂) / (z₁.1 * dot3 (N z₁) (N z₁)) :=
      div_pos (by linarith [show a z₂ ≤ 0 from hz₂.2]) hm
    refine ⟨(1 - a z₂) / (z₁.1 * dot3 (N z₁) (N z₁)), fun t ht x hx => ?_⟩
    by_cases h : a (t, x) ≤ 0
    · have h1 : z₁.1 * dot3 (N z₁) (N z₁) ≤ t * dot3 (N (t, x)) (N (t, x)) :=
        hmin (show (t, x) ∈ Q from ⟨⟨ht, hx⟩, h⟩)
      have h2 : a z₂ ≤ a (t, x) := hmin' (show (t, x) ∈ Q from ⟨⟨ht, hx⟩, h⟩)
      have h3 := mul_le_mul_of_nonneg_left h1 hk0.le
      rw [div_mul_cancel₀ _ hm.ne', ← mul_assoc] at h3
      linarith
    · have h1 : 0 ≤ dot3 (N (t, x)) (N (t, x)) := by
        exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
      have h2 := mul_nonneg (mul_nonneg hk0.le ht.1) h1
      push Not at h
      linarith
  -- the corrected maps
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x => H t x + (k * t * u x) • N (t, x)
  have hf : ContDiff ℝ ∞ (uncurry f) := hs.add
    (((contDiff_const.mul contDiff_fst).mul (hu.contDiff.comp contDiff_snd)).smul hN)
  have hfD : ∀ t, ∀ x ∈ D.support, f t x = H t x := fun t x hx => by simp [f, hu.eq_zero x hx]
  have hfd : ∀ t, ∀ x ∈ D.support, ∀ w,
      fderiv ℝ (f t) x w = fderiv ℝ (H t) x w + (k * t * fderiv ℝ u x w) • N (t, x) := by
    intro t x hx w
    have h1 := ((hHs t).differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun x => k * t * u x) ((k * t) • fderiv ℝ u x) x :=
      ((hu.contDiff.differentiable (by simp) x).hasFDerivAt).const_mul (k * t)
    have h3 : DifferentiableAt ℝ (fun x => N (t, x)) x :=
      (hN.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    have h4 := h1.add (h2.smul h3.hasFDerivAt)
    rw [show f t = H t + (fun x => k * t * u x) • fun x => N (t, x) from rfl, h4.fderiv]
    simp [hu.eq_zero x hx]
  have hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.support, Bijective (fderiv ℝ (f t) x) := by
    intro t ht x hx
    have hi : Injective (fderiv ℝ (f t) x) := by
      refine injective_of_det3_pos _ ?_
      rw [hfd t x hx, hfd t x hx, hfd t x hx]
      exact (hk t ht x hx).trans_eq
        (det3_add_cofactor (fderiv ℝ (H t) x) (gradient3 u x) (k * t)).symm
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (f t) x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))).1 hi⟩
  have hfix' : ∀ t, ∀ x ∉ openCube, f t x = x := fun t x hx => by simp [f, hfix t x hx, hu.off x hx]
  obtain ⟨Θ, τ, hΘ, -, -, hΘfix, -, -, hτ1, -, hΘf⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := D.support) (W := univ) (O := univ)
      (V := ∅) (f := f) (A₀ := openCubeᶜ) hsupp isOpen_univ (subset_univ _) hf.contDiffOn
      (fun y _ => by simp [f, h0]) isOpen_univ isOpen_empty (fun _ _ hy => hy.1.elim)
      (fun t ht x hx y hy e => hinj t ht hx hy (by rwa [hfD t x hx, hfD t y hy] at e)) hdet
      (fun _ _ _ _ => .inl (mem_univ _)) isOpen_openCube'.isClosed_compl
      (fun t _ y hy => hfix' t y hy.1)
      (fun t ht y hy hm hc => hm (by
        rw [hfD t y hy]
        exact apply_mem_openCube_of_figure_eq_map (hinj t ht) (hfix t) (hE t ht) hy hc))
  refine ⟨Θ, hΘ, hΘfix, hend.trans (congrArg _ (Eq.symm ?_))⟩
  have hev : ∀ x ∈ D.support, Θ 1 =ᶠ[𝓝 x] f 1 := fun x hx => by
    filter_upwards [mem_nhdsSet_iff_forall.1 hΘf x hx] with y hy
    rw [hy 1, hτ1]
  refine (Figure.map_congr (g := f 1) (fun z hz => hev _ (D.fst_mem_support_of_mem_figure hz))
    fun w hw q => (hev _ (D.apply_mem_support_of_mem_figure hw q)).eq_of_nhds).trans
      (Prod.ext (image_congr ?_) (image_congr ?_))
  · rintro _ ⟨r, s, hs, α, -, β, -, γ, rfl⟩
    obtain ⟨h1, h2, -⟩ := hu.strand r s hs
    have hm := D.strand_mem_support r hs
    simp only [hfD 1 _ hm, hfd 1 _ hm, map_smul, map_add, h1, h2, smul_zero, add_zero, mul_zero,
      zero_smul]
  · intro w hw
    exact Prod.ext (funext fun q => hfD 1 _ (D.apply_mem_support_of_mem_figure hw q)) rfl

/-- **Diagrams joined by a succession of isotopies that deform space are carried to each other by
diffeomorphisms of space** that fix the complement of the open cube. -/
theorem exists_family_of_eqvGen
    (h : Relation.EqvGen (fun E E' : type_of% D => ∃ H, IsIsotopy H E E') D D') :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily univ Θ ∧
      (∀ t, ∀ x ∉ openCube, Θ t x = x) ∧
      forgetParameters D'.figure = forgetParameters (D.figure.map (Θ 1)) := by
  induction h with
  | rel _ _ h => exact exists_family_of_isIsotopy h.choose_spec
  | refl D => exact ⟨_, .refl _, fun _ _ _ => rfl, by
      rw [show (fun x : ℝ × ℝ × ℝ => x) = id from rfl, Figure.map_id]⟩
  | symm _ _ _ ih =>
    obtain ⟨Θ, hΘ, hfix, h⟩ := ih
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    refine ⟨Θ', hΘ', fun t x hx => by simpa [hfix t x hx] using (hinv t x).1, ?_⟩
    rw [forgetParameters_map, h, ← forgetParameters_map,
      Figure.map_map ((hΘ.contDiff 1).differentiable (by simp))
        ((hΘ'.contDiff 1).differentiable (by simp)),
      show Θ' 1 ∘ Θ 1 = id from funext fun x => (hinv 1 x).1, Figure.map_id]
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨Θ₁, hΘ₁, hfix₁, h₁⟩ := ih₁
    obtain ⟨Θ₂, hΘ₂, hfix₂, h₂⟩ := ih₂
    refine ⟨_, hΘ₂.comp hΘ₁, fun t x hx => by simp only [hfix₁ t x hx, hfix₂ t x hx], ?_⟩
    rw [h₂, forgetParameters_map, h₁, ← forgetParameters_map, Figure.map_map
      ((hΘ₁.contDiff 1).differentiable (by simp)) ((hΘ₂.contDiff 1).differentiable (by simp))]
    rfl

end Links5.RibbonRelation

end
