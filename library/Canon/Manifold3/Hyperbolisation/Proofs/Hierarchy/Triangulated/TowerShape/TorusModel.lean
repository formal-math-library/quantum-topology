/-
A torus cut along disjoint essential circles is a family of annuli.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.AnnulusCircles
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildAnnulus

/-!
# Tori cut along circles

One essential circle is a meridian in suitable coordinates, so the torus is the round annulus with
its rims glued.  The other circles lift to the annulus and go round its hole.

## Main results

* `Manifold3.Hyperbolisation.exists_torus_circles_model`: the model.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open Jordan (continuousOn_invFunOn)

namespace Manifold3.Hyperbolisation

/-- The argument of a point of the round annulus. -/
private def roundArg (z : roundAnnulus) : Circle :=
  ⟨(‖(z : ℂ)‖⁻¹ : ℝ) * (z : ℂ), mem_sphere_zero_iff_norm.2 (by
    have := (mem_roundAnnulus.1 z.2).1
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)])⟩

/-- The map of the round annulus onto the torus that glues the rims. -/
private def glueRims : C(roundAnnulus, Circle × Circle) where
  toFun z := (roundArg z, Circle.exp (2 * Real.pi * (‖(z : ℂ)‖ - 1)))
  continuous_toFun := by
    have hne : ∀ z : roundAnnulus, ‖(z : ℂ)‖ ≠ 0 := fun z => by
      linarith [(mem_roundAnnulus.1 z.2).1]
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    exact (Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun z : roundAnnulus =>
      ‖(z : ℂ)‖).inv₀ hne)).mul continuous_subtype_val

/-- A point on the rim is glued into the meridian, and no other. -/
private theorem glueRims_snd (z : roundAnnulus) :
    (glueRims z).2 = 1 ↔ ‖(z : ℂ)‖ = 1 ∨ ‖(z : ℂ)‖ = 2 := by
  obtain ⟨h1, h2⟩ := mem_roundAnnulus.1 z.2
  have h2π := Real.two_pi_pos
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have hm' : ‖(z : ℂ)‖ - 1 = m := mul_left_cancel₀ h2π.ne' (hm.trans (mul_comm _ _))
    have h0 : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
    have h1' : m ≤ (1 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact Or.inl (by push_cast at hm'; linarith)
    · exact Or.inr (by push_cast at hm'; linarith)
  · rintro (h | h) <;> refine Circle.exp_eq_one.2 ?_
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]; ring⟩

/-- Points with one image are equal up to their distance from the origin. -/
private theorem glueRims_ext {z w : roundAnnulus} (h : roundArg z = roundArg w)
    (hn : ‖(z : ℂ)‖ = ‖(w : ℂ)‖) : z = w := by
  refine Subtype.ext ?_
  have h' : ((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * (z : ℂ) = ((‖(w : ℂ)‖⁻¹ : ℝ) : ℂ) * (w : ℂ) :=
    congrArg Subtype.val h
  rw [hn] at h'
  refine mul_left_cancel₀ ?_ h'
  have := (mem_roundAnnulus.1 w.2).1
  exact_mod_cast inv_ne_zero (show ‖(w : ℂ)‖ ≠ 0 by linarith)

/-- The point with a given argument and distance from the origin. -/
private theorem exists_roundPoint (ζ : Circle) {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    ∃ z : roundAnnulus, (z : ℂ) = r * ζ ∧ roundArg z = ζ ∧ ‖(z : ℂ)‖ = r := by
  have hn : ‖(r : ℂ) * (ζ : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  refine ⟨⟨_, mem_roundAnnulus.2 (by rw [hn]; exact ⟨h1, h2⟩)⟩, rfl, Circle.ext ?_, hn⟩
  show ((‖(r : ℂ) * (ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * ((r : ℂ) * (ζ : ℂ)) = ζ
  rw [hn, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith), Complex.ofReal_one,
    one_mul]

/-- **The torus is the round annulus with its rims glued.** -/
private theorem isCutMap_glueRims : IsCutMap glueRims {x | x.2 = 1} where
  continuous := glueRims.continuous
  surjective := fun x => by
    have hπ := Real.pi_pos
    obtain ⟨θ, h1, h2, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧ Circle.exp θ = x.2 := by
      rcases le_total 0 (Complex.arg x.2) with h | h
      · exact ⟨_, h, by linarith [Complex.arg_le_pi (x.2 : ℂ)], Circle.exp_arg _⟩
      · exact ⟨Complex.arg x.2 + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg (x.2 : ℂ)],
          by linarith, by rw [Circle.exp_add_two_pi, Circle.exp_arg]⟩
    obtain ⟨z, -, ha, hn⟩ := exists_roundPoint x.1 (r := 1 + θ / (2 * Real.pi))
      (le_add_of_nonneg_right (by positivity))
      (by linarith [(div_le_one Real.two_pi_pos).2 h2])
    refine ⟨z, Prod.ext ha ?_⟩
    show Circle.exp (2 * Real.pi * (‖(z : ℂ)‖ - 1)) = x.2
    rw [hn, ← hθ]
    congr 1
    field_simp
    ring
  injOn := fun z hz w hw h => by
    have h' : Circle.exp (2 * Real.pi * (‖(z : ℂ)‖ - 1)) =
        Circle.exp (2 * Real.pi * (‖(w : ℂ)‖ - 1)) := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
    have hm' : ‖(z : ℂ)‖ - ‖(w : ℂ)‖ = m :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)
    have hz' : ¬ (‖(z : ℂ)‖ = 1 ∨ ‖(z : ℂ)‖ = 2) := fun h => hz ((glueRims_snd z).2 h)
    have hw' : ¬ (‖(w : ℂ)‖ = 1 ∨ ‖(w : ℂ)‖ = 2) := fun h => hw ((glueRims_snd w).2 h)
    obtain ⟨hz1, hz2⟩ := mem_roundAnnulus.1 z.2
    obtain ⟨hw1, hw2⟩ := mem_roundAnnulus.1 w.2
    have hz₁ := lt_of_le_of_ne hz1 fun e => hz' (Or.inl e.symm)
    have hw₁ := lt_of_le_of_ne hw1 fun e => hw' (Or.inl e.symm)
    have hlo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    have hhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    obtain rfl : m = 0 := by omega
    exact glueRims_ext (congrArg Prod.fst h) (by push_cast at hm'; linarith)
  pair := fun x hx => by
    obtain ⟨a, -, ha, hna⟩ := exists_roundPoint x.1 le_rfl one_le_two
    obtain ⟨b, -, hb, hnb⟩ := exists_roundPoint x.1 one_le_two le_rfl
    refine ⟨a, b, fun e => by rw [e, hnb] at hna; norm_num at hna,
      Subset.antisymm (fun z hz => ?_) ?_⟩
    · have hz' : glueRims z = x := hz
      rcases (glueRims_snd z).1 (by rw [hz']; exact hx) with h | h
      · exact Or.inl (glueRims_ext (by rw [ha, ← hz']; rfl) (h.trans hna.symm))
      · exact Or.inr (glueRims_ext (by rw [hb, ← hz']; rfl) (h.trans hnb.symm))
    · rintro z (rfl | rfl)
      · exact Prod.ext ha (((glueRims_snd z).2 (Or.inl hna)).trans (Eq.symm hx))
      · exact Prod.ext hb (((glueRims_snd z).2 (Or.inr hnb)).trans (Eq.symm hx))

/-- **The model of a torus cut along disjoint essential circles.** -/
theorem exists_torus_circles_model {ι : Type} [Finite ι] [Nonempty ι]
    {g : ι → C(Circle, Circle × Circle)} (hinj : ∀ i, Injective (g i))
    (hess : ∀ i, ¬ (g i).Nullhomotopic)
    (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j))) :
    ∃ (n : ℕ) (f : (Σ _ : Fin n, Circle × Icc (-1 : ℝ) 1) → Circle × Circle),
      IsCutMap f (⋃ i, range (g i)) ∧ (∀ z, f z ∈ (⋃ i, range (g i)) ↔ |(z.2.2 : ℝ)| = 1) ∧
      ∀ k, ∃ i, ∀ u, f ⟨k, u, ⟨-1, by norm_num⟩⟩ = g i u := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨h, hh⟩ := Jordan.exists_homeomorph_torus_meridian (g i₀).continuous (hinj i₀) (hess i₀)
  let F : C(roundAnnulus, Circle × Circle) :=
    (h : C(Circle × Circle, Circle × Circle)).comp glueRims
  have hR₀ : range (g i₀) = h '' {x | x.2 = 1} := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u, 1), rfl, hh u⟩
    · rintro ⟨⟨u, w⟩, rfl, rfl⟩
      exact ⟨u, (hh u).symm⟩
  have hFrim : ∀ z, F z ∈ range (g i₀) ↔ ‖(z : ℂ)‖ = 1 ∨ ‖(z : ℂ)‖ = 2 := fun z => by
    rw [hR₀]
    exact h.injective.mem_set_image.trans (glueRims_snd z)
  have hG := isCutMap_glueRims
  have hF : IsCutMap F (range (g i₀)) := by
    refine ⟨F.continuous, h.surjective.comp hG.surjective, fun z hz w hw e =>
      hG.injOn (fun h' => hz (hR₀.ge ⟨_, h', rfl⟩)) (fun h' => hw (hR₀.ge ⟨_, h', rfl⟩))
        (h.injective e), fun r hr => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hR₀.le hr
    obtain ⟨a, b, hab, hfib⟩ := hG.pair x hx
    refine ⟨a, b, hab, ?_⟩
    rw [← hfib]
    ext z
    exact h.injective.eq_iff
  -- the other circles lift
  have hAc : CompactSpace roundAnnulus :=
    isCompact_iff_compactSpace.1 ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  have : Nonempty roundAnnulus := ⟨⟨1, mem_roundAnnulus.2 (by simp)⟩⟩
  let K : ι → Set roundAnnulus := fun i => F ⁻¹' range (g i)
  have hoff : ∀ i, i ≠ i₀ → K i ⊆ F ⁻¹' (range (g i₀))ᶜ := fun i hi z hz hz₀ =>
    disjoint_left.1 (hd hi) hz hz₀
  have hKinj : ∀ i, i ≠ i₀ → InjOn F (K i) := fun i hi => hF.injOn.mono (hoff i hi)
  have hmem : ∀ i u, g i u ∈ F '' K i := fun i u => by
    obtain ⟨z, hz⟩ := hF.surjective (g i u)
    exact ⟨z, ⟨u, hz.symm⟩, hz⟩
  let e : {i // i ≠ i₀} → C(Circle, roundAnnulus) := fun i =>
    ⟨fun u => invFunOn F (K i) (g i u),
      (continuousOn_invFunOn ((isCompact_range (g i).continuous).isClosed.preimage
        F.continuous).isCompact F.continuous.continuousOn (hKinj i i.2)).comp_continuous
          (g i).continuous (hmem i)⟩
  have heK : ∀ (i : {i // i ≠ i₀}) u, e i u ∈ K i := fun i u => invFunOn_mem (hmem i u)
  have hFe : ∀ (i : {i // i ≠ i₀}) u, F (e i u) = g i u := fun i u => invFunOn_eq (hmem i u)
  have hein : ∀ (i : {i // i ≠ i₀}) u, 1 < ‖(e i u : ℂ)‖ ∧ ‖(e i u : ℂ)‖ < 2 := fun i u => by
    have hn : ¬ (‖(e i u : ℂ)‖ = 1 ∨ ‖(e i u : ℂ)‖ = 2) := fun h' =>
      hoff i i.2 (heK i u) ((hFrim _).2 h')
    obtain ⟨h1, h2⟩ := mem_roundAnnulus.1 (e i u).2
    exact ⟨h1.lt_of_ne fun h' => hn (Or.inl h'.symm), h2.lt_of_ne fun h' => hn (Or.inr h')⟩
  have heinj : ∀ (i : {i // i ≠ i₀}), Injective (e i) := fun i u v huv =>
    hinj i (by rw [← hFe, ← hFe, huv])
  have hcomp : ∀ (i : {i // i ≠ i₀}), F.comp (e i) = g i := fun i => ContinuousMap.ext (hFe i)
  have he0 : ∀ (i : {i // i ≠ i₀}), (0 : ℂ) ∈ Jordan.inside (range fun u => (e i u : ℂ)) := fun i =>
    zero_mem_inside_of_not_nullhomotopic fun h' => hess i (hcomp i ▸ h'.comp_right F)
  have her : ∀ (i : {i // i ≠ i₀}), range (e i) = F ⁻¹' range (g i) := fun i => by
    refine Subset.antisymm (range_subset_iff.2 (heK i)) fun z hz => ?_
    obtain ⟨u, hu⟩ := hz
    exact ⟨u, hKinj i i.2 (heK i u) ⟨u, hu⟩ ((hFe i u).trans hu)⟩
  have hed : Pairwise fun i j => Disjoint (range (e i)) (range (e j)) := fun i j hij => by
    show Disjoint _ _
    rw [her, her]
    exact (hd fun h' => hij (Subtype.ext h')).preimage F
  obtain ⟨n, f, hf, hends, hlow⟩ := exists_circles_model heinj hein he0 hed
  set R₁ : Set (Circle × Circle) := ⋃ i : {i // i ≠ i₀}, range (g i)
  have hR₁ : (⋃ i, range (e i)) = F ⁻¹' R₁ := by simp only [her, R₁, preimage_iUnion]
  rw [hR₁] at hf
  have hall : range (g i₀) ∪ R₁ = ⋃ i, range (g i) := by
    ext z
    simp only [R₁, mem_union, mem_iUnion]
    exact ⟨fun hz => hz.elim (fun h' => ⟨i₀, h'⟩) fun ⟨i, h'⟩ => ⟨i, h'⟩, fun ⟨i, h'⟩ =>
      if hi : i = i₀ then Or.inl (hi ▸ h') else Or.inr ⟨⟨i, hi⟩, h'⟩⟩
  refine ⟨n, F ∘ f, hall ▸ hf.comp hF (disjoint_left.2 fun z hz hz' => ?_), fun z => ?_,
    fun k => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
    exact disjoint_left.1 (hd i.2.symm) hz hi
  · rw [← hends z, ← or_assoc, ← hall, mem_union, comp_apply, hFrim, hR₁]
    rfl
  · rcases hlow k with hk | ⟨i, hi⟩
    · refine ⟨i₀, fun u => ?_⟩
      have h1 : ‖(f ⟨k, u, ⟨-1, by norm_num⟩⟩ : ℂ)‖ = 1 := by rw [hk, Circle.norm_coe]
      rw [← hh u]
      refine congrArg h (Prod.ext (Circle.ext ?_) ((glueRims_snd _).2 (Or.inl h1)))
      show ((‖(f ⟨k, u, ⟨-1, by norm_num⟩⟩ : ℂ)‖⁻¹ : ℝ) : ℂ) * _ = (u : ℂ)
      rw [h1, inv_one, Complex.ofReal_one, one_mul, hk]
    · exact ⟨i, fun u => (congrArg F (hi u)).trans (hFe i u)⟩

end Manifold3.Hyperbolisation
