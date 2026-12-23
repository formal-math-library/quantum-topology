import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Skein.InteriorModule
import Canon.Lemmas.Skein.MeridianOperator.Existence

/-!
# The skein module of the exterior of a knot

The complement of a knot in the 3-sphere is an open manifold; the exterior, the complement of an
open tube around the knot, is a compact manifold with a torus as its boundary.  We show that they
have the same Kauffman bracket skein module: a manifold can be moved off the outer part of a collar,
and the interior of the exterior is the complement without a collar of the knot.

## Main results

* `Skein.SkeinModule.bijective_map_subtype_val_of_deformation`: an open subset into which the
  manifold can be moved has the same skein module.
* `Skein.IsCollarOfEnd.bijective_map_subtype_val`: so has a manifold without the outer part of a
  collar.
* `Skein.bijective_map_exterior`: the exterior of a knot has the skein module of the complement.
-/

open Set Function Metric LaurentPolynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section Deformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- An open subset into which the manifold can be moved has the same skein module. -/
theorem SkeinModule.bijective_map_subtype_val_of_deformation (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (A : Rˣ) {U : TopologicalSpace.Opens M} {G : ℝ → M → M}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => G p.1 p.2)
    (hinj : ∀ u, Injective (G u)) (ho : ∀ u, o.Preserves o (G u)) (h0 : G 0 = id)
    (h1 : ∀ x, G 1 x ∈ U) (hU : ∀ u, ∀ x ∈ U, G u x ∈ U) :
    Bijective (map (o.restrictOpens U) o R A (Subtype.val : U → M)) := by
  let r : M → U := fun x => ⟨G 1 x, h1 x⟩
  let g : ℝ → U → U := fun u x => ⟨G u x, hU u x x.2⟩
  have hr : ContMDiff I I ∞ r := (ContMDiff.subtypeVal_comp_iff U r).1
    (hG.comp (contMDiff_const.prodMk contMDiff_id))
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × U => g p.1 p.2 :=
    (ContMDiff.subtypeVal_comp_iff U _).1
      (hG.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)))
  have hri : Injective r := fun x y h => hinj 1 (congrArg Subtype.val h)
  have hro : o.Preserves (o.restrictOpens U) r := fun x =>
    preservesAt_restrictOpens_of_comp (hr.mdifferentiableAt (by simp)) (ho 1 x)
  have hj : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hjo := o.restrictOpens_preserves U
  have hgo (u : ℝ) : (o.restrictOpens U).Preserves (o.restrictOpens U) (g u) := fun x =>
    preservesAt_restrictOpens_of_comp
      ((hg.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      ((ho u x).comp (hjo x) ((hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)) (hj.mdifferentiableAt (by simp)))
  have hleft : (map o (o.restrictOpens U) R A r).comp
      (map (o.restrictOpens U) o R A Subtype.val) = LinearMap.id := by
    rw [← map_comp hr hri hro hj Subtype.val_injective hjo]
    have h := map_eq_of_family (R := R) (A := A) hg
      (fun u _ x y h => Subtype.ext (hinj u (congrArg Subtype.val h))) fun u _ => hgo u
    have h' : g 0 = id := funext fun x => Subtype.ext (congrFun h0 x)
    rw [h', map_id] at h
    exact h.symm
  have hright : (map (o.restrictOpens U) o R A Subtype.val).comp
      (map o (o.restrictOpens U) R A r) = LinearMap.id := by
    rw [← map_comp hj Subtype.val_injective hjo hr hri hro]
    have h := map_eq_of_family (R := R) (A := A) hG (fun u _ => hinj u) fun u _ => ho u
    rw [h0, map_id] at h
    exact h.symm
  exact ⟨LeftInverse.injective (LinearMap.congr_fun hleft),
    RightInverse.surjective (LinearMap.congr_fun hright)⟩

end Deformation

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [T2Space M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

/-- Removing the outer part of a collar does not change the skein module. -/
theorem IsCollarOfEnd.bijective_map_subtype_val (h : IsCollarOfEnd oF o e) (R : Type*)
    [CommRing R] (A : Rˣ) {U : TopologicalSpace.Opens M}
    (hU : (U : Set M) = (e '' {p | 1 ≤ p.2})ᶜ) :
    Bijective (SkeinModule.map (o.restrictOpens U) o R A (Subtype.val : U → M)) := by
  have hid (u t : ℝ) (ht : t ≤ 0) : Height.mix id Collar.squeeze u t = t := by
    rw [Height.mix, Collar.squeeze_of_nonpos ht]
    simp only [id]
    ring
  have hs : Differentiable ℝ Collar.squeeze := Collar.contDiff_squeeze.differentiable (by simp)
  refine SkeinModule.bijective_map_subtype_val_of_deformation o R A
    (G := fun u => Collar.push e (Height.mix id Collar.squeeze u))
    (Collar.contMDiff_push_family h.1 h.2.1 h.2.2.2
      (Φ := fun q => Height.mix id Collar.squeeze q.1 q.2)
      (Height.contDiff_mix contDiff_id Collar.contDiff_squeeze) hid)
    (fun u => Collar.injective_push h.2.1
      (Height.injective_mix differentiable_id hs Height.deriv_id_pos Collar.deriv_squeeze_pos u))
    (fun u => Collar.preserves_push h.1 h.2.1 h.2.2.1 h.2.2.2
      (Height.contDiff_mix_apply contDiff_id Collar.contDiff_squeeze u)
      (Height.deriv_mix_pos differentiable_id hs Height.deriv_id_pos Collar.deriv_squeeze_pos u)
      (hid u)) ?_ (fun x => ?_) fun u x hx => ?_
  · change Collar.push e (Height.mix id Collar.squeeze 0) = id
    rw [show Height.mix id Collar.squeeze 0 = id from funext fun t => Height.mix_zero _ _ t]
    exact Collar.push_id h.2.1
  · rw [← SetLike.mem_coe, hU, show Height.mix id Collar.squeeze 1 = Collar.squeeze from
      funext fun t => Height.mix_one _ _ t]
    exact disjoint_left.1 (Collar.disjoint_range_push h.2.1 Collar.squeeze_lt_one)
      (mem_range_self x)
  · rw [← SetLike.mem_coe, hU] at hx ⊢
    by_cases hr : x ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      have hp : p.2 < 1 := not_le.1 fun hp => hx ⟨p, hp, rfl⟩
      rw [Collar.push_apply h.2.1]
      rintro ⟨q, hq, hqp⟩
      have hq' : 1 ≤ q.2 := hq
      rw [h.2.1 hqp] at hq'
      have := Height.mix_lt (h₀ := id) hp (Collar.squeeze_lt_one p.2) u
      linarith
    · rwa [Collar.push_of_notMem_range hr]

end Collar

section Knot

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] {oX : Manifold.Orientation I X}
  {o : Manifold.Orientation (𝓡 3) K.complement}

/-- The part of the closed tube off the knot is the part of the collar of the larger tube above
the height `1`. -/
theorem image_tubeCollar_scale (T : Knot.Tube K) :
    tubeCollar (T.scale (Real.exp 1) (Real.exp_ne_zero 1)) '' {p | 1 ≤ p.2} =
      Subtype.val ⁻¹' T.closedTube := by
  set S := T.scale (Real.exp 1) (Real.exp_ne_zero 1)
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : (1 : ℝ) ≤ p.2 := hp
    obtain ⟨⟨s, w⟩, ⟨-, hw⟩, h⟩ := (coe_tubeCollar_mem_image_closedBall_iff S p
      (Real.exp (-1))).2 (Real.exp_le_exp.2 (by linarith))
    rw [mem_preimage, ← h]
    refine (T.apply_mem_closedTube_iff (i := 0)).2 ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
    calc Real.exp 1 * ‖w‖ ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (Real.exp_pos 1).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · intro hx
    obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, h⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    have hw0 : w ≠ 0 := by
      rintro rfl
      have hx' : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ K.carrier := x.2
      rw [← h, T.apply_mem_carrier_iff] at hx'
      exact hx' rfl
    have he : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero 1)
    have hv : w / Real.exp 1 ≠ 0 := div_ne_zero hw0 he
    refine ⟨((Circle.exp (Complex.arg (w / Real.exp 1)), Circle.exp s),
      -Real.log ‖w / Real.exp 1‖), ?_, Subtype.ext ((coe_tubeCollar_arg_log S s hv).trans ?_)⟩
    · have h1 : Real.log ‖w‖ ≤ 0 :=
        Real.log_nonpos (norm_nonneg w) (mem_closedBall_zero_iff.1 hw)
      change (1 : ℝ) ≤ -Real.log ‖w / Real.exp 1‖
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1),
        Real.log_div (norm_ne_zero_iff.2 hw0) (Real.exp_ne_zero 1), Real.log_exp]
      linarith
    · rw [Knot.Tube.scale_apply, mul_div_cancel₀ w he]
      exact h

/-- Removing a closed tube from the complement of a knot does not change the skein module. -/
theorem bijective_map_compl_closedTube (T : Knot.Tube K)
    (o : Manifold.Orientation (𝓡 3) K.complement) (R : Type*) [CommRing R] (A : Rˣ)
    {U : TopologicalSpace.Opens K.complement}
    (hU : (U : Set K.complement) = Subtype.val ⁻¹' T.closedTubeᶜ) :
    Bijective (SkeinModule.map (o.restrictOpens U) o R A (Subtype.val : U → K.complement)) := by
  rw [preimage_compl, ← image_tubeCollar_scale] at hU
  rcases isCollarOfEnd_tubeCollar_or_neg (T.scale (Real.exp 1) (Real.exp_ne_zero 1)) o with h | h
  · exact h.bijective_map_subtype_val R A hU
  · refine IsCollarOfEnd.bijective_map_subtype_val (oF := -Surface.torusOrientation)
      ⟨h.1, h.2.1, ?_, h.2.2.2⟩ R A hU
    rw [thickenedOrientation, Manifold.Orientation.neg_prod,
      ← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact h.2.2.1

/-- **The exterior of a knot has the skein module of the complement.**  Let `X` be an oriented
manifold with boundary and `ι` an oriented embedding of `X` onto the exterior of a tube of the
knot that carries the boundary to the boundary torus.  Then `ι` induces an isomorphism of skein
modules. -/
theorem bijective_map_exterior (T : Knot.Tube K) {ι : X → K.complement}
    (hι : ContMDiff I (𝓡 3) ∞ ι) (hinj : Injective ι) (ho : oX.Preserves o ι)
    (hr : Subtype.val '' range ι = T.exterior)
    (hb : Subtype.val '' (ι '' I.boundary X) = T.boundaryTorus 0) (R : Type*) [CommRing R]
    (A : Rˣ) : Bijective (SkeinModule.map oX o R A ι) := by
  let U : TopologicalSpace.Opens K.complement :=
    ⟨Subtype.val ⁻¹' T.closedTubeᶜ, T.isClosed_closedTube.isOpen_compl.preimage
      continuous_subtype_val⟩
  let W := interiorSubset I X
  have hW : ι '' (W : Set X) = U := by
    apply Subtype.val_injective.image_injective
    have h1 : Subtype.val '' (ι '' (W : Set X)) = T.exterior \ T.boundaryTorus 0 := by
      rw [← hr, ← hb, ← image_univ, ← image_sdiff Subtype.val_injective, ← image_sdiff hinj]
      congr 2
      ext x
      simp [W, interiorSubset, ← ModelWithCorners.compl_boundary]
    have h2 : T.closedTubeᶜ ⊆ K.complement := fun x hx =>
      T.exterior_subset_coe_complement fun h => hx (T.closedTube_eq ▸ Or.inl h)
    refine h1.trans (Eq.trans ?_ ((Subtype.image_preimage_coe _ _).trans
      (inter_eq_right.2 h2)).symm)
    rw [T.closedTube_eq, compl_union, iUnion, iSup_unique]
    rfl
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (I := I) (J := 𝓡 3) (n := ∞) (j := ι)
    (V := W) (U := U) (fun x hx => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
      (Filter.Eventually.of_forall fun y => hι y)
      ⟨injective_mfderiv_of_preserves ho x, surjective_mfderiv_of_preserves ho x⟩) hinj.injOn hW
  have hΦo : (oX.restrictOpens W).Preserves (o.restrictOpens U) Φ :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => Φ.contMDiff.mdifferentiableAt (by simp))
      (fun x _ => hι.mdifferentiableAt (by simp)) fun x _ => ho x
  have e : (SkeinModule.map oX o R A ι).comp
      (SkeinModule.map (oX.restrictOpens W) oX R A Subtype.val) =
        (SkeinModule.map (o.restrictOpens U) o R A Subtype.val).comp
          (SkeinModule.map (oX.restrictOpens W) (o.restrictOpens U) R A Φ) := by
    rw [← SkeinModule.map_comp hι hinj ho contMDiff_subtype_val Subtype.val_injective
        (oX.restrictOpens_preserves W),
      ← SkeinModule.map_comp contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves U) Φ.contMDiff Φ.injective hΦo]
    exact congrArg _ (funext fun x => (hΦ x).symm)
  have h1 := SkeinModule.bijective_map_subtype_val_of_interior_subset oX R A W subset_rfl
  have h2 := (bijective_map_compl_closedTube T o R A (U := U) rfl).comp
    (SkeinModule.mapEquiv (R := R) (A := A) Φ hΦo).bijective
  exact (Bijective.of_comp_iff _ h1).1 (by
    rw [← LinearMap.coe_comp, e]
    exact h2)

end Knot

end Skein
