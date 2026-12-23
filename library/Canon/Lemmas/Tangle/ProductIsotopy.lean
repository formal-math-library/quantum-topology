/-
The product of tangles is well defined on fixed-end isotopy classes: products of fixed-end
isotopic factors with vertical ends are fixed-end isotopic.
-/
import Canon.Lemmas.Tangle.RigidCollar
import Canon.Lemmas.Tangle.ProductClass

/-!
# The product of two fixed-end isotopy classes of tangles

The product `TangleB.IsProduct` is a relation between parametrised tangles.  This file proves
that it descends to fixed-end isotopy classes, which is the uniqueness half of the statement
that the product of two classes is well defined; the existence half is in
`Canon.Lemmas.Tangle.ProductClass`.

* `TangleB.IsProduct.exists_fixedEndIsotopic`, `TangleB.IsProduct.fixedEndIsotopic`: if `T` is a
  product of `S₁` and `S₂`, `T'` is a product of `S₁'` and `S₂'`, the four factors are vertical
  near their end points, `S₁` is fixed-end isotopic to `S₁'` and `S₂` to `S₂'`, then `T` is
  fixed-end isotopic to `T'`.
* `TangleB.exists_isProduct_forall_fixedEndIsotopic`: two tangles of the same width with matching
  ends, not tangent to the faces, have representatives with vertical ends that have a product,
  and the products of any two such pairs of representatives are fixed-end isotopic.

The isotopies of the two factors are realised by ambient isotopies that are the identity near
the top and bottom faces of the boxes (`TangleB.FixedEndIsotopic.exists_isAmbientIsotopyRel_collar`);
the one of the upper factor is moved up by the height of the lower factor, and the two are
composed.  The composition is an ambient isotopy relative to the big box that carries the
oriented image of `T` to that of `T'`.
-/

open Set Function Metric
open scoped ContDiff NNReal Topology

namespace IsotopyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An ambient isotopy conjugated by a translation is an ambient isotopy. -/
theorem IsAmbientIsotopyRel.conj_add {H : ℝ → E → E} (h : IsAmbientIsotopyRel (∅ : Set E) H)
    (v : E) : IsAmbientIsotopyRel (∅ : Set E) (fun u x => H u (x - v) + v) := by
  refine ⟨?_, fun x => ?_, fun u => ?_⟩
  · exact (h.1.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add contDiff_const
  · simp only
    rw [h.2.1, sub_add_cancel]
  · obtain ⟨⟨K, hK, hl, hr⟩, -⟩ := h.2.2 u
    refine ⟨⟨fun x => K (x - v) + v,
      (hK.comp (contDiff_id.sub contDiff_const)).add contDiff_const, fun x => ?_, fun x => ?_⟩,
      fun x hx => ?_, fun x hx => hx, fun x hx => hx⟩
    · simp only
      rw [add_sub_cancel_right, hl, sub_add_cancel]
    · simp only
      rw [add_sub_cancel_right, hr, sub_add_cancel]
    · rw [frontier_empty] at hx
      exact absurd hx (notMem_empty x)

end IsotopyExtension

namespace TangleB

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-- A tangle with straight ends whose arcs are vertical at their end points has arcs that are
vertical near their end points. -/
theorem HasStraightEnds.hasVerticalEnds {T : TangleB a c} (hT : T.HasStraightEnds)
    (hv : ∀ i, ((deriv (T.arc i) 0).1 = 0 ∧ (deriv (T.arc i) 0).2.1 = 0) ∧
      (deriv (T.arc i) 1).1 = 0 ∧ (deriv (T.arc i) 1).2.1 = 0) : T.HasVerticalEnds := by
  intro i
  obtain ⟨⟨ε, hε, hs⟩, -⟩ := hT i
  have h0 : ∀ t, |t| < ε → deriv (T.arc i) t = deriv (T.arc i) 0 := by
    intro t ht
    have he : T.arc i =ᶠ[𝓝 t] fun s => T.arc i 0 + s • deriv (T.arc i) 0 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs'
      exact (hs s hs').1
    rw [he.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => T.arc i 0 + s • deriv (T.arc i) 0)
        ((1 : ℝ) • deriv (T.arc i) 0) t :=
      ((hasDerivAt_id t).smul_const _).const_add _
    rw [hd.deriv, one_smul]
  have h1 : ∀ t, |t - 1| < ε → deriv (T.arc i) t = deriv (T.arc i) 1 := by
    intro t ht
    have he : T.arc i =ᶠ[𝓝 t] fun s => T.arc i 1 + (s - 1) • deriv (T.arc i) 1 := by
      filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds ht] with s hs'
      have := (hs (s - 1) hs').2
      rwa [add_sub_cancel] at this
    rw [he.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => T.arc i 1 + (s - 1) • deriv (T.arc i) 1)
        ((1 : ℝ) • deriv (T.arc i) 1) t :=
      (((hasDerivAt_id t).sub_const 1).smul_const _).const_add _
    rw [hd.deriv, one_smul]
  refine ⟨ε / 2, half_pos hε, fun t ht => ?_⟩
  rcases ht with ht | ht
  · rw [h0 t (by rw [abs_of_nonneg ht.1]; linarith [ht.2])]
    exact (hv i).1
  · rw [h1 t (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1])]
    exact (hv i).2

/-- **The product is well defined on fixed-end isotopy classes.**  Let `T` be a product of `S₁`
and `S₂` and `T'` a product of `S₁'` and `S₂'`, all four factors being vertical near their end
points.  If `S₁` is fixed-end isotopic to `S₁'` and `S₂` to `S₂'`, then `T` is fixed-end isotopic
to a tangle with the oriented image of `T'`.  The numbers of components of `T` and `T'` are not
assumed to agree.

The two isotopies are realised by ambient isotopies that are the identity near the top and
bottom faces of the boxes of the factors; these are stacked. -/
theorem IsProduct.exists_fixedEndIsotopic {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂}
    {T : TangleB a c} {T' : TangleB a' c'} (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T')
    (hv₁ : S₁.HasVerticalEnds) (hv₁' : S₁'.HasVerticalEnds) (hv₂ : S₂.HasVerticalEnds)
    (hv₂' : S₂'.HasVerticalEnds) (i₁ : S₁.FixedEndIsotopic S₁') (i₂ : S₂.FixedEndIsotopic S₂') :
    ∃ T'' : TangleB a c, T.FixedEndIsotopic T'' ∧ T''.orientedCarrier = T'.orientedCarrier := by
  obtain ⟨hw, hTw, hTh, -, hoc⟩ := h
  obtain ⟨-, -, -, -, hoc'⟩ := h'
  obtain ⟨H₁, ρ₁, hρ₁, hH₁, off₁, img₁⟩ := i₁.exists_isAmbientIsotopyRel_collar hv₁ hv₁'
  obtain ⟨H₂, ρ₂, hρ₂, hH₂, off₂, img₂⟩ := i₂.exists_isAmbientIsotopyRel_collar hv₂ hv₂'
  have hh₂ : S₂'.height = S₂.height := i₂.height_eq.symm
  set v : ℝ × ℝ × ℝ := (0, 0, S₂.height) with hv
  -- the isotopy of the lower factor, in the big box
  have hB₂ : IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H₂ := by
    refine hH₂.of_fixed_off off₂ ?_
    rw [interior_closedBox, hTw, hTh]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith [S₁.height_pos]⟩
  -- the isotopy of the upper factor, moved up into the big box
  have off₁' : ∀ u x, x ∉ Ioo ρ₁ (S₁.width - ρ₁) ×ˢ (Ioo (-1 + ρ₁) (1 - ρ₁) ×ˢ
      Ioo (S₂.height + ρ₁) (S₂.height + S₁.height - ρ₁)) → H₁ u (x - v) + v = x := by
    intro u x hx
    rw [off₁ u (x - v) ?_, sub_add_cancel]
    rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    simp only [hv, Prod.fst_sub, Prod.snd_sub, sub_zero] at a1 a2 a3 a4 a5 a6
    exact hx ⟨⟨a1, a2⟩, ⟨a3, a4⟩, by linarith, by linarith⟩
  have hB₁ : IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height)
      (fun u x => H₁ u (x - v) + v) := by
    refine (hH₁.conj_add v).of_fixed_off off₁' ?_
    rw [interior_closedBox, hTw, hTh, ← hw]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith [S₂.height_pos],
      by linarith⟩
  have hΦ := hB₂.comp hB₁
  have hd₁ : Differentiable ℝ (H₁ 1) :=
    (contDiff_stage_of_isAmbientIsotopyRel hH₁ 1).differentiable (by simp)
  have hd₂ : Differentiable ℝ (H₂ 1) :=
    (contDiff_stage_of_isAmbientIsotopyRel hH₂ 1).differentiable (by simp)
  have hdc : Differentiable ℝ fun x => H₁ 1 (x - v) + v :=
    (hd₁.comp (differentiable_id.sub_const v)).add_const v
  refine ⟨T.stageImage _ hΦ 1,
    fixedEndIsotopic_of_isAmbientIsotopyRel T _ _ hΦ rfl rfl (fun i t _ => rfl) (fun j t => rfl),
    ?_⟩
  rw [orientedCarrier_stageImage, hoc, hoc', image_union, image_image, ← img₁, ← img₂,
    image_image, hh₂]
  congr 1
  · -- on the lower factor the upper isotopy is the identity
    refine image_congr fun q hq => ?_
    have hq' : (H₂ 1 q.1, fderiv ℝ (H₂ 1) q.1 q.2) ∈ S₂'.orientedCarrier := by
      rw [← img₂]
      exact mem_image_of_mem _ hq
    have hz : (H₂ 1 q.1).2.2 ≤ S₂.height := by
      rw [← hh₂]
      exact (S₂'.snd_snd_mem_Icc_of_mem_orientedCarrier hq').2
    have he : (fun x => H₁ 1 (x - v) + v) =ᶠ[𝓝 (H₂ 1 q.1)] fun x => x := by
      have ho : IsOpen {x : ℝ × ℝ × ℝ | x.2.2 < S₂.height + ρ₁} :=
        isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
      filter_upwards [ho.mem_nhds (show (H₂ 1 q.1).2.2 < S₂.height + ρ₁ by linarith)] with x hx
      exact off₁' 1 x fun hmem => absurd hmem.2.2.1 (not_lt.2 (le_of_lt hx))
    have hcomp : fderiv ℝ (fun x => H₁ 1 (H₂ 1 x - v) + v) q.1 =
        (fderiv ℝ (fun x => H₁ 1 (x - v) + v) (H₂ 1 q.1)).comp (fderiv ℝ (H₂ 1) q.1) :=
      fderiv_comp (g := fun x => H₁ 1 (x - v) + v) q.1 (hdc _) (hd₂ _)
    refine Prod.ext ?_ ?_
    · exact he.eq_of_nhds
    · show fderiv ℝ (fun x => H₁ 1 (H₂ 1 x - v) + v) q.1 q.2 = fderiv ℝ (H₂ 1) q.1 q.2
      rw [hcomp, he.fderiv_eq]
      simp
  · -- on the upper factor the lower isotopy is the identity
    refine image_congr fun q hq => ?_
    have hz : 0 ≤ q.1.2.2 := (S₁.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
    have he : (fun x => H₁ 1 (H₂ 1 x - v) + v) =ᶠ[𝓝 (q.1 + v)] fun x => H₁ 1 (x - v) + v := by
      have ho : IsOpen {x : ℝ × ℝ × ℝ | S₂.height - ρ₂ < x.2.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      have hmem : q.1 + v ∈ {x : ℝ × ℝ × ℝ | S₂.height - ρ₂ < x.2.2} := by
        show S₂.height - ρ₂ < (q.1 + v).2.2
        simp only [hv, Prod.snd_add]
        linarith
      filter_upwards [ho.mem_nhds hmem] with x hx
      rw [off₂ 1 x fun hmem => absurd hmem.2.2.2 (not_lt.2 (le_of_lt hx))]
    refine Prod.ext ?_ ?_
    · show H₁ 1 (H₂ 1 (q.1 + v) - v) + v = H₁ 1 q.1 + v
      rw [he.eq_of_nhds, add_sub_cancel_right]
    · show fderiv ℝ (fun x => H₁ 1 (H₂ 1 x - v) + v) (q.1 + v) q.2 = fderiv ℝ (H₁ 1) q.1 q.2
      rw [he.fderiv_eq, fderiv_add_const, fderiv_comp_sub, add_sub_cancel_right]

/-- **The product is well defined on fixed-end isotopy classes.**  Let `T` be a product of `S₁`
and `S₂` and `T'` a product of `S₁'` and `S₂'`, all four factors being vertical near their end
points.  If `S₁` is fixed-end isotopic to `S₁'` and `S₂` to `S₂'`, then `T` is fixed-end isotopic
to `T'`. -/
theorem IsProduct.fixedEndIsotopic {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂}
    {T T' : TangleB a c} (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T')
    (hv₁ : S₁.HasVerticalEnds) (hv₁' : S₁'.HasVerticalEnds) (hv₂ : S₂.HasVerticalEnds)
    (hv₂' : S₂'.HasVerticalEnds) (i₁ : S₁.FixedEndIsotopic S₁') (i₂ : S₂.FixedEndIsotopic S₂') :
    T.FixedEndIsotopic T' := by
  obtain ⟨T'', hiso, hoc⟩ := h.exists_fixedEndIsotopic h' hv₁ hv₁' hv₂ hv₂' i₁ i₂
  refine hiso.trans (isReparam_of_orientedCarrier_eq ?_ ?_ hoc).fixedEndIsotopic
  · rw [← hiso.width_eq, h.2.1, h'.2.1]
    exact i₂.width_eq
  · rw [← hiso.height_eq, h.2.2.1, h'.2.2.1, i₁.height_eq, i₂.height_eq]

/-- **The product of two fixed-end isotopy classes.**  Let two tangles of the same width have no
arc tangent to the top or bottom face at an end point, and let the end points of the first on
its bottom line be the end points of the second on its top line, with the same directions.  Then
they are fixed-end isotopic to tangles `S₁`, `S₂` with vertical ends that have a product `T`;
and for any other such representatives `S₁'`, `S₂'` with a product `T'`, the tangle `T` is
fixed-end isotopic to a tangle with the oriented image of `T'`, hence to `T'` itself when `T'`
has the same numbers of components as `T`. -/
theorem exists_isProduct_forall_fixedEndIsotopic {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (hw : T₁.width = T₂.width)
    (ht₁ : ∀ i, (deriv (T₁.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₁.arc i) 1).2.2 ≠ 0)
    (ht₂ : ∀ i, (deriv (T₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₂.arc i) 1).2.2 ≠ 0)
    (hup : ∀ x, (∃ i, T₁.arc i 0 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 1 = (x, 0, T₂.height))
    (hdown : ∀ x, (∃ i, T₁.arc i 1 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 0 = (x, 0, T₂.height)) :
    ∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.FixedEndIsotopic S₁ ∧ T₂.FixedEndIsotopic S₂ ∧ S₁.HasVerticalEnds ∧
      S₂.HasVerticalEnds ∧ IsProduct S₁ S₂ T ∧
      ∀ (S₁' : TangleB a₁ c₁) (S₂' : TangleB a₂ c₂), T₁.FixedEndIsotopic S₁' →
        T₂.FixedEndIsotopic S₂' → S₁'.HasVerticalEnds → S₂'.HasVerticalEnds →
        (∀ (m' n' : ℕ) (T' : TangleB m' n'), IsProduct S₁' S₂' T' →
          ∃ T'' : TangleB m n, T.FixedEndIsotopic T'' ∧
            T''.orientedCarrier = T'.orientedCarrier) ∧
        ∀ T' : TangleB m n, IsProduct S₁' S₂' T' → T.FixedEndIsotopic T' := by
  obtain ⟨S₁, hi₁, hs₁, he₁, hv₁⟩ := exists_fixedEndIsotopic_hasStraightEnds T₁ ht₁
  obtain ⟨S₂, hi₂, hs₂, he₂, hv₂⟩ := exists_fixedEndIsotopic_hasStraightEnds T₂ ht₂
  have hh : S₂.height = T₂.height := hi₂.height_eq.symm
  have hends := ends_iff_of_hasStraightEnds hs₁ hs₂ hv₁ hv₂
    (fun x => by
      simp only [fun i => (he₁ i).1, fun i => (he₂ i).2, hh]
      exact hup x)
    (fun x => by
      simp only [fun i => (he₁ i).2, fun i => (he₂ i).1, hh]
      exact hdown x)
  obtain ⟨m, n, T, -, hT⟩ := exists_isProduct_of_hasStraightEnds
    (hi₁.width_eq.symm.trans (hw.trans hi₂.width_eq)) hends hs₁ hs₂
  have hV₁ := hs₁.hasVerticalEnds hv₁
  have hV₂ := hs₂.hasVerticalEnds hv₂
  exact ⟨S₁, S₂, m, n, T, hi₁, hi₂, hV₁, hV₂, hT, fun S₁' S₂' j₁ j₂ hV₁' hV₂' =>
    ⟨fun m' n' T' hT' => hT.exists_fixedEndIsotopic hT' hV₁ hV₁' hV₂ hV₂' (hi₁.symm.trans j₁)
        (hi₂.symm.trans j₂),
      fun T' hT' => hT.fixedEndIsotopic hT' hV₁ hV₁' hV₂ hV₂' (hi₁.symm.trans j₁)
        (hi₂.symm.trans j₂)⟩⟩

end TangleB
