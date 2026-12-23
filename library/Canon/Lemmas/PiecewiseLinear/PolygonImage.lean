/-
The image of a simple closed polygon under an injective continuous selection among affine maps,
or under an injective radial projection, is a simple closed polygon.
-/
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.ClosedPolygon
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.Lemmas.PiecewiseLinear.CubeSphere

/-!
# Images of simple closed polygons under piecewise linear maps

A map that is continuous and injective on a simple closed polygon, and takes there at every point
the value of one of finitely many affine maps, sends the polygon to a simple closed polygon.  The
polygon is run through by a closed curve `γ` that is affine on each piece of a subdivision of a
parameter interval.  Two different affine maps of the real line agree in at most one point, so
only finitely many parameters are crossing points of two of the affine maps among which `f ∘ γ`
selects.  Between two neighbouring points of the subdivision refined by these parameters the
connectedness argument of `PiecewiseLinear.exists_eq_of_selection` shows that `f ∘ γ` is one
affine map, and the refined subdivision gives the vertices of the image.

The same subdivision serves for radial projections `y ↦ (N y)⁻¹ • y`, where `N` is a positive
continuous selection among affine maps, such as the maximum norm of `ℝ⁴`: on a piece on which both
`γ` and `N ∘ γ` are affine the projection is a perspectivity, which maps the piece onto the
segment between the images of its ends, and a closed curve that is injective on the half-open
parameter interval and maps every piece onto the segment between the values at its ends runs
through a simple closed polygon.

* `Knot.exists_subdivision_comp_affine_of_isAffineSelectionOn`: the refined subdivision.
* `Knot.IsPolygonal.image_of_isAffineSelectionOn`: the image of a polygonal knot.
* `Knot.IsPolygonalLink.image_of_isAffineSelectionOn`: the image of a polygonal link.
* `PiecewiseLinear.image_inv_smul_lineMap_eq_segment`: a perspectivity maps segments onto
  segments.
* `Knot.isPolygonal_image_Icc_of_image_eq_segment`: closed curves mapping pieces onto segments.
* `Knot.IsPolygonal.image_inv_smul_of_isAffineSelectionOn`: radial images of polygonal knots.
* `Knot.IsPolygonal.image_cubeNormalize`: the projection of a polygonal knot of `ℝ⁴` to the
  boundary of the cube.
-/

open Set

namespace PiecewiseLinear

/-- Two affine maps of the real line that agree at two distinct points are equal. -/
theorem affineMap_real_eq_of_eq_of_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    {b b' : ℝ →ᵃ[ℝ] F} {u w : ℝ} (huw : u ≠ w) (hu : b u = b' u) (hw : b w = b' w) : b = b' := by
  refine AffineMap.ext fun x => ?_
  have hx : x = AffineMap.lineMap u w ((x - u) / (w - u)) := by
    rw [AffineMap.lineMap_apply_ring']
    have : w - u ≠ 0 := sub_ne_zero.2 (Ne.symm huw)
    field_simp
    ring
  rw [hx, AffineMap.apply_lineMap, AffineMap.apply_lineMap, hu, hw]

/-- A finite set of real numbers with at least two members is the set of values of a strictly
increasing finite sequence. -/
theorem exists_strictMono_range_eq_of_two_le_card (T : Finset ℝ) (hT : 2 ≤ T.card) :
    ∃ (m : ℕ) (s : Fin (m + 2) → ℝ), StrictMono s ∧ range s = ↑T := by
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 2 := ⟨T.card - 2, by omega⟩
  exact ⟨m, T.orderEmbOfFin hm, (T.orderEmbOfFin hm).strictMono, T.range_orderEmbOfFin hm⟩

/-- **A perspectivity maps segments onto segments.** For positive numbers `r`, `r'`, the points
`((1 - τ) r + τ r')⁻¹ • ((1 - τ) a + τ b)` with `τ` in the unit interval are the points of the
segment from `r⁻¹ • a` to `r'⁻¹ • b`. -/
theorem image_inv_smul_lineMap_eq_segment {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    (fun τ : ℝ => (AffineMap.lineMap r r' τ : ℝ)⁻¹ • (AffineMap.lineMap a b τ : V)) ''
      Icc (0 : ℝ) 1 = segment ℝ (r⁻¹ • a) (r'⁻¹ • b) := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have h1 : 0 ≤ 1 - τ := sub_nonneg.2 hτ.2
    have hD : 0 < (1 - τ) * r + τ * r' := by
      rcases hτ.1.eq_or_lt with h | h
      · rw [← h]
        simpa using hr
      · have h2 := mul_pos h hr'
        have h3 := mul_nonneg h1 hr.le
        linarith
    refine ⟨(1 - τ) * r / ((1 - τ) * r + τ * r'), τ * r' / ((1 - τ) * r + τ * r'),
      div_nonneg (mul_nonneg h1 hr.le) hD.le, div_nonneg (mul_nonneg hτ.1 hr'.le) hD.le, ?_, ?_⟩
    · rw [← add_div, div_self hD.ne']
    · have c1 : (1 - τ) * r / ((1 - τ) * r + τ * r') * r⁻¹ =
          ((1 - τ) * r + τ * r')⁻¹ * (1 - τ) := by
        field_simp
      have c2 : τ * r' / ((1 - τ) * r + τ * r') * r'⁻¹ = ((1 - τ) * r + τ * r')⁻¹ * τ := by
        field_simp
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul, smul_add, smul_smul]
      rw [c1, c2]
  · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
    obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = α / r + β / r' := ⟨_, rfl⟩
    have hμ : 0 < μ := by
      rw [hμdef]
      rcases hα.eq_or_lt with h | h
      · have hβ1 : β = 1 := by linarith
        rw [← h, hβ1]
        positivity
      · have h2 : 0 ≤ β / r' := div_nonneg hβ hr'.le
        have h3 : 0 < α / r := div_pos h hr
        linarith
    have h1 : 1 - β / r' / μ = α / r / μ := by
      rw [eq_div_iff hμ.ne', sub_mul, one_mul, div_mul_cancel₀ _ hμ.ne', hμdef]
      ring
    refine ⟨β / r' / μ, ⟨div_nonneg (div_nonneg hβ hr'.le) hμ.le, ?_⟩, ?_⟩
    · rw [div_le_one hμ, hμdef]
      have h2 : 0 ≤ α / r := div_nonneg hα hr.le
      linarith
    · have e1 : α / r / μ * r = α / μ := by field_simp
      have e2 : β / r' / μ * r' = β / μ := by field_simp
      have hD : (1 - β / r' / μ) * r + β / r' / μ * r' = μ⁻¹ := by
        rw [h1, e1, e2, ← add_div, hαβ, one_div]
      have c1 : μ * (α / r / μ) = α * r⁻¹ := by field_simp
      have c2 : μ * (β / r' / μ) = β * r'⁻¹ := by field_simp
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul, smul_add, smul_smul]
      rw [hD, inv_inv, h1, c1, c2]

end PiecewiseLinear

namespace Knot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Let `γ` be affine on each piece of a subdivision `t 0 < t 1 < … < t (n + 1)`, and let `f` be
continuous on the points of `γ` and there a selection among finitely many affine maps.  Then a
finer subdivision with the same ends exists on each piece of which `f ∘ γ` is affine. -/
theorem exists_subdivision_comp_affine_of_isAffineSelectionOn {n : ℕ} (t : Fin (n + 2) → ℝ)
    (ht : StrictMono t) (γ : ℝ → E)
    (haff : ∀ i : Fin (n + 1), ∀ s ∈ Icc (0 : ℝ) 1,
      γ (AffineMap.lineMap (t i.castSucc) (t i.succ) s) =
        AffineMap.lineMap (γ (t i.castSucc)) (γ (t i.succ)) s)
    {f : E → F} (hc : ContinuousOn f (γ '' Icc (t 0) (t (Fin.last (n + 1)))))
    (hA : PiecewiseLinear.IsAffineSelectionOn f (γ '' Icc (t 0) (t (Fin.last (n + 1))))) :
    ∃ (m : ℕ) (t' : Fin (m + 2) → ℝ), StrictMono t' ∧ t' 0 = t 0 ∧
      t' (Fin.last (m + 1)) = t (Fin.last (n + 1)) ∧
      ∀ j : Fin (m + 1), ∀ s ∈ Icc (0 : ℝ) 1,
        f (γ (AffineMap.lineMap (t' j.castSucc) (t' j.succ) s)) =
          AffineMap.lineMap (f (γ (t' j.castSucc))) (f (γ (t' j.succ))) s := by
  classical
  obtain ⟨A, hA⟩ := hA
  have hlen : ∀ i : Fin (n + 1), t i.castSucc < t i.succ := fun i => ht Fin.castSucc_lt_succ
  have hsub : ∀ i : Fin (n + 1),
      Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last (n + 1))) := fun i x hx =>
    ⟨(ht.monotone (Fin.zero_le _)).trans hx.1, hx.2.trans (ht.monotone (Fin.le_last _))⟩
  -- the affine map of the line that agrees with `γ` on the `i`-th piece
  obtain ⟨α, hγα⟩ : ∃ α : Fin (n + 1) → ℝ →ᵃ[ℝ] E,
      ∀ i : Fin (n + 1), ∀ u ∈ Icc (t i.castSucc) (t i.succ), γ u = α i u := by
    refine ⟨fun i => (AffineMap.lineMap (γ (t i.castSucc)) (γ (t i.succ))).comp
      (AffineMap.lineMap (-(t i.castSucc) / (t i.succ - t i.castSucc))
        ((1 - t i.castSucc) / (t i.succ - t i.castSucc))), fun i u hu => ?_⟩
    have hpos : 0 < t i.succ - t i.castSucc := sub_pos.2 (hlen i)
    have h1 : (AffineMap.lineMap (-(t i.castSucc) / (t i.succ - t i.castSucc))
        ((1 - t i.castSucc) / (t i.succ - t i.castSucc)) : ℝ →ᵃ[ℝ] ℝ) u =
          (u - t i.castSucc) / (t i.succ - t i.castSucc) := by
      rw [AffineMap.lineMap_apply_ring']
      field_simp
      ring
    have h2 : AffineMap.lineMap (t i.castSucc) (t i.succ)
        ((u - t i.castSucc) / (t i.succ - t i.castSucc)) = u := by
      rw [AffineMap.lineMap_apply_ring']
      field_simp
      ring
    have h3 : (u - t i.castSucc) / (t i.succ - t i.castSucc) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hu.1) hpos.le, by rw [div_le_one hpos]; linarith [hu.2]⟩
    rw [AffineMap.comp_apply, h1, ← haff i _ h3, h2]
  -- the finitely many affine maps of the line among which `f ∘ γ` selects
  set B : Finset (ℝ →ᵃ[ℝ] F) :=
    Finset.image (fun p : (E →ᵃ[ℝ] F) × Fin (n + 1) => p.1.comp (α p.2)) (A ×ˢ Finset.univ)
    with hB
  have hsel : ∀ i : Fin (n + 1), ∀ u ∈ Icc (t i.castSucc) (t i.succ),
      ∃ b ∈ B, f (γ u) = b u := by
    intro i u hu
    obtain ⟨a, ha, hfa⟩ := hA (γ u) ⟨u, hsub i hu, rfl⟩
    refine ⟨a.comp (α i), ?_, ?_⟩
    · rw [hB, Finset.mem_image]
      exact ⟨(a, i), Finset.mem_product.2 ⟨ha, Finset.mem_univ _⟩, rfl⟩
    · rw [hfa, hγα i u hu, AffineMap.comp_apply]
  -- the parameters at which two different ones of these maps agree
  have hX : {u : ℝ | ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ b u = b' u}.Finite := by
    have h : {u : ℝ | ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ b u = b' u} =
        ⋃ b ∈ (B : Set (ℝ →ᵃ[ℝ] F)), ⋃ b' ∈ (B : Set (ℝ →ᵃ[ℝ] F)),
          {u : ℝ | b ≠ b' ∧ b u = b' u} := by
      ext u
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_coe, exists_prop]
    rw [h]
    refine B.finite_toSet.biUnion fun b _ => B.finite_toSet.biUnion fun b' _ => ?_
    refine Set.Subsingleton.finite fun u hu w hw => ?_
    by_contra huw
    exact hu.1 (PiecewiseLinear.affineMap_real_eq_of_eq_of_eq huw hu.2 hw.2)
  -- the finer subdivision: the old points and the crossing parameters between the ends
  set T : Finset ℝ :=
    (hX.toFinset.filter fun u => t 0 ≤ u ∧ u ≤ t (Fin.last (n + 1))) ∪
      Finset.image t Finset.univ with hT
  have htT : ∀ k : Fin (n + 2), t k ∈ T := fun k =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ k))
  have hTsub : ∀ u ∈ T, u ∈ Icc (t 0) (t (Fin.last (n + 1))) := by
    intro u hu
    rcases Finset.mem_union.1 hu with h | h
    · exact (Finset.mem_filter.1 h).2
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨ht.monotone (Fin.zero_le _), ht.monotone (Fin.le_last _)⟩
  have hcard : 2 ≤ T.card := by
    have h01 : t 0 ≠ t (Fin.last (n + 1)) := (ht (Fin.pos_iff_ne_zero.2 (by simp))).ne
    have : ({t 0, t (Fin.last (n + 1))} : Finset ℝ) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact htT 0
      · rw [Finset.mem_singleton.1 hx]
        exact htT _
    calc 2 = ({t 0, t (Fin.last (n + 1))} : Finset ℝ).card := (Finset.card_pair h01).symm
      _ ≤ T.card := Finset.card_le_card this
  obtain ⟨m, t', ht', hrange⟩ := PiecewiseLinear.exists_strictMono_range_eq_of_two_le_card T hcard
  have hmem' : ∀ k, t' k ∈ T := fun k => by
    have : t' k ∈ range t' := mem_range_self k
    rw [hrange] at this
    exact this
  have hex : ∀ u ∈ T, ∃ k, t' k = u := fun u hu => by
    have : u ∈ range t' := by
      rw [hrange]
      exact hu
    exact this
  have h0 : t' 0 = t 0 := by
    obtain ⟨k, hk⟩ := hex (t 0) (htT 0)
    exact le_antisymm (hk ▸ ht'.monotone (Fin.zero_le k)) (hTsub _ (hmem' 0)).1
  have hl : t' (Fin.last (m + 1)) = t (Fin.last (n + 1)) := by
    obtain ⟨k, hk⟩ := hex (t (Fin.last (n + 1))) (htT _)
    exact le_antisymm (hTsub _ (hmem' _)).2 (hk ▸ ht'.monotone (Fin.le_last k))
  refine ⟨m, t', ht', h0, hl, fun j s hs => ?_⟩
  have hlen' : t' j.castSucc < t' j.succ := ht' Fin.castSucc_lt_succ
  -- the new piece lies in one old piece
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1),
      Icc (t' j.castSucc) (t' j.succ) ⊆ Icc (t i.castSucc) (t i.succ) := by
    have hj : t' j.castSucc ∈ Ico (t 0) (t (Fin.last (n + 1))) :=
      ⟨(hTsub _ (hmem' _)).1, hlen'.trans_le (hTsub _ (hmem' _)).2⟩
    obtain ⟨i, hi⟩ := exists_mem_Ico_of_strictMono t hj
    obtain ⟨k, hk⟩ := hex (t i.succ) (htT _)
    have hjk : j.castSucc < k := ht'.lt_iff_lt.1 (hk ▸ hi.2)
    have : t' j.succ ≤ t i.succ := hk ▸ ht'.monotone (Fin.castSucc_lt_iff_succ_le.1 hjk)
    exact ⟨i, fun u hu => ⟨hi.1.trans hu.1, hu.2.trans this⟩⟩
  -- no crossing parameter lies strictly inside the new piece
  have hcross : ∀ u ∈ Ioo (t' j.castSucc) (t' j.succ), ∀ b ∈ B, ∀ b' ∈ B, b u = b' u → b = b' := by
    intro u hu b hb b' hb' hbb
    by_contra hne
    have huI := hsub i (hi ⟨hu.1.le, hu.2.le⟩)
    have huT : u ∈ T := Finset.mem_union_left _ (Finset.mem_filter.2
      ⟨hX.mem_toFinset.2 ⟨b, hb, b', hb', hne, hbb⟩, huI⟩)
    obtain ⟨k, hk⟩ := hex u huT
    have h1 : j.castSucc < k := ht'.lt_iff_lt.1 (hk ▸ hu.1)
    have h2 : k < j.succ := ht'.lt_iff_lt.1 (hk ▸ hu.2)
    exact absurd (Fin.castSucc_lt_iff_succ_le.1 h1) (not_le.2 h2)
  -- continuity of `f ∘ γ` on the new piece
  have hcont : ContinuousOn (fun u => f (γ u)) (Icc (t' j.castSucc) (t' j.succ)) := by
    have h1 : ContinuousOn (fun u => f (α i u)) (Icc (t' j.castSucc) (t' j.succ)) := by
      refine hc.comp (α i).continuous_of_finiteDimensional.continuousOn fun u hu => ?_
      exact ⟨u, hsub i (hi hu), hγα i u (hi hu)⟩
    exact h1.congr fun u hu => by rw [hγα i u (hi hu)]
  -- on the open piece `f ∘ γ` is one of the affine maps
  have : PreconnectedSpace (Ioo (t' j.castSucc) (t' j.succ)) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have : Nonempty (Ioo (t' j.castSucc) (t' j.succ)) := (nonempty_Ioo.2 hlen').to_subtype
  obtain ⟨b, hb, hfb⟩ := PiecewiseLinear.exists_eq_of_selection
    (f := fun u : Ioo (t' j.castSucc) (t' j.succ) => f (γ u))
    ((hcont.mono Ioo_subset_Icc_self).domRestrict) B
    (g := fun (b : ℝ →ᵃ[ℝ] F) (u : Ioo (t' j.castSucc) (t' j.succ)) => b u)
    (fun b _ => b.continuous_of_finiteDimensional.comp continuous_subtype_val)
    (fun u => hsel i u (hi ⟨u.2.1.le, u.2.2.le⟩))
    (fun b hb b' hb' => by
      by_cases h : b = b'
      · exact Or.inl fun u => by rw [h]
      · exact Or.inr fun u hbb => h (hcross u u.2 b hb b' hb' hbb))
  -- hence on the closed piece
  have heq : EqOn (fun u => f (γ u)) b (Icc (t' j.castSucc) (t' j.succ)) := by
    refine Set.EqOn.of_subset_closure (s := Ioo (t' j.castSucc) (t' j.succ))
      (fun u hu => hfb ⟨u, hu⟩) hcont b.continuous_of_finiteDimensional.continuousOn
      Ioo_subset_Icc_self ?_
    rw [closure_Ioo hlen'.ne]
  have hmemJ : AffineMap.lineMap (t' j.castSucc) (t' j.succ) s ∈
      Icc (t' j.castSucc) (t' j.succ) := by
    rw [AffineMap.lineMap_apply_ring']
    constructor
    · nlinarith [hs.1, hlen']
    · nlinarith [hs.2, hlen']
  have e1 := heq hmemJ
  have e2 := heq (left_mem_Icc.2 hlen'.le)
  have e3 := heq (right_mem_Icc.2 hlen'.le)
  simp only at e1 e2 e3
  rw [e1, e2, e3, AffineMap.apply_lineMap]

/-- The image of a polygonal knot under a map that is continuous and injective on it and is
there a selection among finitely many affine maps is a polygonal knot. -/
theorem IsPolygonal.image_of_isAffineSelectionOn {K : Set E} (hK : IsPolygonal K) {f : E → F}
    (hc : ContinuousOn f K) (hi : InjOn f K) (hA : PiecewiseLinear.IsAffineSelectionOn f K) :
    IsPolygonal (f '' K) := by
  obtain ⟨n, v, hinj, rfl⟩ := hK
  obtain ⟨t, γ, ht, hclosed, hγinj, haff, himg⟩ :=
    exists_piecewise_affine_of_closedPolygon v (polygonPath v) (fun _ _ => rfl) hinj
  rw [← himg] at hc hi hA ⊢
  obtain ⟨m, t', ht', h0, hl, haff'⟩ :=
    exists_subdivision_comp_affine_of_isAffineSelectionOn t ht γ haff hc hA
  have hmem : ∀ u ∈ Ico (t 0) (t (Fin.last (n + 1))),
      γ u ∈ γ '' Icc (t 0) (t (Fin.last (n + 1))) := fun u hu => ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
  obtain ⟨h1, h2⟩ := closedPolygon_of_piecewise_affine t' ht' (fun u => f (γ u))
    (by rw [h0, hl, hclosed])
    (by
      rw [h0, hl]
      intro u hu w hw huw
      exact hγinj hu hw (hi (hmem u hu) (hmem w hw) huw))
    haff' (polygonPath fun j : Fin (m + 1) => f (γ (t' j.castSucc))) (fun _ _ => rfl)
  refine ⟨m, fun j => f (γ (t' j.castSucc)), h1, ?_⟩
  rw [h2, h0, hl, image_image]

/-- The image of a polygonal link under a map that is continuous and injective on it and is
there a selection among finitely many affine maps is a polygonal link with the same number of
components. -/
theorem IsPolygonalLink.image_of_isAffineSelectionOn {L : Set E} {k : ℕ}
    (hL : IsPolygonalLink L k) {f : E → F} (hc : ContinuousOn f L) (hi : InjOn f L)
    (hA : PiecewiseLinear.IsAffineSelectionOn f L) : IsPolygonalLink (f '' L) k := by
  obtain ⟨K, hK, hdisj, rfl⟩ := hL
  refine ⟨fun i => f '' K i, fun i => (hK i).image_of_isAffineSelectionOn
    (hc.mono (subset_iUnion K i)) (hi.mono (subset_iUnion K i)) (hA.mono (subset_iUnion K i)),
    fun i j hij => ?_, image_iUnion⟩
  rw [Function.onFun, disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have h := hi (mem_iUnion.2 ⟨j, hy⟩) (mem_iUnion.2 ⟨i, hx⟩) hxy
  exact disjoint_left.1 (hdisj hij) hx (h ▸ hy)

/-- A closed curve that is injective on the half-open parameter interval and sends each piece of
a subdivision `t 0 < t 1 < … < t (n + 1)` onto the segment between the values at the ends of the
piece runs through a simple closed polygon, with the vertices `G (t 0), …, G (t n)`. -/
theorem isPolygonal_image_Icc_of_image_eq_segment {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (t : Fin (n + 2) → ℝ) (ht : StrictMono t) (G : ℝ → V)
    (hclosed : G (t 0) = G (t (Fin.last (n + 1))))
    (hinj : InjOn G (Ico (t 0) (t (Fin.last (n + 1)))))
    (himg : ∀ i : Fin (n + 1),
      G '' Icc (t i.castSucc) (t i.succ) = segment ℝ (G (t i.castSucc)) (G (t i.succ))) :
    IsPolygonal (G '' Icc (t 0) (t (Fin.last (n + 1)))) := by
  have hlen : ∀ i : Fin (n + 1), t i.castSucc < t i.succ := fun i => ht Fin.castSucc_lt_succ
  have h0l : t 0 < t (Fin.last (n + 1)) := ht (Fin.pos_iff_ne_zero.2 (by simp))
  have hsub : ∀ i : Fin (n + 1),
      Ico (t i.castSucc) (t i.succ) ⊆ Ico (t 0) (t (Fin.last (n + 1))) := fun i x hx =>
    ⟨(ht.monotone (Fin.zero_le _)).trans hx.1, hx.2.trans_le (ht.monotone (Fin.le_last _))⟩
  -- no point of a half-open piece has the value at the end of the piece
  have hend : ∀ i : Fin (n + 1), ∀ u ∈ Ico (t i.castSucc) (t i.succ), G u ≠ G (t i.succ) := by
    intro i u hu heq
    by_cases hi : i = Fin.last n
    · subst hi
      have h2 : (Fin.last n).succ = Fin.last (n + 1) := by simp
      have heq' : G u = G (t 0) := by rw [heq, h2, hclosed]
      have h3 : u = t 0 := hinj (hsub _ hu) ⟨le_rfl, h0l⟩ heq'
      have h4 : t (Fin.last n).castSucc ≤ t 0 := h3 ▸ hu.1
      have h5 : t (Fin.last n).castSucc = t 0 := le_antisymm h4 (ht.monotone (Fin.zero_le _))
      have hm1 : t (Fin.last n).castSucc <
          (t (Fin.last n).castSucc + t (Fin.last n).succ) / 2 := by
        linarith [hlen (Fin.last n)]
      have hm2 : (t (Fin.last n).castSucc + t (Fin.last n).succ) / 2 < t (Fin.last n).succ := by
        linarith [hlen (Fin.last n)]
      have hGm : G ((t (Fin.last n).castSucc + t (Fin.last n).succ) / 2) ∈
          segment ℝ (G (t (Fin.last n).castSucc)) (G (t (Fin.last n).succ)) := by
        rw [← himg]
        exact mem_image_of_mem G ⟨hm1.le, hm2.le⟩
      have hseg : segment ℝ (G (t (Fin.last n).castSucc)) (G (t (Fin.last n).succ)) =
          {G (t 0)} := by
        rw [h5, h2, ← hclosed, segment_same]
      rw [hseg, mem_singleton_iff] at hGm
      have h6 := hinj (hsub _ ⟨hm1.le, hm2⟩) ⟨le_rfl, h0l⟩ hGm
      exact absurd h6 (lt_of_eq_of_lt h5.symm hm1).ne'
    · have hne : i.succ ≠ Fin.last (n + 1) := fun h => hi (Fin.succ_eq_last_succ.1 h)
      have h1 : t i.succ ∈ Ico (t 0) (t (Fin.last (n + 1))) :=
        ⟨ht.monotone (Fin.zero_le _), ht (lt_of_le_of_ne (Fin.le_last _) hne)⟩
      have := hinj (hsub i hu) h1 heq
      exact absurd this hu.2.ne
  -- the end of each piece is the start of the next one, cyclically
  have hnext : ∀ i : Fin (n + 1), G (t (i + 1).castSucc) = G (t i.succ) := by
    intro i
    by_cases hi : i = Fin.last n
    · subst hi
      have h1 : (Fin.last n + 1 : Fin (n + 1)) = 0 := by simp
      rw [h1]
      have h2 : (Fin.last n).succ = Fin.last (n + 1) := by simp
      rw [h2]
      simpa using hclosed
    · have h1 : (i + 1).castSucc = i.succ := by
        apply Fin.ext
        simp [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)]
      rw [h1]
  have hP : ∀ (i : Fin (n + 1)) (s : ℝ),
      polygonPath (fun j : Fin (n + 1) => G (t j.castSucc)) (i, s) =
        AffineMap.lineMap (G (t i.castSucc)) (G (t i.succ)) s := by
    intro i s
    rw [← hnext i]
    rfl
  -- the points of a half-open piece and the points of the half-open edge correspond
  have hd : ∀ i : Fin (n + 1), ∀ u ∈ Ico (t i.castSucc) (t i.succ), ∃ s ∈ Ico (0 : ℝ) 1,
      G u = AffineMap.lineMap (G (t i.castSucc)) (G (t i.succ)) s := by
    intro i u hu
    have h1 : G u ∈ segment ℝ (G (t i.castSucc)) (G (t i.succ)) := by
      rw [← himg]
      exact mem_image_of_mem G ⟨hu.1, hu.2.le⟩
    rw [segment_eq_image_lineMap] at h1
    obtain ⟨s, hs, hsu⟩ := h1
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h1 => ?_⟩, hsu.symm⟩
    rw [h1, AffineMap.lineMap_apply_one] at hsu
    exact hend i u hu hsu.symm
  have he : ∀ i : Fin (n + 1), ∀ s ∈ Ico (0 : ℝ) 1, ∃ u ∈ Ico (t i.castSucc) (t i.succ),
      G u = AffineMap.lineMap (G (t i.castSucc)) (G (t i.succ)) s := by
    intro i s hs
    have h1 : AffineMap.lineMap (G (t i.castSucc)) (G (t i.succ)) s ∈
        segment ℝ (G (t i.castSucc)) (G (t i.succ)) := by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨hs.1, hs.2.le⟩
    rw [← himg i] at h1
    obtain ⟨u, hu, hGu⟩ := h1
    refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h1 => ?_⟩, hGu⟩
    rw [h1] at hGu
    have h2 : AffineMap.lineMap (G (t i.castSucc)) (G (t i.succ)) (1 : ℝ) =
        AffineMap.lineMap (G (t i.castSucc)) (G (t i.succ)) s := by
      rw [AffineMap.lineMap_apply_one]
      exact hGu
    rcases AffineMap.lineMap_eq_lineMap_iff.1 h2 with h3 | h3
    · exact hend i _ (left_mem_Ico.2 (hlen i)) h3
    · exact absurd h3 hs.2.ne'
  refine ⟨n, fun j => G (t j.castSucc), ?_, ?_⟩
  · rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, s'⟩ ⟨-, hs'⟩ h
    have hs1 : s ∈ Ico (0 : ℝ) 1 := hs
    have hs1' : s' ∈ Ico (0 : ℝ) 1 := hs'
    rw [hP, hP] at h
    obtain ⟨u, hu, hGu⟩ := he i s hs1
    obtain ⟨u', hu', hGu'⟩ := he j s' hs1'
    have huu : u = u' := hinj (hsub i hu) (hsub j hu') (hGu.trans (h.trans hGu'.symm))
    subst huu
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | heq | hlt
      · exfalso
        have : t i.succ ≤ t j.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 hlt)
        linarith [hu.2, hu'.1]
      · exact heq
      · exfalso
        have : t j.succ ≤ t i.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 hlt)
        linarith [hu.1, hu'.2]
    subst hij
    rcases AffineMap.lineMap_eq_lineMap_iff.1 h with h4 | h4
    · exact absurd h4 (hend i _ (left_mem_Ico.2 (hlen i)))
    · rw [h4]
  · ext x
    constructor
    · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      have hs1 : s ∈ Ico (0 : ℝ) 1 := hs
      rw [hP]
      obtain ⟨u, hu, hGu⟩ := he i s hs1
      exact ⟨u, ⟨(hsub i hu).1, (hsub i hu).2.le⟩, hGu⟩
    · rintro ⟨y, hy, rfl⟩
      rcases eq_or_lt_of_le hy.2 with h | h
      · refine ⟨(0, 0), mk_mem_prod (mem_univ _) (by norm_num), ?_⟩
        rw [hP, AffineMap.lineMap_apply_zero, h]
        simpa using hclosed
      · obtain ⟨i, hi⟩ := exists_mem_Ico_of_strictMono t (x := y) ⟨hy.1, h⟩
        obtain ⟨s, hs, hGs⟩ := hd i y hi
        exact ⟨(i, s), mk_mem_prod (mem_univ _) hs, by rw [hP]; exact hGs.symm⟩

/-- **Radial images of polygons.** Let `N` be a real function that is continuous and positive on
a polygonal knot `P` and is there a selection among finitely many affine maps.  If the division
`y ↦ (N y)⁻¹ • y` is injective on `P`, it sends `P` to a polygonal knot. -/
theorem IsPolygonal.image_inv_smul_of_isAffineSelectionOn {P : Set E} (hP : IsPolygonal P)
    {N : E → ℝ} (hNc : ContinuousOn N P) (hNA : PiecewiseLinear.IsAffineSelectionOn N P)
    (hpos : ∀ y ∈ P, 0 < N y) (hinj : InjOn (fun y => (N y)⁻¹ • y) P) :
    IsPolygonal ((fun y => (N y)⁻¹ • y) '' P) := by
  obtain ⟨n, v, hinjP, rfl⟩ := hP
  obtain ⟨t, γ, ht, hclosed, hγinj, haff, himg⟩ :=
    exists_piecewise_affine_of_closedPolygon v (polygonPath v) (fun _ _ => rfl) hinjP
  rw [← himg] at hNc hNA hpos hinj ⊢
  obtain ⟨m, t', ht', h0, hl, haff'⟩ :=
    exists_subdivision_comp_affine_of_isAffineSelectionOn t ht γ haff (f := fun y => (y, N y))
      (continuousOn_id.prodMk hNc)
      ((PiecewiseLinear.isAffineSelectionOn_affine (AffineMap.id ℝ E) _).prodMk hNA)
  have hmemIcc : ∀ u ∈ Icc (t' 0) (t' (Fin.last (m + 1))),
      γ u ∈ γ '' Icc (t 0) (t (Fin.last (n + 1))) := fun u hu => by
    rw [h0, hl] at hu
    exact mem_image_of_mem γ hu
  have hsub' : ∀ j : Fin (m + 1),
      Icc (t' j.castSucc) (t' j.succ) ⊆ Icc (t' 0) (t' (Fin.last (m + 1))) := fun j x hx =>
    ⟨(ht'.monotone (Fin.zero_le _)).trans hx.1, hx.2.trans (ht'.monotone (Fin.le_last _))⟩
  have hpoly := isPolygonal_image_Icc_of_image_eq_segment t' ht' (fun u => (N (γ u))⁻¹ • γ u)
    (by rw [h0, hl, hclosed])
    (by
      rw [h0, hl]
      intro u hu w hw huw
      exact hγinj hu hw (hinj ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩ ⟨w, ⟨hw.1, hw.2.le⟩, rfl⟩ huw))
    (by
      intro j
      have hlen' : t' j.castSucc < t' j.succ := ht' Fin.castSucc_lt_succ
      have hIcc : Icc (t' j.castSucc) (t' j.succ) =
          (fun s : ℝ => (AffineMap.lineMap (t' j.castSucc) (t' j.succ) s : ℝ)) '' Icc 0 1 := by
        rw [← segment_eq_image_lineMap, segment_eq_Icc hlen'.le]
      rw [hIcc, image_image,
        ← PiecewiseLinear.image_inv_smul_lineMap_eq_segment (γ (t' j.castSucc)) (γ (t' j.succ))
          (hpos _ (hmemIcc _ (hsub' j (left_mem_Icc.2 hlen'.le))))
          (hpos _ (hmemIcc _ (hsub' j (right_mem_Icc.2 hlen'.le))))]
      refine image_congr fun s hs => ?_
      have h := haff' j s hs
      rw [Prod.ext_iff, AffineMap.fst_lineMap, AffineMap.snd_lineMap] at h
      simp only at h ⊢
      rw [h.2, h.1])
  rw [h0, hl] at hpoly
  rw [image_image]
  exact hpoly

/-- The radial projection to the boundary of the cube sends a polygonal knot that misses the
origin, and on which the projection is injective, to a polygonal knot. -/
theorem IsPolygonal.image_cubeNormalize {P : Set (Fin 4 → ℝ)} (hP : IsPolygonal P)
    (h0 : (0 : Fin 4 → ℝ) ∉ P) (hinj : InjOn cubeNormalize P) :
    IsPolygonal (cubeNormalize '' P) := by
  have hfun : cubeNormalize = fun y : Fin 4 → ℝ => ‖y‖⁻¹ • y := funext cubeNormalize_eq
  rw [hfun] at hinj ⊢
  have hcoord : ∀ i : Fin 4,
      PiecewiseLinear.IsAffineSelectionOn (fun y : Fin 4 → ℝ => |y i|) P := fun i =>
    ((PiecewiseLinear.isAffineSelectionOn_affine
      ((LinearMap.proj i : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toAffineMap) P).congr fun _ _ => rfl).abs
  exact hP.image_inv_smul_of_isAffineSelectionOn continuous_norm.continuousOn
    ((((hcoord 0).max (hcoord 1)).max ((hcoord 2).max (hcoord 3))).congr fun y _ =>
      (max_abs_eq_norm y).symm)
    (fun y hy => norm_pos_iff.2 fun h => h0 (h ▸ hy)) hinj

end Knot
