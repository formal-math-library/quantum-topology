/-
The glued space less the vertices as a product end about the dual spine.
-/
import Canon.Lemmas.Topology.ProductEnd
import Canon.Lemmas.Topology.TetrahedralGluing.SpineSet

/-!
# The open cones about the dual spine

Off the dual spine a point of a tetrahedron has one largest barycentric coordinate.  Its excess
over the others is one at the vertex, zero on the spine and affine along the straight segment from
the vertex through the point, so the glued space less its vertices is a product end whose core is
the dual spine.
-/

noncomputable section

open Equiv Set Topology Function

namespace TetrahedralGluing

/-- The excess of the largest coordinate over the others. -/
def coordGap (y : Fin 4 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a =>
    (Finset.univ.erase a).inf' (Finset.card_pos.1 (by simp)) fun c => y a - y c

/-- The excess is at least a number exactly when some coordinate exceeds all others by it. -/
theorem le_coordGap_iff {y : Fin 4 → ℝ} {g : ℝ} :
    g ≤ coordGap y ↔ ∃ a, ∀ c, c ≠ a → g ≤ y a - y c := by
  simp [coordGap, Finset.le_sup'_iff]

/-- The excess is at most a number exactly when every coordinate has another this close. -/
theorem coordGap_le_iff {y : Fin 4 → ℝ} {g : ℝ} :
    coordGap y ≤ g ↔ ∀ a, ∃ c, c ≠ a ∧ y a - y c ≤ g := by
  simp [coordGap, Finset.inf'_le_iff]

/-- The excess is a continuous function. -/
theorem continuous_coordGap : Continuous coordGap := by
  unfold coordGap
  exact Continuous.finset_sup'_apply _ fun a _ => Continuous.finset_inf'_apply _ fun c _ =>
    (continuous_apply a).sub (continuous_apply c)

/-- The excess does not depend on the names of the coordinates. -/
theorem coordGap_comp (e : Perm (Fin 4)) (y : Fin 4 → ℝ) : coordGap (y ∘ e) = coordGap y := by
  refine eq_of_forall_le_iff fun g => ?_
  rw [le_coordGap_iff, le_coordGap_iff, e.exists_congr_left]
  refine exists_congr fun a => ?_
  rw [e.forall_congr_left]
  simp only [comp_apply, apply_symm_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- The excess is attained at the largest coordinate, by the second largest. -/
theorem exists_coordGap (y : Fin 4 → ℝ) : ∃ a, (∀ c, c ≠ a → coordGap y ≤ y a - y c) ∧
    (∀ c, y c ≤ y a) ∧ ∃ b, b ≠ a ∧ y a - y b = coordGap y := by
  obtain ⟨a, ha⟩ := le_coordGap_iff.1 (le_refl (coordGap y))
  obtain ⟨b, hb, hle⟩ := coordGap_le_iff.1 (le_refl (coordGap y)) a
  refine ⟨a, ha, fun c => ?_, b, hb, le_antisymm hle (ha b hb)⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  obtain rfl | hma := eq_or_ne m a
  · exact hm c (Finset.mem_univ c)
  · have h0 : 0 ≤ coordGap y :=
      le_coordGap_iff.2 ⟨m, fun d _ => sub_nonneg.2 (hm d (Finset.mem_univ d))⟩
    linarith [hm c (Finset.mem_univ c), ha m hma]

/-- The excess is not negative. -/
theorem coordGap_nonneg (y : Fin 4 → ℝ) : 0 ≤ coordGap y := by
  obtain ⟨a, -, htop, b, -, hb⟩ := exists_coordGap y
  linarith [htop b]

/-- The excess vanishes exactly on the butterfly. -/
theorem coordGap_eq_zero_iff {y : Fin 4 → ℝ} : coordGap y = 0 ↔ IsSpinePoint y := by
  refine ⟨fun h => ?_, fun ⟨a, b, hab, he, htop⟩ => ?_⟩
  · obtain ⟨a, -, htop, b, hb, hg⟩ := exists_coordGap y
    exact ⟨a, b, hb.symm, by linarith, htop⟩
  · refine le_antisymm (coordGap_le_iff.2 fun d => ?_) (coordGap_nonneg y)
    obtain rfl | hd := eq_or_ne d a
    · exact ⟨b, hab.symm, by linarith⟩
    · exact ⟨a, hd.symm, by linarith [htop d]⟩

/-- On the simplex the excess is at most one. -/
theorem coordGap_le_one (y : stdSimplex ℝ (Fin 4)) : coordGap y ≤ 1 := by
  obtain ⟨a, -, -, b, -, hg⟩ := exists_coordGap (y : Fin 4 → ℝ)
  linarith [stdSimplex.zero_le y b, stdSimplex.le_one y a]

/-- On the simplex the excess is one exactly at the vertices. -/
theorem coordGap_eq_one_iff (y : stdSimplex ℝ (Fin 4)) :
    coordGap y = 1 ↔ ∃ a, (y : Fin 4 → ℝ) = Pi.single a 1 := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => le_antisymm (coordGap_le_one y) (le_coordGap_iff.2
    ⟨a, fun c hc => by rw [ha]; simp [hc]⟩)⟩
  obtain ⟨a, hgap, -, -⟩ := exists_coordGap (y : Fin 4 → ℝ)
  refine ⟨a, funext fun c => ?_⟩
  have hb : ∀ d, d ≠ a → (y : Fin 4 → ℝ) d = 0 := fun d hd => le_antisymm
    (by linarith [hgap d hd, stdSimplex.le_one y a]) (stdSimplex.zero_le y d)
  obtain rfl | hc := eq_or_ne c a
  · rw [Pi.single_eq_same]
    exact (Fintype.sum_eq_single c hb).symm.trans (stdSimplex.sum_eq_one y)
  · rw [Pi.single_eq_of_ne hc]
    exact hb c hc

/-- Off the butterfly, the corner at the largest coordinate, by a continuous formula. -/
def apexWeights (y : Fin 4 → ℝ) (c : Fin 4) : ℝ :=
  max 0 (y c - topCoord y + coordGap y) / coordGap y

/-- The point of excess `1 - t` on the segment from the largest corner through `y`. -/
def slidePoint (y : Fin 4 → ℝ) (t : ℝ) (c : Fin 4) : ℝ :=
  apexWeights y c + t / (1 - coordGap y) * (y c - apexWeights y c)

/-- The formula gives the corner. -/
theorem apexWeights_eq {y : Fin 4 → ℝ} (h : 0 < coordGap y) {a : Fin 4}
    (ha : ∀ c, c ≠ a → coordGap y ≤ y a - y c) : apexWeights y = Pi.single a 1 := by
  have htop : topCoord y = y a := topCoord_eq fun c => by
    obtain rfl | hc := eq_or_ne c a
    · exact le_rfl
    · linarith [ha c hc]
  funext c
  obtain rfl | hc := eq_or_ne c a
  · rw [apexWeights, htop, sub_self, zero_add, max_eq_right h.le, div_self h.ne',
      Pi.single_eq_same]
  · rw [apexWeights, htop, max_eq_left (by linarith [ha c hc]), zero_div, Pi.single_eq_of_ne hc]

/-- The largest coordinate does not depend on the names. -/
theorem topCoord_comp (e : Perm (Fin 4)) (y : Fin 4 → ℝ) : topCoord (y ∘ e) = topCoord y :=
  le_antisymm (Finset.sup'_le _ _ fun c _ => le_topCoord y (e c))
    (Finset.sup'_le _ _ fun c _ => by simpa using le_topCoord (y ∘ e) (e.symm c))

/-- Sliding commutes with renaming. -/
theorem slidePoint_comp (e : Perm (Fin 4)) (y : Fin 4 → ℝ) (t : ℝ) :
    slidePoint (y ∘ e) t = slidePoint y t ∘ e := by
  funext c
  simp [slidePoint, apexWeights, coordGap_comp, topCoord_comp]

section Slide

variable {y : Fin 4 → ℝ} {t : ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
  (h : coordGap y ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
include hy h ht

/-- The slid point has the same corner and excess `1 - t`. -/
theorem slidePoint_spec : slidePoint y t ∈ stdSimplex ℝ (Fin 4) ∧
    coordGap (slidePoint y t) = 1 - t ∧ apexWeights (slidePoint y t) = apexWeights y := by
  obtain ⟨a, hgap, htop, b, hb, hg⟩ := exists_coordGap y
  have hapex := apexWeights_eq h.1 hgap
  set r := t / (1 - coordGap y) with hr
  have hr0 : 0 < r := div_pos ht.1 (by linarith [h.2])
  have hrt : r * (1 - coordGap y) = t := div_mul_cancel₀ _ (by linarith [h.2])
  have hval : ∀ c, c ≠ a → slidePoint y t c = r * y c := fun c hc => by
    rw [slidePoint, hapex, Pi.single_eq_of_ne hc, ← hr]; ring
  have hvala : slidePoint y t a = 1 + r * (y a - 1) := by
    rw [slidePoint, hapex, Pi.single_eq_same]
  have hdiff : ∀ c, c ≠ a → 1 - t ≤ slidePoint y t a - slidePoint y t c := fun c hc => by
    rw [hval c hc, hvala]
    nlinarith [mul_le_mul_of_nonneg_left (hgap c hc) hr0.le]
  have hmem : slidePoint y t ∈ stdSimplex ℝ (Fin 4) := by
    have h0 : ∀ c, c ≠ a → 0 ≤ slidePoint y t c := fun c hc => by
      rw [hval c hc]; exact mul_nonneg hr0.le (hy.1 c)
    refine ⟨fun c => ?_, ?_⟩
    · obtain rfl | hc := eq_or_ne c a
      · linarith [h0 b hb, hdiff b hb, ht.2]
      · exact h0 c hc
    · simp only [slidePoint, hapex, ← hr, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true, hy.2]
      ring
  have hgap' : coordGap (slidePoint y t) = 1 - t := by
    refine le_antisymm (coordGap_le_iff.2 fun d => ?_) (le_coordGap_iff.2 ⟨a, hdiff⟩)
    obtain rfl | hd := eq_or_ne d a
    · exact ⟨b, hb, by rw [hval b hb, hvala]; nlinarith [hg, hrt]⟩
    · exact ⟨a, hd.symm, by linarith [hdiff d hd, ht.2]⟩
  exact ⟨hmem, hgap', (apexWeights_eq (by rw [hgap']; linarith [ht.2])
    fun c hc => hgap'.trans_le (hdiff c hc)).trans hapex.symm⟩

/-- Slides compose. -/
theorem slidePoint_slidePoint (s : ℝ) : slidePoint (slidePoint y t) s = slidePoint y s := by
  obtain ⟨-, hgap, hapex⟩ := slidePoint_spec hy h ht
  funext c
  rw [slidePoint, hapex, hgap, sub_sub_cancel]
  have : s / t * (t / (1 - coordGap y)) = s / (1 - coordGap y) := by
    have := ht.1.ne'; field_simp
  rw [slidePoint, slidePoint, add_sub_cancel_left, ← mul_assoc, this]

omit ht in
/-- A coordinate that vanishes stays zero. -/
theorem slidePoint_eq_zero {c : Fin 4} (hc : y c = 0) : slidePoint y t c = 0 := by
  obtain ⟨a, hgap, htop, -⟩ := exists_coordGap y
  have hca : c ≠ a := by
    rintro rfl
    have : ∑ d, y d ≤ 0 := Finset.sum_nonpos fun d _ => (htop d).trans hc.le
    linarith [hy.2]
  rw [slidePoint, apexWeights_eq h.1 hgap, Pi.single_eq_of_ne hca, hc]
  simp

end Slide

universe u

variable {τ : Type u} (G : TetrahedralGluing τ)

/-- The excess on the glued space. -/
def spaceGap : G.space → ℝ :=
  Quot.lift (fun p => coordGap p.2) fun p q h => by
    obtain ⟨a, -, -, hc⟩ := h
    rw [← coordGap_comp (G.vertexMap (p.1, a)) (q.2 : Fin 4 → ℝ)]
    exact congrArg coordGap (funext fun c => (hc c).symm)

/-- It is continuous. -/
theorem continuous_spaceGap : Continuous G.spaceGap :=
  continuous_quot_lift _ (continuous_sigma fun _ =>
    continuous_coordGap.comp continuous_subtype_val)

/-- It is one exactly at the vertices. -/
theorem spaceGap_eq_one_iff (x : G.space) :
    G.spaceGap x = 1 ↔ x ∈ range fun v : τ × Fin 4 => G.vertex v.1 v.2 := by
  induction x using Quot.ind with
  | mk p =>
    refine (coordGap_eq_one_iff p.2).trans ⟨fun ⟨a, ha⟩ => ⟨(p.1, a), ?_⟩, fun ⟨⟨s, a⟩, hs⟩ => ?_⟩
    · exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext ha.symm)))
    · refine (coordGap_eq_one_iff p.2).1 ?_
      have : G.spaceGap (G.vertex s a) = 1 := (coordGap_eq_one_iff _).2 ⟨a, rfl⟩
      have hs' : G.vertex s a = Quot.mk G.Glued p := hs
      rw [hs'] at this
      exact this

/-- It vanishes exactly on the dual spine. -/
theorem spaceGap_eq_zero_iff (x : G.space) : G.spaceGap x = 0 ↔ x ∈ G.spineSet := by
  induction x using Quot.ind with
  | mk p => exact coordGap_eq_zero_iff.trans (G.mk_mem_spineSet_iff p).symm

open Classical in
/-- The slide of a point of a tetrahedron, in the glued space. -/
def slideMk (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) (t : ℝ) : G.space :=
  if h : coordGap p.2 ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 then
    Quot.mk G.Glued ⟨p.1, slidePoint p.2 t, (slidePoint_spec p.2.2 h.1 h.2).1⟩
  else Quot.mk G.Glued p

/-- Glued points slide to one point. -/
theorem slideMk_eq_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (hg : G.Glued p q) (t : ℝ) :
    G.slideMk p t = G.slideMk q t := by
  obtain ⟨a, ha, hq, hc⟩ := hg
  have hpq : (p.2 : Fin 4 → ℝ) = (q.2 : Fin 4 → ℝ) ∘ G.vertexMap (p.1, a) :=
    funext fun c => (hc c).symm
  have hgap : coordGap p.2 = coordGap q.2 := by rw [hpq, coordGap_comp]
  by_cases h : coordGap p.2 ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1
  · rw [slideMk, slideMk, dif_pos h, dif_pos (hgap ▸ h)]
    refine Quot.sound ⟨a, slidePoint_eq_zero p.2.2 h.1 ha, hq, fun c => ?_⟩
    change slidePoint q.2 t (G.vertexMap (p.1, a) c) = slidePoint p.2 t c
    rw [hpq, slidePoint_comp]
    rfl
  · rw [slideMk, slideMk, dif_neg h, dif_neg (hgap ▸ h)]
    exact Quot.sound ⟨a, ha, hq, hc⟩

/-- The slide on the glued space. -/
def spaceSlide (x : G.space) (t : ℝ) : G.space :=
  Quot.lift (fun p => G.slideMk p t) (fun _ _ h => G.slideMk_eq_of_glued h t) x

/-- The slide in a representative. -/
theorem spaceSlide_mk {p : Σ _ : τ, stdSimplex ℝ (Fin 4)} {t : ℝ}
    (h : coordGap p.2 ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    G.spaceSlide (Quot.mk G.Glued p) t =
      Quot.mk G.Glued ⟨p.1, slidePoint p.2 t, (slidePoint_spec p.2.2 h ht).1⟩ :=
  dif_pos ⟨h, ht⟩

/-- The excess after a slide. -/
theorem spaceGap_spaceSlide {x : G.space} (hx : G.spaceGap x ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : G.spaceGap (G.spaceSlide x t) = 1 - t := by
  induction x using Quot.ind with
  | mk p =>
    change G.spaceGap (G.slideMk p t) = 1 - t
    rw [slideMk, dif_pos ⟨hx, ht⟩]
    exact (slidePoint_spec p.2.2 hx ht).2.1

/-- Slides off the vertices stay off them. -/
theorem spaceGap_spaceSlide_ne_one {x : G.space} (hx : G.spaceGap x ≠ 1) (t : ℝ) :
    G.spaceGap (G.spaceSlide x t) ≠ 1 := by
  induction x using Quot.ind with
  | mk p =>
    by_cases h : coordGap p.2 ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1
    · exact fun he => by
        have := (G.spaceGap_spaceSlide (x := Quot.mk G.Glued p) h.1 h.2).symm.trans he
        linarith [h.2.1]
    · simpa only [spaceSlide, slideMk, dif_neg h] using hx

/-- The slide is continuous where it is defined. -/
theorem continuousOn_spaceSlide [Finite τ] :
    ContinuousOn (fun p : G.space × ℝ => G.spaceSlide p.1 p.2)
      ((G.spaceGap ⁻¹' Ioo 0 1) ×ˢ Ioo 0 1) := by
  have := G.t2Space_space
  have hU : IsOpen ((G.spaceGap ⁻¹' Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1) :=
    (isOpen_Ioo.preimage G.continuous_spaceGap).prod isOpen_Ioo
  have hmk : IsProperMap (Quot.mk G.Glued) :=
    continuous_quot_mk.isProperMap
  have hq : IsQuotientMap (Prod.map (Quot.mk G.Glued) (id : ℝ → ℝ)) :=
    (hmk.prodMap isProperMap_id).isClosedMap.isQuotientMap
      (continuous_quot_mk.prodMap continuous_id) (Quot.mk_surjective.prodMap surjective_id)
  rw [continuousOn_iff_continuous_domRestrict, (hq.restrictPreimage_isOpen hU).continuous_iff]
  have hsub : ContinuousOn (fun w : (Fin 4 → ℝ) × ℝ => slidePoint w.1 w.2)
      {w | coordGap w.1 ∈ Ioo (0 : ℝ) 1} := by
    have hc : Continuous fun w : (Fin 4 → ℝ) × ℝ => coordGap w.1 :=
      continuous_coordGap.comp continuous_fst
    refine continuousOn_pi.2 fun c => ?_
    have hy : Continuous fun w : (Fin 4 → ℝ) × ℝ => w.1 c :=
      (continuous_apply c).comp continuous_fst
    have happ : ContinuousOn (fun w : (Fin 4 → ℝ) × ℝ => apexWeights w.1 c)
        {w | coordGap w.1 ∈ Ioo (0 : ℝ) 1} :=
      ContinuousOn.div ((continuous_const.max
        ((hy.sub (continuous_topCoord.comp continuous_fst)).add hc)).continuousOn)
        hc.continuousOn fun w hw => hw.1.ne'
    exact happ.add ((ContinuousOn.div continuousOn_snd (continuousOn_const.sub hc.continuousOn)
      fun w hw => (sub_pos.2 hw.2).ne').mul (hy.continuousOn.sub happ))
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨⟨⟨s, y⟩, t⟩, hz⟩ := z
  have hev : Continuous fun z : ↥(Prod.map (Quot.mk G.Glued) (id : ℝ → ℝ) ⁻¹'
      ((G.spaceGap ⁻¹' Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1)) =>
      (⟨slidePoint z.1.1.2 z.1.2, (slidePoint_spec z.1.1.2.2 z.2.1 z.2.2).1⟩ :
        stdSimplex ℝ (Fin 4)) :=
    (hsub.comp_continuous (((continuous_subtype_val.comp (continuous_sigma fun _ =>
      continuous_id)).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) fun z => z.2.1).subtype_mk _
  have hidx : Continuous fun z : ↥(Prod.map (Quot.mk G.Glued) (id : ℝ → ℝ) ⁻¹'
      ((G.spaceGap ⁻¹' Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1)) =>
      Quot.mk G.Glued (⟨z.1.1.1, slidePoint z.1.1.2 z.1.2,
        (slidePoint_spec z.1.1.2.2 z.2.1 z.2.2).1⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) := by
    let _ : TopologicalSpace τ := ⊥
    have : DiscreteTopology τ := ⟨rfl⟩
    have hsig : Continuous fun w : τ × stdSimplex ℝ (Fin 4) =>
        (⟨w.1, w.2⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
      continuous_prod_of_discrete_left.2 fun s =>
        continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := s)
    have hfst : Continuous fun w : Σ _ : τ, stdSimplex ℝ (Fin 4) => w.1 :=
      continuous_sigma fun _ => continuous_const
    exact continuous_quot_mk.comp (hsig.comp
      ((hfst.comp (continuous_fst.comp continuous_subtype_val)).prodMk hev))
  refine (hidx.congr fun w => ?_).continuousAt
  change _ = G.slideMk w.1.1 w.1.2
  rw [slideMk, dif_pos ⟨w.2.1, w.2.2⟩]

/-- Slides compose in the glued space. -/
theorem spaceSlide_spaceSlide {x : G.space} (hx : G.spaceGap x ∈ Ioo (0 : ℝ) 1) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    G.spaceSlide (G.spaceSlide x s) t = G.spaceSlide x t := by
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨i, y⟩ := p
    obtain ⟨y, hy⟩ := y
    change coordGap y ∈ Ioo (0 : ℝ) 1 at hx
    obtain ⟨hmem, hgap, -⟩ := slidePoint_spec hy hx hs
    have hg' : coordGap (slidePoint y s) ∈ Ioo (0 : ℝ) 1 := by
      rw [hgap]; exact ⟨sub_pos.2 hs.2, sub_lt_self _ hs.1⟩
    rw [spaceSlide_mk (p := ⟨i, y, hy⟩) G hx hs, spaceSlide_mk (p := ⟨i, y, hy⟩) G hx ht]
    refine (spaceSlide_mk (p := ⟨i, slidePoint y s, hmem⟩) G hg' ht).trans ?_
    congr 3
    exact slidePoint_slidePoint hy hx hs t

/-- The slide to its own level fixes a point. -/
theorem spaceSlide_self {x : G.space} (hx : G.spaceGap x ∈ Ioo (0 : ℝ) 1) :
    G.spaceSlide x (1 - G.spaceGap x) = x := by
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨i, y⟩ := p
    obtain ⟨y, hy⟩ := y
    change coordGap y ∈ Ioo (0 : ℝ) 1 at hx
    change G.spaceSlide _ (1 - coordGap y) = _
    rw [spaceSlide_mk (p := ⟨i, y, hy⟩) G hx ⟨sub_pos.2 hx.2, sub_lt_self _ hx.1⟩]
    congr 3
    funext c
    change slidePoint y (1 - coordGap y) c = y c
    simp [slidePoint, div_self (sub_pos.2 hx.2).ne']

/-- A point of level below one has excess strictly between zero and one. -/
theorem spaceGap_mem_Ioo (x : ↥(range fun v : τ × Fin 4 => G.vertex v.1 v.2)ᶜ)
    (hx : 1 - G.spaceGap x.1 < 1) : G.spaceGap x.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x, hxv⟩ := x
  have h1 : G.spaceGap x ≠ 1 := fun h => hxv ((G.spaceGap_eq_one_iff x).1 h)
  induction x using Quot.ind with
  | mk p => exact ⟨by linarith, (coordGap_le_one p.2).lt_of_ne h1⟩

/-- The glued space less the vertices is a product end about the dual spine. -/
def spineEnd [Finite τ] :
    ProductEnd ↥(range fun v : τ × Fin 4 => G.vertex v.1 v.2)ᶜ where
  level x := 1 - G.spaceGap x.1
  ray x t := ⟨G.spaceSlide x.1 t, fun h =>
    G.spaceGap_spaceSlide_ne_one (fun h' => x.2 ((G.spaceGap_eq_one_iff _).1 h')) t
      ((G.spaceGap_eq_one_iff _).2 h)⟩
  continuous_level := continuous_const.sub (G.continuous_spaceGap.comp continuous_subtype_val)
  level_mem := by
    rintro ⟨x, hx⟩
    have h1 : G.spaceGap x ≠ 1 := fun h => hx ((G.spaceGap_eq_one_iff x).1 h)
    induction x using Quot.ind with
    | mk p =>
      exact ⟨sub_pos.2 ((coordGap_le_one p.2).lt_of_ne h1), sub_le_self _ (coordGap_nonneg _)⟩
  level_ray x t hx ht := by
    change 1 - G.spaceGap (G.spaceSlide x.1 t) = t
    rw [G.spaceGap_spaceSlide (G.spaceGap_mem_Ioo x hx) ht, sub_sub_cancel]
  ray_ray x s t hx hs ht :=
    Subtype.ext (G.spaceSlide_spaceSlide (G.spaceGap_mem_Ioo x hx) hs ht)
  ray_level x hx := Subtype.ext (G.spaceSlide_self (G.spaceGap_mem_Ioo x hx))
  continuousOn_ray := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact G.continuousOn_spaceSlide.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨G.spaceGap_mem_Ioo p.1 hp.1, hp.2⟩
  isCompact_ge a ha := by
    have := G.compactSpace_space
    refine Subtype.isCompact_iff.2 ?_
    have : Subtype.val '' {x : ↥(range fun v : τ × Fin 4 => G.vertex v.1 v.2)ᶜ |
        a ≤ 1 - G.spaceGap x.1} = {x | a ≤ 1 - G.spaceGap x} := by
      refine Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx => ?_
      exact ⟨⟨x, fun h => by
        have := (G.spaceGap_eq_one_iff x).2 h
        simp only [mem_ofPred_eq] at hx
        linarith⟩, hx, rfl⟩
    rw [this]
    exact (isClosed_le continuous_const (continuous_const.sub G.continuous_spaceGap)).isCompact

/-- Its core is the dual spine. -/
theorem core_spineEnd [Finite τ] : G.spineEnd.core = Subtype.val ⁻¹' G.spineSet := by
  ext x
  rw [mem_preimage, ← G.spaceGap_eq_zero_iff]
  exact ⟨fun h => by
    have h' : 1 - G.spaceGap x.1 = 1 := h
    linarith, fun h => by
    change 1 - G.spaceGap x.1 = 1
    rw [h, sub_zero]⟩

end TetrahedralGluing

end
