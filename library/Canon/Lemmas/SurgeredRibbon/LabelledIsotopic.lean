/-
The labelled ribbon graphs of isotopic ribbon diagrams with surgery ribbons.
-/
import Canon.SurgeredRibbon.Labelled
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.TubeFamily
import Canon.Lemmas.SurgeredRibbon.Directions
import Canon.Lemmas.SurgeredRibbon.Isotopy
import Canon.Lemmas.SurgeredRibbon.Recolour

/-!
# Labelled ribbon graphs and isotopy

Let the graph of a ribbon diagram with surgery ribbons be closed and without coupons. Directions and
labels on its surgery ribbons are carried along by every isotopy, so its labelled ribbon graphs are
those of every isotopic ribbon diagram with surgery ribbons.

## Main results

* `RibbonGraphB.Diagram.carry`: closed ribbons carried by a smooth map of space.
* `RibbonGraphB.ESRG.Rep.labelled_eq_of_isDeformationWithin`: the labelled ribbon graph when the
  graph moves beside the surgery ribbons.
* `RibbonGraphB.ESRG.Rep.Isotopic.range_labelled_eq`: the labelled ribbon graphs of isotopic ribbon
  diagrams with surgery ribbons.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

namespace RibbonGraphB

open FurtherNotions.CouponTurn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {D E : Diagram (Boundary.empty : Boundary C) Boundary.empty} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The map `h` carries the closed ribbons of `D` to ribbons of `E`, whatever the colours and the
directions are. -/
def Carries (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (D E : Diagram (Boundary.empty : Boundary C) Boundary.empty) : Prop :=
  D.graph.coupons = 0 ∧ ContDiff ℝ ∞ h ∧ InjOn h D.support ∧
    (D.figure.map h).bands ⊆ E.figure.bands

/-- The velocity of a ribbon moved by a smooth map. -/
theorem Carries.deriv_eq (H : Carries h D E) (r : Fin D.graph.ribbons) (s : ℝ) :
    deriv (fun s => h (D.strand r s)) s = fderiv ℝ h (D.strand r s) (deriv (D.strand r) s) :=
  ((H.2.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt).deriv

/-- A point of a ribbon of `D`, with its velocity and its framing, is carried to a point of a ribbon
of `E`. -/
theorem Carries.exists_eq (H : Carries h D E) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, ∃ a b c : ℝ, a ≠ 0 ∧ 0 < b ∧
      h (D.strand r s) = E.strand r' s' ∧
      fderiv ℝ h (D.strand r s) (deriv (D.strand r) s) = a • deriv (E.strand r') s' ∧
      fderiv ℝ h (D.strand r s) (D.framing r s) =
        b • E.framing r' s' + c • deriv (E.strand r') s' := by
  have ho : ∀ d, outward d * outward d = 1 := by intro d; cases d <;> norm_num [outward]
  have hm : (h (D.strand r s), outward (D.graph.dir r) • fderiv ℝ h (D.strand r s)
      ((1 * outward (D.graph.dir r)) • deriv (D.strand r) s), fderiv ℝ h (D.strand r s)
        ((1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s)) ∈ (D.figure.map h).bands :=
    ⟨_, ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, _,
      fun e => by simpa [e] using ho (D.graph.dir r), rfl⟩
  obtain ⟨_, ⟨r', s', hs', a', ha', b, hb, c, rfl⟩, a, ha, e⟩ := H.2.2.2 hm
  refine ⟨r', s', hs', a * (a' * outward (E.graph.dir r')), b, c, ?_, hb, congrArg Prod.fst e, ?_,
    ?_⟩
  · exact mul_ne_zero ha (mul_ne_zero ha'.ne' fun e => by simpa [e] using ho (E.graph.dir r'))
  · have e2 := congrArg (fun z => z.2.1) e
    simp only [map_smul, smul_smul, one_mul, ho, one_smul] at e2
    exact e2
  · have e3 := congrArg (fun z => z.2.2) e
    simpa using e3

/-- Closed ribbons carried by a smooth map of space. -/
noncomputable def carry (H : Carries h D E) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := D.graph
  colouring := D.colouring
  strand r s := h (D.strand r s)
  framing r s := fderiv ℝ h (D.strand r s) (D.framing r s)
  plaque := D.plaque
  boundary_covered top a ha := by cases top <;> exact absurd ha (notMem_empty a)
  plaque_upward := D.plaque_upward
  strand_contDiff r := H.2.1.comp (D.strand_contDiff r)
  framing_contDiff r := ((H.2.1.fderiv_right (m := ∞) (by simp)).comp
    (D.strand_contDiff r)).clm_apply (D.framing_contDiff r)
  plaque_contDiff := D.plaque_contDiff
  framing_independent r s hs := by
    obtain ⟨r', s', hs', a, b, c, ha, hb, -, e1, e2⟩ := H.exists_eq r hs
    have hi := LinearIndependent.pair_iff.1 (E.framing_independent r' s' hs')
    rw [H.deriv_eq, e1, e2, LinearIndependent.pair_iff]
    intro x y hxy
    obtain ⟨h1, h2⟩ := hi (x * a + y * c) (y * b) (by rw [← hxy]; module)
    have hy : y = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
    rw [hy, zero_mul, add_zero] at h1
    exact ⟨(mul_eq_zero.1 h1).resolve_right ha, hy⟩
  plaque_immersion := D.plaque_immersion
  annular_periodic r hr := by
    obtain ⟨h1, h2⟩ := D.annular_periodic r hr
    exact ⟨fun s => congrArg h (h1 s), fun s => by
      change fderiv ℝ h (D.strand r (s + 1)) (D.framing r (s + 1)) = _
      rw [h1 s, h2 s]⟩
  strand_injective r r' s s' hs hs' e := D.strand_injective r r' s s' hs hs'
    (H.2.2.1 (D.strand_mem_support r hs) (D.strand_mem_support r' hs') e)
  plaque_injective := D.plaque_injective
  strand_plaque _ c := (Fin.cast H.1 c).elim0
  legs_attached c := (Fin.cast H.1 c).elim0
  strand_mem_openCube r s hs _ := by
    obtain ⟨r', s', hs', -, -, -, -, -, e, -⟩ := H.exists_eq r hs
    exact e ▸ E.strand_mem_openCube_of_empty r' hs'
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := absurd hb (D.not_isFree_of_empty b)

/-- The figure of closed ribbons carried by a map is the image of their figure. -/
theorem figure_carry (H : Carries h D E) : (carry H).figure = D.figure.map h := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩)
    ((Diagram.figure_snd_eq_empty (D := carry H) H.1).trans
      ((congrArg _ (Diagram.figure_snd_eq_empty H.1)).trans (image_empty _)).symm)
  · rintro ⟨(r : Fin D.graph.ribbons), s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
    change _ = (h (D.strand r s),
      (a * outward (D.graph.dir r)) • deriv (fun s => h (D.strand r s)) s,
      b • fderiv ℝ h (D.strand r s) (D.framing r s) + c • deriv (fun s => h (D.strand r s)) s,
      D.colouring.ribbon r)
    simp only [H.deriv_eq r s, map_add, map_smul]
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
    change _ = (h (D.strand r s),
      (a * outward (D.graph.dir r)) • deriv (fun s => h (D.strand r s)) s,
      b • fderiv ℝ h (D.strand r s) (D.framing r s) + c • deriv (fun s => h (D.strand r s)) s,
      D.colouring.ribbon r)
    simp only [H.deriv_eq r s, map_add, map_smul]

end Diagram

/-- Closed ribbons with the same points and framings have the same support. -/
theorem Diagram.support_eq_of_bands_eq
    {D E : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hD : D.graph.coupons = 0)
    (hE : E.graph.coupons = 0) (hb : D.figure.bands = E.figure.bands) : D.support = E.support := by
  have h {F : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hF : F.graph.coupons = 0) :
      (Diagram.void Boundary.empty_pts Boundary.empty_pts :
        Diagram (Boundary.empty : Boundary C) Boundary.empty).IsSurgeryLink F.figure.bands F := by
    refine ⟨hF, ?_, rfl⟩
    rw [Diagram.support_eq_image_figure, Diagram.void_figure]
    simp
  rw [(h hD).support_eq, (h hE).support_eq, hb]

/-- New colours and directions do not change the ribbons stripped of their colours and
directions. -/
theorem Turned.bands_withColours_dir
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h0 : Λ.graph.coupons = 0)
    (c : Fin Λ.graph.ribbons → C) (d : Fin Λ.graph.ribbons → Bool) :
    (withColours Λ h0 c d).figure.bands = Λ.figure.bands := by
  have ho : ∀ b, outward b * outward b = 1 := by intro b; cases b <;> norm_num [outward]
  have hn : ∀ b, outward b ≠ 0 := fun b e => by simpa [e] using ho b
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨(r : Fin Λ.graph.ribbons), s, hs, a, ha, b, hb, e, rfl⟩, a', ha', rfl⟩
    refine ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, a' * outward (d r) * outward (Λ.graph.dir r),
      mul_ne_zero (mul_ne_zero ha' (hn _)) (hn _), Prod.ext rfl (Prod.ext ?_ rfl)⟩
    change a' • (a * outward (d r)) • deriv (Λ.strand r) s = _ • (a * _) • deriv (Λ.strand r) s
    rw [smul_smul, smul_smul]
    congr 1
    linear_combination (-a' * a * outward (d r)) * ho (Λ.graph.dir r)
  · rintro ⟨_, ⟨(r : Fin Λ.graph.ribbons), s, hs, a, ha, b, hb, e, rfl⟩, a', ha', rfl⟩
    refine ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, a' * outward (d r) * outward (Λ.graph.dir r),
      mul_ne_zero (mul_ne_zero ha' (hn _)) (hn _), Prod.ext rfl (Prod.ext ?_ rfl)⟩
    change a' • (a * _) • deriv (Λ.strand r) s = _ • (a * outward (d r)) • deriv (Λ.strand r) s
    rw [smul_smul, smul_smul]
    congr 1
    linear_combination (-a' * a * outward (Λ.graph.dir r)) * ho (d r)

/-- The closed ribbons `D`, on the points and framings of the closed ribbons `E`, are moved by an
isotopy of `E`. -/
theorem Diagram.IsIsotopy.exists_of_bands_eq {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {D E E' : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hI : E.IsIsotopy H E')
    (hE : E.graph.coupons = 0) (hD : D.graph.coupons = 0) (hb : D.figure.bands = E.figure.bands) :
    ∃ D' : Diagram (Boundary.empty : Boundary C) Boundary.empty, D.IsIsotopy H D' ∧
      D'.figure = D.figure.map (H 1) := by
  have hs := Diagram.support_eq_of_bands_eq hD hE hb
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∃ F : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      F.figure = D.figure.map (H t) := by
    intro t ht
    obtain ⟨hi, F, hF⟩ := hI.2.2.2.1 t ht
    have hc : Diagram.Carries (H t) D F :=
      ⟨hD, contDiff_slice hI.1 t, hs ▸ hi, by rw [hF, Figure.bands_map, Figure.bands_map, hb]⟩
    exact ⟨_, Diagram.figure_carry hc⟩
  obtain ⟨D', hD'⟩ := key 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨D', ⟨hI.1, hI.2.1, hI.2.2.1, fun t ht => ⟨hs ▸ (hI.2.2.2.1 t ht).1, key t ht⟩,
    congrArg _ hD'⟩, hD'⟩

namespace ESRG.Rep

/-- Closed ribbons on the points and framings of the surgery ribbons put directions and colours on
them. -/
theorem isSurgeryLink_of_bands_eq {P : Set C} {A B : Boundary C} (R : ESRG.Rep P A B)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h0 : Λ.graph.coupons = 0)
    (hb : Λ.figure.bands = R.ribbons) : R.graph.IsSurgeryLink R.ribbons Λ := by
  obtain ⟨Λ', hΛ'⟩ := R.exists_link
  exact ⟨h0, Diagram.support_eq_of_bands_eq h0 hΛ'.1 (hb.trans hΛ'.2.2.symm) ▸ hΛ'.2.1, hb⟩

variable {P L : Set C} {R R' : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty}
  {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- An isotopy that carries directions and labels on the surgery ribbons to directions and labels
makes the labelled ribbon graphs equal. -/
theorem IsIsotopy.labelled_eq (h : R.IsIsotopy H R') (h0 : R.graph.graph.coupons = 0)
    (l : R.Labelling L) (l' : R'.Labelling L) (hl : l'.link.figure = l.link.figure.map (H 1)) :
    R'.labelled l' = R.labelled l := by
  obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := h
  obtain ⟨D, hD⟩ := R.graph.exists_figure_eq_sup l.link l.2.1.2.1
  have h2 : R.graph.figure.2 = ∅ := Diagram.figure_snd_eq_empty h0
  have hE0 : E.graph.coupons = 0 := E.coupons_eq_zero_of_figure_snd (by
    rw [hE]
    exact (congrArg₂ (· ∪ ·) h2 (Diagram.figure_snd_eq_empty hΛ.1)).trans (union_empty _))
  have hD0 : D.graph.coupons = 0 := D.coupons_eq_zero_of_figure_snd (by
    rw [hD]
    exact (congrArg₂ (· ∪ ·) h2 (Diagram.figure_snd_eq_empty l.2.1.1)).trans (union_empty _))
  obtain ⟨D', hI, hD'⟩ := hH.exists_of_bands_eq hE0 hD0 (by
    rw [hD, hE, Figure.bands_sup, Figure.bands_sup, hΛ.2.2]
    exact congrArg _ l.2.1.2.2)
  have hg' : R'.graph.figure = R.graph.figure.map (H 1) := (eq_of_forgetParameters_eq hg.symm
    ((congrArg _ h2).trans (image_empty _))).symm
  rw [labelled_eq_mk R l D hD, labelled_eq_mk R' l' D' (by rw [hD', hD, Figure.map_sup, hg', hl])]
  exact (Quot.sound (.rel _ _ (.inl ⟨H, hI⟩))).symm

/-- An isotopy carries directions and labels on the surgery ribbons to directions and labels. -/
theorem IsIsotopy.exists_labelling (h : R.IsIsotopy H R') (l : R.Labelling L) :
    ∃ l' : R'.Labelling L, l'.link.figure = l.link.figure.map (H 1) := by
  have hr := h.ribbons_eq
  obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := h
  have hs : l.link.support ⊆ E.support := by
    rw [Diagram.support_eq_of_bands_eq (D := l.link) l.2.1.1 hΛ.1 (l.2.1.2.2.trans hΛ.2.2.symm),
      E.support_eq_union_of_figure_eq_sup R.graph Λ hE]
    exact subset_union_right
  have hb : (l.link.figure.map (H 1)).bands = R'.ribbons := by
    rw [Figure.bands_map, hr]
    exact congrArg _ l.2.1.2.2
  have hc : Diagram.Carries (H 1) l.link Λ' := ⟨l.2.1.1, contDiff_slice hH.1 1,
    (hH.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1.mono hs, hb.trans_subset hΛ'.2.2.symm.subset⟩
  have hb' : (Diagram.carry hc).figure.bands = R'.ribbons := by rw [Diagram.figure_carry, hb]
  exact ⟨⟨Diagram.carry hc, R'.isSurgeryLink_of_bands_eq l.2.1.1 hb', l.2.2⟩,
    Diagram.figure_carry hc⟩

/-- Directions and labels on the surgery ribbons to which an isotopy leads come from directions and
labels at its start. -/
theorem IsIsotopy.exists_labelling' (h : R.IsIsotopy H R') (l' : R'.Labelling L) :
    ∃ l : R.Labelling L, l'.link.figure = l.link.figure.map (H 1) := by
  obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := h
  have hf := figure_link_eq hΛ hΛ' hE hE' hH hg
  have hi : InjOn (H 1) Λ.support := (hH.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1.mono (by
    rw [E.support_eq_union_of_figure_eq_sup R.graph Λ hE]
    exact subset_union_right)
  have hc : Diagram.Carries (H 1) Λ Λ' :=
    ⟨hΛ.1, contDiff_slice hH.1 1, hi, (congrArg _ hf).symm.subset⟩
  obtain ⟨e, b, he⟩ := Diagram.exists_equiv_of_bands_eq (W := Diagram.carry hc) (X := l'.link) hΛ.1
    l'.2.1.1 (by
      rw [Diagram.figure_carry, ← hf, hΛ'.2.2]
      exact l'.2.1.2.2.symm)
  let D := Turned.withColours Λ hΛ.1 (fun r => l'.link.colouring.ribbon (e r)) fun r =>
    Turned.turnSign (b r) (Λ.graph.dir r)
  have hD : D.figure.bands = Λ.figure.bands := Turned.bands_withColours_dir hΛ.1 _ _
  have hcD : Diagram.Carries (H 1) D Λ' := ⟨hΛ.1, hc.2.1, hi, by
    rw [Figure.bands_map, hD, ← Figure.bands_map]
    exact hc.2.2.2⟩
  refine ⟨⟨D, ⟨hΛ.1, hΛ.2.1, hD.trans hΛ.2.2⟩, fun r => l'.2.2 (e r)⟩, ?_⟩
  change l'.link.figure = D.figure.map (H 1)
  rw [← Diagram.figure_carry hcD]
  refine Prod.ext ?_ ((Diagram.figure_snd_eq_empty l'.2.1.1).trans
    (Diagram.figure_snd_eq_empty (D := Diagram.carry hcD) hΛ.1).symm)
  exact (congrArg Prod.fst (he l'.link.colouring.ribbon)).symm

end ESRG.Rep

namespace ESRG.Rep

variable {P L : Set C} {A B : Boundary C} {R R' : ESRG.Rep P A B}

/-- Directions and labels stay when the graph moves beside the surgery ribbons, and the labelled
ribbon graphs are equal. -/
theorem labelled_eq_of_isDeformationWithin
    (hD : R.graph.IsDeformationWithin {p | ∀ z ∈ R.ribbons, z.1 ≠ p} R'.graph)
    (l : R.Labelling L) (l' : R'.Labelling L) (hl : l'.link.figure = l.link.figure) :
    R'.labelled l' = R.labelled l := by
  obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := hD
  let F : Diagram.Family A B (Icc (0 : ℝ) 1) := ⟨R.graph.graph, R.graph.colouring, γ, ν, κ, hγ, hν,
    hκ, fun t ht => (hS t ht).imp fun S hS => Diagram.shape_eq_of_data_eq hS.2⟩
  let G : Diagram.Family (Boundary.empty : Boundary C) Boundary.empty (Icc (0 : ℝ) 1) :=
    ⟨l.link.graph, l.link.colouring, fun r z => l.link.strand r z.2,
      fun r z => l.link.framing r z.2, fun c z => l.link.plaque c z.2,
      fun r => ((l.link.strand_contDiff r).comp contDiff_snd).contDiffOn,
      fun r => ((l.link.framing_contDiff r).comp contDiff_snd).contDiffOn,
      fun c => ((l.link.plaque_contDiff c).comp contDiff_snd).contDiffOn, fun t _ => ⟨l.link, rfl⟩⟩
  have hG : ∀ t ht, G.diagram t ht = l.link := fun t ht => (G.eq_diagram ht rfl).symm
  have hF0 : F.diagram 0 (left_mem_Icc.2 zero_le_one) = R.graph :=
    (F.eq_diagram _ (Diagram.shape_eq_of_data_eq h0)).symm
  have hF1 : F.diagram 1 (right_mem_Icc.2 zero_le_one) = R'.graph :=
    (F.eq_diagram _ (Diagram.shape_eq_of_data_eq h1)).symm
  obtain ⟨U, hU⟩ := F.exists_union (X := A) (Y := B) G (fun t ht => by
    obtain ⟨S, hS, hS'⟩ := hS t ht
    rw [hG, ← F.eq_diagram ht (Diagram.shape_eq_of_data_eq hS')]
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨z, hz, e⟩ := (Diagram.IsSurgeryLink.support_eq l.2.1).subset hp'
    exact hS hp z hz e) (union_empty _).symm (union_empty _).symm
  rw [labelled_eq_mk R l _ ((hU 0 (left_mem_Icc.2 zero_le_one)).trans (by rw [hF0, hG])),
    labelled_eq_mk R' l' _ ((hU 1 (right_mem_Icc.2 zero_le_one)).trans (by rw [hF1, hG, hl]))]
  exact (Quot.sound (.rel _ _ (.inr ⟨_, _, rfl,
    Diagram.isDeformationStep_iff_exists_family.2 ⟨U, rfl, rfl⟩, rfl⟩))).symm

/-- **The labelled ribbon graphs of an extended surgered ribbon graph.** Let the graphs be closed
and without coupons. Isotopic ribbon diagrams with surgery ribbons have the same labelled ribbon
graphs: every choice of directions and labels on the surgery ribbons of one is carried to such a
choice on those of the other. -/
theorem Isotopic.range_labelled_eq {R R' : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty}
    (h : R.Isotopic R') (L : Set C) : (R.graph.graph.coupons = 0 ↔ R'.graph.graph.coupons = 0) ∧
      (R.graph.graph.coupons = 0 → range (R'.labelled (L := L)) = range (R.labelled (L := L))) := by
  induction h with
  | rel R R' h =>
    obtain ⟨H, hH⟩ | ⟨hr, hD⟩ := h
    · refine ⟨?_, fun h0 => Subset.antisymm ?_ ?_⟩
      · obtain ⟨-, -, -, -, -, -, -, -, -, hg⟩ := hH
        rw [Diagram.coupons_eq_zero_iff_figure, Diagram.coupons_eq_zero_iff_figure,
          ← snd_forgetParameters_eq_empty_iff (T := R'.graph.figure), hg,
          snd_forgetParameters_eq_empty_iff]
        exact image_eq_empty.symm
      · rintro _ ⟨l', rfl⟩
        obtain ⟨l, hl⟩ := hH.exists_labelling' l'
        exact ⟨l, (hH.labelled_eq h0 l l' hl).symm⟩
      · rintro _ ⟨l, rfl⟩
        obtain ⟨l', hl⟩ := hH.exists_labelling l
        exact ⟨l', hH.labelled_eq h0 l l' hl⟩
    · refine ⟨by rw [congrArg (fun d => d.1.coupons) hD.isDeformationStep.colouring_eq],
        fun _ => Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨l', rfl⟩
        exact ⟨⟨l'.link, R.isSurgeryLink_of_bands_eq l'.2.1.1 (l'.2.1.2.2.trans hr), l'.2.2⟩,
          (labelled_eq_of_isDeformationWithin hD _ l' rfl).symm⟩
      · rintro _ ⟨l, rfl⟩
        exact ⟨⟨l.link, R'.isSurgeryLink_of_bands_eq l.2.1.1 (l.2.1.2.2.trans hr.symm), l.2.2⟩,
          labelled_eq_of_isDeformationWithin hD l _ rfl⟩
  | refl R => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm R R' _ ih => exact ⟨ih.1.symm, fun h0 => (ih.2 (ih.1.2 h0)).symm⟩
  | trans R R' R'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h0 => (ih'.2 (ih.1.1 h0)).trans (ih.2 h0)⟩

end ESRG.Rep

end RibbonGraphB
