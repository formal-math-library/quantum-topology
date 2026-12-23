/-
Loops through the gaps beside the ends of a string link.
-/
import Canon.Lemmas.Tangle.GapLoopCross
import Canon.Lemmas.Tangle.Tube.MeridianLasso

/-!
# Loops through the gaps beside the ends of a string link

The loops through the gaps on the two sides of an end point of a string are parted by the meridian
of the string at this end.  Near a face, where the levels are regular, the place of a string is the
place of its end.

## Main results

* `TangleB.IsStringLink.gapLoop_mul_inv`: the gaps beside an end point.
* `TangleB.IsStringLink.place_eq_of_bundle`: the place of a string near a face.
-/

open Set Filter unitInterval
open FiniteTypeFoundations.DrawnTangle (place eventually_place_within place_eq_of_regular)
open scoped Topology

noncomputable section

namespace TangleB

variable {a c : ℕ} {T : TangleB a c} {x x' y : ℝ}

/-- Two region loops on a face of the box: their difference runs around the points between them. -/
theorem regionLoop_mul_inv_of_face (hy : y = 0 ∨ y = T.height)
    (h : uIcc (x, -1, y) (x, 1, y) ⊆ T.complement)
    (h' : uIcc (x', -1, y) (x', 1, y) ⊆ T.complement) :
    regionLoop T x y * (regionLoop T x' y)⁻¹ =
      edge T.basePoint (T.width / 2, -1, T.height) (T.width / 2, -1, y) *
        (edge T.basePoint (T.width / 2, -1, y) (x, -1, y) *
          (edge T.basePoint (x, -1, y) (x, 1 / 2, y) *
            (edge T.basePoint (x, 1 / 2, y) (x', 1 / 2, y) *
              (edge T.basePoint (x', 1 / 2, y) (x', -1, y) *
                edge T.basePoint (x', -1, y) (T.width / 2, -1, y))))) *
        edge T.basePoint (T.width / 2, -1, y) (T.width / 2, -1, T.height) := by
  have hx := (h left_mem_uIcc).1
  have hx' := (h' left_mem_uIcc).1
  have hm : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hb : uIcc (x, 1 / 2, y) (x', 1, y) ⊆ T.complement := by
    intro q hq
    rw [mem_uIcc_iff, uIcc_self, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    have h3 : q.2.2 = y := h3
    refine T.mem_complement_of_face ⟨uIcc_subset_Icc hx.1 hx'.1 h1, ⟨by linarith [h2.1], h2.2⟩,
      by rw [h3]; exact hx.2.2⟩ (Or.inr ⟨by rw [h3]; exact hy, by linarith [h2.1]⟩)
  have hw := T.width_pos
  have hO : ∀ {z}, z ∈ Icc 0 T.height → ((T.width / 2, -1, z) : ℝ × ℝ × ℝ) ∈ T.complement :=
    fun {z} hz => T.mem_complement_of_wall ⟨⟨by positivity, by dsimp; linarith⟩, by norm_num, hz⟩
      (Or.inr (Or.inr (Or.inl rfl)))
  have tri : ∀ {p q r : ℝ × ℝ × ℝ}, p ∈ T.complement → q ∈ T.complement → r ∈ T.complement →
      p.2.1 = -1 → q.2.1 = -1 → r.2.1 = -1 →
      edge T.basePoint p q * edge T.basePoint q r = edge T.basePoint p r := fun hp hq hr e e' e'' =>
    edge_mul_edge_of_box (uIcc_wall_subset (Or.inl rfl)) (mem_uIcc_wall (q := ⟨_, hp⟩) e)
      (mem_uIcc_wall (q := ⟨_, hq⟩) e') (mem_uIcc_wall (q := ⟨_, hr⟩) e'')
  have hH := hO (z := T.height) ⟨T.height_pos.le, le_rfl⟩
  have hO' := hO hx.2.2
  have hinv : (edge T.basePoint (x', -1, y) (x', 1 / 2, y))⁻¹ =
      edge T.basePoint (x', 1 / 2, y) (x', -1, y) :=
    inv_edge (convex_uIcc_prod _ _) h' left_mem_uIcc (by simp; norm_num)
  have hinv' : (edge T.basePoint (T.width / 2, -1, T.height) (x', -1, y))⁻¹ =
      edge T.basePoint (x', -1, y) (T.width / 2, -1, T.height) := by
    refine inv_edge (convex_uIcc_prod _ _) (uIcc_wall_subset (Or.inl rfl))
      (mem_uIcc_wall (q := ⟨_, hH⟩) rfl) (mem_uIcc_wall (q := ⟨_, h' left_mem_uIcc⟩) rfl)
  rw [regionLoop_mul_inv hm h h' hb, wayIn, wayIn, mul_inv_rev, hinv]
  show edge T.basePoint (T.width / 2, -1, T.height) _ * _ * _ * (_ *
    (edge T.basePoint (T.width / 2, -1, T.height) _)⁻¹) = _
  rw [hinv', ← tri hH hO' (h left_mem_uIcc) rfl rfl rfl,
    ← tri (h' left_mem_uIcc) hO' hH rfl rfl rfl]
  simp only [mul_assoc]


/-- The class of a path with five straight pieces. -/
theorem pathClass_five {S : Set (ℝ × ℝ × ℝ)} (b : S) {x₀ x₁ x₂ x₃ x₄ x₅ : ℝ × ℝ × ℝ}
    (h₁ : ∀ t : I, segPoint x₀ x₁ t ∈ S) (h₂ : ∀ t : I, segPoint x₁ x₂ t ∈ S)
    (h₃ : ∀ t : I, segPoint x₂ x₃ t ∈ S) (h₄ : ∀ t : I, segPoint x₃ x₄ t ∈ S)
    (h₅ : ∀ t : I, segPoint x₄ x₅ t ∈ S) :
    pathClass b (.mk ((segPath x₀ x₁ h₁).trans ((segPath x₁ x₂ h₂).trans
      ((segPath x₂ x₃ h₃).trans ((segPath x₃ x₄ h₄).trans (segPath x₄ x₅ h₅)))))) =
    edge b x₀ x₁ * (edge b x₁ x₂ * (edge b x₂ x₃ * (edge b x₃ x₄ * edge b x₄ x₅))) := by
  simp only [Path.Homotopic.Quotient.mk_trans, pathClass_trans, edge_eq h₁, edge_eq h₂, edge_eq h₃,
    edge_eq h₄, edge_eq h₅]

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The region loops beside an initial point are parted by the meridian. -/
theorem regionLoop_top (hL : L.IsStringLink p) (k : Fin n)
    (h : uIcc (p k - gap p k, -1, L.height) (p k - gap p k, 1, L.height) ⊆ L.complement)
    (h' : uIcc (p k + gap p k, -1, L.height) (p k + gap p k, 1, L.height) ⊆ L.complement) :
    regionLoop L (p k - gap p k) L.height * (regionLoop L (p k + gap p k) L.height)⁻¹ =
      hL.meridianHom (.of k) := by
  rw [regionLoop_mul_inv_of_face (Or.inr rfl) h h', meridianHom, FreeGroup.lift_apply_of,
    ← pathClass_self]
  have hO : edge L.basePoint (L.width / 2, -1, L.height) (L.width / 2, -1, L.height) = 1 :=
    edge_self L.basePoint.2
  rw [hO, one_mul, mul_one]
  exact (pathClass_five _ _ _ _ _ _).symm

/-- The region loops beside a final point are parted by the meridian of the bottom face, with the
front edge. -/
theorem regionLoop_bottom (hL : L.IsStringLink p) (k : Fin n)
    (h : uIcc (p k - gap p k, -1, 0) (p k - gap p k, 1, 0) ⊆ L.complement)
    (h' : uIcc (p k + gap p k, -1, 0) (p k + gap p k, 1, 0) ⊆ L.complement) :
    regionLoop L (p k - gap p k) 0 * (regionLoop L (p k + gap p k) 0)⁻¹ =
      .op (.fromPath (.mk (L.frontEdge.trans ((hL.meridianLoopBottom k).trans
        L.frontEdge.symm)))) := by
  rw [regionLoop_mul_inv_of_face (Or.inl rfl) h h', ← pathClass_self,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, pathClass_trans,
    pathClass_trans, mul_assoc]
  refine congrArg₂ (· * ·) (edge_eq _) (congrArg₂ (· * ·) (pathClass_five _ _ _ _ _ _).symm ?_)
  rw [Path.Homotopic.Quotient.mk_symm, pathClass_symm]
  refine Eq.trans (inv_edge (convex_uIcc_prod _ _) (uIcc_wall_subset (Or.inl rfl))
    (mem_uIcc_wall (q := L.basePoint) rfl) (mem_uIcc_wall
      (q := L.frontPoint 0 ⟨le_rfl, L.height_pos.le⟩) rfl)).symm (congrArg (·⁻¹) (edge_eq _))

/-- A string meets the levels between two of its points. -/
theorem exists_height_eq (L : TangleB n 0) (k : Fin n) {t t' : ℝ} (htt : t ≤ t')
    (hy : y ∈ Icc (L.arc k t').2.2 (L.arc k t).2.2) : ∃ s ∈ Icc t t', (L.arc k s).2.2 = y :=
  intermediate_value_Icc' htt (L.contDiff_comp_height (.inl k)).continuous.continuousOn hy

/-- A point of a string is a point of its level. -/
theorem jet_mem_of_height (L : TangleB n 0) {k : Fin n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : (L.arc k t).2.2 = y) : (L.arc k t, deriv (L.arc k) t) ∈ L.levelJets 0 L.width y :=
  ⟨L.comp_mem_jets (.inl k) ht, hy, L.fst_mem_Ioo_of_mem_jets (L.comp_mem_jets (.inl k) ht)⟩

/-- On a regular level with at most as many points as strings, every string has one point. -/
theorem eq_of_height_eq (hL : L.IsStringLink p) {l : List Bool} (hl : L.IsLevelWord 0 L.width y l)
    (hn : l.length ≤ n) (hy : y ∈ Icc 0 L.height) {k : Fin n} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : (L.arc k t).2.2 = y) (h' : (L.arc k t').2.2 = y) : t = t' := by
  have hex : ∀ j : L.levelJets 0 L.width y, ∃ i, ∃ r ∈ Icc (0 : ℝ) 1, j.1.1 = L.arc i r := by
    rintro ⟨j, hj, -⟩
    obtain ⟨κ, r, hr, rfl⟩ := L.mem_jets_iff_comp.1 hj
    rcases κ with i | i
    · exact ⟨i, r, hr, rfl⟩
    · exact i.elim0
  choose f r hr hfr using hex
  have hval : ∀ {i s} (hs : s ∈ Icc (0 : ℝ) 1) (e : (L.arc i s).2.2 = y),
      f ⟨_, jet_mem_of_height L hs e⟩ = i := fun {i s} hs e =>
    (L.arc_injective _ _ _ (hr _) _ hs (hfr ⟨_, jet_mem_of_height L hs e⟩).symm).1
  have : Finite (L.levelJets 0 L.width y) := hl.2.finite_levelJets
  have hbij := Function.Surjective.bijective_of_nat_card_le (f := f) (fun i => by
    obtain ⟨s, hs, e⟩ := exists_height_eq L i zero_le_one (y := y)
      (by rw [(hL.2 i).1, (hL.2 i).2]; exact hy)
    exact ⟨_, hval hs e⟩) (by
      rw [Nat.card_fin]
      exact (hl.2.ncard_levelJets ▸ hn : (L.levelJets 0 L.width y).ncard ≤ n))
  have := hbij.1 ((hval ht h).trans (hval ht' h').symm)
  exact (L.arc_injective k k t ht t' ht' (congrArg (fun j => j.1.1) this)).2

/-- The points on the faces are the ends of the strings. -/
theorem exists_end (hL : L.IsStringLink p) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ L.jets)
    {e : ℝ} (he : j.1.2.2 = L.height ∧ e = 0 ∨ j.1.2.2 = 0 ∧ e = 1) :
    ∃ k, j = (L.arc k e, deriv (L.arc k) e) := by
  obtain ⟨κ, r, hr, rfl⟩ := L.mem_jets_iff_comp.1 hj
  rcases κ with i | i
  · refine ⟨i, ?_⟩
    suffices h : r = e by rw [h]; rfl
    have he' : (L.arc i r).2.2 = L.height ∧ e = 0 ∨ (L.arc i r).2.2 = 0 ∧ e = 1 := he
    rcases hr.1.eq_or_lt with rfl | h0
    · rw [(hL.2 i).1] at he'
      rcases he' with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h.symm, absurd h L.height_pos.ne']
    rcases hr.2.eq_or_lt with rfl | h1
    · rw [(hL.2 i).2] at he'
      rcases he' with ⟨h, -⟩ | ⟨-, h⟩
      exacts [absurd h L.height_pos.ne, h.symm]
    · have := L.arc_mem_openBox i r ⟨h0, h1⟩
      rcases he' with ⟨h, -⟩ | ⟨h, -⟩
      exacts [absurd h this.2.2.2.2.2.ne, absurd h this.2.2.2.2.1.ne']
  · exact i.elim0

/-- A regular face has a point for every string. -/
theorem length_le (hL : L.IsStringLink p) (hy : y = 0 ∨ y = L.height) {l : List Bool}
    (hl : L.IsLevelWord 0 L.width y l) : l.length ≤ n := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, y = L.height ∧ e = 0 ∨ y = 0 ∧ e = 1 := by
    rcases hy with h | h
    exacts [⟨1, Or.inr ⟨h, rfl⟩⟩, ⟨0, Or.inl ⟨h, rfl⟩⟩]
  rw [← hl.2.ncard_levelJets]
  refine (ncard_le_ncard (t := range fun k => (L.arc k e, deriv (L.arc k) e)) (fun j hj => ?_)
    (finite_range _)).trans ?_
  · obtain ⟨k, rfl⟩ := hL.exists_end hj.1 (hj.2.1.symm ▸ he)
    exact mem_range_self k
  · rw [← image_univ]
    exact (ncard_image_le finite_univ).trans (by rw [ncard_univ, Nat.card_fin])

/-- Before the level a string is above it, and afterwards below. -/
theorem height_of_lt (hL : L.IsStringLink p) {l : List Bool} (hl : L.IsLevelWord 0 L.width y l)
    (hn : l.length ≤ n) (hy : y ∈ Icc 0 L.height) {k : Fin n} {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (h : (L.arc k t).2.2 = y) :
    (r ≤ t → y ≤ (L.arc k r).2.2) ∧ (t ≤ r → (L.arc k r).2.2 ≤ y) := by
  have huniq : ∀ {r}, r ∈ Icc (0 : ℝ) 1 → (L.arc k r).2.2 = y → r = t := fun hr e =>
    hL.eq_of_height_eq hl hn hy hr ht e h
  constructor <;> intro hle <;> by_contra hlt <;> rw [not_le] at hlt
  · obtain ⟨s, hs, e⟩ := exists_height_eq L k hr.1 (y := y)
      ⟨hlt.le, by rw [(hL.2 k).1]; exact hy.2⟩
    have hst := huniq ⟨hs.1, hs.2.trans hr.2⟩ e
    rw [le_antisymm hle (hst ▸ hs.2), h] at hlt
    exact lt_irrefl _ hlt
  · obtain ⟨s, hs, e⟩ := exists_height_eq L k hr.2 (y := y)
      ⟨by rw [(hL.2 k).2]; exact hy.1, hlt.le⟩
    have hst := huniq ⟨hr.1.trans hs.1, hs.2⟩ e
    rw [le_antisymm (hst ▸ hs.1) hle, h] at hlt
    exact lt_irrefl _ hlt

/-- The place of a string is the same on all levels of a bundle up to its end. -/
theorem place_eq_end (L : TangleB n 0) {k : Fin n} {t e : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : e = 0 ∨ e = 1)
    (h : ∀ r ∈ uIcc e t, ∃ l, L.IsLevelWord 0 L.width (L.arc k r).2.2 l) :
    place L (.inl k) t = place L (.inl k) e := by
  obtain ⟨S, hS, hne, hSd, hSt, hSe⟩ : ∃ S : Set ℝ, IsPreconnected S ∧ (𝓝[S] e).NeBot ∧
      S ⊆ Ioo 0 1 ∧ t ∈ S ∧ S ⊆ uIcc e t := by
    rcases he with rfl | rfl
    · refine ⟨Ioc 0 t, isPreconnected_Ioc, ?_, fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩,
        right_mem_Ioc.2 ht.1, fun r hr => Icc_subset_uIcc ⟨hr.1.le, hr.2⟩⟩
      rw [nhdsWithin_Ioc_eq_nhdsGT ht.1]
      infer_instance
    · refine ⟨Ico t 1, isPreconnected_Ico, ?_, fun r hr => ⟨ht.1.trans_le hr.1, hr.2⟩,
        left_mem_Ico.2 ht.2, fun r hr => Icc_subset_uIcc' ⟨hr.1, hr.2.le⟩⟩
      rw [nhdsWithin_Ico_eq_nhdsLT ht.2]
      infer_instance
  obtain ⟨l, hl⟩ := h e left_mem_uIcc
  have hev := eventually_place_within (T := L) (κ := .inl k) (t := e) hl
    (by rcases he with rfl | rfl; exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one])
  have hsub : S ⊆ familyDomain (a := n) (c := 0) (.inl k) := hSd.trans Ioo_subset_Icc_self
  obtain ⟨r, hr, hr'⟩ :=
    ((hev.filter_mono (nhdsWithin_mono _ hsub)).and self_mem_nhdsWithin).exists
  rw [← hr]
  refine place_eq_of_regular (κ := .inl k) hS (fun r hr => ?_) (fun r hr => h r (hSe hr)) hSt hr'
  show r ∈ interior (Icc (0 : ℝ) 1)
  rw [interior_Icc]
  exact hSd hr

/-- **The place of a string near a face**: below the top face the place of the initial point, and
above the bottom face that of the final point. -/
theorem place_eq_of_bundle (hL : L.IsStringLink p) {l : List Bool} (hy : y ∈ Ioo 0 L.height)
    {y' e : ℝ} (he : y' = L.height ∧ e = 0 ∨ y' = 0 ∧ e = 1)
    (hl : ∀ z ∈ uIcc y y', L.IsLevelWord 0 L.width z l) {k : Fin n} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : (L.arc k t).2.2 = y) :
    place L (.inl k) t = place L (.inl k) e := by
  have hn := hL.length_le (he.symm.imp And.left And.left) (hl _ right_mem_uIcc)
  have ht' : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 fun e => hy.2.ne (by rw [← h, ← e, (hL.2 k).1]),
      lt_of_le_of_ne ht.2 fun e => hy.1.ne (by rw [← h, e, (hL.2 k).2])⟩
  refine place_eq_end L ht' (he.imp And.right And.right) fun r hr => ⟨l, hl _ ?_⟩
  have hr1 : r ∈ Icc (0 : ℝ) 1 := by
    rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht hr,
      uIcc_subset_Icc ⟨zero_le_one, le_rfl⟩ ht hr]
  have hside := hL.height_of_lt (hl _ left_mem_uIcc) hn (Ioo_subset_Icc_self hy) ht hr1 h
  have hbox := L.snd_snd_mem_Icc_of_mem_carrier (p := L.arc k r) (by
    rw [carrier_eq_image_jets]
    exact mem_image_of_mem Prod.fst (L.comp_mem_jets (.inl k) hr1))
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [uIcc_of_le ht.1] at hr
    exact Icc_subset_uIcc ⟨hside.1 hr.2, hbox.2⟩
  · rw [uIcc_of_ge ht.2] at hr
    exact Icc_subset_uIcc' ⟨hbox.1, hside.2 hr.1⟩

/-- The gaps beside an end point. -/
theorem gapLoop_face (hL : L.IsStringLink p) {e : ℝ} (he : y = L.height ∧ e = 0 ∨ y = 0 ∧ e = 1)
    {l : List Bool} (hl : L.IsLevelWord 0 L.width y l) (k : Fin n) :
    (∀ j ∈ L.jets, j.1.2.2 = y → j.1.1 ≠ p k - gap p k ∧ j.1.1 ≠ p k + gap p k) ∧
      gapLoop L y (place L (.inl k) e) = regionLoop L (p k - gap p k) y ∧
      gapLoop L y (place L (.inl k) e + 1) = regionLoop L (p k + gap p k) y := by
  have hend : ∀ i, L.arc i e = (p i, 0, y) := fun i => by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hL.2 i).1, (hL.2 i).2]
  have hg := gap_pos hL.point_injective hL.point_mem k
  have hjet : ∀ j ∈ L.jets, j.1.2.2 = y → j = (L.arc k e, deriv (L.arc k) e) ∨
      2 * gap p k ≤ |j.1.1 - p k| := by
    intro j hj hjy
    obtain ⟨i, rfl⟩ := hL.exists_end hj (hjy.symm ▸ he)
    by_cases hi : i = k
    · exact Or.inl (by rw [hi])
    · right
      have := gap_le p k (x := p i) (Or.inr (Or.inr ⟨i, hi, rfl⟩))
      show _ ≤ |(L.arc i e).1 - _|
      rw [hend]
      linarith
  have hJ : (L.arc k e, deriv (L.arc k) e) ∈ L.levelJets 0 L.width y :=
    jet_mem_of_height L (by rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num) (by rw [hend])
  have hJx : (L.arc k e).1 = p k := by rw [hend]
  have hclear : ∀ j ∈ L.jets, j.1.2.2 = y → j.1.1 ≠ p k - gap p k ∧ j.1.1 ≠ p k + gap p k := by
    intro j hj hjy
    rcases hjet j hj hjy with rfl | h
    · rw [hJx]
      exact ⟨by linarith, by linarith⟩
    · constructor <;> intro e' <;> rw [e'] at h
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hg] at h
        linarith
      · rw [add_sub_cancel_left, abs_of_pos hg] at h
        linarith
  have hyb : y ∈ Icc 0 L.height := by
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨L.height_pos.le, le_rfl⟩, ⟨le_rfl, L.height_pos.le⟩]
  have hp : place L (.inl k) e = (L.levelJets 0 (p k - gap p k) y).ncard := by
    show (L.levelJets 0 (L.arc k e).1 (L.arc k e).2.2).ncard = _
    rw [hend]
    congr 1
    ext j
    refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, h.2.2.1,
      h.2.2.2.trans (by dsimp; linarith)⟩⟩
    have hlt : j.1.1 < p k := h.2.2.2
    rcases hjet j h.1 h.2.1 with rfl | h'
    · exact absurd hJx hlt.ne
    · rw [abs_of_neg (sub_neg.2 hlt)] at h'
      linarith
  have hfin : (L.levelJets 0 (p k - gap p k) y).Finite := hl.2.finite_levelJets.subset
    fun j hj => ⟨hj.1, hj.2.1, hj.2.2.1, (L.fst_mem_Ioo_of_mem_jets hj.1).2⟩
  have hp' : place L (.inl k) e + 1 = (L.levelJets 0 (p k + gap p k) y).ncard := by
    rw [hp, ← ncard_insert_of_notMem (a := (L.arc k e, deriv (L.arc k) e)) (fun h => ?_) hfin]
    · congr 1
      ext j
      rw [mem_insert_iff]
      constructor
      · rintro (rfl | h)
        · exact ⟨hJ.1, hJ.2.1, hJ.2.2.1, by rw [hJx]; linarith⟩
        · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by linarith)⟩
      · intro h
        have hlt : j.1.1 < p k + gap p k := h.2.2.2
        refine (hjet j h.1 h.2.1).imp id fun h' => ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        rcases le_abs.1 h' with h' | h' <;> linarith
    · have : (L.arc k e).1 < p k - gap p k := h.2.2.2
      rw [hJx] at this
      linarith
  have h0 : L.IsLevelWord 0 0 y [] :=
    isLevelWord_self fun j hj _ => (L.fst_mem_Ioo_of_mem_jets hj).1.ne'
  have key : ∀ {v}, v ∈ Icc 0 L.width → (∀ j ∈ L.jets, j.1.2.2 = y → j.1.1 ≠ v) →
      gapLoop L y (L.levelJets 0 v y).ncard = regionLoop L v y := fun {v} hv hc => by
    have := gapLoop_eq_add hl h0 hyb le_rfl hv.1 hv.2 hc
    rwa [List.length_nil, zero_add] at this
  refine ⟨hclear, ?_, ?_⟩
  · rw [hp]
    exact key ⟨by linarith [hL.gap_lt_left k], by
      linarith [hL.gap_lt_left k, (hL.point_mem k).2, hL.1]⟩ fun j hj hjy => (hclear j hj hjy).1
  · rw [hp']
    exact key ⟨by linarith [hL.gap_lt_left k], by
      linarith [hL.gap_lt_right k, hL.1]⟩ fun j hj hjy => (hclear j hj hjy).2

/-- **The gaps beside an end of a string** are parted by its meridian in the top face, or by the one
in the bottom face with the front edge. -/
theorem gapLoop_mul_inv (hL : L.IsStringLink p) {e : ℝ}
    (he : y = L.height ∧ e = 0 ∨ y = 0 ∧ e = 1) {l : List Bool}
    (hl : L.IsLevelWord 0 L.width y l) (k : Fin n) :
    gapLoop L y (place L (.inl k) e) * (gapLoop L y (place L (.inl k) e + 1))⁻¹ =
      if e = 0 then hL.meridianHom (.of k) else
        .op (.fromPath (.mk (L.frontEdge.trans ((hL.meridianLoopBottom k).trans
          L.frontEdge.symm)))) := by
  obtain ⟨hc, h₁, h₂⟩ := hL.gapLoop_face he hl k
  have hyb : y ∈ Icc 0 L.height := by
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨L.height_pos.le, le_rfl⟩, ⟨le_rfl, L.height_pos.le⟩]
  have hline : ∀ {v}, v ∈ Icc 0 L.width → (∀ j ∈ L.jets, j.1.2.2 = y → j.1.1 ≠ v) →
      uIcc (v, -1, y) (v, 1, y) ⊆ L.complement := fun {v} hv hc =>
    uIcc_subset_complement ⟨hv, by norm_num, hyb⟩ ⟨hv, by norm_num, hyb⟩ fun j hj hq => by
      rw [mem_uIcc_iff, uIcc_self, uIcc_self] at hq
      exact hc j hj hq.2.2 hq.1
  have hg := gap_pos hL.point_injective hL.point_mem k
  have hv : p k - gap p k ∈ Icc 0 L.width := ⟨by linarith [hL.gap_lt_left k], by
    linarith [hL.gap_lt_left k, (hL.point_mem k).2, hL.1]⟩
  have hv' : p k + gap p k ∈ Icc 0 L.width := ⟨by linarith [hL.gap_lt_left k], by
    linarith [hL.gap_lt_right k, hL.1]⟩
  have hu := hline hv fun j hj hjy => (hc j hj hjy).1
  have hu' := hline hv' fun j hj hjy => (hc j hj hjy).2
  rw [h₁, h₂]
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos rfl, hL.regionLoop_top k hu hu']
  · rw [if_neg one_ne_zero, hL.regionLoop_bottom k hu hu']

end IsStringLink

end TangleB
