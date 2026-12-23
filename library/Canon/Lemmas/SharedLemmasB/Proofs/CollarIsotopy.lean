/-
Straightening one collar against another by an isotopy which does not move a ribbon graph.
-/
import Canon.DefectTQFT.Proofs.Collar.Straighten
import Canon.Lemmas.SharedLemmasB.CollarSlide

/-!
# Exchanging two straightening collars by an isotopy

Let a ribbon graph be straight near an end in a collar `c`, and let its figure contain the
straight ribbons of another collar `c'` of the same end.  The diffeomorphism which carries `c'` to
`c` near the end and the figure to itself can be chosen isotopic to the identity in the complement
of the graph, by an isotopy that fixes the end and the points off a given part of the collar.

## Main results

* `SharedLemmasB.exists_isotopy_straighten`.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
open BordismB DGGPR CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {F : ClosedOrientedManifold 2}

/-- Two collars in which a graph is straight are exchanged by a diffeomorphism which carries the
figure to itself and whose inverse is joined to the identity in the complement of the graph. -/
theorem exists_isotopy_straighten (T : CobordismGraph (S := S) (S' := S') W)
    {c c' : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool}
    {P : Set (MarkedPoint C F)} (hP : P.Finite) (hpt : InjOn MarkedPoint.pt P) {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hS : T.IsStraightBelow c top P ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c') (hinj' : Injective c')
    (h0 : ∀ x, c' (halfLineMk 0, x) = c (halfLineMk 0, x))
    (hsub : ribbonsOver (collarLine c' top) P {v | -outward top * v ∈ Ioo 0 ε'} ⊆ T.figure.1) :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (δ : ℝ), 0 < δ ∧
      (∀ q : EuclideanHalfSpace 1 × F.carrier, halfLineCoord q.1 < δ → Φ (c' q) = c q) ∧
      (∀ (oP : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × F.carrier))
        (o : Manifold.Orientation (𝓡∂ (2 + 1)) W.carrier),
        oP.Preserves o c → o.Preserves o Φ) ∧
      T.figure.map Φ = T.figure ∧
      ∃ H : C(unitInterval × W.carrier, W.carrier), (∀ w, H (0, w) = w) ∧
        (∀ w, H (1, w) = Φ.symm w) ∧ (∀ s w, H (s, w) ∈ T.support ↔ w ∈ T.support) ∧
        ∀ s w, w ∉ c '' {q | halfLineCoord q.1 ∈ Ioo 0 ε} → H (s, w) = w := by
  classical
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hcoord : Continuous fun q : EuclideanHalfSpace 1 × F.carrier => halfLineCoord q.1 :=
    continuous_halfLineCoord.comp continuous_fst
  -- the germ `c⁻¹ ∘ c'` and its inverse
  have hlift : ∀ {d d' : EuclideanHalfSpace 1 × F.carrier → W.carrier},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ d → Injective d →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ d' →
      (∀ x, d' (halfLineMk 0, x) = d (halfLineMk 0, x)) →
      ∃ g : EuclideanHalfSpace 1 × F.carrier → EuclideanHalfSpace 1 × F.carrier,
        (∀ q ∈ d' ⁻¹' range d, d (g q) = d' q) ∧ (∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) ∧
        IsOpen (d' ⁻¹' range d) ∧ (∀ x, (halfLineMk 0, x) ∈ d' ⁻¹' range d) ∧
        ∀ q ∈ d' ⁻¹' range d,
          IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ g q := by
    intro d d' hd hdi hd' h0'
    set g : EuclideanHalfSpace 1 × F.carrier → EuclideanHalfSpace 1 × F.carrier :=
      fun q => if h : ∃ r, d r = d' q then h.choose else q
    have hspec : ∀ q ∈ d' ⁻¹' range d, d (g q) = d' q := fun q (hq : ∃ r, d r = d' q) => by
      simp only [g, dif_pos hq]
      exact hq.choose_spec
    have hop : IsOpen (d' ⁻¹' range d) := hd.isOpen_range.preimage hd'.contMDiff.continuous
    have hm : ∀ x, ((halfLineMk 0, x) : EuclideanHalfSpace 1 × F.carrier) ∈ d' ⁻¹' range d :=
      fun x => ⟨(halfLineMk 0, x), (h0' x).symm⟩
    refine ⟨g, hspec, fun x => hdi ((hspec _ (hm x)).trans (h0' x)), hop, hm, fun q hq => ?_⟩
    refine isLocalDiffeomorphAt_of_comp_left hdi (hd (g q)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hd' q) ?_
    filter_upwards [hop.mem_nhds hq] with r hr using (hspec r hr).symm
  obtain ⟨g, hgspec, hg0, hUo, hU0, hgloc⟩ := hlift hc hinj hc' h0
  obtain ⟨h, hhspec, hh0, hVo, hV0, hhloc⟩ := hlift hc' hinj' hc fun x => (h0 x).symm
  obtain ⟨δ₀, hδ₀, hδ₀U, hlines⟩ := DefectTQFT.exists_germ_keeps_lines hP hpt hε hε' hS hc hinj
    hc' hsub hUo hU0 hgloc hgspec hg0
  -- restrict the germ to the strip in which the lines are kept, and extend it
  set U : Set (EuclideanHalfSpace 1 × F.carrier) := {q | halfLineCoord q.1 < δ₀} with hU
  set V : Set (EuclideanHalfSpace 1 × F.carrier) := c ⁻¹' range c' ∩ h ⁻¹' U with hV
  have hUmem : ∀ x, ((halfLineMk 0, x) : EuclideanHalfSpace 1 × F.carrier) ∈ U := fun x =>
    show halfLineCoord (halfLineMk 0) < δ₀ by rwa [hzero]
  have hVopen : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hhloc q hq).contMDiffAt.continuousAt.continuousWithinAt) hVo
    (isOpen_lt hcoord continuous_const)
  obtain ⟨Γ, κ, δ, hδ, hnear, hfar, hκc, hκz, hκfar, hκnn, hκU, hsl⟩ :=
    exists_diffeomorph_eq_germ_track_le (g := g) (h := h) (U := U) (V := V)
    (isOpen_lt hcoord continuous_const) hVopen hUmem
    (fun x => ⟨hV0 x, by rw [mem_preimage, hh0]; exact hUmem x⟩)
    (fun q hq => hinj' ((hhspec (g q) ⟨q, (hgspec q (hδ₀U q hq)).symm⟩).trans
      (hgspec q (hδ₀U q hq))))
    (fun q hq => hinj ((hgspec _ (hδ₀U _ hq.2)).trans (hhspec q hq.1)))
    (fun q hq => hgloc q (hδ₀U q hq)) (fun q hq => hhloc q hq.1) hg0
    (half_pos hε)
  have hstrip : ∀ x : F.carrier, ∀ t, 0 ≤ t → ∀ u ∈ Icc 0 (κ t), u ∈ Ico 0 δ₀ :=
    fun x t ht u hu => ⟨hu.1, by
      have h1 : halfLineCoord (halfLineMk u) < δ₀ := (hκU t ht u hu).1 x
      rwa [halfLineCoord_mk_of_nonneg hu.1] at h1⟩
  have hΓ0 : ∀ q : EuclideanHalfSpace 1 × F.carrier, halfLineCoord q.1 = 0 → Γ q = q := by
    intro q hq
    have e : q = (halfLineMk 0, q.2) := Prod.ext (halfLine_ext (hq.trans hzero.symm)) rfl
    rw [hnear q (hq.trans_lt hδ), e, hg0]
  -- the figure is kept
  have hfix : T.figure.map (collarMapDiffeomorph hc hinj Γ hfar) = T.figure :=
    DefectTQFT.figure_map_collarMapDiffeomorph T hS hc hinj Γ (half_lt_self hε) hfar
    (fun x => hΓ0 _ hzero)
    (fun p hp t ht => by
      rw [hsl]
      exact (hlines p hp _ (hstrip p.pt _ (halfLineCoord_nonneg _) _
        ⟨hκnn _ (halfLineCoord_nonneg _), le_rfl⟩)).1)
    (fun p hp t ht => by
      obtain ⟨b, hb, e⟩ := (hlines p hp _ (hstrip p.pt _ (halfLineCoord_nonneg (halfLineMk t)) _
        ⟨hκnn _ (halfLineCoord_nonneg _), le_rfl⟩)).2
      refine ⟨b, hb, Eq.trans ?_ e⟩
      rw [show (fun y => (Γ (halfLineMk t, y)).2) =
        fun y => (g (halfLineMk (κ (halfLineCoord (halfLineMk t))), y)).2 from
          funext fun y => hsl (halfLineMk t, y)]
      rfl)
  -- the isotopy
  have hKself : ∀ (s : unitInterval) (q : EuclideanHalfSpace 1 × F.carrier),
      halfLineCoord q.1 ∉ Ioo 0 (ε / 2) → collarTrack g Γ κ s q = q := by
    intro s q hq
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
    · exact collarTrack_eq_self hg0 s (hΓ0 q h0.symm) (by rw [← h0, hκz])
    · have h1 : ε / 2 ≤ halfLineCoord q.1 := not_lt.1 fun h1 => hq ⟨h0, h1⟩
      exact collarTrack_eq_self hg0 s (hfar q h1) (hκfar _ h1)
  have hKc : Continuous fun p : unitInterval × W.carrier =>
      collarMap c (collarTrack g Γ κ p.1) p.2 :=
    continuous_uncurry_collarMap hc hinj (continuous_collarTrack Γ.continuous hκc
      (fun q hq => (hgloc q (hδ₀U q hq)).contMDiffAt.continuousAt.continuousWithinAt) hκnn
      fun t ht u hu => (hκU t ht u hu).1) (R := ε / 2)
      fun s q hq => hKself s q fun h1 => h1.2.not_ge hq
  refine ⟨(collarMapDiffeomorph hc hinj Γ hfar).symm, min δ δ₀, lt_min hδ hδ₀, fun q hq => ?_,
    fun oP o ho => (Manifold.Orientation.preserves_collarMapDiffeomorph hc hinj ho Γ
      hfar).diffeomorph_symm, ?_, ⟨_, hKc⟩, fun w => ?_, fun w => ?_, fun s w => ?_,
    fun s w hw => ?_⟩
  · refine (collarMapDiffeomorph hc hinj Γ hfar).toEquiv.symm_apply_eq.2 ?_
    show c' q = collarMap c Γ (c q)
    rw [collarMap_apply hinj, hnear q (hq.trans_le (min_le_left _ _)),
      hgspec q (hδ₀U q (hq.trans_le (min_le_right _ _)))]
  · conv_lhs => rw [← hfix]
    rw [BordismFigure.map_map_of_mem _ _ _
      (fun z _ => (collarMapDiffeomorph hc hinj Γ hfar).mdifferentiable (by simp) _)
      (fun z _ => (collarMapDiffeomorph hc hinj Γ hfar).symm.mdifferentiable (by simp) _),
      show (collarMapDiffeomorph hc hinj Γ hfar).symm ∘ collarMapDiffeomorph hc hinj Γ hfar =
        id from funext (collarMapDiffeomorph hc hinj Γ hfar).symm_apply_apply,
      DefectTQFT.figure_map_id]
  · show collarMap c (collarTrack g Γ κ 0) w = w
    rw [show collarTrack g Γ κ 0 = id from funext (collarTrack_zero hg0), collarMap_id hinj]
  · show collarMap c (collarTrack g Γ κ 1) w = collarMap c Γ w
    rw [show collarTrack g Γ κ 1 = Γ from funext (collarTrack_one hsl)]
  · show collarMap c (collarTrack g Γ κ s) w ∈ T.support ↔ w ∈ T.support
    by_cases hr : w ∈ range c
    swap
    · rw [collarMap_of_notMem_range hr]
    obtain ⟨q, rfl⟩ := hr
    rw [collarMap_apply hinj]
    by_cases hq : halfLineCoord q.1 ∈ Ioo 0 (ε / 2)
    swap
    · rw [hKself s q hq]
    have hq' : halfLineCoord (Γ q).1 ≤ ε / 2 := not_lt.1 fun h1 => by
      have h2 : Γ q = q := Γ.injective (hfar (Γ q) h1.le)
      rw [h2] at h1
      exact h1.not_gt hq.2
    have hK1 : halfLineCoord (collarTrack g Γ κ s q).1 < ε := by
      show halfLineCoord (halfLineMk ((1 - s) * halfLineCoord q.1 + s * halfLineCoord (Γ q).1)) < ε
      rw [halfLineCoord_mk_of_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.2 s.2.2) (halfLineCoord_nonneg _))
        (mul_nonneg s.2.1 (halfLineCoord_nonneg _)))]
      nlinarith [s.2.1, s.2.2, hq.2]
    rw [hS.1 _ hK1, hS.1 _ (hq.2.trans (half_lt_self hε))]
    refine ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, e⟩ => ⟨p, hp, ?_⟩⟩
    · exact ((collarTrack_snd_eq_iff hκnn (fun t ht u hu => (hκU t ht u hu).2)
        (fun t ht u hu => (hlines p hp u (hstrip p.pt t ht u hu)).1) s q).1 e.symm).symm
    · exact ((collarTrack_snd_eq_iff hκnn (fun t ht u hu => (hκU t ht u hu).2)
        (fun t ht u hu => (hlines p hp u (hstrip p.pt t ht u hu)).1) s q).2 e.symm).symm
  · show collarMap c (collarTrack g Γ κ s) w = w
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [collarMap_apply hinj, hKself s q fun h1 => hw ⟨q, ⟨h1.1, by linarith [h1.2]⟩, rfl⟩]
    · exact collarMap_of_notMem_range hr _

end SharedLemmasB

end
