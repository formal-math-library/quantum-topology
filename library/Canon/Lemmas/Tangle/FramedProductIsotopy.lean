/-
The product of framed tangles is well defined on fixed-end isotopy classes: products of fixed-end
isotopic framed factors in normal form near the faces are fixed-end isotopic.
-/
import Canon.Lemmas.Tangle.FramedSpatial
import Canon.Lemmas.Tangle.FramedEnds
import Canon.Lemmas.Tangle.CircleFraming
import Canon.Lemmas.Tangle.ProductIsotopy
import Canon.Lemmas.Tangle.EndInvariants

/-!
# The product of two fixed-end isotopy classes of framed tangles

The product `FramedTangleB.IsProduct` is a relation between parametrised framed tangles.  This
file proves that it descends to fixed-end isotopy classes, for factors in normal form near the
faces of their boxes: the arcs are vertical near their end points (`TangleB.HasVerticalEnds`) and
the framing is `(0, -1, 0)` there (`FramedTangleB.HasBlackboardEnds`).

The isotopies of the underlying tangles are realised by ambient isotopies that are the identity
near the faces of the boxes of the factors and carry every closed component to the closed
component with the same index (`TangleB.exists_isAmbientIsotopyRel_collar_of_family`);
they are stacked and carry the framing of the product along.  The framing that results on each
factor and the framing of the second factor are two framings of one tangle with the same framing
numbers of the arcs and the same self-linking numbers of the closed components, so they are
joined by a deformation (`FramedTangleB.exists_arcFrame_homotopy`,
`FramedTangleB.exists_circleFrame_homotopy`), which is the restriction of a family of fields on
space supported away from the faces (`FramedTangleB.exists_field_of_homotopy`); the two families
of fields are added to the framing of the product.

* `FramedTangleB.IsInnerIsotopic`: a framed tangle is carried to another one inside a smaller
  box, by an ambient isotopy followed by a deformation of the framing.
* `FramedTangleB.exists_fixedEndIsotopic_of_toTangle`: a fixed-end isotopy of the underlying
  tangle of a framed tangle, between tangles with vertical ends, lifts to the framed tangle.
* `FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic`: fixed-end isotopic framed tangles in normal
  form near the faces are so related.
* `FramedTangleB.IsProduct.exists_fixedEndIsotopic_of_isInnerIsotopic`: products of factors that
  are so related are fixed-end isotopic, up to the choice of the parametrisation of the second.
* `FramedTangleB.isReparam_of_orientedCarrier_eq_of_framing_eq`: a framed tangle is determined,
  up to a change of parametrisation, by its box, its oriented image and its framing.
* `FramedTangleB.IsProduct.exists_fixedEndIsotopic`, `FramedTangleB.IsProduct.fixedEndIsotopic`:
  the product is well defined on fixed-end isotopy classes of framed tangles in normal form near
  the faces.
-/

open Set Function
open scoped ContDiff Topology

namespace IsotopyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A stage of an ambient isotopy that is the identity outside a set `W` moves no point to a
point outside `W`: a point whose image lies outside `W` is fixed. -/
theorem IsAmbientIsotopyRel.eq_self_of_apply_notMem {B W : Set E} {H : ℝ → E → E}
    (h : IsAmbientIsotopyRel B H) (hW : ∀ u, ∀ x, x ∉ W → H u x = x) (u : ℝ) {p : E}
    (hp : H u p ∉ W) : H u p = p := by
  obtain ⟨⟨K, -, hl, -⟩, -⟩ := h.2.2 u
  have h2 : H u (H u p) = H u p := hW u _ hp
  have := congrArg K h2
  rwa [hl, hl] at this

end IsotopyExtension

namespace TangleB

/-- The map on pairs of a point and a vector that is induced by a map `f` of space: the point is
mapped by `f` and the vector by the derivative of `f` at the point. -/
noncomputable def pushPair (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (f q.1, fderiv ℝ f q.1 q.2)

/-- A stage of an ambient isotopy that is the identity outside the box at the distance `ρ` from
the faces of a box fixes, with all vectors there, every point that it maps below the level `ρ`
or above the level `h - ρ`. -/
theorem pushPair_eq_self_of_off {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {w h ρ : ℝ}
    (hH : IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℝ × ℝ × ℝ)) H)
    (off : ∀ u x, x ∉ Ioo ρ (w - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (h - ρ)) → H u x = x)
    (u : ℝ) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hz : (H u q.1).2.2 < ρ ∨ h - ρ < (H u q.1).2.2) : pushPair (H u) q = q := by
  have hp : H u q.1 = q.1 := hH.eq_self_of_apply_notMem off u (by
    rintro ⟨-, -, h5, h6⟩
    rcases hz with hz | hz
    · exact absurd h5 (not_lt.2 hz.le)
    · exact absurd h6 (not_lt.2 hz.le))
  rw [hp] at hz
  have he : H u =ᶠ[𝓝 q.1] fun x => x := by
    rcases hz with hz | hz
    · have ho : IsOpen {x : ℝ × ℝ × ℝ | x.2.2 < ρ} :=
        isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
      filter_upwards [ho.mem_nhds hz] with x hx
      exact off u x fun hmem => absurd hmem.2.2.1 (not_lt.2 (le_of_lt hx))
    · have ho : IsOpen {x : ℝ × ℝ × ℝ | h - ρ < x.2.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      filter_upwards [ho.mem_nhds hz] with x hx
      exact off u x fun hmem => absurd hmem.2.2.2 (not_lt.2 (le_of_lt hx))
  refine Prod.ext hp ?_
  show fderiv ℝ (H u) q.1 q.2 = q.2
  rw [he.fderiv_eq]
  simp

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- The framing of the image of a framed tangle under a stage of an ambient isotopy is the image
of its framing under the stage and its differential. -/
theorem framing_stageImage (T : FramedTangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H) (u : ℝ) :
    (T.stageImage H hH u).framing = TangleB.pushPair (H u) '' T.framing := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, T.mem_framing_arc i ht, rfl⟩
    · exact ⟨_, T.mem_framing_circle j t, rfl⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

/-- A change of parametrisation does not change the framing, as a field on the image. -/
theorem IsReparam.framing_eq {T T' : FramedTangleB a c} (h : T.IsReparam T') :
    T.framing = T'.framing := by
  have key : ∀ {S S' : FramedTangleB a c}, S.IsReparam S' → S'.framing ⊆ S.framing := by
    rintro S S' ⟨σ, τ, φ, ψ, hv, hA, hC⟩ q (⟨i', t, ht, rfl⟩ | ⟨j', t, rfl⟩)
    · obtain ⟨i, rfl⟩ := σ.surjective i'
      rw [hv.arc_eq i ht, hA i t ht]
      exact S.mem_framing_arc i ((hv.arc_diffeo i).mem_Icc (hv.arc_zero i) (hv.arc_one i) ht)
    · obtain ⟨j, rfl⟩ := τ.surjective j'
      rw [hv.circle_eq j t, hC j t]
      exact S.mem_framing_circle j _
  exact Subset.antisymm (key h.symm) (key h)

/-- The framing of a framed tangle is carried along a change of parametrisation of the
underlying tangle. -/
theorem exists_isReparam_toTangle_eq (T : FramedTangleB a c) {X : TangleB a c}
    (h : T.toTangleB.IsReparam X) : ∃ T' : FramedTangleB a c, T'.toTangleB = X ∧ T.IsReparam T' := by
  obtain ⟨σ, τ, φ, ψ, hv⟩ := h
  have hT : T.IsReparamOf X.width X.height X.arc X.circle
      (fun i' t => T.arcFrame (σ.symm i') (φ (σ.symm i') t))
      (fun j' t => T.circleFrame (τ.symm j') (ψ (τ.symm j') t)) :=
    ⟨σ, τ, φ, ψ, hv.width_eq, hv.height_eq,
      fun i => ⟨hv.arc_diffeo i, hv.arc_zero i, hv.arc_one i, fun t ht =>
        ⟨hv.arc_eq i ht, by simp⟩⟩,
      fun j => ⟨hv.circle_diffeo j, hv.circle_add_one j, fun t => ⟨hv.circle_eq j t, by simp⟩⟩⟩
  exact ⟨mkOfReparam X.width X.height X.arc X.circle _ _ X.arc_contDiff
    (fun i' => (T.arcFrame_contDiff _).comp (hv.arc_diffeo _).contDiff) ⟨T, hT⟩, rfl,
    isReparam_mkOfReparam _ _ _ hT⟩

/-- The framing vector at a point of a closed component of a framed tangle is the vector of the
framing of this component at any parameter of the point. -/
theorem eq_circleFrame_of_mem_framing (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) {j : Fin c} {t : ℝ}
    (h : q.1 = T.circle j t) : q.2 = T.circleFrame j t := by
  rcases hq with ⟨i, s, hs, rfl⟩ | ⟨j', s, rfl⟩
  · exact absurd h (T.arc_ne_circle i j s hs t)
  · obtain ⟨rfl, n, hn⟩ := T.toTangleB.circle_eq_imp h
    have e : t = s - n * 1 := by linarith
    show T.circleFrame j' s = T.circleFrame j' t
    rw [e, (T.circleFrame_periodic j').sub_int_mul_eq]

/-- At a point of a framed tangle on the plane of the bottom or of the top face of its box, the
framing vector is `(0, -1, 0)`. -/
theorem eq_of_mem_framing_of_face (T : FramedTangleB a c) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ T.framing) (hz : q.1.2.2 ≤ 0 ∨ T.height ≤ q.1.2.2) : q.2 = (0, -1, 0) := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact T.arcFrame_eq_of_face i ht hz
  · obtain ⟨-, -, -, -, h5, h6⟩ := T.circle_mem_openBox j t
    rcases hz with hz | hz
    · exact absurd hz (not_le.2 h5)
    · exact absurd hz (not_le.2 h6)

/-- At a point of a framed tangle on the plane of the bottom or of the top face of its box, the
vector `(0, -1, 0)` is not tangent to the tangle. -/
theorem ne_smul_of_mem_orientedCarrier_of_face (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.orientedCarrier)
    (hz : q.1.2.2 ≤ 0 ∨ T.height ≤ q.1.2.2) (r : ℝ) :
    ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ r • q.2 := by
  rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
  · rw [← T.arcFrame_eq_of_face i ht hz, smul_smul]
    exact T.arcFrame_not_tangent i t ht _
  · obtain ⟨-, -, -, -, h5, h6⟩ := T.circle_mem_openBox j t
    rcases hz with hz | hz
    · exact absurd hz (not_le.2 h5)
    · exact absurd hz (not_le.2 h6)

/-- A framed tangle whose framing is `(0, -1, 0)` near the end points of its arcs has this
framing vector at all its points near the planes of the bottom and of the top face. -/
theorem HasBlackboardEnds.exists_pos_forall_mem_framing {T : FramedTangleB a c}
    (hT : T.HasBlackboardEnds) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ T.framing, q.1.2.2 < ρ ∨ T.height - ρ < q.1.2.2 →
      q.2 = (0, -1, 0) := by
  obtain ⟨ε, hε, hc⟩ := hT.exists_forall
  have hK : IsCompact ((⋃ i, T.arc i '' Icc ε (1 - ε)) ∪ ⋃ j, range (T.circle j)) :=
    (isCompact_iUnion fun i => isCompact_Icc.image (T.arc_contDiff i).continuous).union
      (isCompact_iUnion fun j =>
        (T.circle_periodic j).compact_of_continuous one_ne_zero (T.circle_contDiff j).continuous)
  obtain ⟨m, hm, hmK⟩ := TangleB.exists_pos_forall_mem_Icc_of_isCompact hK (w := T.width)
    (h := T.height)
    (by
      rintro p (hp | hp)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact T.arc_mem_openBox i t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact T.circle_mem_openBox j t)
  refine ⟨m, hm, ?_⟩
  rintro q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩) hz
  · by_cases hmid : t ∈ Icc ε (1 - ε)
    · obtain ⟨-, -, h5, h6⟩ := hmK _ (Or.inl (mem_iUnion.2 ⟨i, t, hmid, rfl⟩))
      simp only at hz
      rcases hz with hz | hz
      · exact absurd h5 (not_le.2 hz)
      · exact absurd h6 (not_le.2 hz)
    · have ht' : t ≤ ε ∨ 1 - ε ≤ t := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmid
        exact hmid.imp le_of_lt le_of_lt
      exact hc i t (ht'.imp (fun h => ⟨ht.1, h⟩) fun h => ⟨h, ht.2⟩)
  · obtain ⟨-, -, h5, h6⟩ := hmK _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))
    simp only at hz
    rcases hz with hz | hz
    · exact absurd h5 (not_le.2 hz)
    · exact absurd h6 (not_le.2 hz)

/-- A framed tangle whose framing vector is `(0, -1, 0)` at all its points near the planes of
the bottom and of the top face has this framing near the end points of its arcs. -/
theorem hasBlackboardEnds_of_forall_mem_framing {T : FramedTangleB a c} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ q ∈ T.framing, q.1.2.2 < ρ ∨ T.height - ρ < q.1.2.2 → q.2 = (0, -1, 0)) :
    T.HasBlackboardEnds := by
  have key : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, t ≤ ε ∨ 1 - ε ≤ t →
      (T.arc i t).2.2 < ρ ∨ T.height - ρ < (T.arc i t).2.2 := by
    intro i
    have hcont : Continuous fun t => (T.arc i t).2.2 := (T.arc_contDiff i).continuous.snd.snd
    have hend : ∀ e : ℝ, e = 0 ∨ e = 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t - e| < ε →
        (T.arc i t).2.2 < ρ ∨ T.height - ρ < (T.arc i t).2.2 := by
      intro e he
      obtain ⟨ε, hε, hεc⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ρ hρ
      refine ⟨ε, hε, fun t ht => ?_⟩
      have h1 := hεc (x := t) (by rwa [Real.dist_eq])
      rw [Real.dist_eq, abs_lt] at h1
      rcases T.toTangleB.arc_end_snd_snd i he with h0 | h0
      · exact Or.inl (by linarith [h1.2])
      · exact Or.inr (by linarith [h1.1])
    obtain ⟨ε₀, hε₀, h0⟩ := hend 0 (Or.inl rfl)
    obtain ⟨ε₁, hε₁, h1⟩ := hend 1 (Or.inr rfl)
    refine ⟨min ε₀ ε₁ / 2, by positivity, fun t ht hz => ?_⟩
    have hl0 := min_le_left ε₀ ε₁
    have hl1 := min_le_right ε₀ ε₁
    have hpos : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
    rcases hz with hz | hz
    · exact h0 t (by rw [sub_zero, abs_of_nonneg ht.1]; linarith)
    · exact h1 t (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith)
  intro i
  obtain ⟨ε, hε, hεz⟩ := key i
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun t ht => ?_⟩
  have hl := min_le_left ε (1 / 2)
  have hr := min_le_right ε (1 / 2)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with ht | ht
    · exact ⟨ht.1, by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], ht.2⟩
  exact h _ (T.mem_framing_arc i ht01)
    (hεz t ht01 (ht.imp (fun h => h.2.trans hl) fun h => by linarith [h.1]))

/-- The heights of the points of a framed tangle that carry a framing vector lie between `0` and
the height of the box. -/
theorem snd_snd_mem_Icc_of_mem_framing (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) : q.1.2.2 ∈ Icc (0 : ℝ) T.height := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact T.toTangleB.arc_snd_snd_mem_Icc i ht
  · obtain ⟨-, -, -, -, h5, h6⟩ := T.circle_mem_openBox j t
    exact ⟨h5.le, h6.le⟩

/-- Every point of a framed tangle that carries a framing vector carries a direction. -/
theorem exists_orientedCarrier_fst_eq_of_mem_framing (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) :
    ∃ q₀ ∈ T.orientedCarrier, q₀.1 = q.1 := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact ⟨_, T.toTangleB.mem_orientedCarrier_arc i ht one_pos, rfl⟩
  · exact ⟨_, T.toTangleB.mem_orientedCarrier_circle j t one_pos, rfl⟩

/-- `S.IsInnerIsotopic S'`: the framed tangle `S` is carried to `S'` inside a smaller box.  The
two have the same box; an ambient isotopy `H` of space whose stages are the identity outside the
box at a positive distance `ρ` from all faces carries the oriented image of `S` to that of `S'`;
and a smooth family `V (s, ·)` of vector fields on space, vanishing outside the same smaller box,
deforms the framing of `S`, carried along by the final stage of `H`, into the framing of `S'`
through fields that are nowhere tangent to `S'`. -/
def IsInnerIsotopic (S S' : FramedTangleB a c) : Prop :=
  S.width = S'.width ∧ S.height = S'.height ∧
  ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (V : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧
    IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℝ × ℝ × ℝ)) H ∧ ContDiff ℝ ∞ V ∧
    (∀ u x, x ∉ Ioo ρ (S.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (S.height - ρ)) →
      H u x = x ∧ V (u, x) = 0) ∧
    TangleB.pushPair (H 1) '' S.orientedCarrier = S'.orientedCarrier ∧
    (∀ s, ∀ q ∈ S'.orientedCarrier, ∀ q' ∈ TangleB.pushPair (H 1) '' S.framing, q.1 = q'.1 →
      ∀ r : ℝ, q'.2 + V (s, q.1) ≠ r • q.2) ∧
    (∀ q' ∈ TangleB.pushPair (H 1) '' S.framing, V (0, q'.1) = 0) ∧
    (fun q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q'.1, q'.2 + V (1, q'.1))) ''
      (TangleB.pushPair (H 1) '' S.framing) = S'.framing

/-- **Carrying a framed tangle along an ambient isotopy supported in a smaller box.** Let an
ambient isotopy that is the identity outside a smaller box carry the oriented image of the framed
tangle `S` to that of a tangle `X` in the same box.  Then `S` is fixed-end isotopic to a framed
tangle with underlying tangle `X` whose framing is the framing of `S` carried along by the final
stage; it is `(0, -1, 0)` near the end points of the arcs if the framing of `S` is. -/
theorem exists_fixedEndIsotopic_of_collar_isotopy {S : FramedTangleB a c} {X : TangleB a c}
    (hw : S.width = X.width) (hh : S.height = X.height)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℝ × ℝ × ℝ)) H)
    (off : ∀ u x, x ∉ Ioo ρ (S.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (S.height - ρ)) →
      H u x = x)
    (img : TangleB.pushPair (H 1) '' S.orientedCarrier = X.orientedCarrier) :
    ∃ P : FramedTangleB a c, P.toTangleB = X ∧ S.FixedEndIsotopic P ∧
      P.framing = TangleB.pushPair (H 1) '' S.framing ∧
      (S.HasBlackboardEnds → P.HasBlackboardEnds) := by
  -- the image of `S` under the final stage
  have hB : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox S.width S.height) H := by
    refine hH.of_fixed_off off ?_
    rw [TangleB.interior_closedBox]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hSP : S.FixedEndIsotopic (S.stageImage H hB 1) :=
    fixedEndIsotopic_of_isAmbientIsotopyRel S _ H hB rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl)
  have hPoc : (S.stageImage H hB 1).orientedCarrier = X.orientedCarrier :=
    (TangleB.orientedCarrier_stageImage S.toTangleB H hB 1).trans img
  -- the framing of the image, on the parametrisation of `X`
  obtain ⟨P, hPt, hPr⟩ := (S.stageImage H hB 1).exists_isReparam_toTangle_eq
    (TangleB.isReparam_of_orientedCarrier_eq hw hh hPoc)
  have hPfr : P.framing = TangleB.pushPair (H 1) '' S.framing := by
    rw [← hPr.framing_eq, framing_stageImage]
  refine ⟨P, hPt, hSP.trans hPr.fixedEndIsotopic, hPfr, fun hc => ?_⟩
  obtain ⟨ρS, hρS, hSface⟩ := hc.exists_pos_forall_mem_framing
  refine hasBlackboardEnds_of_forall_mem_framing (lt_min hρ hρS) fun q hq hz => ?_
  rw [hPfr] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := hq
  have hPh : P.height = S.height := by
    rw [show P.height = P.toTangleB.height from rfl, hPt]
    exact hh.symm
  rw [hPh] at hz
  have hz' : (H 1 q₀.1).2.2 < ρ ∨ S.height - ρ < (H 1 q₀.1).2.2 :=
    hz.imp (fun h => lt_of_lt_of_le h (min_le_left _ _))
      fun h => lt_of_le_of_lt (by linarith [min_le_left ρ ρS]) h
  have e := TangleB.pushPair_eq_self_of_off hH off 1 hz'
  rw [e] at hz ⊢
  exact hSface q₀ hq₀ (hz.imp (fun h => lt_of_lt_of_le h (min_le_right _ _))
    fun h => lt_of_le_of_lt (by linarith [min_le_right ρ ρS]) h)

/-- **Lifting a fixed-end isotopy of the underlying tangle.** Let `T` be a framed tangle whose
underlying tangle is fixed-end isotopic to a tangle `S`, both being vertical near the end points
of their arcs.  Then `T` is fixed-end isotopic to a framed tangle with underlying tangle `S`; its
framing is `(0, -1, 0)` near the end points of the arcs if the framing of `T` is. -/
theorem exists_fixedEndIsotopic_of_toTangle {T : FramedTangleB a c} {S : TangleB a c}
    (h : T.toTangleB.FixedEndIsotopic S) (hv : T.toTangleB.HasVerticalEnds)
    (hv' : S.HasVerticalEnds) :
    ∃ S' : FramedTangleB a c, S'.toTangleB = S ∧ T.FixedEndIsotopic S' ∧
      (T.HasBlackboardEnds → S'.HasBlackboardEnds) := by
  obtain ⟨H, ρ, hρ, hH, off, img⟩ := h.exists_isAmbientIsotopyRel_collar hv hv'
  obtain ⟨P, hPt, hTP, -, hPc⟩ :=
    exists_fixedEndIsotopic_of_collar_isotopy h.width_eq h.height_eq hρ hH off img
  exact ⟨P, hPt, hTP, hPc⟩

/-- **From an ambient isotopy supported in a smaller box to an isotopy of framed tangles
supported there.** Let `S` and `S'` be fixed-end isotopic framed tangles whose framings are
`(0, -1, 0)` near the end points of the arcs, `S'` being vertical there, and let an ambient
isotopy that is the identity outside a smaller box carry the oriented image of `S` to that of
`S'`.  If the framing of the closed components of `S`, carried along by the isotopy, can be
deformed into that of `S'`, then `S` is carried to `S'` inside a smaller box. -/
theorem IsInnerIsotopic.of_collar_isotopy {S S' : FramedTangleB a c}
    (hiso : S.FixedEndIsotopic S') (hv' : S'.toTangleB.HasVerticalEnds)
    (hc : S.HasBlackboardEnds) (hc' : S'.HasBlackboardEnds)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℝ × ℝ × ℝ)) H)
    (off : ∀ u x, x ∉ Ioo ρ (S.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (S.height - ρ)) →
      H u x = x)
    (img : TangleB.pushPair (H 1) '' S.orientedCarrier = S'.orientedCarrier)
    (hcircle : ∀ P : FramedTangleB a c, P.toTangleB = S'.toTangleB →
      P.framing = TangleB.pushPair (H 1) '' S.framing →
      ∃ Gc : Fin c → ℝ → ℝ → ℝ × ℝ × ℝ, (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Gc j p.1 p.2) ∧
        (∀ j s, Function.Periodic (Gc j s) 1) ∧ (∀ j t, Gc j 0 t = P.circleFrame j t) ∧
        (∀ j t, Gc j 1 t = S'.circleFrame j t) ∧
        ∀ j s t, ∀ r : ℝ, Gc j s t ≠ r • deriv (S'.circle j) t) :
    S.IsInnerIsotopic S' := by
  have hw : S.width = S'.width := hiso.toTangleB.width_eq
  have hh : S.height = S'.height := hiso.toTangleB.height_eq
  -- the framing of `S`, carried along, on the parametrisation of `S'`
  obtain ⟨P, hPt, hSP, hPfr, hPcol⟩ :=
    exists_fixedEndIsotopic_of_collar_isotopy (X := S'.toTangleB) hw hh hρ hH off img
  have hfn : ∀ i, P.framingNumber i = S'.framingNumber i := fun i =>
    (hSP.symm.trans hiso).framingNumber_eq hPt i
  obtain ⟨ε₁, hε₁, hP1⟩ := (hPcol hc).exists_forall
  obtain ⟨ε₂, hε₂, hS'2⟩ := hc'.exists_forall
  -- the deformation of the framing
  obtain ⟨Gc, hGc, hGcper, hGc0, hGc1, hGcnt⟩ := hcircle P hPt hPfr
  obtain ⟨ρV, V, hρV, hV, hVoff, hVnt, hV0, hV1⟩ :=
    exists_field_of_homotopy hPt hfn hv' (lt_min hε₁ hε₂)
      (fun i t ht hz => ⟨hP1 i t (hz.imp (fun h => ⟨ht.1, h.trans (min_le_left _ _)⟩)
          fun h => ⟨by linarith [min_le_left ε₁ ε₂], ht.2⟩),
        hS'2 i t (hz.imp (fun h => ⟨ht.1, h.trans (min_le_right _ _)⟩)
          fun h => ⟨by linarith [min_le_right ε₁ ε₂], ht.2⟩)⟩)
      Gc hGc hGcper hGc0 hGc1 hGcnt
  rw [hPfr] at hVnt hV0 hV1
  refine ⟨hw, hh, H, V, min ρ ρV, lt_min hρ hρV, hH, hV, fun u x hx => ⟨off u x ?_, hVoff u x ?_⟩,
    img, hVnt, hV0, hV1⟩
  · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    have := min_le_left ρ ρV
    exact hx ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [← hw, ← hh]
    rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    have := min_le_right ρ ρV
    exact hx ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Fixed-end isotopic framed tangles, vertical and with the framing `(0, -1, 0)` near the end
points of their arcs, are carried to each other inside a smaller box.**

The ambient isotopy of the family of the underlying tangles that is rigid near the faces
(`TangleB.exists_isAmbientIsotopyRel_collar_of_family`) carries every closed component to the
closed component with the same index.  So the framing carried along has, on every closed
component of the second framed tangle, the self-linking number of its own framing
(`FramedTangleB.selfLinking_stageImage`, `FramedTangleB.IsSmoothFamily.selfLinking_eq`), and it can
be deformed into it (`FramedTangleB.exists_circleFrame_homotopy`). -/
theorem IsInnerIsotopic.of_fixedEndIsotopic {S S' : FramedTangleB a c}
    (hiso : S.FixedEndIsotopic S') (hv : S.toTangleB.HasVerticalEnds)
    (hv' : S'.toTangleB.HasVerticalEnds) (hc : S.HasBlackboardEnds) (hc' : S'.HasBlackboardEnds) :
    S.IsInnerIsotopic S' := by
  obtain ⟨F, hF, hE, hS0, h1S'⟩ := id hiso
  have hS0t : S.toTangleB.IsReparam (F 0).toTangleB := hS0.toTangleB
  have h1t : (F 1).toTangleB.IsReparam S'.toTangleB := h1S'.toTangleB
  obtain ⟨H, ρ, hρ, hH, off, track, img⟩ :=
    TangleB.exists_isAmbientIsotopyRel_collar_of_family hF.toTangleB hE
      (hS0t.hasVerticalEnds hv) (h1t.symm.hasVerticalEnds hv')
  have hw : S.width = (F 0).width := hS0t.width_eq
  have hh : S.height = (F 0).height := hS0t.height_eq
  have off' : ∀ u x,
      x ∉ Ioo ρ (S.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (S.height - ρ)) → H u x = x := by
    rw [hw, hh]
    exact off
  have img' : TangleB.pushPair (H 1) '' S.orientedCarrier = S'.orientedCarrier :=
    (congrArg (fun X => TangleB.pushPair (H 1) '' X) hS0t.orientedCarrier_eq.symm).trans
      (img.trans h1t.orientedCarrier_eq.symm)
  refine IsInnerIsotopic.of_collar_isotopy hiso hv' hc hc' hρ hH off' img' fun P hPt hPfr => ?_
  obtain ⟨σ₁, τ₁, φ₁, ψ₁, hvia, -, hC₁⟩ := h1S'
  have hB : IsotopyExtension.IsAmbientIsotopyRel
      (TangleB.closedBox (F 0).width (F 0).height) H := by
    refine hH.of_fixed_off off ?_
    rw [TangleB.interior_closedBox]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hinj : Function.Injective (H 1) := by
    obtain ⟨⟨K, -, hl, -⟩, -⟩ := hH.2.2 1
    exact Function.LeftInverse.injective hl
  have hPc : ∀ j, P.circle j = S'.circle j := fun j =>
    congrArg (fun X : TangleB a c => X.circle j) hPt
  -- the framing carried along has the self-linking numbers of the framing of `S'`
  have hsl : ∀ j, P.selfLinking j = S'.selfLinking j := by
    intro j
    obtain ⟨j', rfl⟩ := τ₁.surjective j
    have e1 : S'.selfLinking (τ₁ j') = (F 1).selfLinking j' :=
      selfLinking_eq_of_isReparamVia hvia hC₁ j'
    have e2 : (F 1).selfLinking j' = (F 0).selfLinking j' := hF.selfLinking_eq j' 1 0
    have e3 : ((F 0).stageImage H hB 1).selfLinking j' = (F 0).selfLinking j' :=
      (F 0).selfLinking_stageImage H hB 1 j'
    have hcirc : ∀ t, P.circle (τ₁ j') t = H 1 ((F 0).circle j' (ψ₁ j' t)) := fun t => by
      rw [hPc, track]
      exact hvia.circle_eq j' t
    have e4 : P.selfLinking (τ₁ j') = ((F 0).stageImage H hB 1).selfLinking j' := by
      refine selfLinking_eq_of_circle_comp (ψ := ψ₁ j')
        (contDiff_infty.1 (hvia.circle_diffeo j').contDiff 2) (hvia.circle_add_one j') hcirc
        fun t => ?_
      have hmem : (P.circle (τ₁ j') t, P.circleFrame (τ₁ j') t) ∈ P.framing :=
        P.mem_framing_circle _ t
      rw [hPfr, hS0.framing_eq] at hmem
      obtain ⟨q, hq, hqe⟩ := hmem
      have h1 : H 1 q.1 = P.circle (τ₁ j') t := congrArg Prod.fst hqe
      have h2 : fderiv ℝ (H 1) q.1 q.2 = P.circleFrame (τ₁ j') t := congrArg Prod.snd hqe
      have hq1 : q.1 = (F 0).circle j' (ψ₁ j' t) := hinj (h1.trans (hcirc t))
      have hq2 : q.2 = (F 0).circleFrame j' (ψ₁ j' t) :=
        (F 0).eq_circleFrame_of_mem_framing hq hq1
      show P.circleFrame (τ₁ j') t =
        fderiv ℝ (H 1) ((F 0).circle j' (ψ₁ j' t)) ((F 0).circleFrame j' (ψ₁ j' t))
      rw [← h2, hq1, hq2]
    rw [e4, e3, e1, e2]
  choose Gc hGc hGcp hGc0 hGc1 hGcnt using fun j => exists_circleFrame_homotopy hPt j (hsl j)
  refine ⟨Gc, hGc, hGcp, hGc0, hGc1, fun j s t r => ?_⟩
  have h := hGcnt j s t r
  rwa [hPc j] at h

variable {a' c' a₁ c₁ a₂ c₂ : ℕ}

/-- **Products of framed tangles that are carried to each other inside smaller boxes.** Let `T`
be a product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`.  If `S₁` is carried to `S₁'`
and `S₂` to `S₂'` inside smaller boxes, then `T` is fixed-end isotopic to a framed tangle with the
oriented image and the framing of `T'`.  The numbers of components of `T` and `T'` are not
assumed to agree.

The two ambient isotopies are stacked and carry the framing of `T` along; the two families of
fields on space, the upper one moved up, are added to the framing that results. -/
theorem IsProduct.exists_fixedEndIsotopic_of_isInnerIsotopic {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : S₁.IsProduct S₂ T) (h' : S₁'.IsProduct S₂' T')
    (i₁ : S₁.IsInnerIsotopic S₁') (i₂ : S₂.IsInnerIsotopic S₂') :
    ∃ T'' : FramedTangleB a c, T.FixedEndIsotopic T'' ∧
      T''.orientedCarrier = T'.orientedCarrier ∧ T''.framing = T'.framing := by
  obtain ⟨⟨hw, hTw, hTh, -, hoc⟩, hfr⟩ := h
  obtain ⟨⟨-, -, -, -, hoc'⟩, hfr'⟩ := h'
  obtain ⟨hw₁, hh₁, H₁, V₁, ρ₁, hρ₁, hH₁, hV₁, off₁, img₁, nt₁, z₁, fin₁⟩ := i₁
  obtain ⟨hw₂, hh₂, H₂, V₂, ρ₂, hρ₂, hH₂, hV₂, off₂, img₂, nt₂, z₂, fin₂⟩ := i₂
  rw [← hh₂] at hoc' hfr'
  set v : ℝ × ℝ × ℝ := (0, 0, S₂.height) with hv
  -- the isotopy of the lower factor, in the big box
  have hB₂ : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H₂ := by
    refine hH₂.of_fixed_off (fun u x hx => (off₂ u x hx).1) ?_
    rw [TangleB.interior_closedBox, hTw, hTh]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith [S₁.height_pos]⟩
  -- the isotopy of the upper factor, moved up into the big box
  have off₁' : ∀ u x, x ∉ Ioo ρ₁ (S₁.width - ρ₁) ×ˢ (Ioo (-1 + ρ₁) (1 - ρ₁) ×ˢ
      Ioo (S₂.height + ρ₁) (S₂.height + S₁.height - ρ₁)) → H₁ u (x - v) + v = x := by
    intro u x hx
    rw [(off₁ u (x - v) ?_).1, sub_add_cancel]
    rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    simp only [hv, Prod.fst_sub, Prod.snd_sub, sub_zero] at a1 a2 a3 a4 a5 a6
    exact hx ⟨⟨a1, a2⟩, ⟨a3, a4⟩, by linarith, by linarith⟩
  have hB₁ : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height)
      (fun u x => H₁ u (x - v) + v) := by
    refine (hH₁.conj_add v).of_fixed_off off₁' ?_
    rw [TangleB.interior_closedBox, hTw, hTh, ← hw]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith [S₂.height_pos],
      by linarith⟩
  have hΦ := hB₂.comp hB₁
  have hd₁ : Differentiable ℝ (H₁ 1) :=
    (TangleB.contDiff_stage_of_isAmbientIsotopyRel hH₁ 1).differentiable (by simp)
  have hd₂ : Differentiable ℝ (H₂ 1) :=
    (TangleB.contDiff_stage_of_isAmbientIsotopyRel hH₂ 1).differentiable (by simp)
  have hdc : Differentiable ℝ fun x => H₁ 1 (x - v) + v :=
    (hd₁.comp (differentiable_id.sub_const v)).add_const v
  -- on the lower factor the upper isotopy is the identity
  have hL : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (H₂ 1 q.1).2.2 ≤ S₂.height →
      TangleB.pushPair (fun x => H₁ 1 (H₂ 1 x - v) + v) q = TangleB.pushPair (H₂ 1) q := by
    intro q hz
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
  -- on the upper factor the lower isotopy is the identity
  have hU : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), 0 ≤ q.1.2.2 →
      TangleB.pushPair (fun x => H₁ 1 (H₂ 1 x - v) + v) (q.1 + v, q.2) =
        ((TangleB.pushPair (H₁ 1) q).1 + v, (TangleB.pushPair (H₁ 1) q).2) := by
    intro q hz
    have he : (fun x => H₁ 1 (H₂ 1 x - v) + v) =ᶠ[𝓝 (q.1 + v)] fun x => H₁ 1 (x - v) + v := by
      have ho : IsOpen {x : ℝ × ℝ × ℝ | S₂.height - ρ₂ < x.2.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      have hmem : q.1 + v ∈ {x : ℝ × ℝ × ℝ | S₂.height - ρ₂ < x.2.2} := by
        show S₂.height - ρ₂ < (q.1 + v).2.2
        simp only [hv, Prod.snd_add]
        linarith
      filter_upwards [ho.mem_nhds hmem] with x hx
      rw [(off₂ 1 x fun hmem => absurd hmem.2.2.2 (not_lt.2 (le_of_lt hx))).1]
    refine Prod.ext ?_ ?_
    · show H₁ 1 (H₂ 1 (q.1 + v) - v) + v = H₁ 1 q.1 + v
      rw [he.eq_of_nhds, add_sub_cancel_right]
    · show fderiv ℝ (fun x => H₁ 1 (H₂ 1 x - v) + v) (q.1 + v) q.2 = fderiv ℝ (H₁ 1) q.1 q.2
      rw [he.fderiv_eq, fderiv_add_const, fderiv_comp_sub, add_sub_cancel_right]
  -- heights of the points of the factors and of their images
  have hz₂ : ∀ q ∈ S₂.orientedCarrier, (H₂ 1 q.1).2.2 ≤ S₂.height := by
    intro q hq
    have hq' : TangleB.pushPair (H₂ 1) q ∈ S₂'.orientedCarrier := by
      rw [← img₂]
      exact mem_image_of_mem _ hq
    rw [hh₂]
    exact (S₂'.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq').2
  have hz₂f : ∀ q ∈ S₂.framing, (H₂ 1 q.1).2.2 ≤ S₂.height := by
    intro q hq
    obtain ⟨q₀, hq₀, e⟩ := S₂.exists_orientedCarrier_fst_eq_of_mem_framing hq
    rw [← e]
    exact hz₂ q₀ hq₀
  -- the image of `T` under the stacked isotopy
  have hTT : T.FixedEndIsotopic (T.stageImage _ hΦ 1) :=
    fixedEndIsotopic_of_isAmbientIsotopyRel T _ _ hΦ rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl)
  have hoc₁ : (T.stageImage _ hΦ 1).orientedCarrier = S₂'.orientedCarrier ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + v, q.2)) '' S₁'.orientedCarrier := by
    refine (TangleB.orientedCarrier_stageImage T.toTangleB _ hΦ 1).trans ?_
    rw [hoc, image_union, image_image, ← img₁, ← img₂, image_image]
    congr 1
    · exact image_congr fun q hq => hL q (hz₂ q hq)
    · exact image_congr fun q hq =>
        hU q (S₁.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
  have hfr₁ : (T.stageImage _ hΦ 1).framing = TangleB.pushPair (H₂ 1) '' S₂.framing ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + v, q.2)) ''
        (TangleB.pushPair (H₁ 1) '' S₁.framing) := by
    rw [framing_stageImage, hfr, image_union, image_image, image_image]
    congr 1
    · exact image_congr fun q hq => hL q (hz₂f q hq)
    · exact image_congr fun q hq => hU q (S₁.snd_snd_mem_Icc_of_mem_framing hq).1
  -- the framings carried along by the isotopies of the factors
  have hF₂z : ∀ q' ∈ TangleB.pushPair (H₂ 1) '' S₂.framing, q'.1.2.2 ≤ S₂.height := by
    rintro _ ⟨q, hq, rfl⟩
    exact hz₂f q hq
  have hF₁z : ∀ q' ∈ TangleB.pushPair (H₁ 1) '' S₁.framing, 0 ≤ q'.1.2.2 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨q₀, hq₀, e⟩ := S₁.exists_orientedCarrier_fst_eq_of_mem_framing hq
    have hq' : TangleB.pushPair (H₁ 1) q₀ ∈ S₁'.orientedCarrier := by
      rw [← img₁]
      exact mem_image_of_mem _ hq₀
    have := (S₁'.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq').1
    show 0 ≤ (H₁ 1 q.1).2.2
    rw [← e]
    exact this
  have hF₂e : ∀ q' ∈ TangleB.pushPair (H₂ 1) '' S₂.framing, S₂.height ≤ q'.1.2.2 →
      q'.2 = (0, -1, 0) := by
    rintro _ ⟨q, hq, rfl⟩ hz
    have hz' : (H₂ 1 q.1).2.2 < ρ₂ ∨ S₂.height - ρ₂ < (H₂ 1 q.1).2.2 :=
      Or.inr (lt_of_lt_of_le (by linarith) hz)
    rw [TangleB.pushPair_eq_self_of_off hH₂ (fun u x hx => (off₂ u x hx).1) 1 hz'] at hz ⊢
    exact S₂.eq_of_mem_framing_of_face hq (Or.inr hz)
  have hF₁e : ∀ q' ∈ TangleB.pushPair (H₁ 1) '' S₁.framing, q'.1.2.2 ≤ 0 →
      q'.2 = (0, -1, 0) := by
    rintro _ ⟨q, hq, rfl⟩ hz
    have hz' : (H₁ 1 q.1).2.2 < ρ₁ ∨ S₁.height - ρ₁ < (H₁ 1 q.1).2.2 :=
      Or.inl (lt_of_le_of_lt hz hρ₁)
    rw [TangleB.pushPair_eq_self_of_off hH₁ (fun u x hx => (off₁ u x hx).1) 1 hz'] at hz ⊢
    exact S₁.eq_of_mem_framing_of_face hq (Or.inl hz)
  -- the two families of fields, the upper one moved up
  have hV₂z : ∀ s x, x.2.2 ≤ 0 ∨ S₂.height ≤ x.2.2 → V₂ (s, x) = 0 := by
    intro s x hz
    refine (off₂ s x ?_).2
    rintro ⟨-, -, a5, a6⟩
    rcases hz with hz | hz <;> linarith
  have hV₁z : ∀ s x, x.2.2 ≤ 0 ∨ S₁.height ≤ x.2.2 → V₁ (s, x) = 0 := by
    intro s x hz
    refine (off₁ s x ?_).2
    rintro ⟨-, -, a5, a6⟩
    rcases hz with hz | hz <;> linarith
  have hvz : ∀ x : ℝ × ℝ × ℝ, (x - v).2.2 = x.2.2 - S₂.height := fun x => by simp [hv]
  have hvz' : ∀ x : ℝ × ℝ × ℝ, (x + v).2.2 = x.2.2 + S₂.height := fun x => by simp [hv]
  obtain ⟨T'', hT''t, hiso, hT''fr⟩ := (T.stageImage _ hΦ 1).exists_fixedEndIsotopic_add_field
    (V := fun p => V₂ p + V₁ (p.1, p.2 - v))
    (hV₂.add (hV₁.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))))
    (by
      intro s q hq q' hq' hqq r
      rw [hoc₁] at hq
      rw [hfr₁] at hq'
      rcases hq with hq | ⟨q₁, hq₁, rfl⟩ <;> rcases hq' with hq' | ⟨q₁', hq₁', rfl⟩
      · have hz := (S₂'.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2
        rw [← hh₂] at hz
        simp only
        rw [hV₁z s _ (Or.inl (by rw [hvz]; linarith)), add_zero]
        exact nt₂ s q hq q' hq' hqq r
      · have hz := (S₂'.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2
        rw [← hh₂] at hz
        have hz' := hF₁z q₁' hq₁'
        simp only at hqq
        have e1 : q.1.2.2 = q₁'.1.2.2 + S₂.height := by rw [hqq, hvz']
        simp only
        rw [hF₁e q₁' hq₁' (by linarith), hV₂z s _ (Or.inr (by linarith)),
          hV₁z s _ (Or.inl (by rw [hvz]; linarith)), add_zero, add_zero]
        exact S₂'.ne_smul_of_mem_orientedCarrier_of_face hq (Or.inr (by rw [← hh₂]; linarith)) r
      · have hz := (S₁'.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq₁).1
        have hz' := hF₂z q' hq'
        simp only at hqq
        have e1 : q'.1.2.2 = q₁.1.2.2 + S₂.height := by rw [← hqq, hvz']
        simp only
        rw [hF₂e q' hq' (by linarith), hV₂z s _ (Or.inr (by rw [hvz']; linarith)),
          hV₁z s _ (Or.inl (by rw [hvz, hvz']; linarith)), add_zero, add_zero]
        exact S₁'.ne_smul_of_mem_orientedCarrier_of_face hq₁ (Or.inl (by linarith)) r
      · have hz := (S₁'.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq₁).1
        simp only at hqq
        have e1 : q₁.1 = q₁'.1 := add_right_cancel hqq
        simp only
        rw [hV₂z s _ (Or.inr (by rw [hvz']; linarith)), zero_add, add_sub_cancel_right]
        exact nt₁ s q₁ hq₁ q₁' hq₁' e1 r)
    (by
      intro s x hz
      have hTh' : (T.stageImage _ hΦ 1).height = S₁.height + S₂.height := hTh
      rw [hTh'] at hz
      simp only
      have h1 := S₁.height_pos
      have h2 := S₂.height_pos
      rw [hV₂z s x (hz.imp (fun h => h.le) fun h => by linarith),
        hV₁z s _ (by
          rw [hvz]
          rcases hz with hz | hz
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)), add_zero])
    (by
      intro q' hq'
      rw [hfr₁] at hq'
      rcases hq' with hq' | ⟨q₁', hq₁', rfl⟩
      · simp only
        rw [z₂ q' hq', hV₁z 0 _ (Or.inl (by rw [hvz]; linarith [hF₂z q' hq'])), add_zero]
      · simp only
        rw [hV₂z 0 _ (Or.inr (by rw [hvz']; linarith [hF₁z q₁' hq₁'])), zero_add,
          add_sub_cancel_right]
        exact z₁ q₁' hq₁')
  refine ⟨T'', hTT.trans hiso, ?_, ?_⟩
  · show T''.toTangleB.orientedCarrier = _
    rw [hT''t]
    exact hoc₁.trans hoc'.symm
  · rw [hT''fr, hfr₁, hfr', image_union]
    congr 1
    · rw [← fin₂]
      refine image_congr fun q' hq' => ?_
      simp only
      rw [hV₁z 1 _ (Or.inl (by rw [hvz]; linarith [hF₂z q' hq'])), add_zero]
    · rw [← fin₁]
      simp only [image_image]
      refine image_congr fun q hq => ?_
      have hz := hF₁z _ (mem_image_of_mem (TangleB.pushPair (H₁ 1)) hq)
      rw [hV₂z 1 _ (Or.inr (by rw [hvz']; linarith)), zero_add, add_sub_cancel_right]

/-- A framed tangle is determined, up to a change of parametrisation, by its box, its oriented
image and its framing. -/
theorem isReparam_of_orientedCarrier_eq_of_framing_eq {T T' : FramedTangleB a c}
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hoc : T.orientedCarrier = T'.orientedCarrier) (hfr : T.framing = T'.framing) :
    T.IsReparam T' :=
  isReparam_of_pairs_subset (TangleB.isReparam_of_orientedCarrier_eq hw hh hoc)
    (show T'.framing ⊆ T.framing by rw [hfr])

/-- **The product of framed tangles and factors carried inside smaller boxes.** Let `T` be a
product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`, with the same numbers of
components.  If `S₁` is carried to `S₁'` and `S₂` to `S₂'` inside smaller boxes, then `T` is
fixed-end isotopic to `T'`. -/
theorem IsProduct.fixedEndIsotopic_of_isInnerIsotopic {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂} {T T' : FramedTangleB a c}
    (h : S₁.IsProduct S₂ T) (h' : S₁'.IsProduct S₂' T')
    (i₁ : S₁.IsInnerIsotopic S₁') (i₂ : S₂.IsInnerIsotopic S₂') : T.FixedEndIsotopic T' := by
  obtain ⟨T'', hiso, hoc, hfr⟩ := h.exists_fixedEndIsotopic_of_isInnerIsotopic h' i₁ i₂
  refine hiso.trans (isReparam_of_orientedCarrier_eq_of_framing_eq ?_ ?_ hoc hfr).fixedEndIsotopic
  · rw [← hiso.toTangleB.width_eq, h.1.2.1, h'.1.2.1]
    exact i₂.1
  · rw [← hiso.toTangleB.height_eq, h.1.2.2.1, h'.1.2.2.1, i₁.2.1, i₂.2.1]

/-- **The product of framed tangles is well defined on fixed-end isotopy classes.** Let `T` be a
product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`, the four factors being vertical
and carrying the framing `(0, -1, 0)` near the end points of their arcs.  If `S₁` is fixed-end
isotopic to `S₁'` and `S₂` to `S₂'`, then `T` is fixed-end isotopic to a framed tangle with the
oriented image and the framing of `T'`.  The numbers of components of `T` and `T'` are not
assumed to agree. -/
theorem IsProduct.exists_fixedEndIsotopic {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : S₁.IsProduct S₂ T) (h' : S₁'.IsProduct S₂' T')
    (hv₁ : S₁.toTangleB.HasVerticalEnds) (hv₁' : S₁'.toTangleB.HasVerticalEnds)
    (hv₂ : S₂.toTangleB.HasVerticalEnds) (hv₂' : S₂'.toTangleB.HasVerticalEnds)
    (hb₁ : S₁.HasBlackboardEnds) (hb₁' : S₁'.HasBlackboardEnds) (hb₂ : S₂.HasBlackboardEnds)
    (hb₂' : S₂'.HasBlackboardEnds) (i₁ : S₁.FixedEndIsotopic S₁')
    (i₂ : S₂.FixedEndIsotopic S₂') :
    ∃ T'' : FramedTangleB a c, T.FixedEndIsotopic T'' ∧
      T''.orientedCarrier = T'.orientedCarrier ∧ T''.framing = T'.framing :=
  h.exists_fixedEndIsotopic_of_isInnerIsotopic h'
    (IsInnerIsotopic.of_fixedEndIsotopic i₁ hv₁ hv₁' hb₁ hb₁')
    (IsInnerIsotopic.of_fixedEndIsotopic i₂ hv₂ hv₂' hb₂ hb₂')

/-- **The product of framed tangles is well defined on fixed-end isotopy classes.** Let `T` be a
product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`, the four factors being vertical
and carrying the framing `(0, -1, 0)` near the end points of their arcs.  If `S₁` is fixed-end
isotopic to `S₁'` and `S₂` to `S₂'`, then `T` is fixed-end isotopic to `T'`. -/
theorem IsProduct.fixedEndIsotopic {S₁ S₁' : FramedTangleB a₁ c₁} {S₂ S₂' : FramedTangleB a₂ c₂}
    {T T' : FramedTangleB a c} (h : S₁.IsProduct S₂ T) (h' : S₁'.IsProduct S₂' T')
    (hv₁ : S₁.toTangleB.HasVerticalEnds) (hv₁' : S₁'.toTangleB.HasVerticalEnds)
    (hv₂ : S₂.toTangleB.HasVerticalEnds) (hv₂' : S₂'.toTangleB.HasVerticalEnds)
    (hb₁ : S₁.HasBlackboardEnds) (hb₁' : S₁'.HasBlackboardEnds) (hb₂ : S₂.HasBlackboardEnds)
    (hb₂' : S₂'.HasBlackboardEnds) (i₁ : S₁.FixedEndIsotopic S₁')
    (i₂ : S₂.FixedEndIsotopic S₂') : T.FixedEndIsotopic T' :=
  h.fixedEndIsotopic_of_isInnerIsotopic h'
    (IsInnerIsotopic.of_fixedEndIsotopic i₁ hv₁ hv₁' hb₁ hb₁')
    (IsInnerIsotopic.of_fixedEndIsotopic i₂ hv₂ hv₂' hb₂ hb₂')

end FramedTangleB
