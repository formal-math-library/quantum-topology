/-
String links in vertical position and arbitrary string links in a thickened surface.
-/
import Canon.Bridge.Proofs.Clasper.DiffeomorphTransport
import Canon.Bridge.Proofs.Clasper.StringLink.Isotopy
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Clasper.VerticalStringLinkLink
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# Vertical position loses nothing

The monoid of string links is built from string links in vertical position, which run vertically
near the two faces of the thickened surface, and from isotopies through such string links.  Every
string link is ambient isotopic to one in vertical position, and two string links in vertical
position are isotopic as such exactly when they are ambient isotopic.

## Main definitions

* `Links5.verticalFamily`: string links straight near their ends, continued vertically.
* `Links5.spaceModel`, `Links5.spaceOrientation`, `Links5.spaceLink`: the thickened surface over the
  model on space, its orientation and a string link there.

## Main results

* `Links5.isotopic_iff_equivalent`: isotopy in vertical position is ambient isotopy.
* `Links5.exists_equivalent_toStringLink`: every string link has a vertical position.
-/

open Set Filter
open Canon.SurfaceStringLink (cylinderPoint cylinderPoint_height IsLinkFamily)
open Clasper (VerticalStringLink StringLink CylinderLink)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- A parameter near an end stays near it when it is cut off to the unit interval. -/
theorem projIcc_near {η t : ℝ} (hη : 0 < η) (ht : t ≤ η ∨ 1 - η ≤ t) :
    (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ≤ η ∨ 1 - η ≤ (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) := by
  rw [coe_projIcc]
  exact ht.imp (fun h => max_le hη.le ((min_le_right _ _).trans h))
    fun h => (le_min (by linarith) h).trans (le_max_right _ _)

/-- **Vertical continuation.**  A smooth family of arcs in a thickened surface that are vertical
near their ends, continued by vertical lines, is smooth. -/
theorem contMDiff_continued [IsManifold I ∞ S] {Ψ : ℝ × ℝ → S × unitInterval}
    (hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (Canon.surfaceCylinderModel I) ∞ Ψ (univ ×ˢ Icc 0 1)) {p : S}
    {η : ℝ} (hη : 0 < η)
    (hs : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η ∨ 1 - η ≤ t → Ψ (u, t) = cylinderPoint p t) :
    (ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => (Ψ (q.1, projIcc 0 1 zero_le_one q.2)).1) ∧
      ContDiff ℝ ∞ fun q : ℝ × ℝ => ((Ψ (q.1, projIcc 0 1 zero_le_one q.2)).2 : ℝ) +
        (q.2 - projIcc (0 : ℝ) 1 zero_le_one q.2) := by
  obtain ⟨h1, h2⟩ := Canon.SurfaceStringLink.contMDiffOn_cylinder_iff.1 hΨ
  have key : ∀ q : ℝ × ℝ, (∀ᶠ q' in 𝓝 q, q'.2 ≤ η ∨ 1 - η ≤ q'.2) ∨ q.2 ∈ Ioo (0 : ℝ) 1 := by
    intro q
    rcases lt_or_ge q.2 η with h | h
    · exact .inl ((continuous_snd.continuousAt.eventually (gt_mem_nhds h)).mono
        fun _ h => .inl h.le)
    rcases lt_or_ge (1 - η) q.2 with h' | h'
    · exact .inl ((continuous_snd.continuousAt.eventually (lt_mem_nhds h')).mono
        fun _ h => .inr h.le)
    · exact .inr ⟨by linarith, by linarith⟩
  have hcol : ∀ q : ℝ × ℝ, q.2 ≤ η ∨ 1 - η ≤ q.2 → Ψ (q.1, projIcc 0 1 zero_le_one q.2) =
      cylinderPoint p (projIcc (0 : ℝ) 1 zero_le_one q.2) := fun q hq =>
    hs _ _ (projIcc 0 1 zero_le_one q.2).2 (projIcc_near hη hq)
  have hin : ∀ {q : ℝ × ℝ}, q.2 ∈ Ioo (0 : ℝ) 1 → univ ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝 q := fun {q} hq =>
    prod_mem_nhds univ_mem (Icc_mem_nhds hq.1 hq.2)
  have hproj : ∀ {q : ℝ × ℝ}, q.2 ∈ Ioo (0 : ℝ) 1 → ∀ᶠ q' in 𝓝 q,
      (projIcc (0 : ℝ) 1 zero_le_one q'.2 : ℝ) = q'.2 := fun {q} hq =>
    (eventually_of_mem (hin hq) fun q' hq' => by rw [projIcc_of_mem _ hq'.2])
  refine ⟨fun q => ?_, contDiff_iff_contDiffAt.2 fun q => ?_⟩ <;> rcases key q with hq | hq
  · exact contMDiffAt_const (c := p) |>.congr_of_eventuallyEq
      (hq.mono fun q' hq' => congrArg Prod.fst (hcol q' hq'))
  · exact (h1.contMDiffAt (hin hq)).congr_of_eventuallyEq
      ((hproj hq).mono fun q' hq' => by simp only [hq'])
  · refine contDiffAt_snd.congr_of_eventuallyEq (hq.mono fun q' hq' => ?_)
    simp only [hcol q' hq', cylinderPoint_height _ (projIcc (0 : ℝ) 1 zero_le_one q'.2).2]
    ring
  · exact (h2.contDiffAt (hin hq)).congr_of_eventuallyEq
      ((hproj hq).mono fun q' hq' => by simp only [hq', sub_self, add_zero])

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- In the collar the continued arcs are vertical. -/
theorem continued_of_collar {Ψ : ℝ × ℝ → S × unitInterval} {p : S} {η : ℝ} (hη : 0 < η)
    (hs : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η ∨ 1 - η ≤ t → Ψ (u, t) = cylinderPoint p t) (u : ℝ)
    {t : ℝ} (ht : t ≤ η ∨ 1 - η ≤ t) : (Ψ (u, projIcc 0 1 zero_le_one t)).1 = p ∧
      ((Ψ (u, projIcc 0 1 zero_le_one t)).2 : ℝ) +
        (t - projIcc (0 : ℝ) 1 zero_le_one t) = t := by
  rw [hs u _ (projIcc 0 1 zero_le_one t).2 (projIcc_near hη ht),
    cylinderPoint_height _ (projIcc (0 : ℝ) 1 zero_le_one t).2]
  exact ⟨rfl, by ring⟩

variable [IsManifold I ∞ S] [T2Space S] {x : Fin n ↪ I.interior S}
  {Ψ : Fin n → ℝ × ℝ → S × unitInterval} {η : ℝ}

/-- The string links of a family that are straight near their ends, continued by vertical lines,
are in vertical position. -/
theorem isVerticalStringLink_continued (hΨ : IsLinkFamily I (fun i => (x i : S)) Ψ) (hη : 0 < η)
    (hs : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η ∨ 1 - η ≤ t →
      Ψ i (u, t) = cylinderPoint (x i : S) t) (u : ℝ) :
    Clasper.IsVerticalStringLink I x (fun i t => (Ψ i (u, projIcc 0 1 zero_le_one t)).1)
      fun i t => ((Ψ i (u, projIcc 0 1 zero_le_one t)).2 : ℝ) +
        (t - projIcc (0 : ℝ) 1 zero_le_one t) := by
  have P := hΨ.profile (fun i => (x i).2) u
  have hsm := fun i => contMDiff_continued (hΨ.smooth i) hη (hs i)
  have hu : ContDiff ℝ ∞ fun t : ℝ => (u, t) := by fun_prop
  have hin : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
    fun ht => by rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  refine ⟨fun i => (hsm i).1.comp hu.contMDiff, fun i => (hsm i).2.comp hu,
    ⟨η, hη, fun i t ht => continued_of_collar hη (hs i) u ht⟩,
    fun i t => P.shadow_interior i _ (projIcc 0 1 zero_le_one t).2, fun i t h0 h1 => ?_,
    fun i t => ?_, fun i j t t' he he' => ?_⟩
  · simp only [hin ⟨h0, h1⟩, sub_self, add_zero]
    exact P.height_mem i t ⟨h0, h1⟩
  · by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have hev : ∀ᶠ s in 𝓝 t, (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s :=
        eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hin hs
      have hI := Icc_mem_nhds ht.1 ht.2
      refine (P.velocity i t (Ioo_subset_Icc_self ht)).symm.imp (fun h h0 => h ?_) fun h h0 => h ?_
      · rw [mfderivWithin_of_mem_nhds hI]
        have he : (fun s => (Ψ i (u, projIcc 0 1 zero_le_one s)).1) =ᶠ[𝓝 t]
            fun s => (Ψ i (u, s)).1 := hev.mono fun s hs => by simp only [hs]
        rw [← he.mfderiv_eq, h0]
        rfl
      · rw [derivWithin_of_mem_nhds hI]
        have he : (fun s => ((Ψ i (u, projIcc 0 1 zero_le_one s)).2 : ℝ) +
            (s - projIcc (0 : ℝ) 1 zero_le_one s)) =ᶠ[𝓝 t] fun s => ((Ψ i (u, s)).2 : ℝ) :=
          hev.mono fun s hs => by simp only [hs, sub_self, add_zero]
        exact he.deriv_eq.symm.trans h0
    · refine .inr ?_
      have hev : ∀ᶠ s in 𝓝 t, s ≤ η ∨ 1 - η ≤ s := by
        rcases not_and_or.1 ht with h | h
        · exact (gt_mem_nhds (by linarith : t < η)).mono fun s hs => .inl (le_of_lt hs)
        · exact (lt_mem_nhds (by linarith : 1 - η < t)).mono fun s hs => .inr (le_of_lt hs)
      have he : (fun s => ((Ψ i (u, projIcc 0 1 zero_le_one s)).2 : ℝ) +
          (s - projIcc (0 : ℝ) 1 zero_le_one s)) =ᶠ[𝓝 t] fun s => s :=
        hev.mono fun s hs' => (continued_of_collar hη (hs i) u hs').2
      rw [he.deriv_eq, deriv_id'']
      exact one_ne_zero
  · have key : ∀ (k : Fin n) (t : ℝ),
        (t < 0 ∧ (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = 0 ∧
          ((Ψ k (u, projIcc 0 1 zero_le_one t)).2 : ℝ) = 0) ∨
        (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t ∨
        (1 < t ∧ (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = 1 ∧
          ((Ψ k (u, projIcc 0 1 zero_le_one t)).2 : ℝ) = 1) := fun k t => by
      rcases lt_or_ge t 0 with h | h
      · exact .inl ⟨h, by simp [projIcc_of_le_left _ h.le],
          by simp [projIcc_of_le_left _ h.le, hΨ.start]⟩
      rcases lt_or_ge 1 t with h' | h'
      · exact .inr (.inr ⟨h', by simp [projIcc_of_right_le _ h'.le],
          by simp [projIcc_of_right_le _ h'.le, hΨ.finish]⟩)
      · exact .inr (.inl (by rw [projIcc_of_mem _ ⟨h, h'⟩]))
    have hi := (Ψ i (u, projIcc 0 1 zero_le_one t)).2.2
    have hj := (Ψ j (u, projIcc 0 1 zero_le_one t')).2.2
    have hd : t - projIcc (0 : ℝ) 1 zero_le_one t = t' - projIcc (0 : ℝ) 1 zero_le_one t' := by
      rcases key i t with ⟨a1, a2, a3⟩ | a1 | ⟨a1, a2, a3⟩ <;>
        rcases key j t' with ⟨b1, b2, b3⟩ | b1 | ⟨b1, b2, b3⟩ <;>
        linarith [hi.1, hi.2, hj.1, hj.2]
    obtain ⟨rfl, h⟩ := P.injective i j _ (projIcc 0 1 zero_le_one t).2 _
      (projIcc 0 1 zero_le_one t').2 he (by linarith)
    exact ⟨rfl, by linarith⟩

/-- The string links of a family that are straight near their ends, continued by vertical
lines. -/
def verticalFamily (hΨ : IsLinkFamily I (fun i => (x i : S)) Ψ) (hη : 0 < η)
    (hs : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η ∨ 1 - η ≤ t →
      Ψ i (u, t) = cylinderPoint (x i : S) t) (u : ℝ) : VerticalStringLink I x :=
  ⟨(_, _), isVerticalStringLink_continued hΨ hη hs u⟩

/-- The continued string links form an isotopy. -/
theorem isIsotopy_verticalFamily (hΨ : IsLinkFamily I (fun i => (x i : S)) Ψ) (hη : 0 < η)
    (hs : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η ∨ 1 - η ≤ t →
      Ψ i (u, t) = cylinderPoint (x i : S) t) :
    VerticalStringLink.IsIsotopy (verticalFamily hΨ hη hs) :=
  ⟨⟨η, hη, fun u i _ ht => continued_of_collar hη (hs i) u ht⟩,
    fun i => (contMDiff_continued (hΨ.smooth i) hη (hs i)).1,
    fun i => (contMDiff_continued (hΨ.smooth i) hη (hs i)).2⟩

/-- The arcs of the continued string links are those of the family. -/
theorem verticalFamily_arc (hΨ : IsLinkFamily I (fun i => (x i : S)) Ψ) (hη : 0 < η)
    (hs : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η ∨ 1 - η ≤ t →
      Ψ i (u, t) = cylinderPoint (x i : S) t) (u : ℝ) (i : Fin n) (t : unitInterval) :
    (verticalFamily hΨ hη hs u).toStringLink.arc i t = Ψ i (u, t) := by
  have h : (projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) : ℝ) = t := by rw [projIcc_val]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (Ψ i (u, projIcc (0 : ℝ) 1 zero_le_one (t : ℝ))).1 = _
    rw [h]
  · rw [VerticalStringLink.coe_toStringLink_arc_snd]
    show ((Ψ i (u, projIcc (0 : ℝ) 1 zero_le_one (t : ℝ))).2 : ℝ) +
      ((t : ℝ) - projIcc (0 : ℝ) 1 zero_le_one (t : ℝ)) = _
    rw [h, sub_self, add_zero]

variable (I S) in
/-- The thickened surface over the product model and over the model on space. -/
def spaceModel : (S × unitInterval) ≃ₘ^∞⟮I.prod (𝓡∂ 1), Canon.surfaceCylinderModel I⟯
    (S × unitInterval) :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv (I.prod (𝓡∂ 1)) (S × unitInterval)
    Canon.planeLineEquiv

/-- The product orientation of a thickened surface over the model on space. -/
def spaceOrientation (o : Manifold.Orientation I S) :
    Manifold.Orientation (Canon.surfaceCylinderModel I) (S × unitInterval) :=
  .ofOther ((o.prod (.icc 0 1)).toOther.comap (spaceModel I S).symm
    ((spaceModel I S).symm.contMDiff.of_le (by simp))
    fun q => ((spaceModel I S).symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)

omit [T2Space S] in
/-- The change of the model preserves the orientation. -/
theorem preserves_spaceModel_symm (o : Manifold.Orientation I S) :
    (spaceOrientation o).Preserves (o.prod (.icc 0 1)) (spaceModel I S).symm :=
  ((spaceOrientation o).preserves_toOther_iff _ _).1
    ((o.prod (.icc 0 1)).toOther.isOrientationPreserving_comap (spaceModel I S).symm
      ((spaceModel I S).symm.contMDiff.of_le (by simp))
      fun q => ((spaceModel I S).symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)

omit [T2Space S] in
/-- The change of the model preserves the orientation. -/
theorem preserves_spaceModel (o : Manifold.Orientation I S) :
    (o.prod (.icc 0 1)).Preserves (spaceOrientation o) (spaceModel I S) :=
  (preserves_spaceModel_symm o).diffeomorph_symm

variable {y : Fin n → S}

/-- A string link in a thickened surface over the model on space. -/
def spaceLink (γ : StringLink I y) : CylinderLink I y :=
  γ.mapDiffeomorph (spaceModel I S) fun _ => rfl

/-- The arcs of a string link do not depend on the model. -/
@[simp] theorem spaceLink_arc (γ : StringLink I y) (i : Fin n) (t : unitInterval) :
    (spaceLink γ).arc i t = γ.arc i t := rfl

/-- Equivalence of string links does not depend on the model. -/
theorem equivalent_spaceLink_iff {γ γ' : StringLink I y} :
    (spaceLink γ).Equivalent (spaceLink γ') ↔ γ.Equivalent γ' := by
  refine ⟨fun h => ?_, fun h => h.mapDiffeomorph _ _⟩
  exact h.mapDiffeomorph (spaceModel I S).symm fun _ => rfl

/-- Isotopic string links in vertical position are ambient isotopic. -/
theorem equivalent_of_isotopic {γ γ' : VerticalStringLink I x} (h : γ.Isotopic γ') :
    γ.toStringLink.Equivalent γ'.toStringLink := by
  obtain ⟨Γ, ⟨⟨ε, hε, hc⟩, hs, hh⟩, rfl, rfl⟩ := h
  rw [← equivalent_spaceLink_iff]
  have hx : ∀ i, I.IsInteriorPoint (x i : S) := fun i => (x i).2
  have harc : ∀ u i, (fun t => cylinderPoint ((Γ u).strand i t) ((Γ u).height i t)) =
      (spaceLink (Γ u).toStringLink).toSurface.arcs i := fun u i => by
    funext t
    show _ = ((Γ u).strand i (projIcc (0 : ℝ) 1 zero_le_one t),
      projIcc 0 1 zero_le_one ((Γ u).height i (projIcc (0 : ℝ) 1 zero_le_one t)))
    rcases lt_or_ge t 0 with h | h
    · rw [projIcc_of_le_left _ h.le]
      simp [cylinderPoint, (Γ u).strand_of_nonpos i h.le, (Γ u).height_of_nonpos i h.le,
        (Γ u).strand_of_nonpos i le_rfl, (Γ u).height_of_nonpos i le_rfl, projIcc_of_le_left _ h.le]
    rcases lt_or_ge 1 t with h' | h'
    · rw [projIcc_of_right_le _ h'.le]
      simp [cylinderPoint, (Γ u).strand_of_one_le i h'.le, (Γ u).height_of_one_le i h'.le,
        (Γ u).strand_of_one_le i le_rfl, (Γ u).height_of_one_le i le_rfl,
        projIcc_of_right_le _ h'.le]
    · rw [projIcc_of_mem _ ⟨h, h'⟩]
      rfl
  refine CylinderLink.equivalent_of_straightJoined hx
    ⟨fun i q => cylinderPoint ((Γ q.1).strand i q.2) ((Γ q.1).height i q.2), min ε (1 / 2),
      ⟨fun i => ?_, fun u => ?_, fun i u => ?_, fun i u => ?_⟩, lt_min hε one_half_pos,
      min_le_right _ _, fun u => ⟨fun i t ht => ?_, fun i t ht => ?_⟩, fun i t _ => ?_⟩
  · exact Canon.SurfaceStringLink.contMDiffOn_cylinderPoint (hs i).contMDiffOn (hh i).contDiffOn
      fun q hq => (Γ q.1).height_mem_Icc i hq.2
  · have := (spaceLink (Γ u).toStringLink).toSurface.toProperLink.isProperLinkFamily
    convert this using 2
    exact harc u _
  · exact (congrFun (harc u i) 0).trans ((spaceLink (Γ u).toStringLink).toSurface.arc_zero i)
  · exact (congrFun (harc u i) 1).trans ((spaceLink (Γ u).toStringLink).toSurface.arc_one i)
  · obtain ⟨h1, h2⟩ := hc u i t (.inl (ht.2.trans (min_le_left _ _)))
    simp only [h1, h2]
  · obtain ⟨h1, h2⟩ := hc u i t (.inr (by linarith [ht.1, min_le_left ε (1 / 2)]))
    simp only [h1, h2]
  · exact ⟨congrFun (harc 0 i) t, congrFun (harc 1 i) t⟩

/-- **Ambient isotopic string links in vertical position are isotopic** through such string
links. -/
theorem isotopic_of_equivalent {γ γ' : VerticalStringLink I x}
    (h : γ.toStringLink.Equivalent γ'.toStringLink) : γ.Isotopic γ' := by
  have hx : ∀ i, I.IsInteriorPoint (x i : S) := fun i => (x i).2
  have harc : ∀ (δ : VerticalStringLink I x) i, ∀ t ∈ Icc (0 : ℝ) 1,
      (spaceLink δ.toStringLink).toSurface.arcs i t =
        cylinderPoint (δ.strand i t) (δ.height i t) := fun δ i t ht => by
    show (δ.strand i (projIcc (0 : ℝ) 1 zero_le_one t),
      projIcc 0 1 zero_le_one (δ.height i (projIcc (0 : ℝ) 1 zero_le_one t))) = _
    rw [projIcc_of_mem _ ht]
    rfl
  obtain ⟨ε, hε, -, hc⟩ := γ.exists_collar
  obtain ⟨ε', hε', -, hc'⟩ := γ'.exists_collar
  set η := min (min ε ε') (1 / 2)
  have h1 : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : η ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Ψ, μ, hΨ, hμ, hμ2, hs, he⟩ := Canon.SurfaceStringLink.straightJoined_of_joined hx
    (fun i j e => x.injective (Subtype.ext e))
    (Canon.SurfaceStringLink.joined_of_isIsotopic
      (CylinderLink.isIsotopic_toSurface (equivalent_spaceLink_iff.2 h)))
    (lt_min (lt_min hε hε') one_half_pos) h3
    (fun i t ht => by
      obtain ⟨e1, e2⟩ := hc i t (.inl (ht.2.trans h1))
      rw [harc γ i t ⟨ht.1, by linarith [ht.2]⟩, e1, e2])
    (fun i t ht => by
      obtain ⟨e1, e2⟩ := hc i t (.inr (by linarith [ht.1]))
      rw [harc γ i t ⟨by linarith [ht.1], ht.2⟩, e1, e2])
    (fun i t ht => by
      obtain ⟨e1, e2⟩ := hc' i t (.inl (ht.2.trans h2))
      rw [harc γ' i t ⟨ht.1, by linarith [ht.2]⟩, e1, e2])
    fun i t ht => by
      obtain ⟨e1, e2⟩ := hc' i t (.inr (by linarith [ht.1]))
      rw [harc γ' i t ⟨by linarith [ht.1], ht.2⟩, e1, e2]
  have hs' : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ μ ∨ 1 - μ ≤ t →
      Ψ i (u, t) = cylinderPoint (x i : S) t := fun i u t ht h =>
    h.elim (fun h => (hs u).1 i t ⟨ht.1, h⟩) fun h => (hs u).2 i t ⟨h, ht.2⟩
  have hend : ∀ (δ : VerticalStringLink I x) (u : ℝ),
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (u, t) = (spaceLink δ.toStringLink).toSurface.arcs i t) →
      verticalFamily hΨ hμ hs' u = δ := fun δ u hu => by
    have hp : ∀ i t, (Ψ i (u, projIcc (0 : ℝ) 1 zero_le_one t)) =
        cylinderPoint (δ.strand i (projIcc (0 : ℝ) 1 zero_le_one t))
          (δ.height i (projIcc (0 : ℝ) 1 zero_le_one t)) := fun i t => by
      rw [hu i _ (projIcc 0 1 zero_le_one t).2, harc δ i _ (projIcc 0 1 zero_le_one t).2]
    have hq : ∀ i t, δ.strand i (projIcc (0 : ℝ) 1 zero_le_one t) = δ.strand i t ∧
        δ.height i (projIcc (0 : ℝ) 1 zero_le_one t) +
          (t - projIcc (0 : ℝ) 1 zero_le_one t) = δ.height i t := fun i t => by
      rcases lt_or_ge t 0 with h | h
      · simp [projIcc_of_le_left _ h.le, δ.strand_of_nonpos i h.le, δ.height_of_nonpos i h.le,
          δ.strand_of_nonpos i le_rfl, δ.height_of_nonpos i le_rfl]
      rcases lt_or_ge 1 t with h' | h'
      · simp [projIcc_of_right_le _ h'.le, δ.strand_of_one_le i h'.le, δ.height_of_one_le i h'.le,
          δ.strand_of_one_le i le_rfl, δ.height_of_one_le i le_rfl]
      · simp [projIcc_of_mem _ ⟨h, h'⟩]
    refine VerticalStringLink.ext (fun i t => ?_) fun i t => ?_
    · exact (congrArg Prod.fst (hp i t)).trans (hq i t).1
    · refine Eq.trans ?_ (hq i t).2
      show ((Ψ i (u, projIcc (0 : ℝ) 1 zero_le_one t)).2 : ℝ) + _ = _
      rw [hp i t, cylinderPoint_height _ (δ.height_mem_Icc i (projIcc 0 1 zero_le_one t).2)]
  exact ⟨_, isIsotopy_verticalFamily hΨ hμ hs', hend γ 0 fun i t ht => (he i t ht).1,
    hend γ' 1 fun i t ht => (he i t ht).2⟩

/-- **Isotopy in vertical position is ambient isotopy.** -/
theorem isotopic_iff_equivalent {γ γ' : VerticalStringLink I x} :
    γ.Isotopic γ' ↔ γ.toStringLink.Equivalent γ'.toStringLink :=
  ⟨equivalent_of_isotopic, isotopic_of_equivalent⟩

/-- **Every string link has a vertical position.** -/
theorem exists_equivalent_toStringLink (γ : StringLink I fun i => (x i : S)) :
    ∃ γ' : VerticalStringLink I x, γ.Equivalent γ'.toStringLink := by
  have hx : ∀ i, I.IsInteriorPoint (x i : S) := fun i => (x i).2
  obtain ⟨g, hg, he⟩ := CylinderLink.exists_equivalent_straight hx
    (fun i j e => x.injective (Subtype.ext e)) (spaceLink γ)
  obtain ⟨η, hη, -, hb, ht⟩ :=
    Canon.SurfaceStringLink.exists_straight_of_isStraightNearEnds (γ := g.arcs) hg
  refine ⟨verticalFamily (Canon.SurfaceStringLink.isLinkFamily_const g) hη
    (fun i u t ht' h => h.elim (fun h => hb i t ⟨ht'.1, h⟩) fun h => ht i t ⟨h, ht'.2⟩) 0, ?_⟩
  rw [← equivalent_spaceLink_iff]
  refine he.trans (CylinderLink.equivalent_of_range_eq fun i => congrArg range (funext fun t => ?_))
  rw [spaceLink_arc, verticalFamily_arc]
  rfl

end Links5
