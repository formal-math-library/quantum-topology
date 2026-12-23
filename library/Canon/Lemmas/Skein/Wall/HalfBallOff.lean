/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StatedInsertion
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.Wall.AmbientBridge
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.HalfDiscSqueeze
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# The half-ball of a picture at the boundary is moved off the wall

The boundary relations of the stated skein module (a trivial arc at the boundary, an exchange of
states) are drawn in the image of the standard half-ball under a chart `ψ` at the boundary and a
change of heights.  A wall curve `W` is closed and does not meet the boundary, so in the chart it
stays at a positive distance `d` from the boundary side of the standard half-disc.  This file
moves the members of such a picture, by one ambient isotopy of the thickened surface, to the
members of a picture of the same kind whose half-ball does not meet the wall `W × ℝ`.

The ambient isotopy is the squeeze of the half-disc towards the boundary
(`Skein.squeezeFlow`), implanted in the surface through the chart (`Manifold.implantOn`) and
extended by the identity of the heights.  Its end carries the image under `ψ` of the compressed
half-plane (`Skein.halfDiscCompress`) to the image of the half-plane under the new chart
`ψ' = ψ ∘ squeeze ∘ compress`, whose standard half-disc lies in the strip `x₀ < d`.  The standard
pictures are invariant under the compression, which fixes the points with coordinates at most
`2` in absolute value; the boundary points, in particular the ends, do not move.

## Main statements

* `Skein.IsOrientedHalfDisc.exists_isInteriorDiffeotopy_squeeze`: the squeeze as an interior
  diffeotopy of the surface.
* `Skein.IsInteriorDiffeotopy.prodMap_id`: an interior diffeotopy of the surface, extended by
  the identity of the heights, is an interior diffeotopy of the thickened surface.
* `Skein.IsOrientedHalfDisc.exists_off_wall`: the chart off the wall and the ambient isotopy.
* `Skein.StatedTangle.IsTrivialArcUnion.exists_isTrivialArcUnionOff`: a union with a trivial
  arc at the boundary is isotopic, member by member, to one off the wall.
* `Skein.StatedTangle.IsStateExchange.exists_isStateExchangeOff`: an exchange of states at the
  boundary is isotopic, member by member, to one off the wall.
-/

open Set Filter Topology Function
open scoped ContDiff Manifold

noncomputable section

namespace Skein

/-! ### The standard pictures and the compression of the half-plane -/

/-- The compression of the line takes a value `s` with `|s| ≤ 2` only at `s`. -/
theorem scaledCompress_eq_iff {s : ℝ} (hs : |s| ≤ 2) (t : ℝ) :
    scaledCompress 0 (2 / 3) 1 t = s ↔ t = s := by
  have h : scaledCompress 0 (2 / 3) 1 s = s :=
    scaledCompress_of_abs_le (by norm_num) one_pos (by rw [sub_zero]; linarith)
  constructor
  · intro h'
    exact (strictMono_scaledCompress (by norm_num) one_pos).injective (h'.trans h.symm)
  · rintro rfl
    exact h

/-- The compression of the line keeps the points with `|t| > 2` among them. -/
theorem two_lt_abs_scaledCompress {t : ℝ} (ht : 2 < |t|) :
    2 < |scaledCompress 0 (2 / 3) 1 t| := by
  have hmono := strictMono_scaledCompress (m := 0) (w := 2 / 3) (ε := 1) (by norm_num) one_pos
  have h2 : scaledCompress 0 (2 / 3) 1 2 = 2 := (scaledCompress_eq_iff (by norm_num) 2).2 rfl
  have h2' : scaledCompress 0 (2 / 3) 1 (-2) = -2 :=
    (scaledCompress_eq_iff (by norm_num) (-2)).2 rfl
  rcases lt_abs.1 ht with h | h
  · have := hmono h
    rw [h2] at this
    exact lt_abs.2 (Or.inl this)
  · have := hmono (show t < -2 by linarith)
    rw [h2'] at this
    exact lt_abs.2 (Or.inr (by linarith))

/-- The compression of the half-plane does not change the value of the smooth step at `b - x₀`,
for `b ≤ 2`. -/
theorem smoothTransition_sub_halfDiscCompress (x : EuclideanHalfSpace 2) {b : ℝ} (hb : b ≤ 2) :
    Real.smoothTransition (b - (halfDiscCompress x).val 0) =
      Real.smoothTransition (b - x.val 0) := by
  have hx : (0 : ℝ) ≤ x.val 0 := x.2
  rw [halfDiscCompress_val]
  rcases le_or_gt (x.val 0) 2 with h | h
  · rw [(scaledCompress_eq_iff (by rw [abs_of_nonneg hx]; exact h) _).2 rfl]
  · have h1 := two_lt_abs_scaledCompress (t := x.val 0) (by rw [abs_of_nonneg hx]; exact h)
    have h2 : 0 ≤ scaledCompress 0 (2 / 3) 1 (x.val 0) := by
      have := (strictMono_scaledCompress (m := 0) (w := 2 / 3) (ε := 1) (by norm_num)
        one_pos).monotone hx
      rwa [(scaledCompress_eq_iff (by norm_num) 0).2 rfl] at this
    rw [abs_of_nonneg h2] at h1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- The standard strands are invariant under the compression of the half-plane. -/
theorem halfDiscCompress_mem_endStrands_iff (x : EuclideanHalfSpace 2) (h : ℝ) :
    (halfDiscCompress x, h) ∈ endStrands ↔ (x, h) ∈ endStrands := by
  show ((halfDiscCompress x).val 1 = -1 ∧
      |h - Real.smoothTransition (1 - (halfDiscCompress x).val 0)| ≤ 1 / 4) ∨
        ((halfDiscCompress x).val 1 = 1 ∧ |h| ≤ 1 / 4) ↔
    (x.val 1 = -1 ∧ |h - Real.smoothTransition (1 - x.val 0)| ≤ 1 / 4) ∨
      (x.val 1 = 1 ∧ |h| ≤ 1 / 4)
  rw [smoothTransition_sub_halfDiscCompress x (by norm_num), halfDiscCompress_val x 1,
    scaledCompress_eq_iff (by norm_num), scaledCompress_eq_iff (by norm_num)]

/-- The standard cap is invariant under the compression of the half-plane. -/
theorem halfDiscCompress_mem_endCap_iff (x : EuclideanHalfSpace 2) (h : ℝ) :
    (halfDiscCompress x, h) ∈ endCap ↔ (x, h) ∈ endCap := by
  show ((halfDiscCompress x).val 1 * (halfDiscCompress x).val 1 +
      2 * Real.smoothTransition (2 - (halfDiscCompress x).val 0) = 1 ∧ |h| ≤ 1 / 4) ↔
    (x.val 1 * x.val 1 + 2 * Real.smoothTransition (2 - x.val 0) = 1 ∧ |h| ≤ 1 / 4)
  rw [smoothTransition_sub_halfDiscCompress x le_rfl]
  have hs := Real.smoothTransition.nonneg (2 - x.val 0)
  rcases le_or_gt |x.val 1| 2 with h1 | h1
  · rw [halfDiscCompress_val x 1, (scaledCompress_eq_iff h1 _).2 rfl]
  · have h2 := two_lt_abs_scaledCompress h1
    rw [← halfDiscCompress_val x 1] at h2
    refine iff_of_false (fun h' => ?_) (fun h' => ?_)
    · nlinarith [h'.1, abs_mul_abs_self ((halfDiscCompress x).val 1),
        abs_nonneg ((halfDiscCompress x).val 1)]
    · nlinarith [h'.1, abs_mul_abs_self (x.val 1), abs_nonneg (x.val 1)]

/-- Outside the image of the standard half-disc under the compression of the half-plane, the
standard strands and the standard cap coincide. -/
theorem mem_endStrands_iff_mem_endCap_of_notMem {x : EuclideanHalfSpace 2}
    (hx : x ∉ halfDiscCompress '' standardHalfDisc) (h : ℝ) :
    (x, h) ∈ endStrands ↔ (x, h) ∈ endCap := by
  have hx0 : (0 : ℝ) ≤ x.val 0 := x.2
  have hcase : 2 < x.val 0 ∨ 2 < |x.val 1| := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have h2 : ∀ k, |x.val k| ≤ 2 :=
      Fin.forall_fin_two.2 ⟨by rw [abs_of_nonneg hx0]; exact hcon.1, hcon.2⟩
    exact hx ⟨x, fun k => (h2 k).trans (by norm_num), halfDiscCompress_of_abs_le h2⟩
  show (x.val 1 = -1 ∧ |h - Real.smoothTransition (1 - x.val 0)| ≤ 1 / 4) ∨
      (x.val 1 = 1 ∧ |h| ≤ 1 / 4) ↔
    (x.val 1 * x.val 1 + 2 * Real.smoothTransition (2 - x.val 0) = 1 ∧ |h| ≤ 1 / 4)
  rcases hcase with h0 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_zero, add_zero,
      mul_self_eq_one_iff]
    tauto
  · have hs := Real.smoothTransition.nonneg (2 - x.val 0)
    refine iff_of_false (fun h' => ?_) (fun h' => ?_)
    · rcases h' with h' | h'
      · rw [h'.1] at h1
        norm_num at h1
      · rw [h'.1] at h1
        norm_num at h1
    · nlinarith [h'.1, abs_mul_abs_self (x.val 1), abs_nonneg (x.val 1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### The squeeze as an ambient move of the surface -/

/-- An oriented chart at the boundary, read on the plane, is a local diffeomorphism at the
points of the open half-plane `z₀ > 0`. -/
theorem IsOrientedHalfDisc.isLocalDiffeomorphAt_comp_symm {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 < z 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ (ψ ∘ (𝓡∂ 2).symm) z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} :=
    isOpen_lt continuous_const (contDiff_euclideanCoord 0).continuous
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} ⊆ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact fun y (hy : 0 < y 0) => show 0 ≤ y 0 from hy.le
  have hsm : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0},
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ (ψ ∘ (𝓡∂ 2).symm) y := fun y hy =>
    hψ.1.contMDiffAt.comp y (((𝓡∂ 2).contMDiffOn_symm y (hsub hy)).contMDiffAt
      (mem_of_superset (hopen.mem_nhds hy) hsub))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hopen.mem_nhds hz) hsm) ?_
  -- the chart is its reading on the plane after the model
  set x : EuclideanHalfSpace 2 := (𝓡∂ 2).symm z with hx
  have hxz : (𝓡∂ 2) x = z := (𝓡∂ 2).right_inv (hsub hz)
  have hcomp : ψ = (ψ ∘ (𝓡∂ 2).symm) ∘ (𝓡∂ 2) := by
    funext y
    simp only [comp_apply, (𝓡∂ 2).left_inv]
  have hbij : Bijective (mfderiv (𝓡∂ 2) I ψ x) :=
    Surface.AnnulusExtension.bijective_mfderiv_of_preserves hψ.2.1 x
  have hq : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (ψ ∘ (𝓡∂ 2).symm) ((𝓡∂ 2) x) := by
    rw [hxz]
    exact (hsm z hz).mdifferentiableAt (by simp)
  have hmodel : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) x :=
    (𝓡∂ 2).mdifferentiableAt
  have hchain : mfderiv (𝓡∂ 2) I ψ x =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (ψ ∘ (𝓡∂ 2).symm) ((𝓡∂ 2) x)).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) x) := by
    conv_lhs => rw [hcomp]
    exact mfderiv_comp x hq hmodel
  rw [hxz] at hchain
  have hsurj : Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (ψ ∘ (𝓡∂ 2).symm) z) := by
    intro w
    obtain ⟨u, hu⟩ := hbij.2 w
    rw [hchain] at hu
    exact ⟨_, hu⟩
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ E :=
    (LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) I ψ x).toLinearMap hbij).finrank_eq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (ψ ∘ (𝓡∂ 2).symm) z).toLinearMap)).2 hsurj,
      hsurj⟩

/-- **The squeeze as an ambient move.**  For an oriented chart `ψ` at the boundary of a Hausdorff
surface and a scale `a > 0`, there is an interior diffeotopy of the surface whose end carries
the image under `ψ` of a point of the standard half-disc to the image of the squeezed point. -/
theorem IsOrientedHalfDisc.exists_isInteriorDiffeotopy_squeeze [T2Space S]
    {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    {a : ℝ} (ha : 0 < a) :
    ∃ J : ℝ → S → S, IsInteriorDiffeotopy I J ∧
      ∀ x ∈ standardHalfDisc, J 1 (ψ x) = ψ (halfDiscSqueeze a x) := by
  set q : EuclideanSpace ℝ (Fin 2) → S := ψ ∘ (𝓡∂ 2).symm with hq
  set W₀ : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ z 0 < 3 ∧ |z 1| < 3} with hW₀
  set C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | a ≤ z 0 ∧ z 0 ≤ 29 / 10 ∧ |z 1| ≤ 29 / 10} with hC
  have c0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
    (contDiff_euclideanCoord 0).continuous
  have c1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1 :=
    (contDiff_euclideanCoord 1).continuous
  have hWo : IsOpen W₀ :=
    (isOpen_lt continuous_const c0).inter
      ((isOpen_lt c0 continuous_const).inter (isOpen_lt c1.abs continuous_const))
  -- the points of the open rectangle are points of the standard half-disc
  have hsymm : ∀ z ∈ W₀, (𝓡∂ 2).symm z ∈ standardHalfDisc ∧ ((𝓡∂ 2).symm z).val = z := by
    intro z hz
    have hval : ((𝓡∂ 2).symm z).val = z := (𝓡∂ 2).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact show 0 ≤ z 0 from hz.1.le)
    refine ⟨?_, hval⟩
    show ∀ k, |((𝓡∂ 2).symm z).val k| ≤ 3
    rw [hval]
    exact Fin.forall_fin_two.2 ⟨abs_le.2 ⟨by linarith [hz.1], hz.2.1.le⟩, hz.2.2.le⟩
  have hinj : InjOn q W₀ := by
    intro z hz z' hz' h
    have h' := hψ.2.2.1 (hsymm z hz).1 (hsymm z' hz').1 h
    rw [← (hsymm z hz).2, ← (hsymm z' hz').2, h']
  have hCW : C ⊆ W₀ := fun z hz =>
    ⟨lt_of_lt_of_le ha hz.1, by linarith [hz.2.1], lt_of_le_of_lt hz.2.2 (by norm_num)⟩
  have hCc : IsCompact C := by
    have hcl : IsClosed C :=
      (isClosed_le continuous_const c0).inter
        ((isClosed_le c0 continuous_const).inter (isClosed_le c1.abs continuous_const))
    refine (TwoPunctures.isCompact_standardHalfDisc.image continuous_subtype_val).of_isClosed_subset
      hcl fun z hz => ?_
    exact ⟨_, (hsymm z (hCW hz)).1, (hsymm z (hCW hz)).2⟩
  have hJ : IsInteriorDiffeotopy I fun v => Manifold.implantOn q W₀ fun z => squeezeFlow a (v, z) :=
    isInteriorDiffeotopy_implantOn hWo (fun z hz => hψ.isLocalDiffeomorphAt_comp_symm hz.1) hinj
      hCc hCW (contDiff_squeezeFlow a) (fun v z hz => squeezeFlow_of_notMem ha v hz)
      (fun v z hz => squeezeFlow_mem ha v hz) (squeezeFlow_zero a)
      (fun v _ => injective_squeezeFlow ha v) (fun v _ z => isLocalDiffeomorphAt_squeezeFlow ha v z)
  refine ⟨_, hJ, fun x hx => ?_⟩
  by_cases hxW : x.val ∈ W₀
  · have e : ψ x = q x.val := by
      rw [hq, comp_apply]
      exact congrArg ψ ((𝓡∂ 2).left_inv x).symm
    rw [e, Manifold.implantOn_apply hinj _ hxW]
    rfl
  · rw [halfDiscSqueeze_of_notMem ha fun hmem => hxW (hCW hmem)]
    refine Manifold.implantOn_of_notMem _ ?_
    rintro ⟨z, hz, hzx⟩
    have h' := hψ.2.2.1 (hsymm z hz).1 hx hzx
    exact hxW (by rw [← h', (hsymm z hz).2]; exact hz)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- An interior diffeotopy of the surface, extended by the identity of the heights, is an
interior diffeotopy of the thickened surface. -/
theorem IsInteriorDiffeotopy.prodMap_id {J : ℝ → S → S} (hJ : IsInteriorDiffeotopy I J) :
    IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) fun v => Prod.map (J v) (id : ℝ → ℝ) := by
  refine ⟨?_, ?_, fun u hu => (hJ.injective u hu).prodMap injective_id, fun u hu p => ?_,
    fun u hu p hp => ?_⟩
  · exact (hJ.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  · show Prod.map (J 0) (id : ℝ → ℝ) = id
    rw [hJ.zero]
    exact Prod.map_id
  · rw [mfderiv_prodMap ((hJ.contMDiff_apply u).mdifferentiableAt (by simp)) mdifferentiableAt_id]
    exact (hJ.injective_mfderiv u hu p.1).prodMap
      ((mfderiv_id (I := 𝓘(ℝ, ℝ)) (x := p.2)).symm ▸ injective_id)
  · have hne : J u p.1 ≠ p.1 := fun h => hp (Prod.ext h rfl)
    obtain ⟨h1, h2⟩ := hJ.isInteriorPoint u hu p.1 hne
    have key : ∀ y : S × ℝ, I.IsInteriorPoint y.1 → (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint y := by
      intro y hy
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      exact (I.isInteriorPoint_iff_not_isBoundaryPoint y.1).1 hy
        (TangleStack.mem_boundary_prod_real_iff.1 hb)
    exact ⟨key p h1, key (Prod.map (J u) id p) h2⟩

/-! ### A chart at the boundary whose half-disc avoids the wall -/

omit [FiniteDimensional ℝ E] in
/-- A closed set which does not meet the boundary of the surface stays, in an oriented chart at
the boundary, at a positive distance from the boundary side of the standard half-disc. -/
theorem IsOrientedHalfDisc.exists_pos_forall_le {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {W : Set S} (hW : IsClosed W)
    (hWb : Disjoint W (I.boundary S)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ standardHalfDisc, ψ x ∈ W → d ≤ x.val 0 := by
  have hc : Continuous fun x : EuclideanHalfSpace 2 => x.val 0 :=
    (contDiff_euclideanCoord 0).continuous.comp continuous_subtype_val
  have hK : IsCompact (standardHalfDisc ∩ ψ ⁻¹' W) :=
    TwoPunctures.isCompact_standardHalfDisc.inter_right (hW.preimage hψ.1.continuous)
  rcases (standardHalfDisc ∩ ψ ⁻¹' W).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx hxW => absurd (show x ∈ standardHalfDisc ∩ ψ ⁻¹' W from ⟨hx, hxW⟩)
      (by rw [he]; exact notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    refine ⟨x₀.val 0, lt_of_le_of_ne x₀.2 fun h => ?_, fun x hx hxW => hmin ⟨hx, hxW⟩⟩
    exact Set.disjoint_left.1 hWb hx₀.2 ((hψ.2.2.2 x₀).2 h.symm)

/-- The coordinates of a compressed point of the half-plane are less than `8/3` in absolute
value. -/
theorem abs_halfDiscCompress_val_lt (x : EuclideanHalfSpace 2) (k : Fin 2) :
    |(halfDiscCompress x).val k| < 8 / 3 := by
  have h := abs_scaledCompress_sub_lt (m := 0) (w := 2 / 3) (ε := 1) (by norm_num) one_pos
    (x.val k)
  rw [halfDiscCompress_val]
  rw [sub_zero] at h
  exact lt_of_lt_of_le h (by norm_num)

/-- **A chart at the boundary off the wall.**  For an oriented chart `ψ` at the boundary of a
Hausdorff surface and a wall curve `W`, there are an oriented chart `ψ'` at the boundary whose
image does not meet `W`, and an interior diffeotopy of the thickened surface whose end carries,
height by height, the image under `ψ` of a compressed point of the half-plane to the image of
the point under `ψ'`.  The two charts agree at the boundary points `(0, x₁)` with `|x₁| ≤ 2`. -/
theorem IsOrientedHalfDisc.exists_off_wall [T2Space S] {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {W : Set S}
    (hW : IsWallCurve I W) :
    ∃ (ψ' : EuclideanHalfSpace 2 → S) (Φ : ℝ → S × ℝ → S × ℝ), IsOrientedHalfDisc o ψ' ∧
      IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ ∧ (∀ x, ψ' x ∉ W) ∧
      (∀ x h, Φ 1 (ψ (halfDiscCompress x), h) = (ψ' x, h)) ∧
      ∀ x : EuclideanHalfSpace 2, x.val 0 = 0 → |x.val 1| ≤ 2 → ψ' x = ψ x := by
  obtain ⟨d, hd, hdW⟩ := hψ.exists_pos_forall_le hW.isClosed hW.disjoint_boundary
  have ha : 0 < d / 2 := half_pos hd
  obtain ⟨J, hJ, hJψ⟩ := hψ.exists_isInteriorDiffeotopy_squeeze ha
  -- the squeezed compressed points lie in the standard half-disc, close to the boundary
  have hmem : ∀ x, halfDiscSqueeze (d / 2) (halfDiscCompress x) ∈ standardHalfDisc ∧
      (halfDiscSqueeze (d / 2) (halfDiscCompress x)).val 0 < d := by
    intro x
    have h0 := abs_halfDiscCompress_val_lt x 0
    have h1 := abs_halfDiscCompress_val_lt x 1
    have h2 := halfDiscSqueeze_val_zero_le ha (halfDiscCompress x)
    have h3 := (halfDiscSqueeze (d / 2) (halfDiscCompress x)).2
    have h4 : (halfDiscSqueeze (d / 2) (halfDiscCompress x)).val 0 <
        2 * (d / 2) := by
      rw [halfDiscSqueeze_val_zero ha (h1.le.trans (by norm_num))]
      exact squeezeFn_lt ha ((le_abs_self _).trans (h0.le.trans (by norm_num)))
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith [le_abs_self ((halfDiscCompress x).val 0)]⟩
    · rw [halfDiscSqueeze_val_one ha]
      exact h1.le.trans (by norm_num)
  refine ⟨ψ ∘ halfDiscSqueeze (d / 2) ∘ halfDiscCompress, fun v => Prod.map (J v) id,
    ⟨hψ.1.comp ((contMDiff_halfDiscSqueeze ha).comp contMDiff_halfDiscCompress), fun x => ?_,
      fun x _ y _ hxy => ?_, fun x => ?_⟩, hJ.prodMap_id, fun x hxW => ?_, fun x h => ?_,
    fun x h0 h1 => ?_⟩
  · exact (hψ.2.1 _).comp
      ((preserves_halfDiscSqueeze ha _).comp (preserves_halfDiscCompress x)
        ((contMDiff_halfDiscSqueeze ha).mdifferentiableAt (by simp))
        (contMDiff_halfDiscCompress.mdifferentiableAt (by simp)))
      (hψ.1.mdifferentiableAt (by simp))
      (((contMDiff_halfDiscSqueeze ha).comp contMDiff_halfDiscCompress).mdifferentiableAt
        (by simp))
  · exact injective_halfDiscCompress
      (injective_halfDiscSqueeze ha (hψ.2.2.1 (hmem x).1 (hmem y).1 hxy))
  · exact ((hψ.2.2.2 _).trans (halfDiscSqueeze_val_zero_eq_zero_iff ha _)).trans
      (halfDiscCompress_val_zero_eq_zero_iff x)
  · exact absurd (hdW _ (hmem x).1 hxW) (not_le.2 (hmem x).2)
  · show (J 1 (ψ (halfDiscCompress x)), h) = _
    rw [hJψ _ (halfDiscCompress_mem_standardHalfDisc x)]
    rfl
  · have hc : halfDiscCompress x = x :=
      halfDiscCompress_of_abs_le (Fin.forall_fin_two.2 ⟨by rw [h0]; norm_num, h1⟩)
    show ψ (halfDiscSqueeze (d / 2) (halfDiscCompress x)) = ψ x
    rw [hc, halfDiscSqueeze_of_notMem ha fun hmem => ?_]
    have h2 : d / 2 ≤ x.val 0 := hmem.1
    rw [h0] at h2
    exact absurd ha (not_lt.2 h2)

/-! ### The half-ball of a picture at the boundary is moved off the wall -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- If no boundary point of `B` separates two ends, then no boundary point of the image of `B`
under the end of an interior diffeotopy of the thickened surface does: the boundary points do
not move. -/
theorem NoEndBetween.image_diffeotopy {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ) {B : Set (S × ℝ)} {x : S}
    {V U : Set (S × ℝ)} (h : NoEndBetween I B x V U) : NoEndBetween I (Φ 1 '' B) x V U := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rintro _ ⟨y, hy, rfl⟩ hpb hcomp
  have hyb : y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    (hΦ.apply_mem_boundary_iff h11).1 (TangleStack.mem_boundary_prod_real_iff.2 hpb)
  rw [hΦ.apply_of_mem_boundary h11 hyb] at hpb hcomp ⊢
  exact h y hy hpb hcomp

namespace StatedTangle

/-- A union with a trivial arc at the boundary is isotopic, member by member, to one off the
wall. -/
theorem IsTrivialArcUnion.exists_isTrivialArcUnionOff [T2Space S]
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W) (μ ν : ℤˣ)
    {T T' : StatedSurfaceTangle I S} (h : IsTrivialArcUnion o μ ν T T') :
    ∃ T₁ T₁' : StatedSurfaceTangle I S, IsTrivialArcUnionOff o W μ ν T₁ T₁' ∧
      T.IsotopicB T₁ ∧ T'.IsotopicB T₁' := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hT', hst⟩ := h
  obtain ⟨ψ', Φ, hψ', hΦ, hoff, hΦψ, hfix⟩ := hψ.exists_off_wall hW
  obtain ⟨T₁, hi, hT₁, hs₁⟩ := StatedTangle.exists_isotopicB_image T hΦ
  obtain ⟨T₁', hi', hT₁', hs₁'⟩ := StatedTangle.exists_isotopicB_image T' hΦ
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ p, Prod.map ψ' f p = Φ 1 (Prod.map ψ f (halfDiscCompress p.1, p.2)) :=
    fun p => (hΦψ p.1 (f p.2)).symm
  have hup : Prod.map ψ' f '' upperEnd = Prod.map ψ f '' upperEnd :=
    image_congr fun p hp => Prod.ext (hfix p.1 hp.1 (by rw [hp.2.1]; norm_num)) rfl
  have hlow : Prod.map ψ' f '' lowerEnd = Prod.map ψ f '' lowerEnd :=
    image_congr fun p hp => Prod.ext (hfix p.1 hp.1 (by rw [hp.2.1]; norm_num)) rfl
  have h0 : ψ' 0 = ψ 0 := hfix 0 rfl (by
    show |(0 : ℝ)| ≤ 2
    norm_num)
  refine ⟨T₁, T₁', ⟨ψ', f, hψ', hf, ?_, ?_, ?_, ?_, ?_⟩, hi, hi'⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ hpW
    exact hoff p.1 hpW
  · rw [hT₁, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨y, hy, hyp⟩
    rw [key] at hyp
    have hy' := hΦ.injective 1 h11 hyp
    rw [hy'] at hy
    exact Set.disjoint_left.1 hdisj
      ⟨(halfDiscCompress p.1, p.2), ⟨halfDiscCompress_mem_standardHalfDisc _, hp.2⟩, rfl⟩ hy
  · rw [h0, hlow, hup, hT₁]
    exact hno.image_diffeotopy hΦ
  · rw [hT₁', hT', image_union, hT₁, image_image]
    congr 1
    refine image_congr fun p hp => ?_
    have hp1 : 4 * p.1.val 0 = 1 - p.1.val 1 ^ 2 := hp.1
    have hp0 : (0 : ℝ) ≤ p.1.val 0 := p.1.2
    have h2 : ∀ k, |p.1.val k| ≤ 2 :=
      Fin.forall_fin_two.2
        ⟨abs_le.2 ⟨by linarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
    rw [key, halfDiscCompress_of_abs_le h2]
  · rw [hs₁', hst, hs₁, hup, hlow]

/-- An exchange of states at the boundary is isotopic, member by member, to one off the
wall. -/
theorem IsStateExchange.exists_isStateExchangeOff [T2Space S]
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W) (μ ν : ℤˣ)
    {T₁ T₂ T₃ : StatedSurfaceTangle I S} (h : IsStateExchange o μ ν T₁ T₂ T₃) :
    ∃ T₁' T₂' T₃' : StatedSurfaceTangle I S, IsStateExchangeOff o W μ ν T₁' T₂' T₃' ∧
      T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃' := by
  obtain ⟨ψ, f, hψ, hf, h1, h3, hout, h2, hno, hs1, hs2⟩ := h
  obtain ⟨ψ', Φ, hψ', hΦ, hoff, hΦψ, hfix⟩ := hψ.exists_off_wall hW
  obtain ⟨T₁', hi₁, hT₁, hst₁⟩ := StatedTangle.exists_isotopicB_image T₁ hΦ
  obtain ⟨T₂', hi₂, hT₂, hst₂⟩ := StatedTangle.exists_isotopicB_image T₂ hΦ
  obtain ⟨T₃', hi₃, hT₃, hst₃⟩ := StatedTangle.exists_isotopicB_image T₃ hΦ
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦinj : Injective (Φ 1) := hΦ.injective 1 h11
  have key : ∀ p, Prod.map ψ' f p = Φ 1 (Prod.map ψ f (halfDiscCompress p.1, p.2)) :=
    fun p => (hΦψ p.1 (f p.2)).symm
  have hup : Prod.map ψ' f '' upperEnd = Prod.map ψ f '' upperEnd :=
    image_congr fun p hp => Prod.ext (hfix p.1 hp.1 (by rw [hp.2.1]; norm_num)) rfl
  have hlow : Prod.map ψ' f '' lowerEnd = Prod.map ψ f '' lowerEnd :=
    image_congr fun p hp => Prod.ext (hfix p.1 hp.1 (by rw [hp.2.1]; norm_num)) rfl
  have h0 : ψ' 0 = ψ 0 := hfix 0 rfl (by
    show |(0 : ℝ)| ≤ 2
    norm_num)
  -- the compressed half-ball
  set κ : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ :=
    fun p => (halfDiscCompress p.1, p.2) with hκ
  have hκB : ∀ p ∈ standardHalfBall, κ p ∈ standardHalfBall := fun p hp =>
    ⟨halfDiscCompress_mem_standardHalfDisc _, hp.2⟩
  have hinj : InjOn (Prod.map ψ f) standardHalfBall := by
    intro p hp p' hp' hpp
    exact Prod.ext (hψ.2.2.1 hp.1 hp'.1 (congrArg Prod.fst hpp))
      ((strictMono_of_deriv_pos hf.2).injective (congrArg Prod.snd hpp))
  have himg : ∀ A : Set (EuclideanHalfSpace 2 × ℝ),
      Prod.map ψ' f '' A = Φ 1 '' (Prod.map ψ f '' (κ '' A)) := by
    intro A
    rw [image_image, image_image]
    exact image_congr fun p _ => key p
  -- inside the new half-ball
  have hin : ∀ (P : Set (EuclideanHalfSpace 2 × ℝ)) (B : Set (S × ℝ)),
      (∀ p, κ p ∈ P ↔ p ∈ P) →
      B ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (P ∩ standardHalfBall) →
      Φ 1 '' B ∩ Prod.map ψ' f '' standardHalfBall = Prod.map ψ' f '' (P ∩ standardHalfBall) := by
    intro P B hP hB
    rw [himg, himg, ← image_inter hΦinj]
    congr 1
    ext y
    constructor
    · rintro ⟨hyB, _, ⟨b, hb, rfl⟩, rfl⟩
      have hy : Prod.map ψ f (κ b) ∈ Prod.map ψ f '' (P ∩ standardHalfBall) := by
        rw [← hB]
        exact ⟨hyB, mem_image_of_mem _ (hκB b hb)⟩
      obtain ⟨p', hp', hpp⟩ := hy
      have e : p' = κ b := hinj hp'.2 (hκB b hb) hpp
      rw [e] at hp'
      exact ⟨κ b, ⟨b, ⟨(hP b).1 hp'.1, hb⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have hy : Prod.map ψ f (κ b) ∈ B ∩ Prod.map ψ f '' standardHalfBall := by
        rw [hB]
        exact mem_image_of_mem _ ⟨(hP b).2 hb.1, hκB b hb.2⟩
      exact ⟨hy.1, κ b, mem_image_of_mem _ hb.2, rfl⟩
  -- outside the new half-ball
  have hsub : ∀ (P P' : Set (EuclideanHalfSpace 2 × ℝ)) (B B' : Set (S × ℝ)),
      (∀ p ∈ standardHalfBall, p ∉ κ '' standardHalfBall → p ∈ P → p ∈ P') →
      B ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (P ∩ standardHalfBall) →
      B' ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (P' ∩ standardHalfBall) →
      B \ Prod.map ψ f '' standardHalfBall = B' \ Prod.map ψ f '' standardHalfBall →
      B \ Prod.map ψ f '' (κ '' standardHalfBall) ⊆ B' := by
    intro P P' B B' hPP hB hB' hBB y hy
    by_cases hyb : y ∈ Prod.map ψ f '' standardHalfBall
    · have hy' : y ∈ Prod.map ψ f '' (P ∩ standardHalfBall) := by
        rw [← hB]
        exact ⟨hy.1, hyb⟩
      obtain ⟨p, hp, rfl⟩ := hy'
      have hpκ : p ∉ κ '' standardHalfBall := fun hc => hy.2 (mem_image_of_mem _ hc)
      have hmem : Prod.map ψ f p ∈ B' ∩ Prod.map ψ f '' standardHalfBall := by
        rw [hB']
        exact mem_image_of_mem _ ⟨hPP p hp.2 hpκ hp.1, hp.2⟩
      exact hmem.1
    · have hmem : y ∈ B' \ Prod.map ψ f '' standardHalfBall := by
        rw [← hBB]
        exact ⟨hy.1, hyb⟩
      exact hmem.1
  have hκmem : ∀ p : EuclideanHalfSpace 2 × ℝ, p ∉ κ '' standardHalfBall →
      p ∈ standardHalfBall → p.1 ∉ halfDiscCompress '' standardHalfDisc := by
    rintro p hp hpB ⟨x, hx, hxp⟩
    exact hp ⟨(x, p.2), ⟨hx, hpB.2⟩, Prod.ext hxp rfl⟩
  refine ⟨T₁', T₂', T₃', ⟨ψ', f, hψ', hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hi₁, hi₂, hi₃⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ hpW
    exact hoff p.1 hpW
  · rw [hT₁]
    exact hin endStrands _ (fun p => halfDiscCompress_mem_endStrands_iff p.1 p.2) h1
  · rw [hT₃]
    exact hin endCap _ (fun p => halfDiscCompress_mem_endCap_iff p.1 p.2) h3
  · rw [hT₁, hT₃, himg, ← image_sdiff hΦinj, ← image_sdiff hΦinj]
    congr 1
    refine Subset.antisymm (fun y hy => ⟨?_, hy.2⟩) (fun y hy => ⟨?_, hy.2⟩)
    · exact hsub endStrands endCap _ _ (fun p hpB hpκ hp =>
        (mem_endStrands_iff_mem_endCap_of_notMem (hκmem p hpκ hpB) p.2).1 hp) h1 h3 hout hy
    · exact hsub endCap endStrands _ _ (fun p hpB hpκ hp =>
        (mem_endStrands_iff_mem_endCap_of_notMem (hκmem p hpκ hpB) p.2).2 hp) h3 h1 hout.symm hy
  · rw [hT₂, hT₁, h2]
  · rw [h0, hlow, hup, hT₃]
    exact hno.image_diffeotopy hΦ
  · rw [hst₁, hs1, hst₃, hup, hlow]
  · rw [hst₂, hs2, hst₃, hup, hlow]

end StatedTangle

end Skein
