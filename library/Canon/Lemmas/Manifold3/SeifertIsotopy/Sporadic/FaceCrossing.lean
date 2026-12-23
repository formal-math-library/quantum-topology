/-
A map to the circle that counts the crossings of a cut of one face.
-/
import Canon.Lemmas.Surface.ArcGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.TietzeExtension

/-!
# The crossing map of a face

A face of a graph of arcs has a closed strip with a coordinate that is `0` or `1` where it meets
the rest of the face. Its exponential on the strip and `1` on the rest of the face, continued over
the open arcs by real functions with whole values at their ends, gives a map to the circle of the
surface less the vertices; off the face it has a logarithm, and on the face it extends to the
graph. A loop near a path on which the map has a logarithm gains what the path gains.

## Main results

* `Manifold3.SeifertIsotopy.exists_faceCrossing`
* `Manifold3.SeifertIsotopy.exists_lift_of_dist_lt`
-/

open Set Function Filter Topology Surface
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- **The crossing map of a face.** -/
theorem exists_faceCrossing {S : Type} [TopologicalSpace S] [T2Space S] {ι : Type*} [Finite ι]
    {P : Finset S} {c : ι → C(I, S)} [NormalSpace ↥((↑P : Set S)ᶜ)] (hP : IsArcGraph P c)
    {f : Set S} (hfo : IsOpen f) (hfr : closure f ∩ (graph P c)ᶜ ⊆ f) {K : Set S} (hK : IsClosed K)
    (hKP : ∀ x ∈ P, x ∉ K) (s : C(S, ℝ))
    (hedge : ∀ x ∈ K, x ∈ closure (f \ K) → s x ≤ 0 ∨ 1 ≤ s x) (G : ι → C(I, ℝ))
    (hend : ∀ m, Circle.exp (2 * π * G m 0) = 1 ∧ Circle.exp (2 * π * G m 1) = 1)
    (hin : ∀ m u, 0 < u → u < 1 → c m u ∈ closure f →
      (c m u ∈ K → Circle.exp (2 * π * G m u) = Circle.exp (2 * π * max 0 (min 1 (s (c m u))))) ∧
      (c m u ∉ K → Circle.exp (2 * π * G m u) = 1)) :
    ∃ (Γ : C(↥((↑P : Set S)ᶜ), Circle)) (L : C(↥((↑P : Set S)ᶜ), ℝ)) (Γ' : S → Circle),
      (∀ x : ↥((↑P : Set S)ᶜ), (x : S) ∉ f → Γ x = Circle.exp (2 * π * L x)) ∧
      (∀ x : ↥((↑P : Set S)ᶜ), Γ x = Γ' x) ∧ ContinuousOn Γ' (f ∪ graph P c) ∧
      ∀ (m : ι) (u : I), Γ' (c m u) = Circle.exp (2 * π * G m u) := by
  classical
  -- the real function on the open arcs
  set Z : Set ↥((↑P : Set S)ᶜ) := Subtype.val ⁻¹' graph P c
  have hZ : IsClosed Z := (P.finite_toSet.isClosed.union (isClosed_iUnion_of_finite fun l =>
    (isCompact_range (c l).continuous).isClosed)).preimage continuous_subtype_val
  have hZmem : ∀ x : Z, ∃ m u, c m u = (x : ↥((↑P : Set S)ᶜ)) := fun x =>
    (x.2.resolve_left x.1.2 : ((x : ↥((↑P : Set S)ᶜ)) : S) ∈ _) |> mem_iUnion.1 |>.imp fun m => id
  choose M₀ U₀ hMU using hZmem
  have hinner : ∀ m u, c m u ∈ ((↑P : Set S)ᶜ) → 0 < u ∧ u < 1 := fun m u hu =>
    ⟨unitInterval.pos_iff_ne_zero.2 fun h0 => hu (h0 ▸ (hP.ends m).1),
      unitInterval.lt_one_iff_ne_one.2 fun h1 => hu (h1 ▸ (hP.ends m).2)⟩
  let g : Z → ℝ := fun x => G (M₀ x) (U₀ x)
  have hgval : ∀ (x : Z) m u, c m u = (x : ↥((↑P : Set S)ᶜ)) → g x = G m u := fun x m u hx => by
    obtain ⟨h0, h1⟩ := hinner m u (hx ▸ x.1.2)
    obtain ⟨rfl, rfl⟩ := hP.interior_injective m (M₀ x) u (U₀ x) h0 h1 (hx.trans (hMU x).symm)
    rfl
  have hgc : Continuous g := by
    refine continuous_iff_isClosed.2 fun A hA => ?_
    have hpre : g ⁻¹' A =
        (fun x : Z => ((x : ↥((↑P : Set S)ᶜ)) : S)) ⁻¹' (⋃ m, c m '' (G m ⁻¹' A)) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_image]
      constructor
      · exact fun hx => ⟨_, _, hx, hMU x⟩
      · rintro ⟨m, u, hu, hux⟩
        rwa [hgval x m u hux]
    rw [hpre]
    exact (isClosed_iUnion_of_finite fun m =>
      (((hA.preimage (G m).continuous).isCompact).image (c m).continuous).isClosed).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hZ ⟨g, hgc⟩
  have hLarc : ∀ m u (h : c m u ∈ ((↑P : Set S)ᶜ)), L ⟨c m u, h⟩ = G m u := fun m u h => by
    have hx : (⟨c m u, h⟩ : ↥((↑P : Set S)ᶜ)) ∈ Z := Or.inr (mem_iUnion.2 ⟨m, u, rfl⟩)
    exact (DFunLike.congr_fun hL ⟨_, hx⟩).trans (hgval ⟨_, hx⟩ m u rfl)
  -- the map on the closed face and off the face
  let φ : S → Circle := fun x =>
    if x ∈ K then Circle.exp (2 * π * max 0 (min 1 (s x))) else 1
  let Γ : ↥((↑P : Set S)ᶜ) → Circle := fun x =>
    if (x : S) ∈ f then φ x else Circle.exp (2 * π * L x)
  have hB : ∀ x : ↥((↑P : Set S)ᶜ), (x : S) ∉ f → Γ x = Circle.exp (2 * π * L x) := fun x hx =>
    if_neg hx
  have hA : ∀ x : ↥((↑P : Set S)ᶜ), (x : S) ∈ closure f → Γ x = φ x := fun x hx => by
    by_cases hxf : (x : S) ∈ f
    · exact if_pos hxf
    obtain ⟨m, u, hu⟩ := mem_iUnion.1
      ((by_contra fun hG => hxf (hfr ⟨hx, hG⟩) : (x : S) ∈ graph P c).resolve_left x.2)
    obtain ⟨h0, h1⟩ := hinner m u (hu ▸ x.2)
    obtain ⟨hK1, hK2⟩ := hin m u h0 h1 (hu ▸ hx)
    have hLx : L x = G m u := by
      rw [← hLarc m u (hu ▸ x.2)]
      exact congrArg L (Subtype.ext hu.symm)
    rw [hB x hxf, hLx]
    by_cases hxK : (x : S) ∈ K
    · rw [show φ x = _ from if_pos hxK, hK1 (hu ▸ hxK), hu]
    · rw [show φ x = _ from if_neg hxK, hK2 (hu ▸ hxK)]
  have hφ : ContinuousOn φ (closure f) := by
    have hcov : closure f ⊆ closure f ∩ K ∪ closure (f \ K) := fun x hx => by
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨hx, hxK⟩
      · refine Or.inr (mem_closure_iff_nhds.2 fun N hN => ?_)
        obtain ⟨z, ⟨hzN, hzK⟩, hzf⟩ :=
          mem_closure_iff_nhds.1 hx _ (inter_mem hN (hK.isOpen_compl.mem_nhds hxK))
        exact ⟨z, hzN, hzf, hzK⟩
    refine ((ContinuousOn.congr ?_ fun x hx => if_pos hx.2).union_of_isClosed ?_
      (isClosed_closure.inter hK) isClosed_closure).mono hcov
    · exact (Circle.exp.continuous.comp (by fun_prop)).continuousOn
    · refine (continuousOn_const (c := (1 : Circle))).congr fun x hx => ?_
      show φ x = 1
      by_cases hxK : x ∈ K
      · rw [show φ x = _ from if_pos hxK]
        rcases hedge x hxK hx with hs | hs
        · rw [max_eq_left (min_le_iff.2 (Or.inr hs)), mul_zero, Circle.exp_zero]
        · rw [min_eq_left hs, max_eq_right zero_le_one, mul_one, Circle.exp_two_pi]
      · exact if_neg hxK
  have hΓ : Continuous Γ := by
    have hu : (univ : Set ↥((↑P : Set S)ᶜ)) = Subtype.val ⁻¹' closure f ∪ Subtype.val ⁻¹' fᶜ :=
      (Set.eq_univ_of_forall fun x : ↥((↑P : Set S)ᶜ) =>
        (em ((x : S) ∈ f)).imp (fun hx => subset_closure hx) id).symm
    rw [← continuousOn_univ, hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_closure.preimage continuous_subtype_val)
      (hfo.isClosed_compl.preimage continuous_subtype_val)
    · exact (hφ.comp continuous_subtype_val.continuousOn fun x hx => hx).congr fun x hx => hA x hx
    · exact (Circle.exp.continuous.comp (continuous_const.mul L.continuous)).continuousOn.congr
        fun x hx => hB x hx
  -- the extension to the vertices
  let Γ' : S → Circle := fun x => if hx : x ∈ (↑P : Set S)ᶜ then Γ ⟨x, hx⟩ else 1
  have harc : ∀ m u, Γ' (c m u) = Circle.exp (2 * π * G m u) := fun m u => by
    by_cases hu : c m u ∈ (↑P : Set S)ᶜ
    · obtain ⟨h0, h1⟩ := hinner m u hu
      rw [show Γ' (c m u) = Γ ⟨c m u, hu⟩ from dif_pos hu]
      by_cases huf : c m u ∈ f
      · obtain ⟨hK1, hK2⟩ := hin m u h0 h1 (subset_closure huf)
        rw [show Γ ⟨c m u, hu⟩ = φ (c m u) from if_pos huf]
        by_cases huK : c m u ∈ K
        · exact (if_pos huK).trans (hK1 huK).symm
        · exact (if_neg huK).trans (hK2 huK).symm
      · rw [hB ⟨_, hu⟩ huf, hLarc]
    · rw [show Γ' (c m u) = 1 from dif_neg hu]
      by_cases h0 : u = 0
      · rw [h0, (hend m).1]
      by_cases h1 : u = 1
      · rw [h1, (hend m).2]
      exact absurd (hP.interior_notMem m u (unitInterval.pos_iff_ne_zero.2 h0)
        (unitInterval.lt_one_iff_ne_one.2 h1)) (fun hne => hu hne)
  have hcl : ∀ x ∈ closure f, Γ' x = φ x := fun x hx => by
    by_cases hxP : x ∈ (↑P : Set S)ᶜ
    · exact (dif_pos hxP).trans (hA ⟨x, hxP⟩ hx)
    · exact (dif_neg hxP).trans (if_neg (hKP x (not_not.1 hxP))).symm
  have hgraph : ContinuousOn Γ' (graph P c) := by
    refine (P.finite_toSet.continuousOn Γ').union_of_isClosed
      ((locallyFinite_of_finite _).continuousOn_iUnion
        (fun m => (isCompact_range (c m).continuous).isClosed) fun m => ?_)
      P.finite_toSet.isClosed
      (isClosed_iUnion_of_finite fun m => (isCompact_range (c m).continuous).isClosed)
    rw [continuousOn_iff_continuous_domRestrict]
    have hq : IsQuotientMap (rangeFactorization (c m)) :=
      (Continuous.isClosedMap ((c m).continuous.rangeFactorization)).isQuotientMap
        (c m).continuous.rangeFactorization rangeFactorization_surjective
    rw [hq.continuous_iff, show (range (c m)).domRestrict Γ' ∘ rangeFactorization (c m) =
      fun u => Circle.exp (2 * π * G m u) from funext fun u => harc m u]
    fun_prop
  refine ⟨⟨Γ, hΓ⟩, L, Γ', hB, fun x =>
    (show Γ' x = Γ x from (dif_pos x.2).trans rfl).symm, ?_, harc⟩
  exact ((hφ.congr hcl).union_of_isClosed hgraph isClosed_closure
    (P.finite_toSet.isClosed.union (isClosed_iUnion_of_finite fun m =>
      (isCompact_range (c m).continuous).isClosed))).mono (union_subset_union_left _ subset_closure)

/-- **A logarithm near a given one**: a curve of the circle at distance less than two from the
exponential of a real curve has a logarithm that gains as much, if both curves close. -/
theorem exists_lift_of_dist_lt (g : C(I, Circle)) (ℓ : C(I, ℝ))
    (hd : ∀ u, dist (g u : ℂ) (Circle.exp (ℓ u)) < 2) {k : ℤ} (hk : ℓ 1 = ℓ 0 + k * (2 * π))
    (hg : g 0 = g 1) :
    ∃ L : C(I, ℝ), (∀ u, Circle.exp (L u) = g u) ∧ L 1 = L 0 + k * (2 * π) := by
  let β : I → Circle := fun u => g u / Circle.exp (ℓ u)
  have hβc : Continuous β := g.continuous.div' (Circle.exp.continuous.comp ℓ.continuous)
  have hslit : ∀ u, (β u : ℂ) ∈ Complex.slitPlane := fun u => by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, Circle.coe_ne_zero _⟩
    have hneg : (β u : ℂ) = -1 := by
      rw [← Complex.norm_mul_exp_arg_mul_I (β u : ℂ), h, Circle.norm_coe]
      simp
    have : (g u : ℂ) = -(Circle.exp (ℓ u) : ℂ) := by
      have h1 : (g u : ℂ) = (β u : ℂ) * (Circle.exp (ℓ u) : ℂ) := by
        simp [β]
      rw [h1, hneg, neg_one_mul]
    have h2 := hd u
    rw [this, dist_eq_norm, ← neg_add', norm_neg, ← two_mul, norm_mul, Circle.norm_coe] at h2
    norm_num at h2
  let L : C(I, ℝ) := ⟨fun u => ℓ u + (β u : ℂ).arg, ℓ.continuous.add
    (continuous_iff_continuousAt.2 fun u => (Complex.continuousAt_arg (hslit u)).comp (x := u)
      (f := fun v => (β v : ℂ)) (continuous_subtype_val.comp hβc).continuousAt)⟩
  refine ⟨L, fun u => ?_, ?_⟩
  · show Circle.exp (ℓ u + (β u : ℂ).arg) = g u
    rw [Circle.exp_add, Circle.exp_arg]
    exact mul_div_cancel _ _
  · have hβ : β 1 = β 0 := by
      have he : Circle.exp (ℓ 1) = Circle.exp (ℓ 0) := Circle.exp_eq_exp.2 ⟨k, hk⟩
      simp only [β, he, hg]
    show ℓ 1 + (β 1 : ℂ).arg = ℓ 0 + (β 0 : ℂ).arg + k * (2 * π)
    rw [hβ, hk]
    ring

end Manifold3.SeifertIsotopy

end
