/-
Smooth bundles over the circle from smooth presentations of mapping tori.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth bundles from smooth mapping tori

Let a local diffeomorphism `q : S × ℝ → M` present a mapping torus and let `G ∘ q` be
`(w, t) ↦ exp (2 π d t)` for a non-zero integer `d`.  Then `G` is a smooth bundle whose fibre is
the product of `S` with `|d|` points.

Route: the inverse of a trivialisation over an arc is `q` at the branch of the angle, so its
smoothness is that of `q`.

## Main result

* `MappingTorusB.exists_smooth_trivialization`
-/

open Set Filter Bundle Topology
open scoped Manifold ContDiff Real

namespace MappingTorusB

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold J ∞ S] [Nonempty S]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {K : ModelWithCorners ℝ E' H'} {M : Type} [TopologicalSpace M] [ChartedSpace H' M]

/-- A smooth presentation of a mapping torus makes a multiple of the projection a smooth
bundle. -/
theorem exists_smooth_trivialization {φ : S ≃ₜ S} {q : S × ℝ → M}
    (hq : IsPresentation φ q) (hqd : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) K ∞ q) {G : M → Circle}
    {d : ℤ} (hd : d ≠ 0)
    (hGq : ∀ a, G (q a) = Circle.exp (2 * π * ((d : ℝ) * a.2))) (b : Circle) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace H F) (_ : IsManifold J ∞ F)
      (e : Trivialization F G), b ∈ e.baseSet ∧
      ContMDiffOn K ((𝓡 1).prod J) ∞ e e.source ∧
      ContMDiffOn ((𝓡 1).prod J) K ∞ e.toOpenPartialHomeomorph.symm e.target := by
  let F := S × Fin d.natAbs
  have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.2 hd⟩
  have hfst : IsLocalHomeomorph (Prod.fst : F → S) := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => ?_
    refine ⟨univ ×ˢ {a.2}, (isOpen_univ.prod (isOpen_discrete _)).mem_nhds ⟨trivial, rfl⟩, ?_⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_fst.comp continuous_subtype_val) (fun x y h => Subtype.ext
        (Prod.ext h (x.2.2.trans y.2.2.symm))) ?_
    exact isOpenMap_fst.comp (isOpen_univ.prod (isOpen_discrete _)).isOpenMap_subtype_val
  let _ : ChartedSpace H F := hfst.pullbackChartedSpace
  have : IsManifold J ∞ F := hfst.isManifold_pullbackChartedSpace J ∞
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  -- a branch of the angle near `b`
  obtain ⟨s, hs⟩ : ∃ s, b ≠ Circle.exp (2 * π * s) := by
    refine ⟨circleTurn 0 b + 1 / 2, fun h => ?_⟩
    conv_lhs at h => rw [← exp_circleTurn 0 b]
    obtain ⟨n, hn⟩ := exp_two_pi_mul_eq_iff.1 h
    have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  set U : Set Circle := {z | z ≠ Circle.exp (2 * π * s)}
  have hU : IsOpen U := isOpen_ne
  have hturn : ∀ z ∈ U, circleTurn s z ∈ Ioo s (s + 1) := fun z hz =>
    ⟨(circleTurn_mem s z).1.lt_of_ne fun h => hz (by rw [h, exp_circleTurn]),
      (circleTurn_mem s z).2⟩
  let P : Circle × F → M := fun x =>
    q (x.2.1, (circleTurn s x.1 + (x.2.2 : ℕ)) / (d : ℝ))
  have hPG : ∀ x, G (P x) = x.1 := fun x => by
    show G (q _) = x.1
    rw [hGq, mul_div_cancel₀ _ hdR, mul_add, Circle.exp_add, exp_circleTurn,
      show (2 * π * ((x.2.2 : ℕ) : ℝ)) = ((x.2.2 : ℕ) : ℤ) * (2 * π) by push_cast; ring,
      Circle.exp_int_mul_two_pi, mul_one]
  -- it is a local diffeomorphism
  have hP : ∀ x : Circle × F, x.1 ∈ U → IsLocalDiffeomorphAt ((𝓡 1).prod J) K ∞ P x := by
    rintro ⟨z, w, k⟩ (hz : z ∈ U)
    set t : ℝ := (circleTurn s z + (k : ℕ)) / (d : ℝ) with ht
    let R : S × ℝ → Circle × F :=
      Prod.map (fun t : ℝ => Circle.exp (2 * π * (d : ℝ) * t)) (fun w : S => (w, k)) ∘ Prod.swap
    have hincl : IsLocalDiffeomorphAt J J ∞ (fun w : S => ((w, k) : F)) w :=
      IsLocalDiffeomorphAt.of_comp (f := (Prod.fst : F → S))
        (hfst.isLocalDiffeomorph_pullbackChartedSpace J ∞ _) (by fun_prop)
        ((Diffeomorph.refl J S ∞).isLocalDiffeomorph w)
    have hR : IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod J) ∞ R (w, t) :=
      ((Diffeomorph.prodComm J 𝓘(ℝ, ℝ) S ℝ ∞).isLocalDiffeomorph (w, t)).comp
        (K := (𝓡 1).prod J) (P := Circle × F)
        (IsLocalDiffeomorphAt.prodMap
          (Manifold.isLocalDiffeomorph_circleExp_mul (mul_ne_zero Real.two_pi_pos.ne' hdR) t) hincl)
    have hRt : R (w, t) = (z, w, k) := Prod.ext (by
      show Circle.exp (2 * π * (d : ℝ) * t) = z
      rw [ht, mul_assoc, mul_div_cancel₀ _ hdR, mul_add, Circle.exp_add, exp_circleTurn,
        show (2 * π * ((k : ℕ) : ℝ)) = ((k : ℕ) : ℤ) * (2 * π) by push_cast; ring,
        Circle.exp_int_mul_two_pi, mul_one]) rfl
    rw [← hRt]
    refine hR.of_comp_right ((hqd (w, t)).congr_of_eventuallyEq ?_)
    have hwin : (d : ℝ) * t - (k : ℕ) ∈ Ioo s (s + 1) := by
      rw [ht, mul_div_cancel₀ _ hdR, add_sub_cancel_right]
      exact hturn z hz
    filter_upwards [(isOpen_Ioo.preimage (show Continuous fun a : S × ℝ =>
      (d : ℝ) * a.2 - (k : ℕ) by fun_prop)).mem_nhds hwin] with a ha
    show q (a.1, (circleTurn s (Circle.exp (2 * π * (d : ℝ) * a.2)) + (k : ℕ)) / (d : ℝ)) = q a
    have hturn_eq : circleTurn s (Circle.exp (2 * π * (d : ℝ) * a.2)) = d * a.2 - (k : ℕ) := by
      rw [mul_assoc (2 * π), ← (exp_two_pi_mul_eq_iff.2 ⟨((k : ℕ) : ℤ), by push_cast; ring⟩ :
        Circle.exp (2 * π * ((d : ℝ) * a.2 - (k : ℕ))) = Circle.exp (2 * π * ((d : ℝ) * a.2)))]
      exact circleTurn_exp (Ioo_subset_Ico_self ha)
    rw [hturn_eq, sub_add_cancel, mul_div_cancel_left₀ _ hdR]
  -- it is a bijection onto the preimage of the arc
  have hinj : InjOn P (U ×ˢ univ) := by
    rintro ⟨z, w, k⟩ - ⟨z', w', k'⟩ - h
    obtain rfl : z = z' := by simpa [hPG] using congrArg G h
    obtain ⟨n, hn⟩ := (sameOrbit_iff φ _ _).1 ((hq.apply_eq_iff).1 h)
    obtain ⟨hw, ht⟩ := Prod.mk.inj hn
    rw [div_eq_iff hdR, add_mul, div_mul_cancel₀ _ hdR] at ht
    have hkn : ((k' : ℕ) : ℤ) = (k : ℕ) + n * d := by
      have : (((k' : ℕ) : ℤ) : ℝ) = (((k : ℕ) : ℤ) + n * d : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hn0 : n = 0 := by
      have h1 : |n * d| < |d| := by
        rw [← Int.natCast_natAbs d, show n * d = (k' : ℕ) - ((k : ℕ) : ℤ) by omega, abs_lt]
        have := k.2
        have := k'.2
        constructor <;> omega
      rw [abs_mul] at h1
      by_contra hne
      nlinarith [Int.one_le_abs hne, abs_nonneg d]
    subst hn0
    rw [zpow_zero, Homeomorph.one_apply] at hw
    rw [zero_mul, add_zero] at hkn
    exact Prod.ext rfl (Prod.ext hw.symm (Fin.ext (by exact_mod_cast hkn.symm)))
  have himage : P '' (U ×ˢ univ) = G ⁻¹' U := by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; simpa [hPG] using hx.1) fun m hm => ?_
    obtain ⟨⟨w, t⟩, rfl⟩ := hq.surjective m
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (d : ℝ) * t = circleTurn s (G (q (w, t))) + j :=
      exp_two_pi_mul_eq_iff.1 (by rw [exp_circleTurn, hGq])
    have h0 := Int.emod_nonneg j hd
    have h1 := Int.emod_lt_abs j hd
    rw [← Int.natCast_natAbs] at h1
    refine ⟨(G (q (w, t)), (φ ^ (-(j / d))) w, ⟨(j % d).toNat, by omega⟩), ⟨hm, trivial⟩, ?_⟩
    refine (hq.apply_eq_iff).2 ((sameOrbit_iff φ _ _).2 ⟨j / d, Prod.ext ?_ ?_⟩)
    · show w = (φ ^ (j / d)) ((φ ^ (-(j / d))) w)
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    · show t = (circleTurn s (G (q (w, t))) + ((j % d).toNat : ℕ)) / (d : ℝ) + ((j / d : ℤ) : ℝ)
      have hk : (((j % d).toNat : ℕ) : ℤ) + d * (j / d) = j := by
        rw [Int.toNat_of_nonneg h0, Int.emod_def]; ring
      have hk' : (((j % d).toNat : ℕ) : ℝ) + (d : ℝ) * ((j / d : ℤ) : ℝ) = (j : ℝ) := by
        exact_mod_cast hk
      rw [div_add' _ _ _ hdR, eq_div_iff hdR]
      linarith
  let pe : PartialEquiv (Circle × F) M := hinj.toPartialEquiv P (U ×ˢ univ)
  have hPc : ContinuousOn P (U ×ˢ univ) := fun x hx =>
    (hP x hx.1).contMDiffAt.continuousAt.continuousWithinAt
  have hopen : IsOpenMap ((U ×ˢ univ : Set (Circle × F)).domRestrict P) := fun V hV => by
    have hV' : IsOpen (Subtype.val '' V) := (hU.prod isOpen_univ).isOpenMap_subtype_val V hV
    rw [show (U ×ˢ univ : Set (Circle × F)).domRestrict P '' V = P '' (Subtype.val '' V) from
      (image_image P _ V).symm]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := id hx
    obtain ⟨Φ, hΦx, hΦ⟩ := hP y y.2.1
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hV'.inter Φ.open_source) inter_subset_right).mem_nhds
        ⟨(y : Circle × F), ⟨hx, hΦx⟩, (hΦ hΦx).symm⟩) ?_
    rintro _ ⟨a, ⟨haV, haΦ⟩, rfl⟩
    exact ⟨a, haV, hΦ haΦ⟩
  let oe : OpenPartialHomeomorph (Circle × F) M :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict pe hPc hopen (hU.prod isOpen_univ)
  have htgt : oe.target = G ⁻¹' U := himage
  let e : Trivialization F G :=
    { toOpenPartialHomeomorph := oe.symm
      baseSet := U
      open_baseSet := hU
      source_eq := htgt
      target_eq := rfl
      proj_toFun := fun m hm => by
        have h := hPG (oe.symm m)
        rw [show P (oe.symm m) = m from oe.right_inv hm] at h
        exact h.symm }
  have hsmooth : ∀ x ∈ oe.source, ContMDiffAt K ((𝓡 1).prod J) ∞ oe.symm (P x) := fun x hx => by
    have hl := hP x (show x ∈ U ×ˢ (univ : Set F) from hx).1
    have hc := hl.localInverse_isLocalDiffeomorphAt.contMDiffAt
    have hinv : hl.localInverse (P x) = x :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [oe.open_target.mem_nhds (oe.map_source hx),
      hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
      hc.continuousAt.preimage_mem_nhds ((hU.prod isOpen_univ).mem_nhds
        (hinv.symm ▸ hx : hl.localInverse (P x) ∈ U ×ˢ (univ : Set F)))] with y hy hy' hy''
    exact hinj (oe.map_target hy) hy'' ((oe.right_inv hy).trans
      (hl.localInverse_right_inv hy').symm)
  refine ⟨F, inferInstance, inferInstance, inferInstance, e, hs, fun m hm => ?_, fun x hx => ?_⟩
  · have h := hsmooth _ (oe.map_target hm)
    rw [show P (oe.symm m) = m from oe.right_inv hm] at h
    exact h.contMDiffWithinAt
  · exact (hP x hx.1).contMDiffAt.contMDiffWithinAt

end MappingTorusB
