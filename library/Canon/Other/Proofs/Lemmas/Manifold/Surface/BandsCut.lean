import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# The cores of bands as a collared set

The cores of finitely many disjoint bands form a compact set, with the bands as its collar.

## Main definitions

* `Canon.bandsCut`: this collared set.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {ι : Type*} {band : ι → ℝ × ℝ → M}

/-- A set made of the cores of disjoint bands, collared by them. -/
@[reducible] def bandsCut [T2Space M] [Finite ι] (hb : ∀ c, IsAnnularBand (𝓡 2) (band c))
    (hd : Pairwise (Disjoint on fun c => range (band c))) {S : Set M}
    (hS : ∀ y, y ∈ S ↔ ∃ c x, band c (x, 0) = y) : TwoSidedCut M where
  surface := S
  collar z := band ((hS _).1 z.1.2).choose (((hS _).1 z.1.2).choose_spec.choose, z.2)
  isCompact := by
    have : S = ⋃ c, (fun x : ℝ => band c (x, 0)) '' Icc 0 1 := by
      ext y
      simp only [hS, mem_iUnion, mem_image]
      refine exists_congr fun c => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩
      refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
      conv_rhs => rw [← hx, ← Int.fract_add_floor x]
      exact ((hb c).apply_add_int _ _ _).symm
    rw [this]
    exact isCompact_iUnion fun c =>
      isCompact_Icc.image ((hb c).contMDiff.continuous.comp (by fun_prop))
  isOpenEmbedding := by
    classical
    choose b hbo hbe using fun c => (hb c).exists_isOpenEmbedding_circle
    have hbr : ∀ c z, b c z ∈ range (band c) := fun c ⟨u, s⟩ => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      exact ⟨(x / (2 * π), s), by rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
    let B : (Σ _ : ι, Circle × ℝ) → M := fun z => b z.1 z.2
    have hB : IsOpenEmbedding B := .of_continuous_injective_isOpenMap
      (continuous_sigma fun c => (hbo c).continuous)
      (by
        rintro ⟨c, z⟩ ⟨d, w⟩ h
        obtain rfl : c = d := by
          by_contra hne
          exact disjoint_left.1 (hd hne) (hbr c z)
            (show B ⟨c, z⟩ ∈ range (band d) from h ▸ hbr d w)
        exact Sigma.ext rfl (heq_of_eq ((hbo c).injective h)))
      (isOpenMap_sigma.2 fun c => (hbo c).isOpenMap)
    let P : (Σ _ : ι, Circle) → S := fun z => ⟨b z.1 (z.2, 0), by
      obtain ⟨c, u⟩ := z
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      refine (hS _).2 ⟨c, x / (2 * π), ?_⟩
      rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
    have hPc : Continuous P := (continuous_sigma fun c =>
      (hbo c).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    have hPi : Injective P := fun z w h => by
      have := hB.injective (show B ⟨z.1, z.2, 0⟩ = B ⟨w.1, w.2, 0⟩ from congrArg Subtype.val h)
      obtain ⟨c, u⟩ := z
      obtain ⟨d, u'⟩ := w
      simp only [Sigma.mk.injEq] at this
      obtain ⟨rfl, h'⟩ := this
      exact Sigma.ext rfl (heq_of_eq (congrArg Prod.fst (eq_of_heq h')))
    have hPs : Surjective P := fun ⟨y, hy⟩ => by
      obtain ⟨c, x, rfl⟩ := (hS y).1 hy
      exact ⟨⟨c, Circle.exp (2 * π * x)⟩, Subtype.ext (hbe c x 0)⟩
    let e := hPc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hPi, hPs⟩)
    convert hB.comp (Homeomorph.sigmaProdDistrib.isOpenEmbedding.comp
      (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding) using 1
    funext z
    set c := ((hS _).1 z.1.2).choose
    set x := ((hS _).1 z.1.2).choose_spec.choose
    have hz : band c (x, 0) = (z.1 : M) := ((hS _).1 z.1.2).choose_spec.choose_spec
    have : e.symm z.1 = ⟨c, Circle.exp (2 * π * x)⟩ :=
      e.symm_apply_eq.2 (Subtype.ext (hz.symm.trans (hbe c x 0).symm))
    show band c (x, z.2) = B (Homeomorph.sigmaProdDistrib (e.symm z.1, z.2))
    rw [this]
    exact (hbe c x z.2).symm
  collar_zero s := ((hS _).1 s.2).choose_spec.choose_spec

/-- The collar is the band. -/
theorem bandsCut_collar [T2Space M] [Finite ι] (hb : ∀ c, IsAnnularBand (𝓡 2) (band c))
    (hd : Pairwise (Disjoint on fun c => range (band c))) {S : Set M}
    (hS : ∀ y, y ∈ S ↔ ∃ c x, band c (x, 0) = y) (c : ι) (x t : ℝ) (h : band c (x, 0) ∈ S) :
    (bandsCut hb hd hS).collar (⟨band c (x, 0), h⟩, t) = band c (x, t) := by
  set d := ((hS _).1 h).choose
  set y := ((hS _).1 h).choose_spec.choose
  have hq : band d (y, 0) = band c (x, 0) := ((hS _).1 h).choose_spec.choose_spec
  show band d (y, t) = band c (x, t)
  rcases eq_or_ne d c with hdc | hdc
  · rw [hdc] at hq ⊢
    obtain ⟨-, m, hm⟩ := (hb c).injective_mod _ _ hq
    simp only at hm
    rw [hm, (hb c).apply_add_int]
  · exact absurd (mem_range_self (x, (0 : ℝ))) (disjoint_left.1 (hd hdc) ⟨_, hq⟩)

end Canon

end
