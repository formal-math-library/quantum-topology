import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# An essential disc of a compact side

A loop in the edge of a compact side that is not null there but bounds a singular disc in the side
gives, for small heights, a meridian chart of the side moved to that height whose rim bounds no
disc in the moved edge.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_essential_meridianChart`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- An essential loop of the edge bounding a singular disc in the side gives a meridian chart of
the side at every small height, with rim bounding no disc in the moved edge. -/
theorem IsCompactSide.exists_essential_meridianChart (hh : IsCompactSide h)
    {F : EuclideanSpace ℝ (Fin 2) → N} (hF : ContinuousOn F (closedBall 0 1))
    (hF0 : ∀ p ∈ closedBall 0 1, 0 ≤ h (F p))
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // h x = 0}))
    (hγ : ∀ p, (γ p : N) = F p) (hnull : ¬ γ.Nullhomotopic) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → IsCompactSide (fun x => h x - ε) ∧
      ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, IsMeridianChart (fun x => h x - ε) e ∧
        ¬ BoundsDiscIn {x | h x - ε = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) := by
  classical
  have hhc := hh.contMDiff.continuous
  let γ' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ univ ∧ h x = 0}) :=
    ⟨fun p => ⟨γ p, mem_univ _, (γ p).2⟩, by fun_prop⟩
  have hnull' : ¬ γ'.Nullhomotopic := fun hn => hnull (by
    let u : C({x // x ∈ univ ∧ h x = 0}, {x // h x = 0}) := ⟨fun x => ⟨x, x.2.2⟩, by fun_prop⟩
    rw [show γ = u.comp γ' from ContinuousMap.ext fun p => rfl]
    exact hn.comp_right u)
  obtain ⟨O, G, φ, ρ₀, hO, -, hG, hφ, hφi, hrange, hrim, hdG, hind, hρ₀, hρ₀n⟩ :=
    exists_smooth_levelDisc isOpen_univ hh.contMDiff.contMDiffOn (fun x _ => hh.regular x) hF
      (fun p hp => ⟨mem_univ _, hF0 p hp⟩) γ' hγ hnull'
  obtain ⟨εc, c, hεc, hc, hct, hc0⟩ := hh.exists_slab
  have hzc : {x | h x = 0} ⊆ range c := fun x hx => ⟨(⟨x, hx⟩, _), hc0 ⟨x, hx⟩⟩
  have hO' : ∀ y ∈ range φ, y ∈ O := fun y hy => (hrange.le hy).1
  obtain ⟨ε₀, hε₀, hchart⟩ := exists_discChart hO hG hh.contMDiff.contMDiffOn hφ hφi hrange hrim
    hdG hind (fun y _ h0 => by
      by_contra hall
      push Not at hall
      exact hh.regular y h0 (ContinuousLinearMap.ext hall))
    (hc.isOpen_range) fun y _ h0 => hzc h0
  obtain ⟨δ₀, hδ₀, hside⟩ := hh.exists_pos_sub hc.isOpen_range hzc
  refine ⟨min δ₀ (ε₀ / 2), lt_min hδ₀ (half_pos hε₀), fun ε hε hεδ => ?_⟩
  obtain ⟨hhε, hslab⟩ := hside ε hε.le (hεδ.trans (min_le_left _ _))
  obtain ⟨j, e₀, hj, hjr, hjeq, hjlt, -, hjd, hje, -, heG, he₀, he₀'⟩ :=
    hchart ε hε (by linarith [hεδ.trans (min_le_right δ₀ (ε₀ / 2))])
  have hle : ∀ z, ε ≤ h (j z) ↔ ‖z‖ ≤ 1 := fun z => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hjlt, eq_comm, hjeq]
  refine ⟨hhε, ?_⟩
  -- the meridian chart
  have hsrc : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ e₀.source := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    exact (hje z (mem_closedBall_zero_iff.1 hz)).1
  obtain ⟨e, he1, he2, he3, he4, -, -, herim⟩ := exists_straightened_chart hhε.contMDiff he₀ he₀' hsrc
    (fun z hz => by rw [(hje z hz.le).2]; exact sub_pos.2 ((hjlt z).2 hz))
    (fun z hz => by rw [(hje z hz.le).2]; exact sub_eq_zero.2 ((hjeq z).2 hz))
    fun z hz hd => by
      -- the two functions agree on the disc
      have hj' : DifferentiableAt ℝ (h ∘ j) z := by
        by_contra hn
        exact hjd z hz (fderiv_zero_of_not_differentiableAt hn)
      have hmem : (z, (0 : ℝ)) ∈ e₀.source :=
        hsrc ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
      have he : DifferentiableAt ℝ (fun w : ℂ => h (e₀ (w, 0)) - ε) z := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun w : ℂ => (w, (0 : ℝ))) z :=
          (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
        exact ((contMDiffAt_iff_contDiffAt.1 (hhε.contMDiff.contMDiffAt.comp z
          ((he₀.contMDiffAt (e₀.open_source.mem_nhds hmem)).comp z h1))).differentiableAt
            (by simp))
      have hu : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
        (uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]))
          z (mem_closedBall_zero_iff.2 hz.le)
      have heq : EqOn (fun w : ℂ => h (e₀ (w, 0)) - ε) (fun w => (h ∘ j) w - ε)
          (closedBall 0 1) := fun w hw => by
        simp only [comp_apply, (hje w (mem_closedBall_zero_iff.1 hw)).2]
      refine hjd z hz ?_
      rw [← fderiv_sub_const ε, ← (hj'.sub_const ε).fderivWithin hu,
        ← fderivWithin_congr heq (heq (mem_closedBall_zero_iff.2 hz.le)),
        he.fderivWithin hu, hd]
  refine ⟨e, ⟨he1, he2, he3, fun p hp => (he4 p hp).1, fun p hp => (he4 p hp).2⟩, ?_⟩
  -- the rim is essential
  rw [herim]
  rintro ⟨f, hf, hfS, hfrim⟩
  let ι := Complex.orthonormalBasisOneI.repr
  have hρmem : ∀ u : Circle, h (j u) - ε = 0 ∧
      j u ∈ (fun z : ℂ => e₀ (z, (0 : ℝ))) '' sphere 0 1 := fun u =>
    ⟨sub_eq_zero.2 ((hjeq _).2 (Circle.norm_coe u)), _,
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), (hje _ (Circle.norm_coe u).le).2⟩
  let ρ : C(Circle, {x // h x - ε = 0}) :=
    ⟨fun u => ⟨j u, (hρmem u).1⟩, (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hρnull : ρ.Nullhomotopic := by
    have hzf : ∀ z, (ρ z : N) ∈ range f := fun z => by
      obtain ⟨p, -, hp⟩ := hfrim.ge (hρmem z).2
      exact ⟨p, hp⟩
    choose r hr using hzf
    let rc : C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨r, hf.isInducing.continuous_iff.2 (by
        rw [show f ∘ r = fun z => (ρ z : N) from funext hr]
        exact continuous_subtype_val.comp ρ.continuous)⟩
    let fc : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // h x - ε = 0}) :=
      ⟨fun p => ⟨f p, hfS ⟨p, rfl⟩⟩, hf.continuous.subtype_mk _⟩
    rw [show ρ = fc.comp rc from ContinuousMap.ext fun z => Subtype.ext (hr z).symm]
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    exact ((id_nullhomotopic _).comp_left rc).comp_right fc
  obtain ⟨K, hK⟩ := exists_disc_extension_of_nullhomotopic hρnull
  -- the level disc, with its middle filled in the moved edge
  set A : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := {p | ε ≤ h (φ p)}
  have hin : ∀ p : A, ∃ z : ℂ, j z = φ p := fun p =>
    hjr.ge ⟨hO' _ (mem_range_self p.1), (hrange.le (mem_range_self p.1)).2.1, hε.trans_le p.2⟩
  choose ψ hψ using hin
  have hψc : Continuous ψ := hj.isInducing.continuous_iff.2 (by
    rw [show j ∘ ψ = fun p : A => φ p from funext hψ]
    exact hφ.comp continuous_subtype_val)
  have hψb : ∀ p : A, ι (ψ p) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p => by
    rw [mem_closedBall_zero_iff, ι.norm_map, ← hle, hψ]
    exact p.2
  let Φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N := fun p =>
    if hp : p ∈ A then (K ⟨ι (ψ ⟨p, hp⟩), hψb ⟨p, hp⟩⟩ : N) else φ p
  have hΦA : ∀ p (hp : p ∈ A), Φ p = K ⟨ι (ψ ⟨p, hp⟩), hψb ⟨p, hp⟩⟩ := fun p hp => dif_pos hp
  have hΦB : ∀ p, h (φ p) ≤ ε → Φ p = φ p := fun p hp => by
    by_cases hA : p ∈ A
    · have he : h (φ p) = ε := le_antisymm hp hA
      have h1 : ‖ψ ⟨p, hA⟩‖ = 1 := (hjeq _).1 (by rw [hψ]; exact he)
      rw [hΦA p hA, hK ⟨_, mem_sphere_zero_iff_norm.2 h1⟩]
      exact hψ ⟨p, hA⟩
    · exact dif_neg hA
  have hB : IsClosed {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | h (φ p) ≤ ε} :=
    isClosed_le (hhc.comp hφ) continuous_const
  have hA : IsClosed A := isClosed_le continuous_const (hhc.comp hφ)
  have hΦc : Continuous Φ := by
    rw [← continuousOn_univ, show (univ : Set (closedBall _ _)) = A ∪ {p | h (φ p) ≤ ε} from
      (eq_univ_of_forall fun p => (le_total ε (h (φ p))).imp id id).symm]
    refine ContinuousOn.union_of_isClosed ?_ (hφ.continuousOn.congr hΦB) hA hB
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (K.continuous.comp
      ((ι.continuous.comp hψc).subtype_mk hψb))).congr fun p => ?_
    exact (hΦA p p.2).symm
  have hΦm : ∀ p, Φ p ∈ range c := fun p => hslab <| by
    by_cases hp : p ∈ A
    · rw [hΦA p hp]
      have := (K ⟨ι (ψ ⟨p, hp⟩), hψb ⟨p, hp⟩⟩).2
      exact ⟨by linarith, by linarith⟩
    · rw [hΦB p (le_of_not_ge hp)]
      exact ⟨(hrange.le (mem_range_self p)).2.2, le_of_not_ge hp⟩
  let back : C(range c, {x // x ∈ univ ∧ h x = 0}) :=
    ⟨fun x => ⟨(hc.isEmbedding.toHomeomorph.symm x).1, mem_univ _,
      (hc.isEmbedding.toHomeomorph.symm x).1.2⟩, by fun_prop⟩
  let Ψ : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ univ ∧ h x = 0}) :=
    back.comp ⟨fun p => ⟨Φ p, hΦm p⟩, hΦc.subtype_mk _⟩
  let inc : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  refine hρ₀n ?_
  rw [show ρ₀ = Ψ.comp inc from ContinuousMap.ext fun z => Subtype.ext ?_]
  · have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    exact ((id_nullhomotopic _).comp_left inc).comp_right Ψ
  · have h0 : h (φ (inc z)) = 0 := (hrim _).2 (mem_sphere_zero_iff_norm.1 z.2)
    rw [hρ₀ z]
    show φ (inc z) = ((hc.isEmbedding.toHomeomorph.symm ⟨Φ (inc z), hΦm _⟩).1 : N)
    rw [show (⟨Φ (inc z), hΦm _⟩ : range c) =
        hc.isEmbedding.toHomeomorph (⟨φ (inc z), h0⟩, ⟨0, by norm_num⟩) from Subtype.ext
          ((hΦB _ (h0.trans_le hε.le)).trans (hc0 ⟨_, h0⟩).symm), Homeomorph.symm_apply_apply]

end Canon.Chartwise
