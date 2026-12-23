import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageLoop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Scaffold
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.TietzeExtension

/-!
# A loop of a core that bounds no disc in the side

What sticks out of the side of a core is convex in a chart of the edge, so it slides within the
core into the disc that is the mouth, and a loop that is not null in the core moves into its part
in the side. As discs retreat into this part, it bounds no disc in the side.

## Main results

* `Canon.Sutured.Scaffold.exists_loop`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A compact convex body in the chart slides onto its middle plane when this is a disc in it. -/
private theorem exists_slide {C : Set (ℂ × ℝ)} (hCv : Convex ℝ C) {M : Type*}
    [TopologicalSpace M] (g : M → ℂ × ℝ) (hg : Continuous g)
    (hgi : Injective g) (hgC : ∀ m, g m ∈ C ∧ (g m).2 = 0)
    (f : M ≃ₜ closedBall (0 : ℂ) 1) (hgs : ∀ p ∈ C, p.2 = 0 → ∃ m, g m = p) :
    ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ, ContinuousOn (fun q : ℝ × (ℂ × ℝ) => H q.1 q.2) (Icc 0 1 ×ˢ C) ∧
      ∀ p ∈ C, H 0 p = p ∧ (H 1 p).2 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, H t p ∈ C) ∧
        (p.2 = 0 → ∀ t, H t p = p) := by
  classical
  have : CompactSpace M := f.symm.compactSpace
  let S : Set C := {p | p.1.2 = 0}
  have hS : IsClosed S :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  let g' : M → S := fun m => ⟨⟨g m, (hgC m).1⟩, (hgC m).2⟩
  have hg'b : Bijective g' := ⟨fun a b hab => hgi (congrArg (fun s : S => (s.1 : ℂ × ℝ)) hab),
    fun ⟨⟨p, hp⟩, hp0⟩ => let ⟨m, hm⟩ := hgs p hp hp0; ⟨m, Subtype.ext (Subtype.ext hm)⟩⟩
  let G : M ≃ₜ S := ((hg.subtype_mk _).subtype_mk _ : Continuous g').homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g' hg'b)
  obtain ⟨F, hF⟩ := (⟨fun s => (f (G.symm s) : ℂ), continuous_subtype_val.comp
    (f.continuous.comp G.symm.continuous)⟩ : C(S, ℂ)).exists_restrict_eq hS
  let ρ : C → ℂ × ℝ := fun p =>
    g (f.symm ⟨Chartwise.discRetraction (F p), Chartwise.discRetraction_mem _⟩)
  have hρc : Continuous ρ := hg.comp (f.symm.continuous.comp
    ((Chartwise.continuous_discRetraction.comp F.continuous).subtype_mk _))
  have hρ : ∀ p : C, p.1.2 = 0 → ρ p = p := fun p hp => by
    have h1 : F p = (f (G.symm ⟨p, hp⟩) : ℂ) := DFunLike.congr_fun hF (⟨p, hp⟩ : S)
    simp only [ρ, h1, Chartwise.discRetraction_of_mem (f _).2, Subtype.coe_eta, f.symm_apply_apply]
    exact congrArg (fun s : S => (s.1 : ℂ × ℝ)) (G.apply_symm_apply ⟨p, hp⟩)
  refine ⟨fun t p => if hp : p ∈ C then p + t • (ρ ⟨p, hp⟩ - p) else p, ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun q : ↥(Icc (0 : ℝ) 1 ×ˢ C) =>
      q.1.2 + q.1.1 • (ρ ⟨q.1.2, q.2.2⟩ - q.1.2)) ?_ fun q => by
        simp only [Set.domRestrict_apply, dif_pos q.2.2]
    exact (continuous_snd.comp continuous_subtype_val).add
      ((continuous_fst.comp continuous_subtype_val).smul ((hρc.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).sub
          (continuous_snd.comp continuous_subtype_val)))
  · simp only [dif_pos hp, zero_smul, add_zero, one_smul, add_sub_cancel, true_and]
    exact ⟨(hgC _).2, fun t ht => hCv.add_smul_sub_mem hp (hgC _).1 ht,
      fun hp0 t => by rw [hρ ⟨p, hp⟩ hp0, sub_self, smul_zero, add_zero]⟩

/-- Each core holds in the side a loop that bounds no disc there. -/
theorem Scaffold.exists_loop (S : Scaffold h) (hh : Continuous h) (i : Fin S.card) :
    ∃ f : ℂ → N, ContinuousOn f (sphere 0 1) ∧
      MapsTo f (sphere 0 1) {x | 0 ≤ h x ∧ 0 ≤ S.core i x} ∧
      ¬ ∃ g : ℂ → N, ContinuousOn g (closedBall 0 1) ∧
        MapsTo g (closedBall 0 1) {x | 0 ≤ h x} ∧ (sphere 0 1).EqOn g f := by
  let K := {x | 0 ≤ S.core i x}
  obtain ⟨γ, hγ⟩ : ∃ γ : C(Circle, K), ¬ γ.Nullhomotopic := (S.isStage i).exists_not_nullhomotopic
  obtain ⟨e, C, he, -, hCv, hCe, -, heC⟩ := S.finger i
  obtain ⟨f⟩ := S.mouth i
  have hB : ∀ x ∈ {x | 0 ≤ S.core i x ∧ h x ≤ 0}, e.symm x ∈ C ∧ x ∈ e.target := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := heC.ge hx
    rw [e.left_inv (hCe hp)]
    exact ⟨hp, e.map_source (hCe hp)⟩
  obtain ⟨H, hH, hH'⟩ := exists_slide hCv (fun m : {x | h x = 0 ∧ 0 ≤ S.core i x} => e.symm m.1)
    (e.continuousOn_symm.comp_continuous continuous_subtype_val
      fun m => (hB m ⟨m.2.2, m.2.1.le⟩).2)
    (fun a b hab => Subtype.ext (e.symm.injOn (hB a ⟨a.2.2, a.2.1.le⟩).2
      (hB b ⟨b.2.2, b.2.1.le⟩).2 hab))
    (fun m => ⟨(hB m ⟨m.2.2, m.2.1.le⟩).1,
      (he.eq_zero_iff _ (hCe (hB m ⟨m.2.2, m.2.1.le⟩).1)).1
        (by rw [e.right_inv (hB m ⟨m.2.2, m.2.1.le⟩).2]; exact m.2.1)⟩) f
    fun p hp hp0 => ⟨⟨e p, (he.eq_zero_iff p (hCe hp)).2 hp0, (heC.le ⟨p, hp, rfl⟩).1⟩,
      e.left_inv (hCe hp)⟩
  let r : I × K → N := fun q =>
    if h q.2.1 ≤ 0 then e (H q.1 (e.symm q.2.1)) else q.2.1
  have hrc : Continuous r := by
    refine continuous_if_le (hh.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
      ?_ (continuous_subtype_val.comp continuous_snd).continuousOn fun q hq => ?_
    · refine (e.continuousOn.mono hCe).comp (hH.comp
        ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          (e.continuousOn_symm.comp (continuous_subtype_val.comp continuous_snd).continuousOn
            fun q hq => (hB _ ⟨q.2.2, hq⟩).2))
        fun q hq => ⟨q.1.2, (hB _ ⟨q.2.2, hq⟩).1⟩)
        fun q hq => (hH' _ (hB _ ⟨q.2.2, hq⟩).1).2.2.1 _ q.1.2
    · obtain ⟨h1, h2⟩ := hB _ ⟨q.2.2, hq.le⟩
      rw [(hH' _ h1).2.2.2 ((he.eq_zero_iff _ (hCe h1)).1 (by rw [e.right_inv h2]; exact hq)),
        e.right_inv h2]
  have hrK : ∀ q, r q ∈ K := fun q => by
    by_cases hq : h q.2.1 ≤ 0
    · simp only [r, if_pos hq]
      exact (heC.le ⟨_, (hH' _ (hB _ ⟨q.2.2, hq⟩).1).2.2.1 _ q.1.2, rfl⟩).1
    · simp only [r, if_neg hq]
      exact q.2.2
  have hrS : ∀ z : Circle, r (1, γ z) ∈ {x | 0 ≤ h x ∧ 0 ≤ S.core i x} := fun z => by
    refine ⟨?_, hrK _⟩
    by_cases hq : h (γ z).1 ≤ 0
    · simp only [r, if_pos hq]
      have h1 := hH' _ (hB _ ⟨(γ z).2, hq⟩).1
      exact ((he.eq_zero_iff _ (hCe (h1.2.2.1 1 ⟨zero_le_one, le_rfl⟩))).2 h1.2.1).ge
    · simp only [r, if_neg hq]
      exact (not_le.1 hq).le
  let γ₁ : C(Circle, {x | 0 ≤ h x ∧ 0 ≤ S.core i x}) := ⟨fun z => ⟨r (1, γ z), hrS z⟩,
    (hrc.comp (continuous_const.prodMk γ.continuous)).subtype_mk _⟩
  classical
  let g₁ : ℂ → N := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then
      γ₁ ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩ else γ₁ 1
  have hg₁ : ∀ z : Circle, g₁ z = γ₁ z := fun z =>
    dif_pos (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z))
  refine ⟨g₁, ?_, fun z hz => ?_, fun ⟨g, hg, hgm, hge⟩ => hγ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_subtype_val.comp γ₁.continuous).comp
      (continuous_subtype_val.subtype_mk fun z : sphere (0 : ℂ) 1 => z.2)).congr fun z => by
        simp only [Set.domRestrict_apply, g₁, dif_pos z.2]
        rfl
  · simp only [g₁, dif_pos hz]
    exact (γ₁ _).2
  · let γO : C(Circle, {x | 0 ≤ h x}) :=
      ⟨fun z => ⟨γ₁ z, (γ₁ z).2.1⟩, (continuous_subtype_val.comp γ₁.continuous).subtype_mk _⟩
    have hnull : γ₁.Nullhomotopic := (S.discsRetreat i).nullhomotopic γ₁ γO (fun z => rfl)
      (Chartwise.nullhomotopic_of_disc hg hgm γO fun z =>
        (hg₁ z).symm.trans (hge (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z))).symm)
    let incl : C({x | 0 ≤ h x ∧ 0 ≤ S.core i x}, K) :=
      ⟨Set.inclusion fun x hx => hx.2, continuous_inclusion _⟩
    obtain ⟨y, hy⟩ := hnull.comp_right incl
    refine ⟨y, ContinuousMap.Homotopic.trans (g := incl.comp γ₁) ⟨{
      toFun := fun q => ⟨r (q.1, γ q.2), hrK _⟩
      continuous_toFun := (hrc.comp (continuous_fst.prodMk
        (γ.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z => Subtype.ext ?_
      map_one_left := fun z => rfl }⟩ hy⟩
    by_cases hq : h (γ z).1 ≤ 0
    · obtain ⟨h1, h2⟩ := hB _ ⟨(γ z).2, hq⟩
      simp only [r, if_pos hq, Set.Icc.coe_zero, (hH' _ h1).1, e.right_inv h2]
    · simp only [r, if_neg hq]

end Canon.Sutured

end
