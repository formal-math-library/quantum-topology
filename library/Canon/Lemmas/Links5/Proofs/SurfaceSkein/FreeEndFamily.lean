/-
Directions, normals and the free ends of the ribbons of a moving ribbon diagram over a surface.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Frames
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.LegFamily

/-!
# Directions, normals and free ends of moving ribbons

The directions and the normals along the ribbons of a smooth family of ribbon diagrams over a
surface depend continuously on the time. At a free end the ribbon stands vertically over a point of
an object, and the framing vector of this point extends to smooth vectors in the band.

## Main results

* `Links5.SurfaceSkein.exists_direction`: the directions.
* `Links5.SurfaceSkein.exists_freeEnd`: the framing vectors at a free end.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function Filter
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject)
open FurtherNotions FurtherNotions.SurfaceDeformation FurtherNotions.RibbonGraphB.SurfaceDiagram
open RibbonGraphB (SurfaceDiagram IsOrientedAtlas IsSurfaceVerticalEnd spaceDeriv level outward
  det3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {Γ : RibbonGraphB} {x : Γ.Colouring C} {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ}
  {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

/-- The directions of the ribbons of a smooth family are continuous in time and parameter. -/
theorem exists_direction (hs : IsSmoothFamily univ γ ν κ) (r : Fin Γ.ribbons) :
    ∃ T : ℝ × ℝ → (ℝ × ℝ) × ℝ, Continuous (fun p =>
        (⟨γ r p, T p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) ∧
      ∀ t s, triple (T (t, s)) = outward (Γ.dir r) • spaceDeriv (fun s => γ r (t, s)) s 1 := by
  have hγ := contMDiff_strand hs r
  refine ⟨fun p => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (γ r) p
    ((0, outward (Γ.dir r)) : ℝ × ℝ), ?_, fun t s => ?_⟩
  · have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p : ℝ × ℝ =>
        (⟨p, (0, outward (Γ.dir r))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact (ContMDiff.continuous_tangentMap hγ (by simp)).comp h.continuous
  · rw [← RibbonGraphB.spaceDeriv_smul, RibbonGraphB.spaceDeriv_comp (P := γ r)
      (g := fun s : ℝ => (t, s)) (hγ.mdifferentiableAt (by simp)) (hasFDerivAt_prodMk_right t s),
      RibbonGraphB.spaceDeriv_eq_mfderiv (hγ.mdifferentiableAt (by simp))]
    simp

/-- The normals of the ribbons of a smooth family are smooth in time and parameter. -/
theorem contMDiff_normal_of_family (hs : IsSmoothFamily univ γ ν κ) (r : Fin Γ.ribbons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ fun p =>
      (⟨γ r p, triple.symm (ν r p)⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)) := by
  obtain ⟨-, h1⟩ := hs.strand r
  obtain ⟨h2, h3⟩ := hs.framing r
  rw [univ_prod_univ] at h1 h2 h3
  exact fun p => contMDiffAt_tangent_prod (contMDiffOn_univ.1 h2 p)
    (contDiffOn_univ.1 h1).contDiffAt (contDiffOn_univ.1 h3).contDiffAt

variable [IsOrientedAtlas M] {U : Opens M} {A B : RibbonGraphB.SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {X Y Z : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}

/-- At a free end the direction of the ribbon, the framing vector of the point of the object and the
normal form a positive frame. -/
theorem det3_pos_of_verticalEnd (S : SurfaceDiagram U A B) {b : Fin S.graph.ribbons × Bool}
    {top : Bool} {i : Fin Z.size} (hup : Z.upward i = S.graph.upward b top)
    (h : IsSurfaceVerticalEnd (S.strand b.1) (S.framing b.1) b.2 top (framedPoint Z i).1) :
    0 < det3 (outward (S.graph.dir b.1) • spaceDeriv (S.strand b.1) (level b.2) 1)
      (triple ((Z.point i).2, 0)) (S.framing b.1 (level b.2)) := by
  obtain ⟨h1, h2⟩ := S.speed_ne_of_verticalEnd b.1 h
  obtain ⟨h3, h4⟩ := RibbonGraphB.spaceDeriv_horizontal_eq_zero (RibbonGraphB.level_mem_Icc b.2)
    ((S.strand_contMDiff b.1).1.mdifferentiableAt (by simp))
    (h.2.2.mono fun y hy => hy.1.trans (congrArg Prod.fst h.1).symm)
  have h5 := det3_normalOf_pos (Z.upward i) (Z.framing_ne_zero i) (abs_pos.2 h1) one_pos 0
  have h6 : outward (S.graph.dir b.1) • spaceDeriv (S.strand b.1) (level b.2) 1 =
      (0, 0, |S.speed b.1 (level b.2)| * outward (Z.upward i)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [h3]
    · simp [h4]
    · show outward (S.graph.dir b.1) * (spaceDeriv (S.strand b.1) (level b.2) 1).2.2 = _
      rw [hup, S.spaceDeriv_snd_snd, RibbonGraphB.upward]
      rcases lt_or_gt_of_ne h1 with h7 | h7
      · have h8 : b.2 = !top := by
          have := mt h2.2 h7.not_gt
          revert this
          cases b.2 <;> cases top <;> simp
        rw [abs_of_neg h7, h8]
        cases top <;> cases S.graph.dir b.1 <;> simp [outward]
      · rw [abs_of_pos h7, h2.1 h7]
        cases top <;> cases S.graph.dir b.1 <;> simp [outward]
  rw [h6, h.2.1]
  simp only [one_mul] at h5
  exact h5

/-- **The framing vectors at a free end of a moving diagram** extend to smooth vectors `β` along the
ribbon, which are constant where the ribbon is vertical. -/
theorem exists_freeEnd [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y),
      S.data = dataAt x γ ν κ t) {b : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b) :
    ∃ (O : Set (ℝ × ℝ)) (β : ℝ × ℝ → (ℝ × ℝ) × ℝ), IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun p =>
        (⟨γ b.1 p, β p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) O ∧
      ∀ t, (t, level b.2) ∈ O ∧
        0 < det3 (outward (Γ.dir b.1) • spaceDeriv (fun s => γ b.1 (t, s)) (level b.2) 1)
          (triple (β (t, level b.2))) (ν b.1 (t, level b.2)) ∧
        (∀ i : Fin X.size, γ b.1 (t, level b.2) = ((X.point i).proj, 0) →
          ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), β (t, s) = ((X.point i).2, 0)) ∧
        ∀ i : Fin Y.size, γ b.1 (t, level b.2) = ((Y.point i).proj, 1) →
          ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), β (t, s) = ((Y.point i).2, 0) := by
  have key : ∀ (Z : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M) (i : Fin Z.size) (top : Bool),
      Z.upward i = Γ.upward b top →
      (∀ t, IsSurfaceVerticalEnd (fun s => γ b.1 (t, s)) (fun s => ν b.1 (t, s)) b.2 top
        (framedPoint Z i).1) →
      ∃ (O : Set (ℝ × ℝ)) (β : ℝ × ℝ → (ℝ × ℝ) × ℝ), IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun p =>
        (⟨γ b.1 p, β p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) O ∧
      ∀ t, (t, level b.2) ∈ O ∧
        0 < det3 (outward (Γ.dir b.1) • spaceDeriv (fun s => γ b.1 (t, s)) (level b.2) 1)
          (triple (β (t, level b.2))) (ν b.1 (t, level b.2)) ∧
        ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), β (t, s) = ((Z.point i).2, 0) := by
    intro Z i top hup h
    obtain ⟨V, hV, hVs⟩ := exists_field_apply_eq (Z.point i).proj (Z.point i).2
    have h1 : ∀ t, (γ b.1 (t, level b.2)).1 = (Z.point i).proj := fun t => congrArg Prod.fst (h t).1
    refine ⟨{p | ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞
      (fun q => (⟨γ b.1 q, (V (γ b.1 q).1, 0)⟩ :
        TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) q}, fun p => (V (γ b.1 p).1, 0),
      isOpen_setOfPred_eventually_nhds, fun p hp => hp.self_of_nhds.contMDiffWithinAt, fun t =>
      ⟨eventually_contMDiffAt_extension (.of_forall fun q => (contMDiff_strand hs b.1).contMDiffAt)
        ((h1 t).symm ▸ hVs) 0, ?_, ?_⟩⟩
    · have := det3_pos_of_verticalEnd (ofData _ (hS t)) (b := b) hup (h t)
      beta_reduce
      rw [h1, hV]
      exact this
    · filter_upwards [(h t).2.2] with s hs
      rw [hs.1]
      exact congrArg (·, (0 : ℝ)) hV
  obtain ⟨top, a, ha, h⟩ := exists_verticalEnd_of_family hs hS (r := b.1) (e := b.2) hb
  obtain ⟨top', a', ha', -, hup, h'⟩ := (ofData _ (hS 0)).free_end b hb
  have h0 := h'.1.symm.trans (h 0).1
  obtain rfl := RibbonGraphB.level_injective (congrArg Prod.snd h0)
  obtain rfl := RibbonGraphB.SurfaceBoundary.position_injective _ a' ha' a ha
    (congrArg Prod.fst h0)
  cases top'
  · obtain ⟨i, rfl⟩ := ha
    obtain ⟨O, β, hO, hβ, h2⟩ := key X i false hup h
    refine ⟨O, β, hO, hβ, fun t => ⟨(h2 t).1, (h2 t).2.1, fun j hj => ?_, fun j hj => ?_⟩⟩
    · obtain rfl : i = j := X.injective_proj (congrArg Prod.fst ((h t).1.symm.trans hj))
      exact (h2 t).2.2
    · simpa [level] using congrArg Prod.snd ((h t).1.symm.trans hj)
  · obtain ⟨i, rfl⟩ := ha
    obtain ⟨O, β, hO, hβ, h2⟩ := key Y i true hup h
    refine ⟨O, β, hO, hβ, fun t => ⟨(h2 t).1, (h2 t).2.1, fun j hj => ?_, fun j hj => ?_⟩⟩
    · simpa [level] using congrArg Prod.snd ((h t).1.symm.trans hj)
    · obtain rfl : i = j := Y.injective_proj (congrArg Prod.fst ((h t).1.symm.trans hj))
      exact (h2 t).2.2

end Links5.SurfaceSkein

end
