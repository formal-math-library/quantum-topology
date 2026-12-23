/-
A glueing is a glueing with connected glued surface beside an untouched surface.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.ComponentSplit
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutRank
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SourceTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Glueing

/-!
# Glueings of disconnected surfaces

The seam of a glueing lies in one component of the glued surface, and the collapse matches the
rest of the glued surface with an open and closed part of the surface which is glued.  So both
surfaces are disjoint unions, up to diffeomorphisms over which the collapse is a glueing with
connected glued surface on the first summands and the identity on the second ones.

## Main results

* `FarTopology.ConformalBlocks.Comparison.exists_glueing_restrict`: glueings restrict to summands.
* `FarTopology.ConformalBlocks.Comparison.exists_markedDiffeo_of_collapse_inr`: off the seam
  summands are matched.
* `FarTopology.ConformalBlocks.Comparison.exists_split_of_glueing`: glueings split.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.Comparison

variable {S A T T' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}

/-- The retraction of a disjoint union to the first summand has the identity as differential
there. -/
theorem mfderiv_sumElim_id_const (x y : S.surface.carrier) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 2) (Sum.elim id (fun _ => x) : S.surface.carrier ⊕ T.surface.carrier → _)
      (Sum.inl y) v = v := by
  rw [← Manifold.mfderiv_comp_inl]
  change mfderiv (𝓡 2) (𝓡 2) id y v = v
  rw [mfderiv_id]
  rfl

/-- **Glueing data restrict to a summand**: data of a disjoint union at two points of the first
summand, whose collapse respects the summands, are those of data of the first summands. -/
theorem exists_glueing_restrict
    (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (A.union T'))
    (hl : ∀ a, ∃ x, G'.collapse (Sum.inl a) = Sum.inl x)
    (hr : ∀ b, ∃ x, G'.collapse (Sum.inr b) = Sum.inr x) :
    ∃ (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (G : S.Glueing p q c A), ∀ a, G'.collapse (Sum.inl a) = Sum.inl (G.collapse a) := by
  let rS : (S.union T).surface.carrier → S.surface.carrier :=
    Sum.elim id fun _ => (p : S.surface.carrier)
  have hrS : ContMDiff (𝓡 2) (𝓡 2) ∞ rS := contMDiff_id.sumElim contMDiff_const
  have hseam : ∀ u, ∃ a, G'.seam u = Sum.inl a := fun u => by
    rcases e : G'.seam u with a | b
    · exact ⟨a, rfl⟩
    · obtain ⟨x, hx⟩ := hr b
      rw [← e, G'.collapse_seam] at hx
      cases hx
  obtain ⟨a₀, -⟩ := hseam (S.ray p)
  let rA : (A.union T').surface.carrier → A.surface.carrier := Sum.elim id fun _ => a₀
  let col : A.surface.carrier → S.surface.carrier := fun a => rS (G'.collapse (Sum.inl a))
  have hcol : ∀ a, G'.collapse (Sum.inl a) = Sum.inl (col a) := fun a => by
    obtain ⟨x, hx⟩ := hl a
    show _ = Sum.inl (rS (G'.collapse (Sum.inl a)))
    rw [hx]
    rfl
  let c₀ : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) := c'
  let seam : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) → A.surface.carrier :=
    fun u => rA (G'.seam u)
  have hseam' : ∀ u, G'.seam u = Sum.inl (seam u) := fun u => by
    obtain ⟨a, ha⟩ := hseam u
    show _ = Sum.inl (rA (G'.seam u))
    rw [ha]
    rfl
  have hrange : ∀ a, a ∈ range seam ↔ Sum.inl a ∈ range G'.seam := fun a =>
    ⟨fun ⟨u, hu⟩ => ⟨u, (hseam' u).trans (congrArg Sum.inl hu)⟩,
      fun ⟨u, hu⟩ => ⟨u, Sum.inl_injective ((hseam' u).symm.trans hu)⟩⟩
  obtain ⟨hne, E, hE, hEo, hEr⟩ := G'.isGlueingMap
  obtain ⟨P, Q, L, R, Ψ, ε, hε, hP, hP0, hL, hQ, hQ0, hR, hc, hΨ, hΨ0, hpos, hneg⟩ :=
    G'.exists_polar
  obtain ⟨δ, hδ, hδP, hδQ⟩ : ∃ δ > 0, (∀ v, ‖v‖ < δ → ∃ x, P v = Sum.inl x) ∧
      ∀ v, ‖v‖ < δ → ∃ x, Q v = Sum.inl x := by
    have h : ∀ (P : EuclideanSpace ℝ (Fin 2) → (S.union T).surface.carrier) (x : S.surface.carrier),
        Continuous P → P 0 = Sum.inl x → ∃ δ > 0, ∀ v, ‖v‖ < δ → ∃ x, P v = Sum.inl x := by
      intro P x hP hx
      obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1
        (hP.continuousAt.preimage_mem_nhds (isOpen_range_inl.mem_nhds ⟨x, hx.symm⟩))
      exact ⟨δ, hδ, fun v hv => (h (mem_ball_zero_iff.2 hv)).imp fun _ h => h.symm⟩
    obtain ⟨δ₁, h₁, hP₁⟩ := h P p hP.continuous hP0
    obtain ⟨δ₂, h₂, hQ₂⟩ := h Q q hQ.continuous hQ0
    exact ⟨min δ₁ δ₂, lt_min h₁ h₂, fun v hv => hP₁ v (hv.trans_le (min_le_left _ _)),
      fun v hv => hQ₂ v (hv.trans_le (min_le_right _ _))⟩
  have hlaw : ∀ (P : EuclideanSpace ℝ (Fin 2) → (S.union T).surface.carrier) y v,
      G'.collapse y = P v → (∃ x, P v = Sum.inl x) → col (rA y) = rS (P v) := by
    intro P y v hy ⟨x, hx⟩
    rcases y with a | b
    · exact congrArg rS hy
    · obtain ⟨z, hz⟩ := hr b
      rw [hy, hx] at hz
      cases hz
  refine ⟨c₀, {
    isGlueingMap := ?_
    seam := seam
    collapse := col
    injective_seam := fun u v h => G'.injective_seam
      ((hseam' u).trans ((congrArg Sum.inl h).trans (hseam' v).symm))
    collapse_seam := fun u => by
      exact Sum.inl_injective ((hcol _).symm.trans ((congrArg G'.collapse (hseam' u)).symm.trans
        (G'.collapse_seam u)))
    bijOn_collapse := ?_
    contMDiffOn_collapse := hrS.comp_contMDiffOn
      (G'.contMDiffOn_collapse.comp ContMDiff.inl.contMDiffOn fun a ha h => ha ((hrange a).2 h))
    preservesAt_collapse := fun a ha => ?_
    exists_polar := ?_
    continuous_pinch := ?_
    mem_points_iff := fun a => ?_
    ray_eq := fun a x hx => ?_
    lagrangian_eq := ?_ }, hcol⟩
  · exact ⟨fun h => hne (congrArg (S.sumInl T) h), E, hE, hEo, hEr⟩
  · refine ⟨fun a ha hmem => ?_, fun a ha b hb h => ?_, fun x hx => ?_⟩
    · refine G'.bijOn_collapse.mapsTo (fun h => ha ((hrange a).2 h)) ?_
      rw [hcol]
      exact hmem.imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact Sum.inl_injective (G'.bijOn_collapse.injOn (fun h' => ha ((hrange a).2 h'))
        (fun h' => hb ((hrange b).2 h')) (by rw [hcol, hcol, h]))
    · have hx' : (Sum.inl x : (S.union T).surface.carrier) ∈
          ({((S.sumInl T p : (S.union T).points) : (S.union T).surface.carrier),
            ((S.sumInl T q : (S.union T).points) : (S.union T).surface.carrier)}ᶜ :
            Set (S.union T).surface.carrier) := fun h =>
        hx (h.imp (fun e => Sum.inl_injective e) fun e => Sum.inl_injective e)
      obtain ⟨y, hy, hyx⟩ := G'.bijOn_collapse.surjOn hx'
      rcases y with a | b
      · exact ⟨a, fun h => hy ((hrange a).1 h), Sum.inl_injective ((hcol a).symm.trans hyx)⟩
      · obtain ⟨z, hz⟩ := hr b
        rw [hyx] at hz
        cases hz
  · have h := (Manifold.Orientation.preservesAt_comp_inl_iff A.surface.orientation
      T'.surface.orientation _ G'.collapse a).2
      (G'.preservesAt_collapse _ fun h => ha ((hrange a).2 h))
    erw [show G'.collapse ∘ Sum.inl = Sum.inl ∘ col from funext hcol] at h
    exact (Manifold.Orientation.preservesAt_inl_comp_iff S.surface.orientation
      T.surface.orientation _ col a).1 h
  · have hd : ∀ (P : EuclideanSpace ℝ (Fin 2) → (S.union T).surface.carrier)
        (x : S.surface.carrier),
        ContMDiff (𝓡 2) (𝓡 2) ∞ P → P 0 = Sum.inl x → ∀ v,
        mfderiv (𝓡 2) (𝓡 2) (rS ∘ P) 0 v = mfderiv (𝓡 2) (𝓡 2) P 0 v := by
      intro P x hP hx v
      rw [mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2)) (hrS.mdifferentiableAt (by simp))
        (hP.mdifferentiableAt (by simp)), hx]
      exact mfderiv_sumElim_id_const _ _ _
    refine ⟨rS ∘ P, rS ∘ Q, L, R, rA ∘ Ψ, min ε δ, lt_min hε hδ, hrS.comp hP,
      congrArg rS hP0, fun v => (hL v).trans (hd P p hP hP0 v).symm, hrS.comp hQ,
      congrArg rS hQ0, fun v => (hR v).trans (hd Q q hQ hQ0 v).symm, hc, fun θ => ?_,
      fun θ => congrArg rA (hΨ0 θ), fun r θ h1 h2 => ?_, fun r θ h1 h2 => ?_⟩
    · refine (hΨ θ).comp (𝓡 2) A.surface.carrier ?_
      rw [hΨ0, hseam']
      exact isLocalDiffeomorphAt_sumElim_id_const a₀ _
    · refine hlaw P _ _ (hpos r θ h1 (h2.trans_le (min_le_left _ _))) (hδP _ ?_)
      rw [CurveGlueing.norm_polar h1.le]
      exact h2.trans_le (min_le_right _ _)
    · have h1' : -r < min ε δ := by linarith
      refine hlaw Q _ _ (hneg r θ (by linarith [min_le_left ε δ]) h2) (hδQ _ ?_)
      rw [CurveGlueing.norm_polar (by linarith)]
      exact h1'.trans_le (min_le_right _ _)
  · -- the natural map of the pinched surfaces has a retraction
    let ρ : Pinch ((S.sumInl T p : (S.union T).points) : (S.union T).surface.carrier)
        ((S.sumInl T q : (S.union T).points) : (S.union T).surface.carrier) →
        Pinch (p : S.surface.carrier) q :=
      Quotient.lift (fun x => pinchMap (p : S.surface.carrier) q (rS x)) (by
        rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [rfl, pinchMap_left_eq_right _ _, (pinchMap_left_eq_right _ _).symm])
    have hρ : Continuous ρ :=
      ((pinchMap (p : S.surface.carrier) q).continuous.comp hrS.continuous).quotient_lift _
    exact hρ.comp (G'.continuous_pinch.comp continuous_inl)
  · rw [← Finset.inl_mem_disjSum (t := T'.points), show Sum.inl a ∈ A.points.disjSum T'.points ↔ _
      from G'.mem_points_iff (Sum.inl a), hcol, hrange]
    exact and_congr_right' Finset.inl_mem_disjSum
  · obtain ⟨D, hD, hDr⟩ := G'.ray_eq (A.sumInl T' a) (S.sumInl T x)
      ((hcol _).trans (congrArg Sum.inl hx))
    refine ⟨D, fun v => (hD v).trans ?_, hDr⟩
    change mfderiv (𝓡 2) (𝓡 2) G'.collapse (Sum.inl a.1) v = mfderiv (𝓡 2) (𝓡 2) col a.1 v
    erw [← Manifold.mfderiv_comp_inl, show G'.collapse ∘ Sum.inl = Sum.inl ∘ col from funext hcol]
    exact LinearMap.congr_fun (congrArg ContinuousLinearMap.toLinearMap
      (Manifold.mfderiv_inl_comp col a.1)) v
  · let n := pinchMap (p : S.surface.carrier) q
    let n' : C(S.surface.carrier ⊕ T.surface.carrier,
        Pinch (Sum.inl (p : S.surface.carrier) : S.surface.carrier ⊕ T.surface.carrier)
          (Sum.inl (q : S.surface.carrier))) := pinchMap _ _
    let K : C(A.surface.carrier ⊕ T'.surface.carrier,
        Pinch (Sum.inl (p : S.surface.carrier) : S.surface.carrier ⊕ T.surface.carrier)
          (Sum.inl (q : S.surface.carrier))) :=
      ⟨fun y => n' (G'.collapse y), G'.continuous_pinch⟩
    let jS : C(S.surface.carrier, S.surface.carrier ⊕ T.surface.carrier) :=
      ⟨Sum.inl, continuous_inl⟩
    let jT : C(T.surface.carrier, S.surface.carrier ⊕ T.surface.carrier) :=
      ⟨Sum.inr, continuous_inr⟩
    let jA : C(A.surface.carrier, A.surface.carrier ⊕ T'.surface.carrier) :=
      ⟨Sum.inl, continuous_inl⟩
    let i : C(Pinch (p : S.surface.carrier) q,
        Pinch (Sum.inl (p : S.surface.carrier) : S.surface.carrier ⊕ T.surface.carrier)
          (Sum.inl (q : S.surface.carrier))) :=
      ⟨Quotient.lift (fun x => n' (Sum.inl x)) (by
          rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [rfl, pinchMap_left_eq_right _ _, (pinchMap_left_eq_right _ _).symm]),
        (n'.continuous.comp continuous_inl).quotient_lift _⟩
    let π : C(Pinch (Sum.inl (p : S.surface.carrier) : S.surface.carrier ⊕ T.surface.carrier)
        (Sum.inl (q : S.surface.carrier)), Pinch (p : S.surface.carrier) q ⊕ T.surface.carrier) :=
      ⟨Quotient.lift (Sum.map n id) (by
          rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [rfl, congrArg Sum.inl (pinchMap_left_eq_right _ _),
            congrArg Sum.inl (pinchMap_left_eq_right _ _).symm]),
        (n.continuous.sumMap continuous_id).quotient_lift _⟩
    have hmap : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        (g : C(Y, Z)) (h : C(X, Y)) a, singularCohomologyB.map ℤ ℤ 1 h
          (singularCohomologyB.map ℤ ℤ 1 g a) = singularCohomologyB.map ℤ ℤ 1 (g.comp h) a :=
      fun g h a => by rw [singularCohomologyB.map_comp]; rfl
    have hA : (A.union T').lagrangian.map (restrictFst A.surface T'.surface) = A.lagrangian := by
      refine le_antisymm ?_ fun a ha => ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact hz.1
      · obtain ⟨z, hz₁, hz₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
          (X := A.surface.carrier) (Y := T'.surface.carrier) ℤ ℤ 1 a 0
        exact ⟨z, ⟨show _ ∈ A.lagrangian from hz₁ ▸ ha,
          show _ ∈ T'.lagrangian from hz₂ ▸ zero_mem _⟩, hz₁⟩
    rw [← hA, G'.lagrangian_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨singularCohomologyB.map ℤ ℤ 1 i b, ?_, ?_⟩
      · have e : singularCohomologyB.map ℤ ℤ 1 n (singularCohomologyB.map ℤ ℤ 1 i b) =
            singularCohomologyB.map ℤ ℤ 1 jS (singularCohomologyB.map ℤ ℤ 1 n' b) :=
          (hmap i n b).trans (hmap n' jS b).symm
        exact (congrArg (· ∈ S.lagrangian) e).mpr hb.1
      · refine (hmap i _ b).trans (Eq.trans ?_ (hmap K jA b).symm)
        exact congrArg (fun k => singularCohomologyB.map ℤ ℤ 1 k b)
          (ContinuousMap.ext fun a => congrArg n' (hcol a).symm)
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨z, hz₁, hz₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
        (X := Pinch (p : S.surface.carrier) q) (Y := T.surface.carrier) ℤ ℤ 1 b 0
      subst hz₁
      refine ⟨_, ⟨singularCohomologyB.map ℤ ℤ 1 π z, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · have e : singularCohomologyB.map ℤ ℤ 1 jS
            (singularCohomologyB.map ℤ ℤ 1 n' (singularCohomologyB.map ℤ ℤ 1 π z)) =
            singularCohomologyB.map ℤ ℤ 1 n
              (singularCohomologyB.map ℤ ℤ 1 ⟨Sum.inl, continuous_inl⟩ z) :=
          (((congrArg _ (hmap π n' z)).trans (hmap _ jS z)).trans
            (congrArg (fun k => singularCohomologyB.map ℤ ℤ 1 k z)
              (ContinuousMap.ext fun _ => rfl : (π.comp n').comp jS =
                (⟨Sum.inl, continuous_inl⟩ : C(Pinch (p : S.surface.carrier) q, _)).comp n))).trans
            (hmap _ n z).symm
        exact (congrArg (· ∈ S.lagrangian) e).mpr hb
      · have e : singularCohomologyB.map ℤ ℤ 1 jT
            (singularCohomologyB.map ℤ ℤ 1 n' (singularCohomologyB.map ℤ ℤ 1 π z)) = 0 :=
          (((congrArg _ (hmap π n' z)).trans (hmap _ jT z)).trans
            (congrArg (fun k => singularCohomologyB.map ℤ ℤ 1 k z)
              (ContinuousMap.ext fun _ => rfl : (π.comp n').comp jT =
                (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, _))))).trans hz₂
        exact (congrArg (· ∈ T.lagrangian) e).mpr (zero_mem _)
      · refine ((congrArg (singularCohomologyB.map ℤ ℤ 1 jA) (hmap π K z)).trans
          (hmap _ jA z)).trans (Eq.trans ?_ (hmap _ _ z).symm)
        refine congrArg (fun k => singularCohomologyB.map ℤ ℤ 1 k z) (ContinuousMap.ext fun a => ?_)
        exact (congrArg (fun w => π (n' w)) (hcol a)).trans rfl

/-- The second summands are matched by a diffeomorphism of marked surfaces, when glueing data at
two points of the first summand respect the summands. -/
theorem exists_markedDiffeo_of_collapse_inr
    (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (A.union T'))
    (hl : ∀ a, ∃ x, G'.collapse (Sum.inl a) = Sum.inl x)
    (hr : ∀ b, ∃ x, G'.collapse (Sum.inr b) = Sum.inr x) :
    ∃ k : Morphism.MarkedDiffeo T' T, ∀ b, G'.collapse (Sum.inr b) = Sum.inr (k.1 b) := by
  choose k hk using hr
  have hoff : ∀ b, (Sum.inr b : (A.union T').surface.carrier) ∉ range G'.seam := by
    rintro b ⟨u, hu⟩
    have h := G'.collapse_seam u
    rw [hu, hk] at h
    cases h
  have hat : ∀ b, ContMDiffAt (𝓡 2) (𝓡 2) ∞ G'.collapse (Sum.inr b) := fun b =>
    G'.contMDiffOn_collapse.contMDiffAt (G'.isClosed_range_seam.isOpen_compl.mem_nhds (hoff b))
  have hsmooth : ContMDiff (𝓡 2) (𝓡 2) ∞ k := fun b => by
    have h : k = (Sum.elim (fun _ => k b) id : (S.union T).surface.carrier → _) ∘
        G'.collapse ∘ Sum.inr := funext fun b' =>
      (congrArg (Sum.elim (fun _ => k b) id : (S.union T).surface.carrier → _) (hk b')).symm
    rw [h]
    exact ((contMDiff_const.sumElim contMDiff_id) _).comp b
      ((hat b).comp b ContMDiff.inr.contMDiffAt)
  have heq : G'.collapse ∘ Sum.inr = Sum.inr ∘ k := funext hk
  have hpres : T'.surface.orientation.Preserves T.surface.orientation k := fun b => by
    have h := (Manifold.Orientation.preservesAt_comp_inr_iff A.surface.orientation
      T'.surface.orientation _ G'.collapse b).2 (G'.preservesAt_collapse _ (hoff b))
    erw [heq] at h
    exact (Manifold.Orientation.preservesAt_inr_comp_iff S.surface.orientation
      T.surface.orientation _ k b).1 h
  have hderiv : ∀ b (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡 2) (𝓡 2) G'.collapse (Sum.inr b) v = mfderiv (𝓡 2) (𝓡 2) k b v := fun b v => by
    erw [← Manifold.mfderiv_comp_inr, heq]
    exact LinearMap.congr_fun (congrArg ContinuousLinearMap.toLinearMap
      (Manifold.mfderiv_inr_comp k b)) v
  have hbij : Bijective k := by
    refine ⟨fun a b h => Sum.inr_injective (G'.bijOn_collapse.injOn (hoff a) (hoff b)
      (by rw [hk, hk, h])), fun x => ?_⟩
    obtain ⟨y, -, hy⟩ := G'.bijOn_collapse.surjOn (show (Sum.inr x : (S.union T).surface.carrier) ∈
      ({((S.sumInl T p : (S.union T).points) : (S.union T).surface.carrier),
        ((S.sumInl T q : (S.union T).points) : (S.union T).surface.carrier)}ᶜ : Set _) from
      fun h => h.elim Sum.inr_ne_inl Sum.inr_ne_inl)
    rcases y with a | b
    · obtain ⟨z, hz⟩ := hl a
      rw [hy] at hz
      cases hz
    · exact ⟨b, Sum.inr_injective ((hk b).symm.trans hy)⟩
  obtain ⟨e, he⟩ : ∃ e : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier, ⇑e = k :=
    Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hsmooth hbij fun b => by
      obtain ⟨D, hD, -⟩ := hpres b
      rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) k b) = ⇑D from funext fun v => (hD v).symm]
      exact D.bijective
  have hmem : ∀ b, k b ∈ T.points ↔ b ∈ T'.points := fun b => by
    rw [← Finset.inr_mem_disjSum (s := S.points), ← hk]
    exact (and_iff_right (hoff b)).symm.trans
      ((G'.mem_points_iff (Sum.inr b)).symm.trans Finset.inr_mem_disjSum)
  refine ⟨⟨e, he ▸ hpres, ?_, fun b hb => ?_⟩, fun b => by rw [he]; exact hk b⟩
  · ext x
    rw [he]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (hmem b).2 hb
    · intro hx
      obtain ⟨b, rfl⟩ := hbij.2 x
      exact ⟨b, (hmem b).1 hx, rfl⟩
  · obtain ⟨D, hD, hDr⟩ := G'.ray_eq (A.sumInr T' b) (S.sumInr T ⟨e b, hb⟩)
      ((hk _).trans (congrArg Sum.inr (congrFun he b).symm))
    refine Eq.trans (hDr.symm :) ?_
    change Module.Ray.map D (T'.ray b) = _
    induction T'.ray b using Module.Ray.ind with
    | h v hv =>
      erw [Module.Ray.map_apply, Module.Ray.map_apply]
      congr 1
      refine (hD v).trans ((hderiv b.1 v).trans ?_)
      rw [← he]
      rfl

variable {S' : MarkedSurface}

/-- **A glueing splits**: up to diffeomorphisms it is a glueing with connected glued surface
beside an untouched surface. -/
theorem exists_split_of_glueing (G : S.Glueing p q c S') :
    ∃ (S₀ A T : MarkedSurface) (p₀ q₀ : S₀.points)
      (c₀ : Module.RaySpace (TangentSpace (𝓡 2) (p₀ : S₀.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q₀ : S₀.surface.carrier)))
      (G₀ : S₀.Glueing p₀ q₀ c₀ A) (φ : Morphism.MarkedDiffeo (S₀.union T) S)
      (φ' : Morphism.MarkedDiffeo (A.union T) S'),
      ConnectedSpace A.surface.carrier ∧ φ.1 (Sum.inl p₀) = p ∧ φ.1 (Sum.inl q₀) = q ∧
        ∀ y, G.collapse (φ'.1 y) = φ.1 (Sum.map G₀.collapse id y) := by
  have : LocallyConnectedSpace S'.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  set y₀ := G.seam (S.ray p)
  set U := connectedComponent y₀
  have hU : IsClopen U := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hseam : range G.seam ⊆ U :=
    (isPreconnected_range_seam G).subset_connectedComponent (mem_range_self _)
  -- the image of the other components
  have := CurveGlueing.t2Space_pinch (p : S.surface.carrier) (q : S.surface.carrier)
  set n := pinchMap (p : S.surface.carrier) q
  set K := fun y => n (G.collapse y)
  have hK : ∀ y ∉ range G.seam, ∀ y', K y' = K y → y' = y := by
    intro y hy y' h
    have hp : G.collapse y ≠ p := fun h' => hy ((G.mem_range_seam_iff y).2 h')
    have e : G.collapse y' = G.collapse y := by
      rcases (pinchMap_eq_iff _ _ _ _).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
      exacts [h, absurd h (G.collapse_ne_right y), absurd h hp]
    exact G.bijOn_collapse.injOn (fun h' => hp (e ▸ (G.mem_range_seam_iff y').1 h')) hy e
  have hclosed : ∀ Z : Set S'.surface.carrier, IsClosed Z → IsClosed (n ⁻¹' (K '' Z)) :=
    fun Z hZ => (G.continuous_pinch.isClosedMap Z hZ).preimage n.continuous
  have hpre : ∀ y y', n (G.collapse y) = K y' → y ∈ U → y' ∈ U := fun y y' h hy => by
    by_contra hy'
    exact hy' (hK y' (fun h' => hy' (hseam h')) y h ▸ hy)
  set X := n ⁻¹' (K '' U)
  have hXc : Xᶜ = n ⁻¹' (K '' Uᶜ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := surjective_pinchMap_collapse G (n x)
      exact ⟨y, fun h => hx ⟨y, h, hy⟩, hy⟩
    · rintro ⟨y, hy, hyx⟩ ⟨y', hy', hy'x⟩
      exact hy (hpre y' y (hy'x.trans hyx.symm) hy')
  have hX : IsClopen X := ⟨hclosed U hU.1,
    isClosed_compl_iff.1 (by rw [hXc]; exact hclosed _ hU.2.isClosed_compl)⟩
  have hmem : ∀ y, G.collapse y ∈ X ↔ y ∈ U := fun y =>
    ⟨fun ⟨y', hy', h⟩ => hpre y' y h hy', fun h => ⟨y, h, rfl⟩⟩
  have hpX : (p : S.surface.carrier) ∈ X :=
    G.collapse_seam (S.ray p) ▸ (hmem y₀).2 mem_connectedComponent
  have hqX : (q : S.surface.carrier) ∈ X := by
    show n q ∈ K '' U
    rw [← pinchMap_left_eq_right]
    exact hpX
  obtain ⟨S₀, T, φ, hl, hr, hφ⟩ := exists_union_markedDiffeo S X hX
  obtain ⟨A, T', φ', hl', hr', hφ'⟩ := exists_union_markedDiffeo S' U hU
  let ψ : Morphism.MarkedDiffeo S (S₀.union T) := ⟨φ.1.symm, φ.2.symm⟩
  let ψ' : Morphism.MarkedDiffeo S' (A.union T') := ⟨φ'.1.symm, φ'.2.symm⟩
  have hpush : ∀ {X Y : MarkedSurface} (e : Morphism.MarkedDiffeo X Y),
      Morphism.push (Quot.mk _ e) X.lagrangian = Y.lagrangian →
      Morphism.push (Quot.mk _ (⟨e.1.symm, e.2.symm⟩ : Morphism.MarkedDiffeo Y X)) Y.lagrangian =
        X.lagrangian := by
    intro X Y e h
    rw [← h]
    refine Submodule.ext fun z => ?_
    show pullClass e (pullClass (⟨e.1.symm, e.2.symm⟩ : Morphism.MarkedDiffeo Y X) z) ∈
      X.lagrangian ↔ z ∈ X.lagrangian
    rw [pullClass_pullClass_symm]
  obtain ⟨p₁, q₁, c₁, G₁, hp₁, hq₁, hG₁⟩ :=
    exists_glueing_of_source_markedDiffeo_of_push G ψ (hpush φ hφ)
  obtain ⟨G₂, hG₂⟩ := StandardSpheres.exists_glueing_of_markedDiffeo_of_push G₁ ψ' (hpush φ' hφ')
  obtain ⟨x₁, hx₁⟩ := hl.ge hpX
  obtain ⟨x₂, hx₂⟩ := hl.ge hqX
  have hm : ∀ x (r : S.points), φ.1 (Sum.inl x) = r → x ∈ S₀.points := fun x r h =>
    Finset.inl_mem_disjSum.1 ((φ.2.apply_mem_points_iff _).1 (h ▸ r.2))
  obtain rfl : p₁ = S₀.sumInl T ⟨x₁, hm x₁ p hx₁⟩ :=
    Subtype.ext (hp₁.symm.trans ((φ.1.symm_apply_eq).2 hx₁.symm))
  obtain rfl : q₁ = S₀.sumInl T ⟨x₂, hm x₂ q hx₂⟩ :=
    Subtype.ext (hq₁.symm.trans ((φ.1.symm_apply_eq).2 hx₂.symm))
  have hcol : ∀ y, φ.1 (G₂.collapse y) = G.collapse (φ'.1 y) := fun y => by
    have h := hG₂ (φ'.1 y)
    rw [show ψ'.1 (φ'.1 y) = y from φ'.1.symm_apply_apply y, hG₁] at h
    rw [h]
    exact φ.1.apply_symm_apply _
  have hl₂ : ∀ a, ∃ x, G₂.collapse (Sum.inl a) = Sum.inl x := fun a => by
    obtain ⟨x, hx⟩ := hl.ge ((hmem _).2 (hl'.le (mem_range_self a)))
    exact ⟨x, φ.1.injective ((hcol _).trans hx.symm)⟩
  have hr₂ : ∀ b, ∃ x, G₂.collapse (Sum.inr b) = Sum.inr x := fun b => by
    obtain ⟨x, hx⟩ := hr.ge fun h => hr'.le (mem_range_self b) ((hmem _).1 h)
    exact ⟨x, φ.1.injective ((hcol _).trans hx.symm)⟩
  obtain ⟨c₀, G₀, hG₀⟩ := exists_glueing_restrict G₂ hl₂ hr₂
  obtain ⟨k, hk⟩ := exists_markedDiffeo_of_collapse_inr G₂ hl₂ hr₂
  refine ⟨S₀, A, T, _, _, c₀, G₀, φ,
    ⟨_, (MarkedSurface.Morphism.IsMarkedDiffeo.sum (Morphism.isMarkedDiffeo_refl A) k.2.symm).trans
      φ'.2⟩, ?_, hx₁, hx₂, ?_⟩
  · have hemb : Topology.IsEmbedding (φ'.1 ∘ Sum.inl) :=
      φ'.1.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.inl
    refine connectedSpace_iff_univ.2 ⟨?_, ?_⟩
    · obtain ⟨a, -⟩ := hl'.ge (mem_connectedComponent : y₀ ∈ U)
      exact ⟨a, trivial⟩
    · rw [← hemb.isInducing.isPreconnected_image, image_univ, hl']
      exact isPreconnected_connectedComponent
  · rintro (a | b)
    · exact (hcol (Sum.inl a)).symm.trans (congrArg φ.1 (hG₀ a))
    · refine (hcol (Sum.inr (k.1.symm b))).symm.trans (congrArg φ.1 ((hk _).trans ?_))
      exact congrArg Sum.inr (k.1.apply_symm_apply b)

end FarTopology.ConformalBlocks.Comparison
