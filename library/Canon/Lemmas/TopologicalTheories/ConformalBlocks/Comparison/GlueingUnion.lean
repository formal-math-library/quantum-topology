/-
Glueing data beside another marked surface.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Bordism.MarkedSurfaceUnion

/-!
# Glueing data beside another surface

Glueing data of a marked surface, with the identity of a second one beside them, are glueing data
of the disjoint union: the pinched union is the union of the pinched surface and the second
surface, so the induced Lagrangian subgroup is the direct sum.

## Main results

* `FarTopology.ConformalBlocks.exists_glueing_union`: the glueing of the disjoint union.
-/

open BordismB BordismB.MarkedSurface AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Glueing data beside another surface** are glueing data of the disjoint union. -/
theorem exists_glueing_union (G : S.Glueing p q c S') (T : MarkedSurface) :
    ∃ (c' : Module.RaySpace (TangentSpace (𝓡 2)
          (S.sumInl T p : (S.union T).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier)))
      (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T)),
      ∀ y, G'.collapse y = Sum.map G.collapse id y := by
  let seam' : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      S'.surface.carrier ⊕ T.surface.carrier := fun u => Sum.inl (G.seam u)
  have hseam : ∀ y, y ∈ range seam' ↔ ∃ a ∈ range G.seam, Sum.inl a = y := fun y =>
    ⟨fun ⟨u, hu⟩ => ⟨_, ⟨u, rfl⟩, hu⟩, fun ⟨a, ⟨u, hu⟩, ha⟩ => ⟨u, ha ▸ congrArg _ hu⟩⟩
  have hinl : ∀ {a}, (Sum.inl a : S'.surface.carrier ⊕ T.surface.carrier) ∉ range seam' →
      a ∉ range G.seam := fun h h' => h ((hseam _).2 ⟨_, h', rfl⟩)
  have hinl' : ∀ {a}, a ∉ range G.seam →
      (Sum.inl a : S'.surface.carrier ⊕ T.surface.carrier) ∉ range seam' := fun h h' => by
    obtain ⟨b, hb, hab⟩ := (hseam _).1 h'
    exact h (Sum.inl_injective hab ▸ hb)
  have hinr : ∀ b, (Sum.inr b : S'.surface.carrier ⊕ T.surface.carrier) ∉ range seam' :=
    fun b h => by obtain ⟨_, _, h'⟩ := (hseam _).1 h; exact Sum.inl_ne_inr h'
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hc, hΨ, hΨ0, hpos, hneg⟩ :=
    G.exists_polar
  obtain ⟨hpq, A₀, hA₀, hA₀o, hA₀r⟩ := G.isGlueingMap
  let α₀ : Pinch (p : S.surface.carrier) q →
      Pinch (S.sumInl T p : (S.union T).surface.carrier) (S.sumInl T q) :=
    Quotient.map Sum.inl fun a b h => by
      rcases h with h | h | h
      · exact Or.inl (congrArg Sum.inl h)
      · exact Or.inr (Or.inl ⟨congrArg Sum.inl h.1, congrArg Sum.inl h.2⟩)
      · exact Or.inr (Or.inr ⟨congrArg Sum.inl h.1, congrArg Sum.inl h.2⟩)
  let α : C(Pinch (p : S.surface.carrier) q,
      Pinch (S.sumInl T p : (S.union T).surface.carrier) (S.sumInl T q)) :=
    ⟨α₀, continuous_inl.quotient_map' _⟩
  let δ : C(T.surface.carrier,
      Pinch (S.sumInl T p : (S.union T).surface.carrier) (S.sumInl T q)) :=
    (pinchMap _ _).comp ⟨Sum.inr, continuous_inr⟩
  have hcont : Continuous fun y : (S'.union T).surface.carrier =>
      pinchMap (S.sumInl T p : (S.union T).surface.carrier) (S.sumInl T q)
        (Sum.map G.collapse id y) := by
    have h : (fun y : S'.surface.carrier ⊕ T.surface.carrier =>
        pinchMap (S.sumInl T p : (S.union T).surface.carrier) (S.sumInl T q)
          (Sum.map G.collapse id y)) =
        Sum.elim (α₀ ∘ fun a => pinchMap (p : S.surface.carrier) q (G.collapse a)) δ :=
      funext fun y => by rcases y with a | b <;> rfl
    exact h ▸ (α.continuous.comp G.continuous_pinch).sumElim δ.continuous
  refine ⟨c, {
    isGlueingMap := ?_
    seam := seam'
    collapse := Sum.map G.collapse id
    injective_seam := Sum.inl_injective.comp G.injective_seam
    collapse_seam := fun u => congrArg Sum.inl (G.collapse_seam u)
    bijOn_collapse := ⟨?_, ?_, ?_⟩
    contMDiffOn_collapse := ?_
    preservesAt_collapse := ?_
    exists_polar := ?_
    continuous_pinch := hcont
    mem_points_iff := ?_
    ray_eq := ?_
    lagrangian_eq := ?_ }, fun _ => rfl⟩
  · refine ⟨fun h => hpq (Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))), A₀, hA₀,
      hA₀o, hA₀r⟩
  · rintro (a | b) hy
    · have h := G.bijOn_collapse.mapsTo (hinl hy)
      exact fun h' => h (h'.imp Sum.inl.inj Sum.inl.inj)
    · exact fun h' => h'.elim Sum.inr_ne_inl Sum.inr_ne_inl
  · rintro (a | b) hy (a' | b') hy' h
    · exact congrArg Sum.inl (G.bijOn_collapse.injOn (hinl hy) (hinl hy') (Sum.inl.inj h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr.inj h)
  · rintro (a | b) hy
    · obtain ⟨y, hy', rfl⟩ := G.bijOn_collapse.surjOn (show a ∈ ({(p : S.surface.carrier),
        (q : S.surface.carrier)}ᶜ : Set _) from fun h => hy (h.imp (congrArg Sum.inl)
          (congrArg Sum.inl)))
      exact ⟨Sum.inl y, hinl' hy', rfl⟩
    · exact ⟨Sum.inr b, hinr b, rfl⟩
  · rintro (a | b) hy
    · refine ContMDiffAt.contMDiffWithinAt
        ((isLocalDiffeomorphAt_inl (n := ∞) a).contMDiffAt_comp_iff.1 ?_)
      exact ContMDiff.inl.contMDiffAt.comp a (G.contMDiffAt_collapse (hinl hy))
    · exact ContMDiffAt.contMDiffWithinAt
        ((isLocalDiffeomorphAt_inr (n := ∞) b).contMDiffAt_comp_iff.1
          ContMDiff.inr.contMDiffAt)
  · rintro (a | b) hy
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2
        (G.preservesAt_collapse a (hinl hy))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2
        (Manifold.Orientation.Preserves.id _ b)
  · refine ⟨Sum.inl ∘ P, Sum.inl ∘ Q, A, B, Sum.inl ∘ Ψ, ε, hε, ContMDiff.inl.comp hP,
      congrArg Sum.inl hP0, fun v => ?_, ContMDiff.inl.comp hQ, congrArg Sum.inl hQ0, fun v => ?_,
      hc, fun θ => (hΨ θ).comp (𝓡 2) _ (isLocalDiffeomorphAt_inl _),
      fun θ => congrArg Sum.inl (hΨ0 θ), fun r θ h1 h2 => congrArg Sum.inl (hpos r θ h1 h2),
      fun r θ h1 h2 => congrArg Sum.inl (hneg r θ h1 h2)⟩
    · exact (hA v).trans (DFunLike.congr_fun (Manifold.mfderiv_inl_comp P 0) v).symm
    · exact (hB v).trans (DFunLike.congr_fun (Manifold.mfderiv_inl_comp Q 0) v).symm
  · rintro (a | b)
    · exact Finset.inl_mem_disjSum.trans ((G.mem_points_iff a).trans
        ⟨fun h => ⟨hinl' h.1, Finset.inl_mem_disjSum.2 h.2⟩,
          fun h => ⟨hinl h.1, Finset.inl_mem_disjSum.1 h.2⟩⟩)
    · exact ⟨fun h => ⟨hinr b, Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.1 h)⟩,
        fun h => Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.1 h.2)⟩
  · rintro ⟨a | b, hy⟩ ⟨x, hx⟩ hyx
    · obtain rfl : Sum.inl (G.collapse a) = x := hyx
      obtain ⟨D, hD, hDr⟩ := G.ray_eq ⟨a, Finset.inl_mem_disjSum.1 hy⟩
        ⟨_, Finset.inl_mem_disjSum.1 hx⟩ rfl
      refine ⟨D, fun v => (hD v).trans ?_, hDr⟩
      refine (DFunLike.congr_fun (Manifold.mfderiv_inl_comp G.collapse a) v).symm.trans ?_
      exact DFunLike.congr_fun (Manifold.mfderiv_comp_inl (Sum.map G.collapse id) a) v
    · obtain rfl : Sum.inr b = x := hyx
      refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
      · refine Eq.trans ?_
          (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (Sum.map G.collapse id) b) v)
        refine Eq.trans ?_ (DFunLike.congr_fun (Manifold.mfderiv_inr_comp id b) v).symm
        rw [mfderiv_id]
        rfl
      · show Module.Ray.map _ (T.ray ⟨b, _⟩) = T.ray ⟨b, _⟩
        induction T.ray ⟨b, Finset.inr_mem_disjSum.1 hy⟩ using Module.Ray.ind with
        | h v hv => rfl
  · let k₀ : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) :=
      ⟨_, G.continuous_pinch⟩
    let K : C((S'.union T).surface.carrier,
        Pinch (S.sumInl T p : (S.union T).surface.carrier) (S.sumInl T q)) := ⟨_, hcont⟩
    let β : C(Pinch (S.sumInl T p : (S.union T).surface.carrier) (S.sumInl T q),
        Pinch (p : S.surface.carrier) q ⊕ T.surface.carrier) :=
      ⟨Quotient.lift (Sum.map (pinchMap (p : S.surface.carrier) q) id) fun a b h => by
        rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [h]
        · rw [ha, hb]; exact congrArg Sum.inl (pinchMap_left_eq_right _ _)
        · rw [ha, hb]; exact congrArg Sum.inl (pinchMap_left_eq_right _ _).symm,
        ((map_continuous (pinchMap (p : S.surface.carrier) q)).sumMap continuous_id).quotient_lift
          _⟩
    let il' : C(S'.surface.carrier, (S'.union T).surface.carrier) := ⟨Sum.inl, continuous_inl⟩
    let ir' : C(T.surface.carrier, (S'.union T).surface.carrier) := ⟨Sum.inr, continuous_inr⟩
    let il : C(S.surface.carrier, (S.union T).surface.carrier) := ⟨Sum.inl, continuous_inl⟩
    let ir : C(T.surface.carrier, (S.union T).surface.carrier) := ⟨Sum.inr, continuous_inr⟩
    let n := pinchMap (S.sumInl T p : (S.union T).surface.carrier) (S.sumInl T q)
    let H {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :=
      singularCohomologyB.map ℤ ℤ 1 f
    have hcomp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        (g : C(Y, Z)) (f : C(X, Y)) (a : singularCohomologyB ℤ Z ℤ 1),
        H f (H g a) = H (g.comp f) a := fun g f a =>
      (LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 1 g f) a).symm
    ext a
    show H il' a ∈ S'.lagrangian ∧ H ir' a ∈ T.lagrangian ↔ _
    rw [G.lagrangian_eq]
    constructor
    · rintro ⟨⟨b₀, hb₀, hb₀a⟩, ha⟩
      obtain ⟨B', hB₀, hB₁⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
        (X := Pinch (p : S.surface.carrier) q) (Y := T.surface.carrier) ℤ ℤ 1 b₀ (H ir' a)
      have hβα : β.comp α = ContinuousMap.sumInl :=
        ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl
      have hαb : H α (H β B') = b₀ :=
        (hcomp β α B').trans ((congrArg (fun f => H f B') hβα).trans hB₀)
      have hδb : H δ (H β B') = H ir' a := (hcomp β δ B').trans hB₁
      refine ⟨H β B', ⟨?_, ?_⟩, ?_⟩
      · show H il (H n (H β B')) ∈ S.lagrangian
        have hb : H (pinchMap (p : S.surface.carrier) q) b₀ ∈ S.lagrangian := hb₀
        rw [← hαb, hcomp α] at hb
        rw [hcomp n]
        exact hb
      · show H ir (H n (H β B')) ∈ T.lagrangian
        rw [hcomp n]
        exact (show H δ (H β B') ∈ T.lagrangian by rw [hδb]; exact ha)
      · refine sub_eq_zero.1 (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
          (X := S'.surface.carrier) (Y := T.surface.carrier) ℤ ℤ 1 _ ?_ ?_)
        · show H il' (H K (H β B') - a) = 0
          rw [map_sub, hcomp K il', ← hb₀a, sub_eq_zero, ← hαb, show singularCohomologyB.map ℤ ℤ 1
            k₀ (H α (H β B')) = H k₀ (H α (H β B')) from rfl, hcomp α k₀]
          rfl
        · show H ir' (H K (H β B') - a) = 0
          rw [map_sub, hcomp K ir', sub_eq_zero]
          exact hδb
    · rintro ⟨b, ⟨hbl, hbr⟩, rfl⟩
      refine ⟨⟨H α b, ?_, ?_⟩, ?_⟩
      · show H (pinchMap (p : S.surface.carrier) q) (H α b) ∈ S.lagrangian
        have hb : H il (H n b) ∈ S.lagrangian := hbl
        rw [hcomp n] at hb
        rw [hcomp α]
        exact hb
      · show H k₀ (H α b) = H il' (H K b)
        rw [hcomp α, hcomp K]
        rfl
      · show H ir' (H K b) ∈ T.lagrangian
        have hb : H ir (H n b) ∈ T.lagrangian := hbr
        rw [hcomp n] at hb
        rw [hcomp K]
        exact hb

end FarTopology.ConformalBlocks

end
