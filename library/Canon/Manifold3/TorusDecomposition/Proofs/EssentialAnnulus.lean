import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Lemmas.Surface.Circle
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Essential annuli and their rims

An essential annulus may be turned over, its rims are not null-homotopic, and in a product of a
torus and an interval it joins the two ends.

## Main results

* `NormalSurfaces.TorusUniqueness.IsEssentialAnnulus.flip`
* `NormalSurfaces.TorusUniqueness.IsEssentialAnnulus.not_nullhomotopic_rim`
* `NormalSurfaces.TorusUniqueness.IsEssentialAnnulus.not_sameComponent_of_product`
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

/-- A map freely homotopic to one that is injective on fundamental groups is injective on
them. -/
theorem injective_map_of_homotopic {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} (h : f.Homotopic g) (x : A) (hf : Injective (FundamentalGroup.map f x)) :
    Injective (FundamentalGroup.map g x) := by
  obtain ⟨F⟩ := h
  let E : Path.Homotopic.Quotient (f x) (g x) := .mk (F.evalAt x)
  have key : ∀ r : Path.Homotopic.Quotient x x, (r.map f).trans E = E.trans (r.map g) := by
    intro r
    induction r using Path.Homotopic.Quotient.ind with | mk l => ?_
    exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F l)
  intro γ δ hγδ
  refine hf ?_
  have h1 : (Path.Homotopic.Quotient.map γ f).trans E =
      (Path.Homotopic.Quotient.map δ f).trans E := by
    rw [key, key]
    exact congrArg (fun r => E.trans r) hγδ
  have h2 := congrArg (fun r => r.trans E.symm) h1
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h2
  exact h2

variable {X : Type*} [TopologicalSpace X] {a : C(Circle × I, X)}

/-- The rim of an annulus at the end `e`. -/
def rim (a : C(Circle × I, X)) (e : I) : C(Circle, X) :=
  a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle e))

/-- The annulus turned over. -/
def turnOver (a : C(Circle × I, X)) : C(Circle × I, X) :=
  a.comp (ContinuousMap.id Circle |>.prodMap ⟨σ, unitInterval.continuous_symm⟩)

theorem turnOver_apply (a : C(Circle × I, X)) (p : Circle × I) : turnOver a p = a (p.1, σ p.2) :=
  rfl

/-- The levels of an annulus are freely homotopic. -/
theorem homotopic_rim (a : C(Circle × I, X)) : (rim a 0).Homotopic (rim a 1) :=
  ⟨{ toFun := fun p => a (p.2, p.1)
     continuous_toFun := a.continuous.comp (continuous_snd.prodMk continuous_fst)
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

/-- An essential annulus is embedded. -/
theorem IsEssentialAnnulus.injective (ha : IsEssentialAnnulus a) : Injective a := by
  obtain ⟨c, hc, h0⟩ := ha.exists_collar
  intro u v h
  rw [← h0, ← h0] at h
  exact (Prod.ext_iff.1 (hc.injective h)).1

/-- The rims of an essential annulus are embedded. -/
theorem IsEssentialAnnulus.injective_rim (ha : IsEssentialAnnulus a) (e : I) :
    Injective (rim a e) := fun _ _ h => (Prod.ext_iff.1 (ha.injective h)).1

/-- A loop of the boundary on an essential annulus that meets the rim at the end `0` runs in that
rim. -/
theorem IsEssentialAnnulus.range_subset_rim [T2Space X] (ha : IsEssentialAnnulus a)
    {f : C(Circle, X)} (hfb : ∀ z, f z ∈ Canon.manifoldBoundary 3 X) (hfa : range f ⊆ range a)
    {z₀ : Circle} (h0 : f z₀ ∈ range (rim a 0)) : range f ⊆ range (rim a 0) := by
  have hcov : range f ⊆ range (rim a 0) ∪ range (rim a 1) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨⟨w, t⟩, hw⟩ := hfa (mem_range_self z)
    rcases (ha.mem_boundary_iff (w, t)).1 (hw ▸ hfb z) with rfl | rfl
    exacts [.inl ⟨w, hw⟩, .inr ⟨w, hw⟩]
  intro v hv
  by_contra hv0
  obtain ⟨_, -, ⟨w, rfl⟩, ⟨w', hw'⟩⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range f.continuous) _ _ (isCompact_range (rim a 0).continuous).isClosed
    (isCompact_range (rim a 1).continuous).isClosed hcov ⟨_, mem_range_self z₀, h0⟩
    ⟨v, hv, (hcov hv).resolve_left hv0⟩
  exact absurd (Prod.ext_iff.1 (ha.injective hw')).2 (by simp)

/-- A simple loop in the image of an embedded loop is that loop reparametrised. -/
theorem exists_comp_eq_of_range_subset [T2Space X] {f g : C(Circle, X)} (hg : Injective g)
    (hf : Injective f) (h : range f ⊆ range g) :
    ∃ r : C(Circle, Circle), Injective r ∧ (g : Circle → X) ∘ r = f := by
  choose r hr using fun z => h (mem_range_self z)
  refine ⟨⟨r, (g.continuous.isClosedEmbedding hg).isEmbedding.continuous_iff.2
    (f.continuous.congr fun z => (hr z).symm)⟩, fun u v e => hf ?_, funext hr⟩
  rw [← hr u, ← hr v]
  exact congrArg g e

/-- A rim of an essential annulus is not null-homotopic. -/
theorem IsEssentialAnnulus.not_nullhomotopic_rim (ha : IsEssentialAnnulus a) {e : I}
    (he : e = 0 ∨ e = 1) : ¬ (rim a e).Nullhomotopic := by
  intro h
  have h0 : (rim a 0).Nullhomotopic := by
    rcases he with rfl | rfl
    · exact h
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, (homotopic_rim a).trans hx⟩
  exact Circle.not_nullhomotopic_id (Canon.nullhomotopic_of_injective (rim a 0)
    (ContinuousMap.id Circle) (ha.core_injective _) (by rwa [ContinuousMap.comp_id]))

/-- The annulus turned over is essential. -/
theorem IsEssentialAnnulus.flip (ha : IsEssentialAnnulus a) :
    IsEssentialAnnulus (turnOver a) := by
  refine ⟨?_, fun p => ?_, fun z => ?_, fun η hη hh => ?_⟩
  · obtain ⟨c, hc, h0⟩ := ha.exists_collar
    let F : (Circle × I) × ℝ ≃ₜ (Circle × I) × ℝ :=
      ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).prodCongr (Homeomorph.refl ℝ)
    exact ⟨c ∘ F, hc.comp F.isOpenEmbedding, fun p => h0 _⟩
  · rw [turnOver_apply, ha.mem_boundary_iff]
    simp [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
  · -- the rim at the far end is freely homotopic to the core
    show Injective (FundamentalGroup.map (rim (turnOver a) 0) z)
    have h1 : rim (turnOver a) 0 = rim a 1 := ContinuousMap.ext fun w => by
      simp [rim, turnOver_apply]
    rw [h1]
    exact injective_map_of_homotopic (homotopic_rim a) z (ha.core_injective z)
  · have hs : turnOver a (1, 0) = a (1, 1) := by simp [turnOver_apply]
    have ht : turnOver a (1, 1) = a (1, 0) := by simp [turnOver_apply]
    refine ha.not_homotopic_boundary (η.cast hs.symm ht.symm).symm (fun t => hη _) ?_
    have h2 := (hh.pathCast hs.symm ht.symm).symm₂
    convert h2 using 1
    ext t
    show a (1, t) = a (1, σ (σ t))
    rw [unitInterval.symm_symm]

/-- In a product of a torus and the interval an essential annulus joins the two ends. -/
theorem IsEssentialAnnulus.not_sameComponent_of_product (ha : IsEssentialAnnulus a)
    (e : X ≃ₜ (Circle × Circle) × I) : (e (a (1, 0))).2 ≠ (e (a (1, 1))).2 := by
  intro heq
  have hmem : ∀ x, x ∈ Canon.manifoldBoundary 3 X ↔ (e x).2 = 0 ∨ (e x).2 = 1 := fun x => by
    rw [← Canon.mem_manifoldBoundary_torus_prod_interval_iff, ← Canon.image_manifoldBoundary e,
      e.injective.mem_set_image]
  set s : I := (e (a (1, 0))).2
  have hs : s = 0 ∨ s = 1 := (hmem _).1 ((ha.mem_boundary_iff _).2 (.inl rfl))
  let arc : Path (a (1, 0)) (a (1, 1)) :=
    { toFun := fun t => a (1, t)
      continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := rfl }
  let proj : C(X, X) := ⟨fun x => e.symm ((e x).1, s), by fun_prop⟩
  have hfix : ∀ x, (e x).2 = s → proj x = x := fun x hx => by
    simp [proj, ← hx]
  have hp0 : proj (a (1, 0)) = a (1, 0) := hfix _ rfl
  have hp1 : proj (a (1, 1)) = a (1, 1) := hfix _ heq.symm
  let η : Path (a (1, 0)) (a (1, 1)) := (arc.map proj.continuous).cast hp0.symm hp1.symm
  refine ha.not_homotopic_boundary η (fun t => ?_) ?_
  · show proj (arc t) ∈ _
    rw [hmem]
    simpa [proj] using hs
  · let H : C(I × I, X) := ⟨fun p => e.symm ((e (arc p.2)).1,
      ⟨(p.1 : ℝ) * (e (arc p.2)).2 + (1 - (p.1 : ℝ)) * s,
        (convex_Icc (0 : ℝ) 1) (e (arc p.2)).2.2 s.2 p.1.2.1 (by linarith [p.1.2.2]) (by ring)⟩),
      by fun_prop⟩
    refine ⟨{ toFun := H, continuous_toFun := H.continuous, map_zero_left := fun t => ?_,
              map_one_left := fun t => ?_, prop' := ?_ }⟩
    · show H (0, t) = proj (arc t)
      simp [H, proj]
    · show H (1, t) = arc t
      simp [H]
    · intro u t ht
      show H (u, t) = proj (arc t)
      have h2 : (e (arc t)).2 = s := by
        rcases ht with rfl | rfl
        · rfl
        · exact heq.symm
      simp only [H, proj, ContinuousMap.coe_mk]
      congr 2
      exact Subtype.ext (by rw [h2]; ring)

end NormalSurfaces.TorusUniqueness

end
