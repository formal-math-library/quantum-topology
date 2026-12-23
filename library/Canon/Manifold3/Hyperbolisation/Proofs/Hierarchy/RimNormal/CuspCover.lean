/-
Universal covers of injective parts in the universal cover of the whole space.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape

/-!
# Lifted universal covers

Over a part that is injective on fundamental groups a simply connected covering lifts to the
universal cover of the whole space as an embedding onto a component of what lies over the part.

## Main results

* `Manifold3.Hyperbolisation.exists_lift_embedding`: the lifted covering.
* `Manifold3.Hyperbolisation.IsPi1Injective.connectedComponentIn`: components inherit injectivity.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Filter
open scoped unitInterval

namespace Manifold3.Hyperbolisation

variable {M : Type} [TopologicalSpace M]

/-- A loop of an injective part that is null-homotopic in the space is null-homotopic in the
part. -/
theorem homotopic_refl_of_map {K : Set M} (hinj : IsPi1Injective K) {a : K} {γ : Path a a}
    (h : (γ.map continuous_subtype_val).Homotopic (Path.refl (a : M))) :
    γ.Homotopic (Path.refl a) := by
  refine Path.Homotopic.Quotient.eq.1 (hinj a
    (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl a))) ?_)
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h)

/-- A component of an injective part is injective. -/
theorem IsPi1Injective.connectedComponentIn {K : Set M} (hinj : IsPi1Injective K) (x : M) :
    IsPi1Injective (connectedComponentIn K x) := by
  intro a
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have h : (γ.map continuous_subtype_val).Homotopic (Path.refl (a : M)) :=
      Path.Homotopic.Quotient.eq.1 hg
    let j : C(_root_.connectedComponentIn K x, K) :=
      ⟨fun z => ⟨z, connectedComponentIn_subset _ _ z.2⟩, by fun_prop⟩
    obtain ⟨H⟩ := homotopic_refl_of_map hinj (γ := γ.map j.continuous) h
    have hH : ∀ z, (H z : M) ∈ _root_.connectedComponentIn K x := fun z => by
      have hsub : range (fun z => (H z : M)) ⊆ _root_.connectedComponentIn K x :=
        ((isPreconnected_range (continuous_subtype_val.comp H.continuous)
          ).subset_connectedComponentIn
          ⟨(1, 0), by simp; rfl⟩ (by rintro _ ⟨y, rfl⟩; exact (H y).2)).trans_eq
          (connectedComponentIn_eq a.2).symm
      exact hsub (mem_range_self z)
    refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun z => ⟨H z, hH z⟩, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
    · exact fun t => Subtype.ext ((congrArg Subtype.val (H.apply_zero t) :))
    · exact fun t => Subtype.ext ((congrArg Subtype.val (H.apply_one t) :))
    · exact fun s t ht => Subtype.ext ((congrArg Subtype.val (H.eq_fst s ht) :))

variable {W : Type} [TopologicalSpace W] {p : W → M} {K : Set M}
  {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace K] {q : X → K}

/-- **The lifted covering.** A simply connected covering of an injective part lifts through a
given point to an embedding onto the component of what lies over the part. -/
theorem exists_lift_embedding (hp : Canon.IsUniversalCover p) (hinj : IsPi1Injective K)
    (hq : IsCoveringMap q) {x₀ : X} {w : W} (hw : p w = q x₀) :
    ∃ φ : C(X, W), φ x₀ = w ∧ (∀ x, p (φ x) = q x) ∧ IsEmbedding φ ∧
      range φ = connectedComponentIn (p ⁻¹' K) w ∧
      ∀ U : Set X, IsOpen U → ∃ O, IsOpen O ∧ φ '' U = p ⁻¹' K ∩ O := by
  have := hp.simplyConnectedSpace
  obtain ⟨φ, ⟨hφ0, hφ⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun x => (q x : M), continuous_subtype_val.comp hq.continuous⟩ x₀ w hw
  have hφq : ∀ x, p (φ x) = q x := congrFun hφ
  have hmem : ∀ x, φ x ∈ p ⁻¹' K := fun x => show p (φ x) ∈ K by rw [hφq]; exact (q x).2
  let ψ : X → p ⁻¹' K := fun x => ⟨φ x, hmem x⟩
  have hψc : Continuous ψ := φ.continuous.subtype_mk _
  -- the lift is injective
  have hi : Injective φ := fun x x' hxx' => by
    obtain ⟨γ⟩ := PathConnectedSpace.joined x x'
    have hqq : q x = q x' := Subtype.ext (by rw [← hφq, hxx', hφq])
    let η : Path (q x) (q x) := (γ.map hq.continuous).cast rfl hqq
    have h : (η.map continuous_subtype_val).Homotopic (Path.refl (q x : M)) := by
      have h' := (SimplyConnectedSpace.paths_homotopic ((γ.map φ.continuous).cast rfl hxx')
        (Path.refl (φ x))).map ⟨p, hp.isCoveringMap.continuous⟩
      obtain ⟨F⟩ := h'
      exact ⟨ContinuousMap.HomotopyRel.cast F (ContinuousMap.ext fun t => hφq (γ t))
        (ContinuousMap.ext fun t => hφq x)⟩
    have h1 := hq.liftPath_apply_one_eq_of_homotopicRel
      (homotopic_refl_of_map hinj h) x η.source (by simp)
    rw [← (hq.eq_liftPath_iff' η.source (Γ := γ.toContinuousMap)).2 ⟨rfl, γ.source⟩] at h1
    exact (γ.target.symm.trans (h1.trans (DFunLike.congr_fun
      ((hq.eq_liftPath_iff' (Γ := ContinuousMap.const I x) _).2 ⟨funext fun _ => rfl, rfl⟩).symm
      1))).symm
  have hψ : IsLocalHomeomorph ψ := IsLocalHomeomorph.of_comp (g := K.restrictPreimage p)
    (by
      rw [show K.restrictPreimage p ∘ ψ = q from funext fun x => Subtype.ext (hφq x)]
      exact hq.isLocalHomeomorph)
    (hp.isCoveringMap.restrictPreimage K).isLocalHomeomorph hψc
  have hψo : IsOpenEmbedding ψ :=
    .of_continuous_injective_isOpenMap hψc (fun a b h => hi (congrArg Subtype.val h)) hψ.isOpenMap
  have hopen : ∀ U : Set X, IsOpen U → ∃ O, IsOpen O ∧ φ '' U = p ⁻¹' K ∩ O := fun U hU => by
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hψo.isOpenMap _ hU)
    refine ⟨O, hO, ?_⟩
    rw [← Subtype.image_preimage_coe, hOU, ← image_comp]
    rfl
  refine ⟨φ, hφ0, hφq, IsEmbedding.subtypeVal.comp hψo.isEmbedding, ?_, hopen⟩
  refine Subset.antisymm ((isPreconnected_range φ.continuous).subset_connectedComponentIn
    ⟨x₀, hφ0⟩ (range_subset_iff.2 hmem)) fun y hy => ?_
  -- a path to the point, lifted to the covering
  have : LocallyPathConnectedSpace (p ⁻¹' K) := Canon.locallyPathConnectedSpace_of_isLocalHomeomorph
    (hp.isCoveringMap.restrictPreimage K).isLocalHomeomorph
  have hwK : w ∈ p ⁻¹' K := hφ0 ▸ hmem x₀
  have hyK : y ∈ p ⁻¹' K := connectedComponentIn_subset _ _ hy
  have hy' : (⟨y, hyK⟩ : p ⁻¹' K) ∈ pathComponent ⟨w, hwK⟩ := by
    rw [pathComponent_eq_connectedComponent]
    obtain ⟨z, hz, hzy⟩ := (connectedComponentIn_eq_image hwK).le hy
    rwa [show z = ⟨y, hyK⟩ from Subtype.ext hzy] at hz
  obtain ⟨Γ⟩ := hy'
  let η : C(I, K) := ⟨fun t => ⟨p (Γ t).1, (Γ t).2⟩,
    ((hp.isCoveringMap.continuous.comp (continuous_subtype_val.comp Γ.continuous)).subtype_mk _)⟩
  obtain ⟨Δ, hΔ, hΔ0⟩ := hq.exists_path_lifts η x₀ (Subtype.ext (by
    show p (Γ 0).1 = q x₀
    rw [Γ.source, hw]))
  have h : ∀ t, φ (Δ t) = (Γ t).1 := congrFun (hp.isCoveringMap.eq_of_comp_eq
    (g₁ := fun t => φ (Δ t)) (g₂ := fun t => (Γ t).1) (by fun_prop) (by fun_prop)
    (funext fun t => (hφq _).trans (congrArg Subtype.val (congrFun hΔ t))) 0
    (by rw [hΔ0, hφ0, Γ.source]))
  exact ⟨Δ 1, (h 1).trans (congrArg Subtype.val Γ.target)⟩

end Manifold3.Hyperbolisation

end
