/-
Every boundary circle can be filled by a disc.
-/
import Canon.Bridge.Proofs.Surface.BoundaryCorrespondence
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.StableMappingClass.Closing.Proofs.DiscComplement
import Canon.Lemmas.StableMappingClass.Holed.Filling
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Existence of fillings

A compact surface of type `(h, n + 1, 0)` is, up to a diffeomorphism, the closed model surface
less `n + 1` discs.  Putting back the disc of a given circle gives a filling of that circle, of
type `(h, n, 0)`.

## Main results

* `StableMappingClass.exists_contMDiff_lift`: maps into a compact surface embedded with bijective
  differentials in another are smooth when they are so into the larger one.
* `StableMappingClass.DiscFilling.exists_filling`: the filling.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- A map into a compact manifold with boundary which lies in a compact surface with bijective
differentials is smooth as soon as it is so into the surface. -/
theorem exists_contMDiff_lift {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X]
    {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
    [IsManifold (𝓡∂ 2) ∞ S'] [CompactSpace S'] {j : S' → X}
    (hj : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j) (hji : Injective j)
    (hjd : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {f : M → X} (hf : ContMDiff I (𝓡 2) ∞ f) (hfr : ∀ m, f m ∈ range j) :
    ∃ g : M → S', ContMDiff I (𝓡∂ 2) ∞ g ∧ ∀ m, j (g m) = f m := by
  choose g hg using hfr
  obtain ⟨N, e, he, hee, hed⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := X)
  refine ⟨g, ?_, hg⟩
  refine Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (j' := e ∘ j) (he.comp hj)
    (hee.injective.comp hji) (fun x => ?_) (he.comp hf) (fun m => congrArg e (hg m))
  rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
  exact (hed _).comp (hjd x).1

namespace DiscFilling

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Every boundary circle can be filled by a disc.** -/
theorem exists_filling (o : Manifold.Orientation (𝓡∂ 2) S) {h n : ℕ}
    (hS : Surface.IsOfType S h (n + 1) 0) (γ : C(Circle, S)) (hγi : Injective γ)
    (hγb : range γ ⊆ (𝓡∂ 2).boundary S) :
    ∃ (S' : Type) (_ : TopologicalSpace S') (_ : ChartedSpace (EuclideanHalfSpace 2) S')
      (_ : IsManifold (𝓡∂ 2) ∞ S') (o' : Manifold.Orientation (𝓡∂ 2) S') (Φ : DiscFilling o o'),
      Surface.IsOfType S' h n 0 ∧ Φ.map '' range γ = Φ.disc '' sphere 0 1 ∧
        (𝓡∂ 2).boundary S' = Φ.map '' ((𝓡∂ 2).boundary S \ range γ) := by
  classical
  let X := Canon.HandlebodyProfile.Surface h
  -- the model with the discs removed
  have : Infinite X := Closing.infinite_closedModel h
  obtain ⟨P, hP, hd⟩ := Manifold.exists_smallDiscs (X := X) (n := n + 1)
    (p := fun i => Infinite.natEmbedding X (i : ℕ))
    ((Infinite.natEmbedding X).injective.comp Fin.val_injective) (U := fun _ => univ)
    fun i => ⟨isOpen_univ, mem_univ _⟩
  have hsrc := fun i => (hP i).1
  have hemb := fun i => Manifold.isOpenEmbedding_of_source_eq_univ (hsrc i)
  have htype : ∀ {m : ℕ} (σ : Fin m → Fin (n + 1)), Injective σ →
      Surface.IsOfType ↥(⋃ i, P (σ i) '' ball 0 1)ᶜ h m 0 := fun σ hσ =>
    Closing.isOfType_compl_discs (fun i => hemb (σ i)) fun i j hij => hd (hσ.ne hij)
  have hne : ∀ {m : ℕ} (σ : Fin m → Fin (n + 1)), Injective σ →
      ((⋃ i, P (σ i) '' ball 0 1)ᶜ).Nonempty := fun σ hσ =>
    nonempty_coe_sort.1 (htype σ hσ).connectedSpace.toNonempty
  obtain ⟨_, _, hvalL, hderL, hbdL⟩ :=
    Manifold.exists_isManifold_compl_discs hsrc hd (hne id injective_id)
  let oL := (QuantumRep.closedModelOrientation h).comap
    (Subtype.val : ↥(⋃ i, P i '' ball 0 1)ᶜ → X) (hvalL.of_le (by simp)) hderL
  obtain ⟨Ψ, hΨ⟩ := Surface.exists_diffeomorph_of_isOfType_bordered o oL hS (htype id injective_id)
  let ι : S → X := Subtype.val ∘ Ψ
  have hι : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι := hvalL.comp Ψ.contMDiff
  have hιb : ∀ x, x ∈ (𝓡∂ 2).boundary S ↔ ι x ∈ ⋃ i, P i '' sphere 0 1 := fun x => by
    refine Iff.trans ?_ (hbdL (Ψ x))
    have hb := Ψ.image_boundary (by simp)
    exact ⟨fun hx => (hb ▸ mem_image_of_mem Ψ hx :), fun hx => by
      have hx' : Ψ x ∈ (𝓡∂ 2).boundary _ := hx
      rw [← hb] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      exact Ψ.injective hyx ▸ hy⟩
  -- the disc of the circle
  have hcP : ∀ i, Continuous (P i ∘ Surface.circlePlane) := fun i =>
    (hemb i).continuous.comp Surface.continuous_circlePlane
  have hCc : ∀ i j z w, (⟨_, hcP i⟩ : C(Circle, X)) z = (⟨_, hcP j⟩ : C(Circle, X)) w →
      i = j ∧ z = w := fun i j z w hij => by
    obtain rfl : i = j := by
      by_contra hne'
      exact disjoint_left.1 (hd hne') ⟨_, rfl⟩ ⟨_, hij.symm⟩
    exact ⟨rfl, Surface.injective_circlePlane ((hemb i).injective hij)⟩
  have hsphere : ∀ i, range (P i ∘ Surface.circlePlane) = P i '' sphere 0 1 := fun i => by
    rw [range_comp, Surface.range_circlePlane]
  obtain ⟨i, hi⟩ := Surface.exists_range_eq_of_injective hCc
    (γ := ⟨ι ∘ γ, hι.continuous.comp γ.continuous⟩)
    ((Subtype.val_injective.comp Ψ.injective).comp hγi) fun z => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hιb _).1 (hγb (mem_range_self z)))
      rw [← hsphere] at hj
      obtain ⟨w, hw⟩ := hj
      exact ⟨j, w, hw⟩
  have hiγ : ι '' range γ = P i '' sphere 0 1 := by
    rw [← hsphere, ← range_comp]
    exact hi
  -- the filled surface
  let σ := i.succAbove
  have hσ : Injective σ := Fin.succAbove_right_injective
  obtain ⟨_, _, hval, hder, hbd⟩ := Manifold.exists_isManifold_compl_discs
    (Φ := fun k => P (σ k)) (fun k => hsrc _) (fun a b hab => hd (hσ.ne hab)) (hne σ hσ)
  set L' := ↥(⋃ k, P (σ k) '' ball 0 1)ᶜ
  have := (htype σ hσ).compactSpace
  let o' := (QuantumRep.closedModelOrientation h).comap
    (Subtype.val : L' → X) (hval.of_le (by simp)) hder
  have hιmem : ∀ x, ι x ∈ range (Subtype.val : L' → X) := fun x => by
    rw [Subtype.range_coe]
    exact fun hx => (Ψ x).2 (iUnion_subset (fun k => subset_iUnion (fun i => P i '' ball 0 1) _) hx)
  obtain ⟨e, he, hej⟩ := exists_contMDiff_lift hval Subtype.val_injective hder hι hιmem
  have hPmem : ∀ z, P i z ∈ range (Subtype.val : L' → X) := fun z => by
    rw [Subtype.range_coe]
    intro hz
    obtain ⟨k, q, -, hq⟩ := mem_iUnion.1 hz
    exact disjoint_left.1 (hd (i.succAbove_ne k)) ⟨q, hq⟩ ⟨z, rfl⟩
  have hPs : ContMDiff (𝓡 2) (𝓡 2) ∞ (P i) := contMDiffOn_univ.1 (hsrc i ▸ (P i).contMDiffOn_toFun)
  obtain ⟨D, hD, hDj⟩ := exists_contMDiff_lift hval Subtype.val_injective hder hPs hPmem
  have hDval : (Subtype.val : L' → X) ∘ D = P i := funext hDj
  have heval : (Subtype.val : L' → X) ∘ e = ι := funext hej
  have hDnot : ∀ z, ((D z : L') : X) ∉ ⋃ k, P (σ k) '' sphere 0 1 := fun z hz => by
    obtain ⟨k, q, -, hq⟩ := mem_iUnion.1 hz
    exact disjoint_left.1 (hd (i.succAbove_ne k)) ⟨q, hq⟩ ⟨z, (hDj z).symm⟩
  have hmapb : e '' (𝓡∂ 2).boundary S = (Subtype.val : L' → X) ⁻¹' ⋃ j, P j '' sphere 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · rw [mem_preimage, mem_preimage, hej]
      exact (hιb x).1 hx
    · have hyL : (y : X) ∈ (⋃ j, P j '' ball 0 1)ᶜ := fun hb => by
        obtain ⟨j, q, hq, hqy⟩ := mem_iUnion.1 hb
        obtain ⟨k, q', hq', hqy'⟩ := mem_iUnion.1 hy
        obtain rfl : k = j := by
          by_contra hkj
          exact disjoint_left.1 (hd hkj) ⟨q', hqy'⟩ ⟨q, hqy⟩
        obtain rfl := (hemb k).injective (hqy'.trans hqy.symm)
        exact (mem_ball_zero_iff.1 hq).ne (mem_sphere_zero_iff_norm.1 hq')
      obtain ⟨x, hx⟩ := Ψ.surjective ⟨y, hyL⟩
      have hιx : ι x = (y : X) := congrArg Subtype.val hx
      exact ⟨x, (hιb x).2 (hιx ▸ hy), Subtype.val_injective ((hej x).trans hιx)⟩
  have hDs : e '' range γ = D '' sphere 0 1 := by
    refine image_injective.2 Subtype.val_injective ?_
    rw [← image_comp, ← image_comp, heval, hDval, hiγ]
  have hbdry : (𝓡∂ 2).boundary L' =
      (Subtype.val : L' → X) ⁻¹' ⋃ k, P (σ k) '' sphere 0 1 := ext fun y => hbd y
  refine ⟨L', inferInstance, inferInstance, inferInstance, o',
    { map := e
      disc := D
      contMDiff_map := he
      injective_map := fun a b hab => Ψ.injective (Subtype.val_injective
        ((hej a).symm.trans ((congrArg Subtype.val hab).trans (hej b))))
      preserves := fun x => ?_
      contMDiff_disc := hD
      injective_disc := fun a b hab => (hemb i).injective
        ((hDj a).symm.trans ((congrArg Subtype.val hab).trans (hDj b)))
      bijective_mfderiv_disc := fun z => ?_
      interior_disc := fun z => ?_
      range_map := ?_
      image_boundary := ?_ }, htype σ hσ, hDs, ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left
      (g := (Subtype.val : L' → X)) (Manifold.Orientation.preserves_comap _ _ _ hder (e x)) ?_
      (hval.mdifferentiable (by simp) _) (he.mdifferentiable (by simp) x)
    rw [heval]
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_comap (QuantumRep.closedModelOrientation h) _ _ hderL (Ψ x))
      (hΨ x) (hvalL.mdifferentiable (by simp) _) (Ψ.mdifferentiable (by simp) x)
  · have hb := Manifold.bijective_mfderiv_of_source_eq_univ (hsrc i) z
    rw [← hDval, mfderiv_comp z (hval.mdifferentiable (by simp) _)
      (hD.mdifferentiable (by simp) z), ContinuousLinearMap.coe_comp] at hb
    exact (Bijective.of_comp_iff' (hder _) _).1 hb
  · rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hz => hDnot z ((hbd _).1 hz)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩ ⟨z, hz, hzx⟩
      exact (Ψ x).2 (mem_iUnion.2 ⟨i, z, hz,
        ((hDj z).symm.trans ((congrArg Subtype.val hzx).trans (hej x)))⟩)
    · intro hy
      have hyL : (y : X) ∈ (⋃ j, P j '' ball 0 1)ᶜ := fun hb => by
        obtain ⟨j, q, hq, hqy⟩ := mem_iUnion.1 hb
        obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
        · exact hy ⟨q, hq, Subtype.val_injective ((hDj q).trans hqy)⟩
        · exact y.2 (mem_iUnion.2 ⟨k, q, hq, hqy⟩)
      obtain ⟨x, hx⟩ := Ψ.surjective ⟨y, hyL⟩
      exact ⟨x, Subtype.val_injective ((hej x).trans (congrArg Subtype.val hx))⟩
  · rw [hmapb, hbdry]
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
      · obtain ⟨q, hq, hqy⟩ := hj
        exact Or.inr ⟨q, hq, Subtype.val_injective ((hDj q).trans hqy)⟩
      · exact Or.inl (mem_iUnion.2 ⟨k, hj⟩)
    · rintro (hy | ⟨q, hq, rfl⟩)
      · exact iUnion_subset (fun k => subset_iUnion (fun j => P j '' sphere 0 1) (σ k)) hy
      · exact mem_iUnion.2 ⟨i, q, hq, (hDj q).symm⟩
  · rw [image_sdiff (fun a b hab => Ψ.injective (Subtype.val_injective
        ((hej a).symm.trans ((congrArg Subtype.val hab).trans (hej b))))), hmapb, hDs, hbdry]
    ext y
    constructor
    · intro hy
      refine ⟨iUnion_subset (fun k => subset_iUnion (fun j => P j '' sphere 0 1) (σ k)) hy, ?_⟩
      rintro ⟨q, -, rfl⟩
      exact hDnot q hy
    · rintro ⟨hy, hny⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
      · obtain ⟨q, hq, hqy⟩ := hj
        exact absurd ⟨q, hq, Subtype.val_injective ((hDj q).trans hqy)⟩ hny
      · exact mem_iUnion.2 ⟨k, hj⟩

end DiscFilling

end StableMappingClass
