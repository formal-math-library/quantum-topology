/-
The pieces of the moved tori off a vertical band are annuli.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Complementary
import Canon.Manifold3.TorusDecomposition.Proofs.EssentialAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Setting
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.RimCircles
import Mathlib.Topology.LocalAtTarget

/-!
# The annuli between the bands

A torus that crosses the fixed tori in circles injective on fundamental groups, in lines of a
collar of these tori, meets what the open band of the collar leaves in annuli with their rims on
the sides of the band.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_annulus_component`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

/-- In a part of a union, the component of a point is that in the member of the union holding
it, if connected sets of the union that meet the member lie in it. -/
theorem connectedComponentIn_inter_eq {X : Type*} [TopologicalSpace X] {A T V : Set X}
    (hTA : T ⊆ A) (hin : ∀ {U : Set X}, IsPreconnected U → U ⊆ A → (U ∩ T).Nonempty → U ⊆ T)
    {x : X} (hxT : x ∈ T) (hxV : x ∈ V) :
    connectedComponentIn (A ∩ V) x = connectedComponentIn (T ∩ V) x := by
  have hx : x ∈ A ∩ V := ⟨hTA hxT, hxV⟩
  exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) (subset_inter
      (hin isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans inter_subset_left)
        ⟨x, mem_connectedComponentIn hx, hxT⟩)
      ((connectedComponentIn_subset _ _).trans inter_subset_right)))
    (connectedComponentIn_mono _ (inter_subset_inter_left _ hTA))

/-- The pieces into which finitely many disjoint closed connected sets split their union are its
components. -/
theorem connectedComponentIn_iUnion_eq {X κ : Type*} [TopologicalSpace X] [Finite κ]
    {A : κ → Set X} (hc : ∀ i, IsClosed (A i)) (hp : ∀ i, IsPreconnected (A i))
    (hd : Pairwise fun i k => Disjoint (A i) (A k)) {i : κ} {x : X} (hx : x ∈ A i) :
    connectedComponentIn (⋃ i, A i) x = A i := by
  have hne : ∀ k, A k = A i ∨ Disjoint (A k) (A i) := fun k =>
    (eq_or_ne k i).imp (congrArg A) fun h => hd h
  rw [← sUnion_range]
  refine TorusFamily.connectedComponentIn_sUnion (finite_range A) ?_ (forall_mem_range.2 hc)
    (mem_range_self i) (hp i) hx
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  exact hd fun e => hab (congrArg A e)

/-- Injectivity on fundamental groups of an embedded circle depends only on its image. -/
theorem injective_map_of_range_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ δ : C(Circle, X)} (hγ : Injective γ) (hδ : Injective δ) (he : range γ = range δ)
    (h : ∀ z, Injective (FundamentalGroup.map δ z)) (z : Circle) :
    Injective (FundamentalGroup.map γ z) := by
  let θ : Circle ≃ₜ Circle :=
    ((γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr he)).trans
        (δ.continuous.isClosedEmbedding hδ).isEmbedding.toHomeomorph.symm
  have hθ : γ = δ.comp (θ : C(Circle, Circle)) := ContinuousMap.ext fun u =>
    (congrArg Subtype.val ((δ.continuous.isClosedEmbedding hδ).isEmbedding.toHomeomorph
      |>.apply_symm_apply ⟨γ u, he ▸ mem_range_self u⟩)).symm
  rw [hθ]
  intro u v huv
  rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
  exact (Canon.fundamentalGroup_map_bijective_of_homeomorph θ z).injective (h _ huv)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

omit [SecondCountableTopology M] in
/-- A circle in the common part of transverse sets is a component of it, so it is injective on
fundamental groups with the common part. -/
theorem IsTransverse.injective_map_circle {S B : Set M} (h : IsTransverse S B)
    (hinj : Canon.IsPi1Injective (S ∩ B)) {γ : C(Circle, M)} (hγ : Injective γ)
    (hsub : range γ ⊆ S ∩ B) :
    ¬ γ.Nullhomotopic ∧ ∀ z, Injective (FundamentalGroup.map γ z) := by
  obtain ⟨⟨X⟩, hcirc⟩ := h.exists_crossing
  have hcap : S ∩ B ∩ Canon.manifoldInterior 3 M = S ∩ B :=
    inter_eq_left.2 fun x hx => mem_manifoldInterior (h.subset_left hx.1)
  have hmem : range γ ∈ Canon.circlesIn (S ∩ B ∩ Canon.manifoldInterior 3 M) :=
    ⟨γ, hγ, rfl, hcap.symm ▸ hsub⟩
  have hclopen : IsClopen (Subtype.val ⁻¹' range γ : Set ↥(S ∩ B)) := by
    have hi : Continuous fun y : ↥(S ∩ B) =>
        (⟨y, hcap.ge y.2⟩ : ↥(S ∩ B ∩ Canon.manifoldInterior 3 M)) := by fun_prop
    exact (X.isClopen_of_mem_circlesIn h.hasPlaneCharts hmem).preimage hi
  refine ⟨hinj.not_nullhomotopic_circle hγ hsub hclopen, fun z => ?_⟩
  have hC : Canon.IsPi1Injective (range γ) :=
    Canon.IsPi1Injective.of_components_subset hinj hsub fun y hy u hu => by
    have hs : y ∈ S ∩ B := hsub hy
    rw [connectedComponentIn_eq_image hs] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    exact hclopen.connectedComponent_subset (show (⟨y, hs⟩ : ↥(S ∩ B)) ∈ _ from hy) hw
  let e : C(Circle, range γ) := ⟨fun u => ⟨γ u, mem_range_self u⟩, by fun_prop⟩
  let r : C(range γ, Circle) := ⟨(γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph.symm,
    (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph.symm.continuous⟩
  have he : Injective (FundamentalGroup.map e z) := by
    refine Canon.fundamentalGroup_map_injective_of_comp (g := r) ?_
    rw [show r.comp e = ContinuousMap.id Circle from ContinuousMap.ext fun u =>
      (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph.symm_apply_apply u]
    exact Canon.fundamentalGroup_map_id_injective z
  intro a b hab
  refine he (hC (e z) ?_)
  rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
  exact hab

/-- The circles of a transverse intersection in one torus of the second family. -/
theorem IsTransverse.exists_circles_in_torus {𝒯 𝒮 : Set (Set M)}
    (h' : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) (ht : IsTransverse (⋃₀ 𝒯) (⋃₀ 𝒮)) {T : Set M}
    (hT : T ∈ 𝒮) :
    ∃ (κ : Type) (_ : Finite κ) (γ : κ → C(Circle, M)),
      Injective (fun q : κ × Circle => γ q.1 q.2) ∧
      (∀ i z, γ i z ∈ ⋃₀ 𝒯 ∩ ⋃₀ 𝒮 ∧ γ i z ∈ T) ∧
      ∀ p ∈ ⋃₀ 𝒯 ∩ T, ∃ i z, γ i z = p := by
  obtain ⟨⟨X⟩, hcirc⟩ := ht.exists_crossing
  let J := ⋃₀ 𝒯 ∩ ⋃₀ 𝒮
  have hcap : J ∩ Canon.manifoldInterior 3 M = J :=
    inter_eq_left.2 fun x hx => mem_manifoldInterior (ht.subset_left hx.1)
  let κ := {C : Set M // C ∈ Canon.circlesIn J ∧ C ⊆ T}
  have : Finite κ := ((ht.finite_circlesIn).subset fun C hC => hC.1).to_subtype
  choose γ hγi hγr hγM using fun i : κ => i.2.1
  refine ⟨κ, inferInstance, γ, fun q q' e => ?_, fun i z => ?_, fun p hp => ?_⟩
  · obtain ⟨i, z⟩ := q
    obtain ⟨k, w⟩ := q'
    replace e : γ i z = γ k w := e
    have hcirc' : ∀ i : κ, (i : Set M) ∈
        Canon.circlesIn (⋃₀ 𝒯 ∩ ⋃₀ 𝒮 ∩ Canon.manifoldInterior 3 M) :=
      fun i => by rw [hcap]; exact i.2.1
    obtain rfl : i = k := Subtype.ext (X.eq_of_mem_circlesIn ht.hasPlaneCharts (hcirc' i) (hcirc' k)
      ((hγr i).subset (mem_range_self z)) ((hγr k).subset ⟨w, e.symm⟩))
    exact Prod.ext rfl (hγi i e)
  · exact ⟨hγM i ((hγr i).subset (mem_range_self z)),
      i.2.2 ((hγr i).subset (mem_range_self z))⟩
  · obtain ⟨δ, hδ, hpδ, hsub⟩ := hcirc p ⟨hp.1, T, hT, hp.2⟩
    have hin : range δ ⊆ T := TorusFamily.connectedComponentIn_sUnion_tori h' hT hp.2 ▸
      (isPreconnected_range δ.continuous).subset_connectedComponentIn hpδ
        (hsub.trans inter_subset_right)
    obtain ⟨z, hz⟩ := (hγr ⟨range δ, ⟨δ, hδ, rfl, hsub⟩, hin⟩).ge hpδ
    exact ⟨_, z, hz⟩

omit [SecondCountableTopology M] in
/-- A circle of an injective intersection moved along the lines of a collar stays injective on
fundamental groups. -/
theorem IsTransverse.injective_map_moved_circle {S B : Set M} (h : IsTransverse S B)
    (hinj : Canon.IsPi1Injective (S ∩ B)) {c : ↥S × ℝ → M} (hc : Continuous c)
    (h0 : ∀ p, c (p, 0) = p) {γ : C(Circle, M)} (hγ : Injective γ) (hsub : range γ ⊆ S ∩ B)
    (r : ℝ) (z : Circle) : Injective (FundamentalGroup.map
      ⟨fun u => c (⟨γ u, (hsub (mem_range_self u)).1⟩, r), hc.comp (by fun_prop)⟩ z) := by
  refine injective_map_of_homotopic (f := γ)
    ⟨{ toFun := fun q => c (⟨γ q.2, (hsub (mem_range_self q.2)).1⟩, (q.1 : ℝ) * r)
       continuous_toFun := hc.comp (by fun_prop)
       map_zero_left := fun u => by simp [h0]
       map_one_left := fun u => by simp }⟩ z
    ((h.injective_map_circle hinj hγ hsub).2 z)

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- A connected union of tori off each other holds a whole line of a collar if it holds one of its
points and the union is vertical. -/
theorem mem_iff_of_lines {A T : Set M} {S : Set M} {c : ↥S × ℝ → M} (hc : Continuous c)
    (h0 : ∀ x, c (x, 0) = x) (hv : IsVertical c A) (hTA : T ⊆ A)
    (hin : ∀ {U : Set M}, IsPreconnected U → U ⊆ A → (U ∩ T).Nonempty → U ⊆ T) (p : ↥S) (t : ℝ) :
    c (p, t) ∈ T ↔ (p : M) ∈ T := by
  have hpre : IsPreconnected (range fun u : ℝ => c (p, u)) :=
    isPreconnected_range (hc.comp (by fun_prop))
  have hsub : ∀ u, c (p, u) ∈ T → (range fun u : ℝ => c (p, u)) ⊆ T := fun u hu =>
    hin hpre (range_subset_iff.2 fun s => (hv p s).2 ((hv p u).1 (hTA hu)))
      ⟨_, mem_range_self u, hu⟩
  exact ⟨fun h => h0 p ▸ hsub t h ⟨0, rfl⟩,
    fun h => hsub 0 (show c (p, 0) ∈ T by rwa [h0]) ⟨t, rfl⟩⟩

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] in
/-- The lines through the circles of a torus are an open band in it. -/
theorem exists_linesChart {S : Set M} {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c) {T : Set M}
    (φ : Canon.Torus ≃ₜ T) {κ : Type} [Finite κ] [TopologicalSpace κ] [DiscreteTopology κ]
    {γ : κ → C(Circle, M)} (hinjγ : Injective fun q : κ × Circle => γ q.1 q.2)
    (hγS : ∀ i z, γ i z ∈ S) (hγT : ∀ i z, γ i z ∈ T)
    (hsur : ∀ p : ↥S, (p : M) ∈ T → ∃ i z, γ i z = (p : M))
    (hline : ∀ (p : ↥S) (t : ℝ), c (p, t) ∈ T ↔ (p : M) ∈ T) :
    ∃ j : κ × (Circle × ℝ) → Canon.Torus, IsOpenEmbedding j ∧
      ∀ i z s, (φ (j (i, (z, s))) : M) = c (⟨γ i z, hγS i z⟩, 4 * s) := by
  let P := {q : ↥S × ℝ | c (q.1, 4 * q.2) ∈ T}
  let f : κ × (Circle × ℝ) → P := fun q => ⟨(⟨γ q.1 q.2.1, hγS _ _⟩, q.2.2),
    (hline _ _).2 (hγT q.1 q.2.1)⟩
  have hf : IsHomeomorph f := by
    let g : κ × Circle → {p : ↥S // (p : M) ∈ T} := fun q =>
      ⟨⟨γ q.1 q.2, hγS _ _⟩, hγT q.1 q.2⟩
    have hgc : Continuous g := ((continuous_prod_of_discrete_left.2 fun i =>
      (γ i).continuous).subtype_mk _).subtype_mk _
    have hg : Bijective g := ⟨fun a b e => hinjγ (congrArg (fun p => ((p.1 : ↥S) : M)) e),
      fun ⟨p, hp⟩ => by
        obtain ⟨i, z, e⟩ := hsur p hp
        exact ⟨(i, z), Subtype.ext (Subtype.ext e)⟩⟩
    let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) hgc
    let r : {p : ↥S // (p : M) ∈ T} × ℝ ≃ₜ P :=
      { toFun := fun q => ⟨(q.1.1, q.2), (hline _ _).2 q.1.2⟩
        invFun := fun q => (⟨q.1.1, (hline _ _).1 q.2⟩, q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (((Homeomorph.prodAssoc κ Circle ℝ).symm.trans
      (e.prodCongr (Homeomorph.refl ℝ))).trans r).isHomeomorph
  have hc4 : IsOpenEmbedding fun q : ↥S × ℝ => c (q.1, 4 * q.2) :=
    hc.comp (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ (4 : ℝ) (by norm_num)).isOpenEmbedding)
  let j : κ × (Circle × ℝ) → Canon.Torus := φ.symm ∘ T.restrictPreimage (fun q : ↥S × ℝ =>
    c (q.1, 4 * q.2)) ∘ f
  have hj : IsOpenEmbedding j :=
    φ.symm.isOpenEmbedding.comp ((hc4.restrictPreimage T).comp hf.isOpenEmbedding)
  exact ⟨j, hj, fun i z s => congrArg Subtype.val (φ.apply_symm_apply _)⟩

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- Off the band of its lines a torus lies in what the open band of the collar leaves. -/
theorem image_compl_linesChart {S : Set M} {c : ↥S × ℝ → M} {T : Set M} (φ : Canon.Torus ≃ₜ T)
    {κ : Type} {γ : κ → C(Circle, M)} (hγS : ∀ i z, γ i z ∈ S)
    (hsur : ∀ p : ↥S, (p : M) ∈ T → ∃ i z, γ i z = (p : M))
    (hline : ∀ (p : ↥S) (t : ℝ), c (p, t) ∈ T ↔ (p : M) ∈ T)
    {j : κ × (Circle × ℝ) → Canon.Torus}
    (hjv : ∀ i z s, (φ (j (i, (z, s))) : M) = c (⟨γ i z, hγS i z⟩, 4 * s)) :
    (fun w => (φ w : M)) '' (j '' {q | |q.2.2| < 1 / 4})ᶜ = T ∩ cutSet c := by
  ext y
  refine ⟨?_, fun ⟨hyT, hy⟩ => ⟨φ.symm ⟨y, hyT⟩, ?_, by simp⟩⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(φ w).2, ?_⟩
    rintro ⟨⟨p, s⟩, hs, he⟩
    obtain ⟨i, z, hz⟩ := hsur p ((hline p s).1 (by rw [he]; exact (φ w).2))
    refine hw ⟨(i, (z, s / 4)), ?_, φ.injective (Subtype.ext ?_)⟩
    · show |s / 4| < 1 / 4
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_lt.2 (show s ∈ Ioo (-1 : ℝ) 1 from hs)]
    · rw [hjv, show (⟨γ i z, hγS i z⟩ : ↥S) = p from Subtype.ext hz,
        show (4 : ℝ) * (s / 4) = s by ring]
      exact he
  · rintro ⟨⟨i, z, s⟩, hs, he⟩
    refine hy ⟨(⟨γ i z, hγS i z⟩, 4 * s), ?_, ?_⟩
    · exact abs_lt.1 (show |4 * s| < 1 by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [show |s| < 1 / 4 from hs])
    · rw [← hjv, he, φ.apply_symm_apply]

/-- **The segments are annuli.**  A component of what the open band leaves of the moved tori that
reaches the sides of the band is an annulus with exactly its rims on the sides, and these rims
are injective on fundamental groups. -/
theorem exists_annulus_component {𝒯 𝒮 : Set (Set M)}
    (h' : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) (ht : IsTransverse (⋃₀ 𝒯) (⋃₀ 𝒮))
    (hinj : Canon.IsPi1Injective (⋃₀ 𝒯 ∩ ⋃₀ 𝒮))
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hv : IsVertical c (⋃₀ 𝒮)) {x : M} (hx : x ∈ ⋃₀ 𝒮 ∩ cutSet c)
    (hfr : (connectedComponentIn (⋃₀ 𝒮 ∩ cutSet c) x ∩
      c '' {p | p.2 = 1 ∨ p.2 = -1}).Nonempty) :
    ∃ a : C(Circle × I, M), Injective a ∧
      range a = connectedComponentIn (⋃₀ 𝒮 ∩ cutSet c) x ∧
      (∀ p, a p ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} ↔ p.2 = 0 ∨ p.2 = 1) ∧
      ∀ z, Injective (FundamentalGroup.map
        (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) z) := by
  classical
  let _ : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let S := ⋃₀ 𝒯
  let A := ⋃₀ 𝒮
  obtain ⟨T, hT, hxT⟩ := hx.1
  obtain ⟨φ⟩ := TorusFamily.nonempty_homeomorph (TorusFamily.isIncompressibleTorus_of_mem h' hT)
  -- what is connected to the torus inside the union is inside it
  have hin : ∀ {U : Set M}, IsPreconnected U → U ⊆ A → (U ∩ T).Nonempty → U ⊆ T :=
    fun {U} hU hUA ⟨w, hwU, hwT⟩ =>
      TorusFamily.connectedComponentIn_sUnion_tori h' hT hwT ▸
        hU.subset_connectedComponentIn hwU hUA
  have hline := mem_iff_of_lines hc.continuous h0 hv (subset_sUnion_of_mem hT) hin
  -- the circles of the torus
  obtain ⟨κ, _, γ, hinjγ, hγ, hmem⟩ := ht.exists_circles_in_torus h' hT
  let _ : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  have hγi : ∀ i, Injective (γ i) := fun i z w e => congrArg Prod.snd (@hinjγ (i, z) (i, w) e)
  have hγT : ∀ i z, γ i z ∈ T := fun i z => (hγ i z).2
  have hγS : ∀ i z, γ i z ∈ S := fun i z => (hγ i z).1.1
  have hγsub : ∀ i, range (γ i) ⊆ S ∩ A := fun i => range_subset_iff.2 fun z => (hγ i z).1
  have hsur : ∀ (p : ↥S), (p : M) ∈ T → ∃ i z, γ i z = (p : M) := fun p hp => hmem p ⟨p.2, hp⟩
  obtain ⟨j, hj, hjv⟩ := exists_linesChart hc φ hinjγ hγS hγT hsur hline
  let back : C(Canon.Torus, M) := ⟨fun w => (φ w : M), by fun_prop⟩
  let core : κ → C(Circle, Canon.Torus) := fun i =>
    ⟨fun z => j (i, (z, 0)), hj.continuous.comp (by fun_prop)⟩
  have hcut := connectedComponentIn_inter_eq (V := cutSet c) (subset_sUnion_of_mem hT) hin hxT hx.2
  have hne : Nonempty κ := by
    obtain ⟨y, hy, ⟨p, s⟩, -, he⟩ := hfr
    obtain ⟨i, -, -⟩ := hsur p ((hline p s).1 (by
      rw [he]; exact (connectedComponentIn_subset _ _ (hcut.le hy)).1))
    exact ⟨i⟩
  obtain ⟨next, ε, G, hε, hG, hGd, hGU, hG0, hG1, -⟩ :=
    AnnulusCut.exists_complementaryAnnuli hj core (fun _ _ => rfl) fun i hn => by
      refine (ht.injective_map_circle hinj (hγi i) (hγsub i)).1 ?_
      convert hn.comp_right back using 1
      exact ContinuousMap.ext fun z => by simp [back, core, hjv, h0]
  have hback : Injective back := fun y y' e => φ.injective (Subtype.ext e)
  -- the component is one of the annuli
  have hU : ⋃ i, range (back.comp (G i)) = T ∩ cutSet c := by
    simp only [ContinuousMap.coe_comp, range_comp, ← image_iUnion, hGU]
    exact image_compl_linesChart φ hγS hsur hline hjv
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.ge ⟨hxT, hx.2⟩)
  have hcomp : connectedComponentIn (A ∩ cutSet c) x = range (back.comp (G k)) := by
    rw [hcut, ← hU]
    refine connectedComponentIn_iUnion_eq
      (fun i => (isCompact_range (back.comp (G i)).continuous).isClosed)
      (fun i => isPreconnected_range (back.comp (G i)).continuous) (fun i l hil => ?_) hk
    show Disjoint (range (back ∘ G i)) (range (back ∘ G l))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hback).2 (hGd hil)
  have hside : ∀ (i : κ) (z : Circle) (s : ℝ),
      back (j (i, (z, s / 4))) = c (⟨γ i z, hγS i z⟩, s) :=
    fun i z s => (hjv i z _).trans (by rw [show (4 : ℝ) * (s / 4) = s by ring])
  refine ⟨back.comp (G k), hback.comp (hG k), hcomp.symm, fun p => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨q, s⟩, hs, he⟩
    have hs' : s = 1 ∨ s = -1 := hs
    obtain ⟨i, z, hz⟩ := hsur q ((hline q s).1 (by rw [he]; exact (φ _).2))
    have hp : j (i, (z, s / 4)) = G k p :=
      hback (((hside i z s).trans (by rw [show (⟨γ i z, hγS i z⟩ : ↥S) = q from Subtype.ext hz])
        ).trans he)
    by_cases hsε : s = ε i
    · obtain ⟨w, hw⟩ := (hG0 i).ge ⟨z, rfl⟩
      replace hw : G i (w, 0) = j (i, (z, ε i / 4)) := hw
      rw [← hsε, hp] at hw
      obtain rfl : i = k := by
        by_contra hne
        exact disjoint_left.1 (hGd hne) ⟨_, hw⟩ (mem_range_self p)
      exact .inl (congrArg Prod.snd (hG i hw)).symm
    · obtain ⟨w, hw⟩ := (hG1 (next.symm i)).ge (show j (i, (z, -ε i / 4)) ∈ _ by
        rw [next.apply_symm_apply]; exact ⟨z, rfl⟩)
      have hs2 : -ε i = s := by
        rcases hs' with rfl | rfl <;> rcases hε i with h | h <;> simp_all
      replace hw : G (next.symm i) (w, 1) = j (i, (z, -ε i / 4)) := hw
      rw [hs2, hp] at hw
      obtain rfl : next.symm i = k := by
        by_contra hne
        exact disjoint_left.1 (hGd hne) ⟨_, hw⟩ (mem_range_self p)
      exact .inr (congrArg Prod.snd (hG _ hw)).symm
  · intro hp
    obtain ⟨z, t⟩ := p
    rcases hp with rfl | rfl
    · obtain ⟨w, hw⟩ := (hG0 k).le ⟨z, rfl⟩
      exact ⟨(⟨γ k w, hγS k w⟩, ε k), hε k, (hside k w (ε k)).symm.trans (congrArg back hw)⟩
    · obtain ⟨w, hw⟩ := (hG1 k).le ⟨z, rfl⟩
      refine ⟨(⟨γ (next k) w, hγS _ w⟩, -ε (next k)), ?_, ?_⟩
      · show -ε (next k) = 1 ∨ -ε (next k) = -1
        rcases hε (next k) with h | h <;> simp [h]
      · rw [← hside]
        exact congrArg back hw
  · -- the first rim is the circle moved along the lines
    let δ : C(Circle, M) := ⟨fun z => c (⟨γ k z, hγS k z⟩, ε k), hc.continuous.comp (by fun_prop)⟩
    refine injective_map_of_range_eq (δ := δ)
      ((hback.comp (hG k)).comp fun u v e => congrArg Prod.fst e)
      (fun u v e => hγi k (congrArg (fun q : ↥S × ℝ => ((q.1 : ↥S) : M)) (hc.injective e))) ?_
      (fun z => ht.injective_map_moved_circle hinj hc.continuous h0 (hγi k) (hγsub k) (ε k) z)
    show range (fun z => back (G k (z, 0))) = _
    rw [show (fun z => back (G k (z, 0))) = back ∘ fun z => G k (z, 0) from rfl, range_comp,
      show range (fun z => G k (z, 0)) = _ from hG0 k, ← range_comp]
    exact congrArg range (funext fun z => hside k z (ε k))

end NormalSurfaces.TorusUniqueness

end
