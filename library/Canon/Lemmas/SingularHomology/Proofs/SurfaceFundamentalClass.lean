/-
The classes carried by a closed surface are the images of its fundamental classes.
-/
import Canon.Lemmas.ComplementaryLemmas.Newman.Push
import Canon.Lemmas.Export.LocalDegreeAbsolute
import Canon.Lemmas.Links2.Proofs.Manifold.FundamentalClass
import Canon.Lemmas.Links2.Proofs.Manifold3.SurfaceClass

/-!
# Classes carried by a closed surface and fundamental classes

`AlgebraicTopology.IsSurfaceClass S α` is stated with a triangulation of `S`: the class `α` is the
signed sum of the triangles.  This file proves that no triangulation is needed to say so: `S` is a
closed surface and `α` is the image of the fundamental class of `S` for some orientation.

## Main result

* `AlgebraicTopology.isSurfaceClass_iff_exists_isFundamentalClass`.
-/

open Set Topology CategoryTheory TopManifold

noncomputable section

namespace AlgebraicTopology

variable {T : Type} [TopologicalSpace T]

/-- A class that comes from a subset dies in the local homology at a point off the subset. -/
theorem toRelative_map_eq_zero {Y : Type} [TopologicalSpace Y] (f : C(Y, T)) {q : T}
    (hq : q ∉ range f) (n : ℕ) (a : (singularChainComplexB ℤ Y).homology n) :
    (ZeroSetChart.toRelative ℤ ({q}ᶜ : Set T) n).hom
      ((HomologicalComplex.homologyMap (singularChainMap ℤ f) n).hom a) = 0 := by
  have hm : MapsTo f univ ({q}ᶜ : Set T) := fun y _ h => hq ⟨y, h⟩
  have h := congrArg (fun φ => φ.hom a) (ZeroSetChart.toRelative_naturality ℤ f univ {q}ᶜ hm n)
  rw [relativeHomology.map_eq_zero_of_mapsTo ℤ f (subset_univ univ) (subset_univ _)
    (mapsTo_univ _ _) hm hm n] at h
  exact h.symm.trans (by simp)

/-- The local class at a point of the class along the whole space. -/
theorem restrict_toAlong (q : T) {n : ℕ} (w : (singularChainComplexB ℤ T).homology n) :
    (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ q)) n).hom
      ((Export.toAlong n T).hom w) = (ZeroSetChart.toRelative ℤ ({q}ᶜ : Set T) n).hom w :=
  congrArg (fun φ => φ.hom ((HomologicalComplex.homologyMap
    (singularChainMap ℤ (Export.intoUniv T)) n).hom w))
    (relativeHomology.fromAbsolute_comp_map_id ℤ (subset_univ (univ : Set T)ᶜ)
      (subset_univ ({q}ᶜ : Set T)) (mapsTo_univ _ _)
      (fun _ hy => compl_subset_compl.2 (singleton_subset_iff.2 (mem_univ q)) hy) n)

/-- A fundamental class of a closed surface is carried by the surface. -/
theorem isSurfaceClass_univ_of_isFundamentalClass (hT : IsClosedManifold 2 T)
    {o : ROrientation ℤ 2 T} {z : singularHomology ℤ 2 T}
    (hz : Export.Manifold.IsFundamentalClass o z) : IsSurfaceClass (univ : Set T) z := by
  have : CompactSpace T := hT.1
  have : T2Space T := hT.2.1
  have hchart := hT.exists_chart
  let _ := hT.chartedSpace
  have : LocallyConnectedSpace T := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) T
  have : Finite (ConnectedComponents T) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents T)
  obtain ⟨hX, h⟩ := (Published2.Links.FundamentalClass.isFundamentalClass_iff z).2
    ⟨hT.toOther, o, hz⟩
  -- one point of every component, and the part of the class on the component
  let r : ConnectedComponents T → T := Function.surjInv ConnectedComponents.surjective_coe
  have hr : ∀ c, (r c : ConnectedComponents T) = c := Function.surjInv_eq _
  let C : ConnectedComponents T → Set T := fun c => connectedComponent (r c)
  have hC : ∀ (c) (x : T), x ∈ C c ↔ (x : ConnectedComponents T) = c := fun c x => by
    rw [← ConnectedComponents.coe_eq_coe'.trans Iff.rfl, hr]
  choose a b hab ha using fun c => h (r c)
  have hcl : ∀ c, IsClopen (C c) := fun c =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hconn : ∀ c, ConnectedSpace (C c) := fun c =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hM := fun c =>
    Published2.Links.FundamentalClass.isClosedTopologicalManifold_of_isClopen hX (hcl c)
  have hfund : ∀ c, Canon.IsFundamentalClass 2 (C c) (a c) := fun c =>
    Canon.isFundamentalClass_iff_bijective.2 ⟨hM c, ha c⟩
  let a' : ∀ c, singularHomology ℤ 2 (C c) := fun c => (otherHomologyEquiv 2 (C c)).symm (a c)
  let b' : ∀ c, singularHomology ℤ 2 ((C c)ᶜ : Set T) := fun c =>
    (otherHomologyEquiv 2 ((C c)ᶜ : Set T)).symm (b c)
  have ha' : ∀ c, otherHomologyEquiv 2 (C c) (a' c) = a c := fun c =>
    (otherHomologyEquiv 2 (C c)).apply_symm_apply (a c)
  have hb' : ∀ c, otherHomologyEquiv 2 ((C c)ᶜ : Set T) (b' c) = b c := fun c =>
    (otherHomologyEquiv 2 ((C c)ᶜ : Set T)).apply_symm_apply (b c)
  let ι : ∀ S : Set T, C(S, T) := fun S => ⟨Subtype.val, continuous_subtype_val⟩
  let push : ∀ S : Set T, singularHomology ℤ 2 S → singularHomology ℤ 2 T := fun S =>
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ι S))).hom
  have hz' : ∀ c, z = push _ (a' c) + push _ (b' c) := fun c => by
    refine (otherHomologyEquiv 2 T).injective ((hab c).symm.trans ?_)
    rw [map_add, ← ha', ← hb']
    exact (congrArg₂ (· + ·) (otherHomologyEquiv_naturality _ 2 _)
      (otherHomologyEquiv_naturality _ 2 _)).symm
  have hcar : ∀ c, IsSurfaceClass (C c) (push _ (a' c)) := fun c => by
    have hMc := IsClosedManifold.ofOther (hM c)
    obtain ⟨-, μ, -⟩ := (Published2.Links.FundamentalClass.isFundamentalClass_iff (a' c)).1
      ((ha' c).symm ▸ hfund c)
    have := hMc.1
    have := hMc.2.1
    have := hMc.2.2.1
    obtain ⟨g, n, hg⟩ := Published2.Links.Surface.exists_isOfType
      ((Export.isOrientableManifold_iff_orientation le_rfl).2
        ⟨isTopologicalManifold_of_forall_exists_euclidean_chart hMc.exists_chart,
          (NormalSurfaces.nonempty_orientation_iff hMc).2 ⟨fun x => (μ.toFun x).val,
            fun x => (μ.toFun x).span_eq_top, fun x => by
              obtain ⟨U, hU, hx, w, -, hw⟩ := μ.locally_consistent x
              exact ⟨U, hU, hx, w, hw⟩⟩⟩)
    have h1 := ((Published2.Links.SurfaceClass.isFundamentalClass_iff
      (hg.eq_zero_of_forall_isPlanarAt hMc.exists_chart ▸ hg)).1 ((ha' c).symm ▸ hfund c)).map
        (ι (C c)) IsEmbedding.subtypeVal
    rwa [show ι (C c) '' univ = C c from image_univ.trans Subtype.range_coe] at h1
  have hU := Checks.SurfaceDuality.isSurfaceClass_iUnion hcar fun c d hcd =>
    disjoint_left.2 fun x hx hx' => hcd (((hC c x).1 hx).symm.trans ((hC d x).1 hx'))
  rw [eq_univ_of_forall fun x : T => mem_iUnion.2 ⟨_, (hC _ x).2 rfl⟩] at hU
  -- the class is the sum of its parts, as the points detect it
  have hsum : z = ∑ c, push _ (a' c) := by
    refine sub_eq_zero.1 ((Export.bijective_toAlong 2 T).1 (Eq.trans ?_ (map_zero _).symm))
    refine ComplementaryLemmas.Newman.isDetectedAlong_of_charts ℤ hchart isCompact_univ _ fun q _ => ?_
    refine (restrict_toAlong q (z - ∑ c, push _ (a' c))).trans ?_
    let R : singularHomology ℤ 2 T →ₗ[ℤ] homologyAlong ℤ ({q} : Set T) 2 :=
      (ZeroSetChart.toRelative ℤ ({q}ᶜ : Set T) 2).hom
    have hoff : ∀ (S : Set T) (w : singularHomology ℤ 2 S), q ∉ S → R (push S w) = 0 :=
      fun S w hS => toRelative_map_eq_zero (ι S)
        (fun ⟨y, hy⟩ => hS (mem_of_eq_of_mem (Eq.symm hy) y.2)) 2 w
    change R (z - ∑ c, push _ (a' c)) = 0
    have hq : q ∈ C (q : ConnectedComponents T) := (hC _ q).2 rfl
    rw [map_sub, map_sum, Finset.sum_eq_single (q : ConnectedComponents T), hz' q, map_add,
      hoff (C q)ᶜ _ (fun h => h hq), add_zero, sub_self]
    · exact fun c _ hc => hoff _ _ fun h => hc ((hC c q).1 h).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rwa [hsum]

/-- **A class is carried by a closed surface when it is the image of a fundamental class.**  The
subset `S` of the space `X` carries the class `α` of `H₂(X; ℤ)` if and only if `S` is a closed
surface and `α` is the image of the fundamental class of `S` for some orientation of `S`. -/
theorem isSurfaceClass_iff_exists_isFundamentalClass {X : Type} [TopologicalSpace X] {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)} :
    IsSurfaceClass S α ↔ IsClosedManifold 2 S ∧
      ∃ (o : ROrientation ℤ 2 S) (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
        Export.Manifold.IsFundamentalClass o z ∧
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom z = α := by
  constructor
  · intro h
    have : T2Space S := h.1
    have : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
    obtain ⟨γ, hγ, hgen⟩ := h.exists_class
    exact ⟨isClosedManifold_of_compactSpace h.2.1, ⟨fun x => ⟨_, hgen x⟩, fun x => ⟨univ,
      isOpen_univ, mem_univ x, (Export.toAlong 2 S).hom γ,
      fun y _ => (restrict_toAlong y γ).symm ▸ hgen y, fun y _ => restrict_toAlong y γ⟩⟩,
      γ, fun x => rfl, hγ⟩
  · rintro ⟨hS, o, z, hz, rfl⟩
    have h := (isSurfaceClass_univ_of_isFundamentalClass hS hz).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) IsEmbedding.subtypeVal
    rwa [show (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) '' univ = S from
      image_univ.trans Subtype.range_coe] at h

end AlgebraicTopology
