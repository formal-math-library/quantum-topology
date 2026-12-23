import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EdgeLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathDiagram
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Lifting along categorical equivalences up to invertible homotopy

Invertible homotopies into a quasicategory extend along monomorphisms. A categorical equivalence
of quasicategories gives one of quasicategories of maps, so it lifts maps relative to a
monomorphism up to an invertible homotopy relative to it.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
open SSet.Truncated (HomotopyCategory₂)

universe u

namespace SSet

variable {A B K X Y : SSet.{u}}

namespace Homotopy

variable {a b : K ⟶ X}

theorem h_eq_of_edge_eq {a' b' : K ⟶ X} {H : Homotopy a b} {H' : Homotopy a' b'}
    (h : H.edgeOfMaps.edge = H'.edgeOfMaps.edge) : H.h = H'.h :=
  curry_injective (yonedaEquiv.injective h)

/-- An invertible homotopy stays so after a map. -/
theorem IsInvertible.precomp {H : Homotopy a b} (hH : H.IsInvertible) (i : A ⟶ K) :
    (H.precomp i).IsInvertible := fun x ↦ by
  refine isEquivalenceEdge_of_edge_eq ?_ (hH (i.app _ x))
  exact congrArg (fun p ↦ H.h.app (op ⦋1⦌) p)
    (Prod.ext (congrArg Edge.edge (Edge.map_id x i)).symm rfl)

/-- An invertible homotopy stays so when followed by a map. -/
theorem IsInvertible.postcomp {H : Homotopy a b} (hH : H.IsInvertible) (f : X ⟶ Y) :
    (H.postcomp f).IsInvertible := fun x ↦
  isEquivalenceEdge_of_edge_eq (e := (H.track x).map f) rfl ((hH x).map fun I ↦ I.map f)

/-- A homotopy which is pointwise invertible as a map out of the cylinder is invertible. -/
theorem isInvertible_of_isPointwiseInvertible {H : Homotopy a b}
    (h : IsPointwiseInvertible ((β_ _ K).hom ≫ H.h)) : H.IsInvertible := fun x ↦ by
  refine isEquivalenceEdge_of_edge_eq ?_ (h x)
  exact congrArg (H.h.app _)
    (Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))

end Homotopy

variable [Quasicategory X] [Quasicategory Y]

/-- Invertible homotopies extend forwards along a monomorphism. -/
theorem exists_homotopy_extension_forward (i : A ⟶ B) [Mono i] {a : A ⟶ X} (g : B ⟶ X)
    (H : Homotopy (i ≫ g) a) (hH : H.IsInvertible) :
    ∃ (G : B ⟶ X) (L : Homotopy g G), L.IsInvertible ∧ i ≫ G = a ∧ i ▷ Δ[1] ≫ L.h = H.h := by
  have : IsIso (Subfunctor.toRange i) := by infer_instance
  let e : A ⟶ (Subcomplex.range i : SSet.{u}) := Subfunctor.toRange i
  have : IsIso e := ‹_›
  have he : inv e ≫ i = (Subcomplex.range i).ι := by
    rw [IsIso.inv_comp_eq]; exact (Subfunctor.toRange_ι i).symm
  obtain ⟨F, hF₀, hFA, hF⟩ := exists_cylinder_extension hasEquivalenceHornFillers
    (Subcomplex.range i) g ((β_ _ _).hom ≫ (H.precomp (inv e)).h)
    (hH.precomp _).isPointwiseInvertible (by
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) he))
      exact (H.precomp (inv e)).h₀)
  let L : Homotopy g (atTime 1 B ≫ F) :=
    Homotopy.ofCylinder ((β_ _ _).hom ≫ F) (by exact hF₀) rfl
  have hLi : i ▷ Δ[1] ≫ L.h = H.h := by
    show i ▷ Δ[1] ≫ (β_ _ _).hom ≫ F = _
    rw [BraidedCategory.braiding_naturality_left_assoc]
    refine (congrArg (fun j : A ⟶ B ↦ (β_ _ _).hom ≫ (Δ[1] : SSet.{u}) ◁ j ≫ F)
      (Subfunctor.toRange_ι i).symm).trans ?_
    show (β_ _ _).hom ≫ (Δ[1] : SSet.{u}) ◁ (e ≫ (Subcomplex.range i).ι) ≫ F = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hFA,
      BraidedCategory.braiding_naturality_right_assoc]
    show (β_ _ _).hom ≫ (β_ _ _).hom ≫ e ▷ Δ[1] ≫ inv e ▷ Δ[1] ≫ H.h = _
    rw [SymmetricCategory.symmetry_assoc, ← comp_whiskerRight_assoc, IsIso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  refine ⟨_, L, Homotopy.isInvertible_of_isPointwiseInvertible (by
    show IsPointwiseInvertible ((β_ _ _).hom ≫ (β_ _ _).hom ≫ F)
    rwa [SymmetricCategory.symmetry_assoc]), ?_, hLi⟩
  rw [← H.h₁, ← hLi, ι₁_comp_assoc]
  exact congrArg (i ≫ ·) L.h₁.symm

/-- Invertible homotopies extend backwards along a monomorphism. -/
theorem exists_homotopy_extension (i : A ⟶ B) [Mono i] {a : A ⟶ X} (g : B ⟶ X)
    (H : Homotopy a (i ≫ g)) (hH : H.IsInvertible) :
    ∃ (G : B ⟶ X) (L : Homotopy G g), L.IsInvertible ∧ i ≫ G = a ∧ i ▷ Δ[1] ≫ L.h = H.h := by
  obtain ⟨I⟩ := hH.isEquivalenceEdge_funEdge
  obtain ⟨H', hH'⟩ := Homotopy.edgeOfMaps_surjective I.inv
  have hH'i : H'.IsInvertible :=
    Homotopy.isInvertible_of_edgeOfMaps ⟨hH' ▸ I.invStructInv⟩
  obtain ⟨G, L, hL, hG, hLi⟩ := exists_homotopy_extension_forward i g H' hH'i
  subst hG
  let p := (MonoidalClosed.pre i).app X
  let d : Edge (p.app _ (homVertex_o G)) (p.app _ (homVertex_o g)) :=
    H.edgeOfMaps.ofEq (pre_app_homVertex i G).symm (pre_app_homVertex i g).symm
  have t : Edge.CompStruct (L.edgeOfMaps.map p) d ((Edge.id (homVertex_o g)).map p) :=
    I.invHomId.ofEq
      (by rw [← hH', Homotopy.edgeOfMaps_pre]; exact congrArg (fun k ↦ yonedaEquiv (curry k)) hLi.symm)
      rfl (by rw [Edge.map_id, pre_app_homVertex])
  obtain ⟨k, hk, ⟨s⟩⟩ := exists_second_over L.edgeOfMaps (hL.isEquivalenceEdge_funEdge) _ t
  obtain ⟨M, hM⟩ := Homotopy.edgeOfMaps_surjective k
  have hk' : IsEquivalenceEdge_o k := by
    rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
    have := (Canon.isEquivalenceEdge_iff_isIso_homMk _).1 (hL.isEquivalenceEdge_funEdge)
    exact IsIso.of_isIso_fac_left
      (hh := IsIso.id (HomotopyCategory₂.mk (A := (truncation 2).obj
          ((ihom B).obj X)) (homVertex_o g)))
      s.toTruncated.homotopyCategory₂_fac
  refine ⟨G, M, Homotopy.isInvertible_of_edgeOfMaps (hM ▸ hk'), rfl,
    Homotopy.h_eq_of_edge_eq (H := M.precomp i) ?_⟩
  exact (M.edgeOfMaps_pre i).symm.trans ((congrArg (p.app _) (congrArg Edge.edge hM)).trans hk)

/-- A categorical equivalence of quasicategories gives one of quasicategories of maps. -/
theorem IsCategoricalEquivalence_o.ihom {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f)
    (K : SSet.{u}) : IsCategoricalEquivalence_o ((CategoryTheory.ihom K).map f) := by
  obtain ⟨g, ⟨η, hη⟩, ε, hε⟩ := hf
  have key : ∀ {Z W : SSet.{u}} [Quasicategory W] {p q : Z ⟶ W} (H : Homotopy p q),
      H.IsInvertible → (H.ihomMap K).IsInvertible := fun H hH x ↦ by
    obtain ⟨a, rfl⟩ := homVertex_surjective x
    exact isEquivalenceEdge_of_edge_eq (H.track_ihomMap a).symm
        ((hH.precomp a).isEquivalenceEdge_funEdge)
  refine ⟨(CategoryTheory.ihom K).map g,
    ⟨Homotopy.ofCylinder (η.ihomMap K).h
        ((η.ihomMap K).h₀.trans (CategoryTheory.Functor.map_id _ _))
      ((η.ihomMap K).h₁.trans (Functor.map_comp _ _ _)), fun x ↦ ?_⟩,
    Homotopy.ofCylinder (ε.ihomMap K).h ((ε.ihomMap K).h₀.trans (Functor.map_comp _ _ _))
      ((ε.ihomMap K).h₁.trans (CategoryTheory.Functor.map_id _ _)), fun x ↦ ?_⟩
  · exact isEquivalenceEdge_of_edge_eq rfl (key η hη x)
  · exact isEquivalenceEdge_of_edge_eq rfl (key ε hε x)

/-- An invertible homotopy between composites with a categorical equivalence is, up to homotopy,
the composite of an invertible homotopy with it. -/
theorem IsCategoricalEquivalence_o.exists_homotopy_postcomp {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence_o f) {a a' : K ⟶ X} (H : Homotopy (a ≫ f) (a' ≫ f))
    (hH : H.IsInvertible) : ∃ L : Homotopy a a', L.IsInvertible ∧
      HoCat.cls (L.postcomp f).edgeOfMaps = HoCat.cls H.edgeOfMaps := by
  let F := (CategoryTheory.ihom K).map f
  have := (hf.ihom K).isEquivalence_map
  have := Functor.IsEquivalence.full (F := HoCat.map F)
  have := Functor.IsEquivalence.faithful (F := HoCat.map F)
  let d : Edge (F.app _ (homVertex_o a)) (F.app _ (homVertex_o a')) :=
    H.edgeOfMaps.ofEq (ihom_map_homVertex f a).symm (ihom_map_homVertex f a').symm
  obtain ⟨c, hc⟩ := (HoCat.map F).map_surjective (X := HoCat.obj (homVertex_o a))
    (Y := HoCat.obj (homVertex_o a')) (HoCat.cls d)
  obtain ⟨e, rfl⟩ := HoCat.exists_cls_eq c
  obtain ⟨L, rfl⟩ := Homotopy.edgeOfMaps_surjective e
  have hd : IsEquivalenceEdge_o d := isEquivalenceEdge_of_edge_eq rfl (hH.isEquivalenceEdge_funEdge)
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk] at hd
  have : IsIso ((HoCat.map F).map (HoCat.cls L.edgeOfMaps)) := hc ▸ hd
  have := isIso_of_fully_faithful (HoCat.map F) (HoCat.cls L.edgeOfMaps)
  refine ⟨L, Homotopy.isInvertible_of_edgeOfMaps
    ((Canon.isEquivalenceEdge_iff_isIso_homMk _).2 this), ?_⟩
  have t : Edge.CompStruct (L.edgeOfMaps.map F) (Edge.id _) d :=
    .ofTruncated (.ofHomotopyCategory₂Fac ((Category.comp_id _).trans hc))
  have t' : Edge.CompStruct (L.postcomp f).edgeOfMaps (Edge.id _) H.edgeOfMaps :=
    t.ofEq (L.edgeOfMaps_map f) (by rw [ihom_map_homVertex]) rfl
  have e := HoCat.cls_comp t'
  rwa [HoCat.cls_id, Category.comp_id] at e

/-- A categorical equivalence of quasicategories lifts maps relative to a monomorphism up to an
invertible homotopy relative to it. -/
theorem IsCategoricalEquivalence_o.hasHomotopyLifts {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence_o f) : HasHomotopyLifts f := by
  have hf' := hf
  obtain ⟨g, -, ε, hε⟩ := hf'
  intro A B i _ a b H hH
  let εb : Homotopy ((b ≫ g) ≫ f) b :=
    Homotopy.ofCylinder (b ▷ Δ[1] ≫ ε.h) (by rw [ι₀_comp_assoc, ε.h₀]; rfl)
      (by rw [ι₁_comp_assoc, ε.h₁, Category.comp_id])
  have hεb : εb.IsInvertible := fun x ↦
    isEquivalenceEdge_of_edge_eq rfl (hε.precomp b x)
  let E : Homotopy ((i ≫ b ≫ g) ≫ f) (i ≫ b) := Homotopy.ofCylinder (i ▷ Δ[1] ≫ εb.h)
    (by rw [ι₀_comp_assoc, εb.h₀]; rfl) (by rw [ι₁_comp_assoc, εb.h₁])
  have hE : E.IsInvertible := fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hεb.precomp i x)
  have := (Canon.isEquivalenceEdge_iff_isIso_homMk _).1 (hE.isEquivalenceEdge_funEdge)
  have hH' := (Canon.isEquivalenceEdge_iff_isIso_homMk _).1 (hH.isEquivalenceEdge_funEdge)
  obtain ⟨γ, hγ⟩ := HoCat.exists_cls_eq (HoCat.cls H.edgeOfMaps ≫ inv (HoCat.cls E.edgeOfMaps))
  obtain ⟨Γ, rfl⟩ := Homotopy.edgeOfMaps_surjective γ
  have hΓ : Γ.IsInvertible := by
    refine Homotopy.isInvertible_of_edgeOfMaps ((Canon.isEquivalenceEdge_iff_isIso_homMk _).2 ?_)
    show IsIso (HoCat.cls Γ.edgeOfMaps)
    rw [hγ]
    infer_instance
  obtain ⟨θ, hθ, hθΓ⟩ := hf.exists_homotopy_postcomp Γ hΓ
  obtain ⟨z, L, hL, rfl, hLθ⟩ := exists_homotopy_extension i (b ≫ g) θ hθ
  obtain ⟨c, hc⟩ := HoCat.exists_cls_eq
    (HoCat.cls (L.postcomp f).edgeOfMaps ≫ HoCat.cls εb.edgeOfMaps)
  let p := (MonoidalClosed.pre i).app Y
  let d : Edge (p.app _ (homVertex_o (z ≫ f))) (p.app _ (homVertex_o b)) :=
    H.edgeOfMaps.ofEq ((congrArg homVertex_o (Category.assoc _ _ _)).trans
      (pre_app_homVertex i _).symm) (pre_app_homVertex i b).symm
  have t₀ : Edge.CompStruct (L.postcomp f).edgeOfMaps εb.edgeOfMaps c :=
    .ofTruncated (.ofHomotopyCategory₂Fac hc.symm)
  have hθe : (θ.postcomp f).h = i ▷ Δ[1] ≫ (L.postcomp f).h :=
    (congrArg (· ≫ f) hLθ.symm).trans (Category.assoc _ _ _)
  let c' : Edge (homVertex_o ((i ≫ z) ≫ f)) (homVertex_o (i ≫ b)) := (c.map p).ofEq
    ((pre_app_homVertex i _).trans (congrArg homVertex_o (Category.assoc _ _ _).symm))
    (pre_app_homVertex i b)
  have t₁ : Edge.CompStruct (θ.postcomp f).edgeOfMaps E.edgeOfMaps c' :=
    (t₀.map p).ofEq ((Homotopy.edgeOfMaps_pre _ i).trans
      (congrArg (fun k ↦ yonedaEquiv (curry k)) hθe.symm))
      ((Homotopy.edgeOfMaps_pre _ i).trans rfl) rfl
  have hc' : HoCat.cls c' = HoCat.cls H.edgeOfMaps := by
    rw [← HoCat.cls_comp t₁, hθΓ, hγ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))
  have t₂ : Edge.CompStruct c' (Edge.id _) H.edgeOfMaps :=
    .ofTruncated (.ofHomotopyCategory₂Fac ((Category.comp_id _).trans hc'))
  have t₃ : Edge.CompStruct (c.map p) ((Edge.id (homVertex_o b)).map p) d :=
    t₂.ofEq rfl (by rw [Edge.map_id, pre_app_homVertex]) rfl
  obtain ⟨k, hk, ⟨s⟩⟩ := exists_composite_over c (Edge.id _) t₃
  obtain ⟨M, rfl⟩ := Homotopy.edgeOfMaps_surjective k
  refine ⟨z, M, Homotopy.isInvertible_of_edgeOfMaps
    ((Canon.isEquivalenceEdge_iff_isIso_homMk _).2 ?_), rfl,
    Homotopy.h_eq_of_edge_eq (H := M.precomp i) ((M.edgeOfMaps_pre i).symm.trans hk)⟩
  have e := HoCat.cls_comp s
  rw [HoCat.cls_id, Category.comp_id] at e
  show IsIso (HoCat.cls M.edgeOfMaps)
  rw [← e, hc]
  have := (Canon.isEquivalenceEdge_iff_isIso_homMk _).1 ((hL.postcomp f).isEquivalenceEdge_funEdge)
  have := (Canon.isEquivalenceEdge_iff_isIso_homMk _).1 (hεb.isEquivalenceEdge_funEdge)
  infer_instance

end SSet
