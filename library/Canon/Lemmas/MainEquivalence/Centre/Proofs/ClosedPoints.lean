import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals

/-!
# Crystals at closed points

A map of points of a prestack in groupoids that is onto on algebras is a closed immersion of the
schemes of the points.  By Kashiwara's theorem every universal arrow for the inverse image of
crystals is invertible.

## Main definitions

* `SatakeTheory.MainEquivalence.killing`: the points of a closed subscheme of the scheme of a point.

## Main results

* `SatakeTheory.MainEquivalence.isIso_of_isUniversalArrowTo_crystalsAlong`: universal arrows for the
  inverse image along a closed immersion are invertible.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat Opposite SSet
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding)

/-- A universal arrow for a functor is invertible if its source is the value at an object on whose
maps the functor is bijective. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.isIso_of_bijective_map {C D : Type*}
    [Category* C] [Category* D] {G : D ⥤ C} {V : C} {M M' : D} {u : V ⟶ G.obj M}
    (hu : G.IsUniversalArrowTo u) (i : G.obj M' ≅ V)
    (h : ∀ N, Function.Bijective fun f : M' ⟶ N => G.map f) : IsIso u := by
  obtain ⟨f, hf : u ≫ G.map f = i.inv⟩ := (hu M').2 i.inv
  obtain ⟨g, hg : G.map g = i.hom ≫ u⟩ := (h M).2 (i.hom ≫ u)
  have hgf : g ≫ f = 𝟙 M' := (h M').1 (by simp [hg, hf])
  have hfg : f ≫ g = 𝟙 M := (hu M).1 (by simp [reassoc_of% hf, hg])
  have : IsIso g := ⟨f, hgf, hfg⟩
  rw [← Iso.inv_hom_id_assoc i u, ← hg]
  infer_instance

noncomputable section

namespace SatakeTheory

/-- **A right adjoint of a fully faithful functor has invertible universal arrows** on homotopy
categories. -/
theorem StableHomotopy.isIso_of_isUniversalArrowTo_map {C D : SSet.{u}} {hC : IsStableCategory C}
    {hD : IsStableCategory D} {L : C ⟶ D} {G : D ⟶ C} (h : IsLeftAdjoint L G)
    (hff : InfinityCat.IsFullyFaithful L) {V : StableHomotopy hC} {M : StableHomotopy hD}
    {u : V ⟶ (StableHomotopy.map hD hC G).obj M}
    (hu : (StableHomotopy.map hD hC G).IsUniversalArrowTo u) : IsIso u := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨M', hM', ⟨i⟩⟩ := h.exists_app_iso hff V.as.as
  exact hu.isIso_of_bijective_map (M' := hoObj M') i (h.bijective_map_of_mem_essentialImage hff hM')

namespace MainEquivalence

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {a x : X.obj} (s : a ⟶ x)

/-- The maps out of a point that kill the functions that a given one kills. -/
def killing : Set (elementsPrestack X (coyoneda.obj (op a))).obj :=
  {z | RingHom.ker (X.p.map s).hom ≤ RingHom.ker (X.p.map z.2).hom}

/-- **A closed subscheme of a noetherian affine scheme is cut out** by finitely many equations. -/
theorem cutOut_killing [IsNoetherianRing (X.p.obj a)] :
    CutOut _ (killing s) (avoiding _ (killing s)) := by
  classical
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (RingHom.ker (X.p.map s).hom)
  refine cutOut_avoiding fun z => ⟨t.image (X.p.map z.2).hom, fun z' g => ?_⟩
  have h : ∀ y, (X.p.map z'.2).hom y = (X.p.map g.1).hom ((X.p.map z.2).hom y) := fun y =>
    congrArg (fun m => m.hom y) ((congrArg X.p.map g.2).symm.trans (X.p.map_comp z.2 g.1))
  refine (iff_of_eq (congrArg (· ≤ _) ht.symm)).trans (Submodule.span_le.trans ?_)
  refine Iff.trans ?_ Finset.forall_mem_image.symm
  exact forall₂_congr fun y _ => iff_of_eq (congrArg (· = 0) (h y))

variable {s} (hs : Function.Surjective (X.p.map s).hom)

include hs

/-- Maps of points that are onto on algebras can be cancelled. -/
theorem hom_ext_of_surjective {z : X.obj} {f g : x ⟶ z} (h : s ≫ f = s ≫ g) : f = g := by
  have e : X.p.map f = X.p.map g := by
    ext y
    obtain ⟨y, rfl⟩ := hs y
    have := congrArg (fun m => (X.p.map m).hom y) h
    simpa using this
  exact (X.existsUnique_factor s (s ≫ g) (X.p.map g) (X.p.map_comp s g).symm).unique
    ⟨e, h⟩ ⟨rfl, rfl⟩

/-- A map of points that kills the functions that another one kills factors through it when that
is onto on algebras. -/
theorem exists_comp_eq_of_ker_le {z : X.obj} {g : a ⟶ z}
    (hg : RingHom.ker (X.p.map s).hom ≤ RingHom.ker (X.p.map g).hom) : ∃ f : x ⟶ z, s ≫ f = g := by
  let w : X.p.obj x ⟶ X.p.obj z := CommAlgCat.ofHom (AlgHom.liftOfSurjective _ hs _ hg)
  obtain ⟨f, ⟨-, hf⟩, -⟩ := X.existsUnique_factor s g w (by
    ext y
    exact AlgHom.liftOfSurjective_apply _ hs _ hg y)
  exact ⟨f, hf⟩

/-- **Universal arrows for the inverse image along a closed immersion are invertible.** -/
theorem isIso_of_isUniversalArrowTo_crystalsAlong [CharZero k] [IsNoetherianRing (X.p.obj a)]
    {V : crystalsAt x} {M : crystalsAt a} {u : V ⟶ (crystalsAlong s).obj M}
    (hu : (crystalsAlong s).IsUniversalArrowTo u) : IsIso u := by
  let G : (elementsPrestack X (coyoneda.obj (op x))).toBasedCategory ⥤ᵇ
      (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory :=
    ⟨CategoryOfElements.map (coyoneda.map s.op), rfl⟩
  have hG (z) : G.obj z ∈ killing s := fun y hy => (RingHom.mem_ker ..).2 <| by
    have h := congrArg (fun m => m.hom y) (X.p.map_comp s z.2)
    exact h.trans ((congrArg (X.p.map z.2).hom hy).trans (map_zero _))
  obtain ⟨L, hL, hLff, -⟩ := (cutOut_killing s).exists_isLeftAdjoint_dmodPullback G
    (fun z _ => hG z)
    (fun z z' _ => ⟨fun f g h => Subtype.ext (congrArg Subtype.val h :),
      fun g => ⟨⟨g.1, hom_ext_of_surjective hs ((Category.assoc _ _ _).symm.trans g.2)⟩, rfl⟩⟩)
    fun z hz _ => (exists_comp_eq_of_ker_le hs hz).elim fun f hf =>
      ⟨⟨z.1, f⟩, ⟨⟨𝟙 z.1, (Category.comp_id _).trans hf⟩⟩⟩
  exact StableHomotopy.isIso_of_isUniversalArrowTo_map hL hLff hu

end MainEquivalence

end SatakeTheory

end
