import Canon.Lemmas.StatementNotions.Supercohomology.WittCover

/-!
# Components of superspaces with maps from a given superspace

A component of a superspace `A` is reached from `P` if, after `A` is replaced by a Kan complex,
there is a map of superspaces from `P` with values in it.  For the point `P` these are the
components with homotopy fixed points.  Whether all components are reached does not change along
weak equivalences of `A`, nor for a superspace that is weakly equivalent to `P`.

## Main definitions

* `HigherFusion.Superspace.values`: the components of the values of a class of maps.
* `HigherFusion.Superspace.Reaches`: the components that are reached.

## Main results

* `HigherFusion.Superspace.forall_reaches_iff`
* `HigherFusion.Superspace.Reaches.of_source`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat FurtherProofs

universe u

namespace HigherFusion.Superspace

variable {P Q A B Y Z : Superspace.{u}}

/-- The vertices of the product of `P` with the universal space. -/
abbrev Vertices (P : Superspace.{u}) : Type u :=
  (homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ P.X) _⦋0⦌

/-- The components in which the values of a class of maps lie. -/
noncomputable def values [SSet.KanComplex Y.X] :
    SSet.π₀ (mapSpace P Y) → Vertices P → SSet.π₀ Y.X :=
  SSet.π₀.lift (fun f p => SSet.π₀.mk (f.1.app (op ⦋0⦌) (𝟙 _) p)) fun f g e => funext fun p => by
    obtain ⟨s, rfl, rfl⟩ := e
    let U := homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ P.X
    let q := U.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p
    have h (i : Fin 2) : Y.X.δ i (s.1.app (op ⦋1⦌) (𝟙 _) q) =
        ((mapSpace P Y).δ i s).1.app (op ⦋0⦌) (𝟙 _) p := by
      have hp : U.map (SimplexCategory.δ i).op q = p := by
        rw [← Functor.map_comp_apply]
        exact (congrArg (fun θ => U.map θ p)
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans (Functor.map_id_apply U _ p)
      refine (congrArg (fun m => m q)
        (s.1.naturality (SimplexCategory.δ i).op (𝟙 (op ⦋1⦌)))).symm.trans ?_
      exact congrArg₂ (fun b q => s.1.app (op ⦋0⦌) b q)
        (show 𝟙 (op ⦋1⦌) ≫ (SimplexCategory.δ i).op = (SimplexCategory.δ i).op ≫ 𝟙 _ from
          (Category.id_comp _).trans (Category.comp_id _).symm) hp
    exact (congrArg SSet.π₀.mk (h 1)).symm.trans
      ((SSet.π₀.sound (SSet.Edge.mk' _)).trans (congrArg SSet.π₀.mk (h 0)))

theorem values_post [SSet.KanComplex Y.X] [SSet.KanComplex Z.X] (g : Y ⟶ Z)
    (x : SSet.π₀ (mapSpace P Y)) (p : Vertices P) :
    values (SSet.mapπ₀ (mapSpacePost P g) x) p = SSet.mapπ₀ g.hom (values x p) := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective x
  rfl

theorem values_pre [SSet.KanComplex Y.X] (s : P ⟶ Q)
    (x : SSet.π₀ (mapSpace Q Y)) (p : Vertices P) :
    values (SSet.mapπ₀ (mapSpacePre s Y) x) p = values x (p.1, s.hom.app _ p.2) := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective x
  rfl

/-- Up to homotopy there is a map of superspaces from `P` to the component `c` of `A`. -/
def Reaches (P A : Superspace.{u}) (c : SSet.π₀ A.X) : Prop :=
  ∀ (K : Superspace.{u}) [SSet.KanComplex K.X] (g : A ⟶ K),
    ∃ x : SSet.π₀ (mapSpace P K), ∀ p, values x p = SSet.mapπ₀ g.hom c

namespace Reaches

theorem map {c : SSet.π₀ A.X} (h : Reaches P A c) (f : A ⟶ B) :
    Reaches P B (SSet.mapπ₀ f.hom c) := fun K _ g => by
  obtain ⟨x, hx⟩ := h K (f ≫ g)
  refine ⟨x, fun p => (hx p).trans ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  rfl

/-- A component is reached if its image under a weak equivalence is. -/
theorem of_map {c : SSet.π₀ A.X} {f : A ⟶ B} (hf : IsEquivariantWeakEquivalence f)
    (h : Reaches P B (SSet.mapπ₀ f.hom c)) : Reaches P A c := fun K _ g => by
  obtain ⟨R, η, hR, hη'⟩ :=
    ActionSimplex.exists_functor_mod_anodyneExtensions BZTwo.{u}.X
  have hη (X) : IsEquivariantWeakEquivalence (η.app X) := .of_anodyneExtensions (hη' X)
  have := hR A
  have := hR B
  have := hR K
  have key {Y Z : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X] {g : Y ⟶ Z}
      (hg : IsEquivariantWeakEquivalence g) {d : SSet.π₀ Y.X}
      (h : ∃ x : SSet.π₀ (mapSpace P Z), ∀ p, values x p = SSet.mapπ₀ g.hom d) :
      ∃ x : SSet.π₀ (mapSpace P Y), ∀ p, values x p = d := by
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, rfl⟩ :=
      (isWeakEquivalence_mapSpacePost P g hg).bijective_mapπ₀.surjective x
    exact ⟨y, fun p => hg.bijective_mapπ₀.injective ((values_post g y p).symm.trans (hx p))⟩
  have hn {X Y : Superspace.{u}} (m : X ⟶ Y) (d : SSet.π₀ X.X) :
      SSet.mapπ₀ (η.app Y).hom (SSet.mapπ₀ m.hom d) =
        SSet.mapπ₀ (R.map m).hom (SSet.mapπ₀ (η.app X).hom d) := by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective d
    exact congrArg (fun t => SSet.π₀.mk (t.hom.app _ a)) (η.naturality m)
  obtain ⟨x, hx⟩ := h (R.obj B) (η.app B)
  obtain ⟨y, hy⟩ := key (MultifusionClassification.isEquivariantWeakEquivalence_map
    hη hf) ⟨x, fun p => (hx p).trans (hn f c)⟩
  refine key (Y := K) (hη K) ⟨SSet.mapπ₀ (mapSpacePost P (R.map g)) y, fun p => ?_⟩
  rw [values_post, hy]
  exact (hn g c).symm

/-- The source may be replaced by one that is weakly equivalent to it. -/
theorem of_source {c : SSet.π₀ A.X} {s : P ⟶ Q} (hs : IsEquivariantWeakEquivalence s)
    (hs' : Function.Surjective (s.hom.app (op ⦋0⦌))) (h : Reaches P A c) : Reaches Q A c :=
  fun K _ g => by
    obtain ⟨x, hx⟩ := h K g
    obtain ⟨y, rfl⟩ :=
      (isWeakEquivalence_mapSpacePre s hs K).bijective_mapπ₀.surjective x
    refine ⟨y, fun ⟨p, q⟩ => ?_⟩
    obtain ⟨q, rfl⟩ := hs' q
    exact (values_pre s y (p, q)).symm.trans (hx _)

/-- A connected superspace reaches its component. -/
theorem self {c : SSet.π₀ P.X} (h : ∀ x, SSet.π₀.mk x = c) : Reaches P P c := fun _ _ g =>
  ⟨SSet.π₀.mk (toMapSpace g), fun p => congrArg (SSet.mapπ₀ g.hom) (h p.2)⟩

end Reaches

/-- Whether all components are reached does not change along weak equivalences. -/
theorem forall_reaches_iff (h : AreEquivalent A B) :
    (∀ c, Reaches P A c) ↔ ∀ c, Reaches P B c := by
  induction h with
  | rel A B h =>
    obtain ⟨f, hf⟩ := h
    refine ⟨fun h c => ?_, fun h c => .of_map hf (h _)⟩
    obtain ⟨d, rfl⟩ := hf.bijective_mapπ₀.surjective c
    exact (h d).map f
  | refl A => exact Iff.rfl
  | symm A B _ h => exact h.symm
  | trans A B C _ _ h h' => exact h.trans h'

end HigherFusion.Superspace
