import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.ExistsEvaluation

/-!
# Arrows over a diagram of operators

Every arrow of a family on correspondences over a diagram of operators is the arrow of a section,
and it has universal values where the section has.

## Main results

* `SatakeTheory.PlacedPoints.hom_induction`: arrows from sections.
* `SatakeTheory.isUniversalArrow_valuesAlong_of_forall`: universal values.
-/

noncomputable section

universe w u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

namespace PartValues

variable {J : Type w} [Category.{0} J] {π : J ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows J n}
  {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {A : PartValues π P σ}

/-- Projections onto equal values. -/
theorem IsLevelTuple.comp_eqToHom {A' : PartValues π P σ} (e : A = A') {l : Fin (n + 1)}
    {T : E} {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    (hp : A.IsLevelTuple l p) : A'.IsLevelTuple l fun b => p b ≫ eqToHom (by rw [e]) := by
  subst e
  simpa using hp

/-- An arrow between the tuples of two levels is universal if the values of the maps to the outputs
are. -/
theorem IsLevelMap.isUniversalArrow (hP : IsOperatorCategory P) {l l' : Fin (n + 1)}
    {h : l ≤ l'} {T T' : E} {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    {p' : ∀ b : Fin (π.obj (σ.obj l')).card, T' ⟶ A.functor.obj (position l' b)} {f : T ⟶ T'}
    (hf : A.IsLevelMap h p p' f) (hp : A.IsLevelTuple l p) (hp' : A.IsLevelTuple l' p')
    (hu : ∀ b, IsUniversalArrow P (A.functor.map (toOutput h b))) :
    IsUniversalArrow P f :=
  hp'.isOperatorTuple.isUniversalArrow_of_components hP hp'.obj_eq f fun b => by
    obtain ⟨q, hq, e⟩ := hf.exists_input b
    rw [e]
    refine .comp ((A.isOperatorTuple_inputs h b).isUniversalArrow_of_components hP (A.obj_eq _) q
      fun i => ?_) (hu b)
    rw [hq]
    exact hp.isOperatorTuple.isUniversalArrow _

end PartValues

variable {J O : Type w} [Category.{0} J] [Category.{0} O] {D : J ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}

namespace PlacedPoints

/-- An object over the diagram is determined by its vertex. -/
theorem vertex_injective : Function.Injective (vertex (D := D) (ω := ω) (β := β) (p := p)) := by
  rintro ⟨j, ⟨⟨x⟩⟩, hx⟩ ⟨j', ⟨⟨x'⟩⟩, hx'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Subtype.mk.inj h)
  obtain rfl : j = j' := congrArg (fun F : ComposableArrows J 0 => F.obj 0) h₂
  obtain rfl : x = x' := h₁
  rfl

/-- Every simplex over the diagram is that of a section. -/
theorem exists_simplexOf_eq {n : ℕ} (t : (placedSimplices D ω β p : SSet.{w}) _⦋n⦌) :
    ∃ (σ : ComposableArrows J n) (s : partPoints ω (σ ⋙ D) ⟶ E)
      (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s), simplexOf σ hs = t := by
  obtain ⟨⟨⟨σ', s⟩, σ⟩, hσ⟩ := t
  obtain rfl : σ' = σ ⋙ D := hσ
  exact ⟨σ, s.1, s.2, rfl⟩

/-- The ends of the edge of a section. -/
theorem δ_simplexOf (σ : ComposableArrows J 1) {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) (i : Fin 2) :
    (placedSimplices D ω β p : SSet.{w}).δ i (simplexOf σ hs) =
      vertex (ofSection (σ.whiskerLeft (edgeFace i).monotone.functor)
        (hs.restrict ω β p (edgeFace i))) :=
  (vertex_ofSection (σ.whiskerLeft (edgeFace i).monotone.functor)
    (hs.restrict ω β p (edgeFace i))).symm

/-- **Every arrow over the diagram is the arrow of a section.** -/
theorem hom_induction [Quasicategory (correspondenceFamily ω β p)]
    {P : ∀ {x y : PlacedSections D ω β p}, (x ⟶ y) → Prop}
    (h : ∀ (σ : ComposableArrows J 1) {s : partPoints ω (σ ⋙ D) ⟶ E}
      (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s), P (ofEdge σ hs))
    {x y : PlacedSections D ω β p} (φ : x ⟶ y) : P φ := by
  obtain ⟨e, he⟩ := exists_represents φ
  obtain ⟨σ, s, hs, hσ⟩ := exists_simplexOf_eq e.edge
  let Y : SSet.{w} := placedSimplices D ω β p
  obtain rfl : ofSection (σ.whiskerLeft (edgeFace 1).monotone.functor)
      (hs.restrict ω β p (edgeFace 1)) = x := vertex_injective
    ((δ_simplexOf σ hs 1).symm.trans ((congrArg (Y.δ 1) hσ).trans e.src_eq))
  obtain rfl : ofSection (σ.whiskerLeft (edgeFace 0).monotone.functor)
      (hs.restrict ω β p (edgeFace 0)) = y := vertex_injective
    ((δ_simplexOf σ hs 0).symm.trans ((congrArg (Y.δ 0) hσ).trans e.tgt_eq))
  suffices H : ofEdge σ hs = φ from H ▸ h σ hs
  refine Placed.Hom.ext ?_ (Eq.trans ?_ he.hom_eq)
  · have h₁ : σ = ComposableArrows.mk₁ φ.place :=
      (congrArg (fun t : Y _⦋1⦌ => t.1.2) hσ).trans he.place_eq
    exact (Functor.congr_hom h₁ (homOfLE (Fin.zero_le 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  · exact congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e))
      (Edge.ext (congrArg (fun t : Y _⦋1⦌ => t.1.1) hσ))

end PlacedPoints

variable {n : ℕ} {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) {C : Type w} [Category.{0} C]
  (Γ : C ⥤ SubOperation π σ) (H : K ⊗ nerve C ⟶ W)
  (hω : H ≫ ω = snd _ _ ≫ nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ))
  (hβ : H ≫ β = fst _ _ ≫ a) [Quasicategory B] (hq : IsCoCartesianFamily p)

include hq in
/-- **A value on an arrow is universal** if the section takes it to coCartesian edges at all
points. -/
theorem isUniversalArrow_valuesAlong_of_forall {c c' : C} (f : c ⟶ c')
    (h : ∀ v : K _⦋0⦌, IsCoCartesianEdge p (s.app (op ⦋1⦌)
      ((partsPoints (nerveMap Γ) H hω).app (op ⦋1⦌) (K.σ 0 v, (nerve.edgeMk f).edge)))) :
    IsUniversalArrow (sectionsIndex p a) ((valuesAlong hs Γ H hω hβ).map f) := by
  have := quasicategory_tensor_NFin B
  refine isUniversalArrow_edgeClass (sectionsCategory hq a)
    (e := (nerve.edgeMk f).map (partsValue (nerveMap Γ) H hω a hβ hs)) ?_
  refine (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_
  have hu := congrArg (fun r => r.app (op ⦋1⦌) ((K.σ 0 v, (nerve.edgeMk f).edge)))
    (uncurry_partsValue (nerveMap Γ) H hω a hβ hs)
  rw [uncurry_eq_familiesMap] at hu
  exact Eq.mpr (congrArg (IsCoCartesianEdge p) hu) (h v)

end SatakeTheory

end
