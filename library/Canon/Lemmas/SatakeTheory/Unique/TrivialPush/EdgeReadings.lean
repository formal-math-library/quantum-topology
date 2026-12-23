import Canon.Lemmas.LanglandsTheory.Sections.Fibres.PositionClasses
import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.CounitTuples
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.ExtendedPoints

/-!
# Readings of the faces of a simplex

A family of points moved to the operations under a given one reads sections over a chain of
operators as arrows between sections along its parameters.  The arrows that it reads in a face of a
simplex are those that it reads in the simplex.  Such arrows have equal, but not definitionally
equal, ends, so they are compared as objects of the arrow category.

## Main results

* `SatakeTheory.arrow_valueHom_of_face`: the arrows read in a face.
* `SatakeTheory.arrow_step_of_face`: the step of a face over a constant chain is the reading of its
  class.
* `SatakeTheory.exists_merge_of_section`: a section over an operator is read as a merge.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open InfinityCat.Operators (Colour IsUniversalArrow selection_of_isHomLift)
open LanglandsTheory (startPart pushHom)
open LanglandsTheory.Sections

noncomputable section

namespace SatakeTheory

section Arrow

variable {C D : Type*} [Category* C] [Category* D]

/-- Arrows that agree up to identifications of their ends. -/
theorem arrow_mk_eq {X X' Y Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : ∃ h₀ h₁, f = eqToHom h₀ ≫ f' ≫ eqToHom h₁) : Arrow.mk f = Arrow.mk f' := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp

/-- Images of arrows that agree up to identifications of their ends. -/
theorem arrow_mk_map (F : C ⥤ D) {X X' Y Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : Arrow.mk f = Arrow.mk f') : Arrow.mk (F.map f) = Arrow.mk (F.map f') :=
  congrArg F.mapArrow.obj h

/-- Arrows determined by a composite with an isomorphism. -/
theorem arrow_mk_eq_of_comp {X Y Z X' Y' Z' : C} {a : X ⟶ Y} {b : X ⟶ Z} {φ : Y ⟶ Z}
    {a' : X' ⟶ Y'} {b' : X' ⟶ Z'} {φ' : Y' ⟶ Z'} (_ : IsIso a') (ha : Arrow.mk a = Arrow.mk a')
    (hb : Arrow.mk b = Arrow.mk b') (h : a ≫ φ = b) (h' : a' ≫ φ' = b') :
    Arrow.mk φ = Arrow.mk φ' := by
  obtain rfl : X = X' := congrArg Comma.left ha
  obtain rfl : Y = Y' := congrArg Comma.right ha
  obtain rfl : Z = Z' := congrArg Comma.right hb
  obtain rfl := Arrow.mk_injective _ _ ha
  obtain rfl := Arrow.mk_injective _ _ hb
  rw [(cancel_epi a).1 (h.trans h'.symm)]

end Arrow

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows O n}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : K ⟶ B} {ρ : Operation π} (P : UnderFamily ω β a ρ) {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s)

/-- **The arrows read in a face** of a simplex are read in the simplex. -/
theorem arrow_valueHom_of_face {τ : Fin (m + 1) →o Fin (n + 1)} {σ₁ : ComposableArrows O m}
    {s₁ : partPoints ω σ₁ ⟶ E} {hs₁ : IsCorrespondenceSection ω β p σ₁ s₁}
    (h : (⟨_, _, hs.restrict ω β p τ⟩ : (correspondenceFamily ω β p).obj (op ⦋m⦌)) =
      ⟨σ₁, s₁, hs₁⟩)
    {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)} {x₁ y₁ : SubOperation π σ₁}
    (hx : x ≍ x₁) (hy : y ≍ y₁) (k : x ⟶ y) (k₁ : x₁ ⟶ y₁) {w : SubOperation π σ}
    (u : ρ ⟶ (SubOperation.toOperation σ).obj w) (q : w ⟶ (SubOperation.restrict σ τ).obj x)
    (q' : w ⟶ (SubOperation.restrict σ τ).obj y) (u₁ : ρ ⟶ (SubOperation.toOperation σ₁).obj x₁)
    (hpre : (u ≫ (SubOperation.toOperation σ).map q).pre ≍ u₁.pre)
    (hpost : (u ≫ (SubOperation.toOperation σ).map q).post ≍ u₁.post) :
    Arrow.mk (P.valueHom hs₁ u₁ k₁) =
      Arrow.mk (P.valueStep hs u q q' ((SubOperation.restrict σ τ).map k)) := by
  have e₁ := arrow_mk_eq (P.valueHom_congr (hs.restrict ω β p τ) hs₁ h hx hy k k₁ _ u₁ hpre hpost)
  have e₂ := arrow_mk_eq (P.valueHom_restrict hs τ k (u ≫ (SubOperation.toOperation σ).map q))
  have e₃ := arrow_mk_eq (P.valueHom_step hs q q' ((SubOperation.restrict σ τ).map k) u _ rfl)
  exact e₁.symm.trans (e₂.trans e₃)

section Constant

variable {σ₀ : ComposableArrows O 0} {s₀ : partPoints ω (constantChain σ₀ 1) ⟶ E}
  {hs₀ : IsCorrespondenceSection ω β p (constantChain σ₀ 1) s₀}

/-- The arrows of a section over a constant chain are read from the sections over its tuple. -/
theorem arrow_valueHom_constantChain {x y : SubOperation π (constantChain σ₀ 1)} (k : x ⟶ y)
    (u : ρ ⟶ positionOperation σ₀ x.root) :
    Arrow.mk (P.valueHom hs₀ (x := x) u k) = Arrow.mk ((readingFunctor (P.pointsAt u)
      (P.pointsAt_toOperation u) (P.pointsAt_base u)).map
        ((LanglandsSpectral.valueFunctor hs₀).map (homOfLE (tripleOf_le k)))) := by
  have key : ∀ {C D : Type w} [Category.{0} C] [Category.{w} D] {F G : C ⥤ D}, F = G →
      ∀ {c c' : C} (φ : c ⟶ c'), Arrow.mk (F.map φ) = Arrow.mk (G.map φ) := by
    rintro C D _ _ F _ rfl c c' φ
    rfl
  exact key (P.values_constantChain hs₀ (x := x) u) _

variable [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]

/-- The class of a step after the value at the first two levels. -/
theorem valueFunctor_map_comp_stepClass
    (hs₀ : IsCorrespondenceSection ω β p (constantChain σ₀ 1) s₀)
    (h₀ : mkTriple (n := 1) 0 0 1 ≤ mkTriple 0 0 0)
    (h₁ : mkTriple (n := 1) 0 0 1 ≤ mkTriple 1 1 1) :
    (LanglandsSpectral.valueFunctor hs₀).map (homOfLE h₀) ≫ stepClass hs₀ =
      (LanglandsSpectral.valueFunctor hs₀).map (homOfLE h₁) :=
  have := isIso_valueFunctor_map hs₀ (homOfLE h₀) rfl
  IsIso.hom_inv_id_assoc _ _

/-- **The step of a face over a constant chain** is the reading of its class. -/
theorem arrow_step_of_face {τ : Fin 2 →o Fin (n + 1)}
    (h : (⟨_, _, hs.restrict ω β p τ⟩ : (correspondenceFamily ω β p).obj (op ⦋1⦌)) =
      ⟨constantChain σ₀ 1, s₀, hs₀⟩)
    {w' : SubOperation π σ} (u : ρ ⟶ (SubOperation.toOperation σ).obj w')
    {r : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj 1)).card}
    {r₀ : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj 0)).card}
    {b : Fin (π.obj (σ₀.obj 0)).card} (hr : r.val = b.val) (hr₀ : r₀.val = b.val)
    (q₁ : w' ⟶ (SubOperation.restrict σ τ).obj ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩)
    (q₀ : w' ⟶ (SubOperation.restrict σ τ).obj ⟨0, 0, 0, le_rfl, le_rfl, r₀⟩)
    (q : w' ⟶ (SubOperation.restrict σ τ).obj ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
    (k₀ : (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (σ.whiskerLeft τ.monotone.functor))
      ⟶ ⟨0, 0, 0, le_rfl, le_rfl, r₀⟩)
    (k : (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (σ.whiskerLeft τ.monotone.functor))
      ⟶ ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
    (u₁ : ρ ⟶ positionOperation σ₀ b)
    (hpre : (u ≫ (SubOperation.toOperation σ).map q₁).pre ≍ u₁.pre)
    (hpost : (u ≫ (SubOperation.toOperation σ).map q₁).post ≍ u₁.post)
    {φ : (P.values hs u).obj (Under.mk q₀) ⟶ (P.values hs u).obj (Under.mk q)}
    (hφ : P.valueStep hs u q₁ q₀ ((SubOperation.restrict σ τ).map k₀) ≫ φ =
      P.valueStep hs u q₁ q ((SubOperation.restrict σ τ).map k)) :
    Arrow.mk φ = Arrow.mk ((readingFunctor (P.pointsAt u₁) (P.pointsAt_toOperation u₁)
      (P.pointsAt_base u₁)).map (stepClass hs₀)) := by
  have hσ : σ.whiskerLeft τ.monotone.functor = constantChain σ₀ 1 := congrArg Sigma.fst h
  let g₀ : (⟨0, 0, 1, le_rfl, Fin.zero_le _, b⟩ : SubOperation π (constantChain σ₀ 1)) ⟶
      ⟨0, 0, 0, le_rfl, le_rfl, b⟩ :=
    ⟨le_rfl, le_rfl, Fin.zero_le _, positionMap_map_self (σ := σ₀) (l := 0) b⟩
  let g₁ : (⟨0, 0, 1, le_rfl, Fin.zero_le _, b⟩ : SubOperation π (constantChain σ₀ 1)) ⟶
      ⟨1, 1, 1, le_rfl, le_rfl, b⟩ :=
    ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self (σ := σ₀) (l := 0) b⟩
  refine arrow_mk_eq_of_comp (@Functor.map_isIso _ _ _ _ _ _ (readingFunctor _ _ _) _
      (isIso_valueFunctor_map hs₀ (homOfLE (tripleOf_le g₀)) rfl))
    ((arrow_valueHom_of_face P hs h (heq_part hσ hr) (heq_part hσ hr₀) k₀ g₀ u q₁ q₀ u₁ hpre
      hpost).symm.trans (arrow_valueHom_constantChain P g₀ u₁))
    ((arrow_valueHom_of_face P hs h (heq_part hσ hr) (heq_part hσ hr) k g₁ u q₁ q u₁ hpre
      hpost).symm.trans (arrow_valueHom_constantChain P g₁ u₁)) hφ ?_
  refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
  exact valueFunctor_map_comp_stepClass hs₀ _ _

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
/-- **The value at a vertex** is the reading of its section. -/
theorem obj_eq_reading_of_vertex {t₀ : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (ht₀ : IsCorrespondenceSection ω β p (constantChain σ₀ 0) t₀) {τ : Fin 1 →o Fin (n + 1)}
    (h : (⟨_, _, hs.restrict ω β p τ⟩ : (correspondenceFamily ω β p).obj (op ⦋0⦌)) =
      ⟨constantChain σ₀ 0, t₀, ht₀⟩)
    {w' : SubOperation π σ} (u : ρ ⟶ (SubOperation.toOperation σ).obj w')
    {r : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj 0)).card}
    {b : Fin (π.obj (σ₀.obj 0)).card} (hr : r.val = b.val)
    (q : w' ⟶ (SubOperation.restrict σ τ).obj ⟨0, 0, 0, le_rfl, le_rfl, r⟩)
    (u₁ : ρ ⟶ positionOperation σ₀ b)
    (hpre : (u ≫ (SubOperation.toOperation σ).map q).pre ≍ u₁.pre)
    (hpost : (u ≫ (SubOperation.toOperation σ).map q).post ≍ u₁.post) :
    (P.values hs u).obj (Under.mk q) = (readingFunctor (P.pointsAt u₁) (P.pointsAt_toOperation u₁)
      (P.pointsAt_base u₁)).obj ((LanglandsSpectral.valueFunctor ht₀).obj (mkTriple 0 0 0)) := by
  have hσ : σ.whiskerLeft τ.monotone.functor = constantChain σ₀ 0 := congrArg Sigma.fst h
  let x : SubOperation π (constantChain σ₀ 0) := ⟨0, 0, 0, le_rfl, le_rfl, b⟩
  have e := congrArg Comma.left (arrow_valueHom_of_face P hs h (x₁ := x) (y₁ := x)
    (heq_part hσ hr) (heq_part hσ hr) (𝟙 _) (𝟙 x) u q q u₁ hpre hpost)
  exact e.symm.trans (Functor.congr_obj (P.values_constantChain ht₀ (x := x) u₁) (Under.mk (𝟙 x)))

end Constant

variable [Quasicategory B] (hq : IsCoCartesianFamily p) {Y Z : O} {f : Y ⟶ Z}
  {r : Fin (π.obj Z).card} {m : ℕ} {i₀ : Fin m → Fin (π.obj Y).card} (hi₀ : StrictMono i₀)
  (hr : ∀ i, positionMap π f i = some r ↔ i ∈ Set.range i₀)

include hq hi₀ in
/-- **A section over an operator is read as a merge** of its readings at the inputs. -/
theorem exists_merge_of_section {s : partPoints ω (ComposableArrows.mk₁ f) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (ComposableArrows.mk₁ f) s)
    (u : ρ ⟶ (SubOperation.toOperation (ComposableArrows.mk₁ f)).obj (startPart r))
    {z : Fin m → Colour (sectionsIndex p a)} {N : Colour (sectionsIndex p a)}
    (hz : ∀ i, (z i).1 = (P.values hs u).obj (Under.mk (toInput ((hr _).2 ⟨i, rfl⟩))))
    (hN : N.1 = (P.values hs u).obj (Under.mk (pushHom (σ := .mk₁ f) r))) :
    ∃ M : Merge (sectionsIndex p a) z N,
      (∀ i, Arrow.mk (M.proj i) = Arrow.mk (P.valueHom hs u (toInput ((hr _).2 ⟨i, rfl⟩)))) ∧
        Arrow.mk M.op = Arrow.mk (P.valueHom hs u (pushHom (σ := .mk₁ f) r)) := by
  obtain ⟨N, hN'⟩ := N
  obtain rfl : N = _ := hN
  have hz' := fun i => (congrArg (sectionsIndex p a).obj (hz i)).symm.trans (z i).2
  obtain rfl : z = fun i => ⟨_, hz' i⟩ := funext fun i => Subtype.ext (hz i)
  have hn := card_leaves_startPart hi₀ hr
  have ht := (P.index_obj_values hs u (Under.mk (𝟙 _))).trans (congrArg FinPtd.of hn)
  have hleaf : ∀ i, (startPart (π := π) (σ := ComposableArrows.mk₁ f) r).leaves.orderEmbOfFin hn i =
      i₀ i := fun i => (congrFun (Finset.orderEmbOfFin_unique hn (fun i => SubOperation.mem_leaves.2
        ((hr _).2 ⟨i, rfl⟩)) hi₀) i).symm
  have hlift : ∀ {y : SubOperation π (ComposableArrows.mk₁ f)} (k : startPart r ⟶ y)
      {ψ : FinPtd.of.{w} m ⟶ FinPtd.of 1}
      (_ : (sectionsIndex p a).obj ((P.values hs u).obj (Under.mk k)) = FinPtd.of 1)
      (_ : ∃ e e', (SubOperation.toFinPtd _).map k = eqToHom e ≫ ψ ≫ eqToHom e'),
      (sectionsIndex p a).IsHomLift ψ (P.valueHom hs u k) := fun k _ hy h =>
    isHomLift_valuesAlong_of_map_eq hs _ _ _ _
      (Under.homMk k (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)) ht hy h
  refine ⟨⟨_, fun i => P.valueHom hs u (toInput ((hr _).2 ⟨i, rfl⟩)), fun i => ?_, ht,
    P.valueHom hs u (pushHom (σ := .mk₁ f) r), ?_⟩, fun _ => rfl, rfl⟩
  · have hu : IsUniversalArrow (sectionsIndex p a)
        (P.valueHom hs u (toInput ((hr _).2 ⟨i, rfl⟩))) :=
      P.isUniversalArrow_values_map_of_level_eq hs hq u _ rfl
    refine hu.isStronglyCocartesian (hlift _ (hz' i) (exists_toFinPtd_map_eq_rho _ hn i ?_))
    rw [hleaf]
    exact leaves_eq_singleton
  · exact selection_of_isHomLift _ (hlift _ hN' (exists_toFinPtd_map_eq_merge
      (pushHom (σ := .mk₁ f) r) hn ((congrArg Finset.card leaves_eq_singleton).trans
        (Finset.card_singleton _)) fun b hb => ⟨r, leaves_eq_singleton.ge
          (Finset.mem_singleton_self _), SubOperation.mem_leaves.1 hb⟩))

end SatakeTheory

end
