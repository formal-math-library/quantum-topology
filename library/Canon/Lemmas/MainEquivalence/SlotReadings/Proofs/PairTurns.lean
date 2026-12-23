import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SameLabels
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemTurns

/-!
# Two colours in turn beside a module

Let objects over operators of Hecke actions with labels be read as tuples of sheaves on local
systems with points.  If a colour acts on a module, then another one on the value, and both are
joined to a third colour, then the value of the third colour is the composite of the two values.

## Main results

* `SatakeTheory.MainEquivalence.SheafOp.ofPart_id`: colours at the same labels.
* `SatakeTheory.MainEquivalence.SystemPair.value_inTurn`: **two colours in turn.**
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots SystemOp

/-- An arrow lies over one arrow. -/
theorem base_eq_of_total_eq {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {r s : D}
    {f g : r ⟶ s} {a b : C} {θ θ' : a ⟶ b} (hf : p.IsHomLift f θ) (hg : p.IsHomLift g θ')
    (h : θ = θ') : f = g := by
  subst h
  exact (IsHomLift.fac p f θ).trans (IsHomLift.fac p g θ).symm

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {r n : ℕ}

/-- Maps of objects with labels are known without their labels. -/
theorem labelledHom_ext {x y : BaseChange (forget.{u + 1} (Fin n)) P} {f g : x ⟶ y}
    (h : f.total = g.total) : f = g :=
  BaseChange.Hom.ext (Subtype.ext (base_eq_of_total_eq f.isHomLift g.isHomLift h)) h

/-- Maps of colours with labels are known without their labels. -/
theorem labelledColour_ext {x y : BaseChange (CommonLabels.forget.{u + 1} (Fin n)) P'} {f g : x ⟶ y}
    (h : f.total = g.total) : f = g :=
  BaseChange.Hom.ext (Subtype.ext (base_eq_of_total_eq f.isHomLift g.isHomLift h)) h

private theorem comp_eqToHom_eqToHom {C : Type*} [Category* C] {a b c d : C} (f : a ⟶ b)
    (h : b = c) (h' : c = d) (h'' : b = d) : f ≫ eqToHom h'' = (f ≫ eqToHom h) ≫ eqToHom h' := by
  subst h h'
  simp

/-- A colour at the same labels. -/
theorem SheafOp.ofPart_id {x : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1))) P'}
    {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} (f : x ⟶ (R.point n).obj A) :
    SheafOp.ofPart R id f = OpTo.map (SheafOp.ofHom R f) (eqToHom (obj_sheafRelabel_id A).symm) :=
  (comp_eqToHom_eqToHom _ _ _ _).trans (OpTo.map_eqToHom _ _).symm

theorem SystemOp.ofModule_comp {x y : BaseChange (forget.{u + 1} (Fin n)) P}
    {A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))} (p : y ⟶ x)
    (f : x ⟶ (T.point n).obj A) :
    ofModule T (p ≫ f) = OpTo.comp ((T.slots n).map p) (ofModule T f) :=
  (congrArg (· ≫ _) ((T.slots n).map_comp p f)).trans (Category.assoc _ _ _)

variable {s₁ s₃ : ℕ} {b₁ b₂ b₃ : Bool} {r₁ r₂ r₃ : ℕ} {φ : Fin (r + 1) → Fin (n + 1)}
  {e₁ : Fin (r₁ + 1) → Fin (r + 1)} {l₁ : Fin s₁ → Fin (r + 1)}
  {e₂ : Fin (r₂ + 1) → Fin (n + 1)} {e₃ : Fin (r₃ + 1) → Fin (n + 1)} {l₃ : Fin s₃ → Fin (n + 1)}
  {y₁ y₂ y₃ : 𝒴} {A₁ : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {A A₂ A₃ : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
  {D₁ : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s₁)))}
  {D₃ : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s₃)))}
  {K₁ : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (r + 1))))}
  {K : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1))))}
  (x₁ : SystemPair T b₁ e₁ l₁ y₁ A₁ D₁) (x₂ : SystemPair T b₂ e₂ φ y₂ A₂ K₁)
  (x₃ : SystemPair T b₃ e₃ l₃ y₃ A₃ D₃) {w : BaseChange (forget.{u + 1} (Fin (n + 1))) P}
  {u₁ : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj w) A}
  {u₂ : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj w) A₂}

/-- **Two colours in turn**: if both are joined to a third one, then its value is the composite of
the values. -/
theorem SystemPair.value_inTurn (H : Operators.Disjoint u₂.positions u₁.positions)
    (hu₁ : IsUniversalArrow (O n) u₁) (hu₂ : IsUniversalArrow (O n) u₂)
    (p₁ : w ⟶ (relabelModules P φ).obj x₁.object) (p₂ : w ⟶ x₂.object) (p₃ : w ⟶ x₃.object)
    {α : A ⟶ (sheafRelabel φ).obj A₁}
    (h₁ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₁))
      (SheafOp.relabel R φ x₁.colour) = OpTo.map u₁ α)
    (h₂ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₂)) x₂.colour = u₂)
    {β : A₂ ⊗ A ⟶ A₃}
    (h₃ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₃)) x₃.colour =
      OpTo.map (OpTo.tensor u₂ u₁ H) β)
    {d : SystemOp T w ((systemRelabel l₃).obj D₃)} (hd : IsUniversalArrow (Z (n + 1)) d)
    (hd₃ : OpTo.comp ((T.slots (n + 1)).map p₃) x₃.moduleOp = d)
    {γ : (systemRelabel l₃).obj D₃ ⟶ (systemRelabel φ).obj ((systemRelabel l₁).obj D₁)}
    (hd₁ : OpTo.comp ((T.slots (n + 1)).map p₁) (relabel T φ x₁.moduleOp) = OpTo.map d γ)
    {a₁ : y₁ ⟶ (T.module (r + 1)).obj K₁} (ha₁ : P.IsHomLift (pairAction b₁ e₁ l₁) a₁)
    {a₂ : y₂ ⟶ (T.module (n + 1)).obj K} (ha₂ : P.IsHomLift (pairAction b₂ e₂ φ) a₂)
    {a₃ : y₃ ⟶ (T.module (n + 1)).obj K} (ha₃ : P.IsHomLift (pairAction b₃ e₃ l₃) a₃)
    (h : p₁.total ≫ a₁ = p₂.total ≫ x₂.module) (h' : p₂.total ≫ a₂ = p₃.total ≫ a₃) :
    (systemRestrict hm X W n).map β ▷ _ ≫ x₃.value ha₃ =
      δ (systemRestrict hm X W n) _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (((systemRestrict hm X W n).map α ≫ eqToHom (relabel_restrict φ A₁) ⊗ₘ γ) ≫
          μ (systemRelabel φ) _ _ ≫ (systemRelabel φ).map (x₁.value ha₁)) ≫ x₂.value ha₂ := by
  let q₁ := (T.slots (n + 1)).map p₁
  let q₂ := (T.slots (n + 1)).map p₂
  let q₃ := (T.slots (n + 1)).map p₃
  have c₁ : OpTo.comp q₁ (relabel T φ x₁.colourOp) = OpTo.map (ofColours T u₁)
      ((systemRestrict hm X W n).map α ≫ eqToHom (relabel_restrict φ A₁)) := by
    refine (congrArg (OpTo.comp q₁) (relabel_ofColours T φ x₁.colour)).trans
      ((OpTo.comp_map _ _ _).symm.trans ((congrArg (OpTo.map · _) ?_).trans
        (OpTo.map_comp _ _ _).symm))
    exact (ofColours_comp T p₁ _).symm.trans ((congrArg (ofColours T) h₁).trans
      (ofColours_map T u₁ α))
  have c₂ : OpTo.comp q₂ x₂.colourOp = ofColours T u₂ :=
    (ofColours_comp T p₂ _).symm.trans (congrArg (ofColours T) h₂)
  have c₃ : OpTo.comp q₃ x₃.colourOp = OpTo.map (ofColours T (OpTo.tensor u₂ u₁ H))
      ((systemRestrict hm X W n).map β) :=
    (ofColours_comp T p₃ _).symm.trans ((congrArg (ofColours T) h₃).trans (ofColours_map T _ β))
  have k₁ : OpTo.comp q₁ (relabel T φ (ofModule T (x₁.action ha₁))) =
      OpTo.comp q₂ x₂.moduleOp :=
    (congrArg (OpTo.comp q₁) (relabel_ofModule T φ _)).trans ((ofHom_comp T p₁ _).symm.trans
      ((congrArg (ofHom T φ) (labelledHom_ext h)).trans (ofHom_comp T p₂ _)))
  have k₂ : OpTo.comp q₂ (ofModule T (x₂.action ha₂)) =
      OpTo.comp q₃ (ofModule T (x₃.action ha₃)) :=
    (ofModule_comp p₂ _).symm.trans ((congrArg (ofModule T) (labelledHom_ext h')).trans
      (ofModule_comp p₃ _))
  have I₁ := ((isValue_relabel T φ (x₁.isValue ha₁)).comp q₁)
  have I₂ := (x₂.isValue ha₂).comp q₂
  have I₃ := (x₃.isValue ha₃).comp q₃
  rw [c₁, hd₁, k₁] at I₁
  rw [c₂, k₂] at I₂
  rw [c₃, hd₃, ← OpTo.map_id d] at I₃
  have J := isValue_ofColours_tensor I₁.map I₂ H
  have J' := I₃.map
  rw [tensorHom_id] at J'
  exact J'.eq J (isUniversalArrow_ofColours T (OpTo.isUniversalArrow_tensor H hu₂ hu₁)) hd

end SatakeTheory.MainEquivalence

end
