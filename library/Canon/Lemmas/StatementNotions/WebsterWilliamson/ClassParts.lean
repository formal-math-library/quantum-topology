import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClassOperators
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedEndomorphisms
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# The open and the closed part of a projective line bundle

For an inverse image functor and its right adjoint, the transport of a class lies over the class.
If the projection from an open or a closed piece of a projective line bundle to the base has an
invertible unit, and the restriction of the new class to the piece is the restriction of an old
class, the family of the shifts has an open or a closed part.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {D D' D'' : Type*} [Category* D] [Category* D'] [Category* D''] [HasShift D ℤ]
  [HasShift D' ℤ]

section Adjunction

variable {G : D ⥤ D'} {P : D' ⥤ D} (adj : G ⊣ P) [G.CommShift ℤ] [P.CommShift ℤ]
  [adj.CommShift ℤ] {A : D} {A' : D'} (e : G.obj A ≅ A')

/-- The map from `A` to the image of `A'` for an isomorphism from the inverse image of `A` to
`A'`. -/
def unitMap : A ⟶ P.obj A' := adj.unit.app A ≫ P.map e.hom

/-- The transport of a class lies over the class. -/
theorem isOver_transport {m : ℤ} (a : ShiftedHom A A m) :
    IsOver P (unitMap adj e) a (transport G e a) := by
  have h₁ := adj.unit.naturality a
  have h₂ := (P.commShiftIso m).hom.naturality e.hom
  dsimp at h₁ h₂
  simp only [IsOver, unitMap, transport, ShiftedHom.map, Functor.map_comp, Category.assoc, h₂]
  rw [← P.map_comp_assoc, e.hom_inv_id, P.map_id, Category.id_comp, ← reassoc_of% h₁,
    adj.shift_unit_app m A]
  simp

theorem shiftUnit_unitMap (s : ℤ) : shiftUnit P (unitMap adj e) s =
    adj.unit.app (A⟦s⟧) ≫ P.map ((G.commShiftIso s).hom.app A ≫ (shiftFunctor D' s).map e.hom) := by
  have h₂ := (P.commShiftIso s).inv.naturality e.hom
  dsimp at h₂
  rw [shiftUnit, unitMap, Functor.map_comp, adj.shift_unit_app s A]
  simp [h₂]

variable {J : D' ⥤ D''} {R : D'' ⥤ D'} (adj' : J ⊣ R) (h : IsIso (adj.comp adj').unit)

include h in
/-- If the unit of the composite adjunction is invertible, every shift of `A` is the image of the
restriction of the shift of `A'`. -/
theorem isIso_shiftUnit_comp (s : ℤ) :
    IsIso (shiftUnit P (unitMap adj e) s ≫ P.map (adj'.unit.app (A'⟦s⟧))) := by
  let e' : G.obj (A⟦s⟧) ≅ A'⟦s⟧ := (G.commShiftIso s).app A ≪≫ (shiftFunctor D' s).mapIso e
  have h₁ : shiftUnit P (unitMap adj e) s ≫ P.map (adj'.unit.app (A'⟦s⟧)) =
      (adj.comp adj').unit.app (A⟦s⟧) ≫ P.map (R.map (J.map e'.hom)) := by
    have h₂ := adj'.unit.naturality e'.hom
    dsimp at h₂
    rw [shiftUnit_unitMap, Adjunction.comp_unit_app, Category.assoc, Category.assoc,
      ← P.map_comp, ← P.map_comp]
    exact congrArg (_ ≫ P.map ·) h₂
  rw [h₁]
  infer_instance

/-- If the unit of the composite adjunction is invertible, the image of a shift of `A'` retracts to
the shift of `A`, by restriction. -/
def partRestriction (s : ℤ) : P.obj (A'⟦s⟧) ⟶ A⟦s⟧ :=
  have := isIso_shiftUnit_comp adj e adj' h s
  P.map (adj'.unit.app (A'⟦s⟧)) ≫
    inv (shiftUnit P (unitMap adj e) s ≫ P.map (adj'.unit.app (A'⟦s⟧)))

theorem comp_partRestriction_eq_iff (s : ℤ) {T : D} (f : T ⟶ P.obj (A'⟦s⟧)) (g : T ⟶ A⟦s⟧) :
    f ≫ partRestriction adj e adj' h s = g ↔ f ≫ P.map (adj'.unit.app (A'⟦s⟧)) =
      g ≫ shiftUnit P (unitMap adj e) s ≫ P.map (adj'.unit.app (A'⟦s⟧)) := by
  have := isIso_shiftUnit_comp adj e adj' h s
  rw [partRestriction, ← Category.assoc, IsIso.comp_inv_eq]

variable [HasShift D'' ℤ] [J.CommShift ℤ]

/-- If a new class restricts to an old class, so do the operators that they define. -/
theorem map_between_comp_unit {m : ℤ} {a : ShiftedHom A A m} {a' : ShiftedHom A' A' m}
    (hx : a'.map J = (transport G e a).map J) {s s' : ℤ} (hs : s + m = s') :
    shiftUnit P (unitMap adj e) s ≫ P.map (between a' hs) ≫ P.map (adj'.unit.app (A'⟦s'⟧)) =
      between a hs ≫ shiftUnit P (unitMap adj e) s' ≫ P.map (adj'.unit.app (A'⟦s'⟧)) := by
  have h₁ : J.map (between a' hs) = J.map (between (transport G e a) hs) := by
    rw [← cancel_mono ((J.commShiftIso s').hom.app A'), map_between, hx, ← map_between]
  have h₂ : between a' hs ≫ adj'.unit.app (A'⟦s'⟧) =
      between (transport G e a) hs ≫ adj'.unit.app (A'⟦s'⟧) :=
    (adj'.unit.naturality (between a' hs)).trans ((congrArg (_ ≫ R.map ·) h₁).trans
      (adj'.unit.naturality (between (transport G e a) hs)).symm)
  rw [← P.map_comp, h₂, P.map_comp, ← Category.assoc, (isOver_transport adj e a).map_between,
    Category.assoc]

end Adjunction

section Parts

variable {n : ℕ} [Preadditive D] [HasZeroObject D] [∀ r : ℤ, (shiftFunctor D r).Additive]
  [Pretriangulated D] [Preadditive D'] [HasZeroObject D'] [∀ r : ℤ, (shiftFunctor D' r).Additive]
  [Pretriangulated D'] [HasShift D'' ℤ] {G : D ⥤ D'} {P : D' ⥤ D} {adj : G ⊣ P} [G.CommShift ℤ]
  [P.CommShift ℤ] [adj.CommShift ℤ] [P.IsTriangulated] {A : D} {A' : D'} {e : G.obj A ≅ A'}
  {C : ClassFamily A n} {C' : ClassFamily A' n} {i j : Fin n}
  (h : ClassStep (unitMap adj e) C C' i j) (r : ℤ) {J : D' ⥤ D''} {R : D'' ⥤ D'} {adj' : J ⊣ R}
  [J.CommShift ℤ] (hu : IsIso (adj.comp adj').unit) {Γ : D' ⥤ D'}

/-- If the projection from an open piece to the base has an invertible unit and the new class `i` is
the old class `j` there, the family of the shifts has an open part. -/
def ClassStep.openPart {γ : Γ ⟶ 𝟭 D'}
    (hγ : ∀ E, ∃ δ, Triangle.mk (γ.app E) (adj'.unit.app E) δ ∈ distTriang D')
    (hx : (C'.xl i).map J = (transport G e (C.xl j)).map J) : (h.bundleStep r).OpenPart Γ γ where
  ρ s := partRestriction adj e adj' hu (s + r)
  v_ρ s := (comp_partRestriction_eq_iff adj e adj' hu (s + r) _ _).2 (Category.id_comp _).symm
  xl_ρ hs := (Category.assoc _ _ _).symm.trans ((comp_partRestriction_eq_iff adj e adj' hu _ _ _).2
    ((Category.assoc _ _ _).trans (map_between_comp_unit adj e adj' hx (by lia))))
  γ_ρ s := by
    obtain ⟨δ, hδ⟩ := hγ (A'⟦s + r⟧)
    refine (comp_partRestriction_eq_iff adj e adj' hu _ _ _).2 ?_
    exact (comp_distTriang_mor_zero₁₂ _ (P.map_distinguished _ hδ)).trans zero_comp.symm
  mono s := by
    obtain ⟨δ, hδ⟩ := hγ (A'⟦s + r⟧)
    have := isIso_shiftUnit_comp adj e adj' hu (s + r)
    have h₁ := P.map_distinguished _ hδ
    exact Triangle.mono₁ _ h₁ (Triangle.mor₃_eq_zero_of_epi₂ _ h₁
      (epi_of_epi (shiftUnit P (unitMap adj e) (s + r)) (P.map (adj'.unit.app (A'⟦s + r⟧)))))
  exists_lift {s T} f hf := by
    obtain ⟨δ, hδ⟩ := hγ (A'⟦s + r⟧)
    have h₁ := (comp_partRestriction_eq_iff adj e adj' hu _ _ _).1 hf
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (P.map_distinguished _ hδ) f (h₁.trans zero_comp)
    exact ⟨g, hg.symm⟩

include hu in
/-- If the projection from a closed piece to the base has an invertible unit and the new class `i`
is the old class `i` there, the family of the shifts has a closed part. -/
theorem ClassStep.closedPart {γ : 𝟭 D' ⟶ Γ} (θ : J ⋙ R ≅ Γ) (hγ : adj'.unit ≫ θ.hom = γ)
    (hx : (C'.xl i).map J = (transport G e (C.xl i)).map J) :
    (h.bundleStep r).ClosedPart Γ γ where
  isIso s := by
    subst hγ
    have h₁ : shiftUnit P (unitMap adj e) (s + r) ≫ P.map ((adj'.unit ≫ θ.hom).app (A'⟦s + r⟧)) =
        (shiftUnit P (unitMap adj e) (s + r) ≫ P.map (adj'.unit.app (A'⟦s + r⟧))) ≫
          P.map (θ.hom.app (A'⟦s + r⟧)) := by
      simp
    exact h₁ ▸ IsIso.comp_isIso' (isIso_shiftUnit_comp adj e adj' hu (s + r))
      (P.mapIso (θ.app (A'⟦s + r⟧))).isIso_hom
  xl_γ {s s'} hs := by
    subst hγ
    have hs' : s + r + 2 = s' + r := by lia
    have h₁ : shiftUnit P (unitMap adj e) (s + r) ≫ P.map (between (C'.xl i) hs') ≫
        P.map ((adj'.unit ≫ θ.hom).app (A'⟦s' + r⟧)) = between (C.xl i) hs' ≫
          shiftUnit P (unitMap adj e) (s' + r) ≫ P.map ((adj'.unit ≫ θ.hom).app (A'⟦s' + r⟧)) := by
      have h₂ := congrArg (· ≫ P.map (θ.hom.app (A'⟦s' + r⟧)))
        (map_between_comp_unit adj e adj' hx hs')
      simpa using h₂
    exact h₁

end Parts

end StatementNotions.WebsterWilliamson
