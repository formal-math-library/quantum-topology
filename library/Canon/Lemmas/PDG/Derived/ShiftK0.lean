import Canon.Lemmas.PDG.Derived.K0
import Canon.Lemmas.PDG.Derived.Shift

/-!
# The shift on the Grothendieck group

Cones commute with shifts (`PDG.Mod.coneShiftIso`), so shifts take exact triples to exact triples
(`PDG.exists_isExactTriple_shift`) and act on `K₀` by automorphisms
(`PDG.GrothendieckGroup.exists_shift_equiv`).
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

/-- The cone of a shifted morphism is the shifted cone. -/
def Mod.coneShiftIso {M N : Mod A} (u : M ⟶ N) (t : ℤ) :
    (Mod.cone u).shift t ≅ Mod.cone ((Mod.shiftFunctor A t).map u) :=
  have h (e : ℤ) : ((Mod.cone u).shift t).grading e =
      (Mod.cone ((Mod.shiftFunctor A t).map u)).grading e := by
    change Mod.coneGrading M N (e - t) = Mod.coneGrading (M.shift t) (N.shift t) e
    simp only [Mod.coneGrading, Mod.shift, sub_add_eq_add_sub]
    rfl
  { hom := ⟨LinearMap.id, fun e m hm => h e ▸ hm, fun _ => rfl⟩
    inv := ⟨LinearMap.id, fun e m hm => (h e).symm ▸ hm, fun _ => rfl⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }

/-- An iso of modules gives one in the derived category. -/
def toDerivedIso {M N : Mod A} (e : M ≅ N) : toDerived M ≅ toDerived N :=
  (derivedQ A).mapIso ((toHomotopy A).mapIso e)

/-- The shift takes exact triples to exact triples. -/
theorem exists_isExactTriple_shift {X Y Z : DerivedCategory A}
    (h : ∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') (t : ℤ) :
    ∃ f' g' w', IsExactTriple (X := (derivedShift A t).obj X) (Y := (derivedShift A t).obj Y)
      (Z := (derivedShift A t).obj Z) f' g' w' := by
  obtain ⟨M, N, u, ⟨eX⟩, ⟨eY⟩, ⟨eZ⟩⟩ := exists_iso_of_isExactTriple h
  exact exists_isExactTriple ((Mod.shiftFunctor A t).map u)
    ((derivedShift A t).mapIso eX ≪≫ derivedShiftIso M t)
    ((derivedShift A t).mapIso eY ≪≫ derivedShiftIso N t)
    ((derivedShift A t).mapIso eZ ≪≫ derivedShiftIso _ t ≪≫
      toDerivedIso (Mod.coneShiftIso u t))

namespace GrothendieckGroup

/-- The shift by `t` is an automorphism of the Grothendieck group. -/
theorem exists_shift_equiv [HasCoproducts.{u} (DerivedCategory A)] (t : ℤ) :
    ∃ q : GrothendieckGroup A ≃+ GrothendieckGroup A,
      ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
        q (of (toDerived M) hM) = of (toDerived (M.shift t)) (hM.shift t) := by
  have hlift : ∀ s : ℤ, ∃ φ : GrothendieckGroup A →+ GrothendieckGroup A, ∀ X hX,
      φ (of X hX) = of ((derivedShift A s).obj X) (hX.map (derivedShiftEquiv A s)) := fun s =>
    exists_lift (fun X hX => of _ (hX.map (derivedShiftEquiv A s)))
      (fun _ _ _ _ ⟨e⟩ => of_eq_of_iso _ _ ((derivedShift A s).mapIso e))
      (fun _ _ _ _ _ _ h => of_eq_add _ _ _ (exists_isExactTriple_shift h s))
  obtain ⟨φ, hφ⟩ := hlift t
  obtain ⟨ψ, hψ⟩ := hlift (-t)
  refine ⟨φ.toAddEquiv ψ ?_ ?_, fun M hM => (hφ _ hM).trans
    (of_eq_of_iso _ _ (derivedShiftIso M t))⟩
  · refine hom_ext fun X hX => ?_
    rw [AddMonoidHom.comp_apply, hφ]
    exact (hψ _ (hX.map (derivedShiftEquiv A t))).trans
      (of_eq_of_iso _ hX ((derivedShiftEquiv A t).unitIso.app X).symm)
  · refine hom_ext fun X hX => ?_
    rw [AddMonoidHom.comp_apply, hψ]
    exact (hφ _ (hX.map (derivedShiftEquiv A (-t)))).trans
      (of_eq_of_iso _ hX ((derivedShiftEquiv A t).counitIso.app X))

end GrothendieckGroup

end PDG
