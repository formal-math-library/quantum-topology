import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionResolution

/-!
# Maps of torsion sheaves

Homomorphisms of the functions on charts that depend naturally on another chart induce maps of the
torsion sheaves.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChartAlgHom`: natural homomorphisms of functions on charts.
* `WebsterWilliamson.QuotientStack.ChartAlgHom.torsionMap`: the map of torsion elements.
* `WebsterWilliamson.QuotientStack.ChartAlgHom.cyclesMap`: the map of torsion cocycles.
-/

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem locusIdeal_empty (p : Chart S F) : p.locusIdeal ∅ = ⊥ := by
  rw [Chart.locusIdeal, Set.image_empty, Ideal.span_empty]

/-- Homomorphisms of the functions on charts that depend naturally on an object of a category. -/
structure ChartAlgHom {D : Type*} [Category* D] (v : D ⥤ Chart S F) (w : D ⥤ Chart T F) where
  /-- The homomorphism. -/
  algHom (p : D) : (v.obj p).ring →ₐ[k] (w.obj p).ring
  level_eq (p : D) : (w.obj p).level = (v.obj p).level
  power_eq {p q : D} (f : p ⟶ q) : (w.map f).power = (v.map f).power
  algHom_comp {p q : D} (f : p ⟶ q) :
    (algHom p).comp (v.map f).algHom = (w.map f).algHom.comp (algHom q)

namespace ChartAlgHom

variable {D : Type*} [Category* D] {v : D ⥤ Chart S F} {w : D ⥤ Chart T F} (φ : ChartAlgHom v w)

/-- The homomorphism on the closed subscheme without equations. -/
def locusAlgHom (p : D) : (v.obj p).locusRing ∅ →ₐ[k] (w.obj p).locusRing ∅ :=
  Ideal.quotientMapₐ _ (φ.algHom p) ((locusIdeal_empty _).trans_le bot_le)

theorem locusAlgHom_comp {p q : D} (f : p ⟶ q) :
    (φ.locusAlgHom p).comp (Chart.locusAlgHom ∅ (v.map f)) =
      (Chart.locusAlgHom ∅ (w.map f)).comp (φ.locusAlgHom q) :=
  Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a ↦
    congrArg (Ideal.Quotient.mk _) congr($(φ.algHom_comp f) a))

variable (J : FlasqueComplex.{0, 0} k) (n : ℕ) {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

/-- The map of torsion elements. -/
def torsionApp (p : D) : PowerTorsion ℓ (v.obj p).level (J.obj n ((v.obj p).locusRing ∅)) →ₗ[ℤ_[ℓ]]
    PowerTorsion ℓ (w.obj p).level (J.obj n ((w.obj p).locusRing ∅)) :=
  PowerTorsion.map (φ.level_eq p).le (J.map n (φ.locusAlgHom p))

theorem torsionApp_torsionRestriction {p q : D} (f : p ⟶ q)
    (x : PowerTorsion ℓ (v.obj q).level (J.obj n ((v.obj q).locusRing ∅))) :
    φ.torsionApp J n p (torsionRestriction ∅ J n u (v.map f) x) =
      torsionRestriction ∅ J n u (w.map f) (φ.torsionApp J n q x) := by
  have h : (J.map n (φ.locusAlgHom p)).comp (J.map n (Chart.locusAlgHom ∅ (v.map f))) =
      (J.map n (Chart.locusAlgHom ∅ (w.map f))).comp (J.map n (φ.locusAlgHom q)) :=
    AddMonoidHom.ext fun y ↦ (J.map_comp n _ _ y).symm.trans
      ((congrArg (J.map n · y) (φ.locusAlgHom_comp f)).trans (J.map_comp n _ _ y))
  simp only [torsionRestriction, torsionApp, LinearMap.smul_apply, map_smul, PowerTorsion.map_map,
    h, φ.power_eq]

/-- The map of the presheaves of torsion elements. -/
def torsionMap : v.op ⋙ torsionPresheaf S F ∅ J n u ⟶ w.op ⋙ torsionPresheaf T F ∅ J n u where
  app p := ModuleCat.ofHom (φ.torsionApp J n p.unop)
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    φ.torsionApp_torsionRestriction J n u f.unop x

theorem d_torsionApp (p : D)
    (x : PowerTorsion ℓ (v.obj p).level (J.obj n ((v.obj p).locusRing ∅))) :
    PowerTorsion.map le_rfl (J.d n _) (φ.torsionApp J n p x) =
      φ.torsionApp J (n + 1) p (PowerTorsion.map le_rfl (J.d n _) x) := by
  have h : (J.d n _).comp (J.map n (φ.locusAlgHom p)) =
      (J.map (n + 1) (φ.locusAlgHom p)).comp (J.d n _) :=
    AddMonoidHom.ext fun y ↦ J.d_map n _ y
  simp only [torsionApp, PowerTorsion.map_map, h]

/-- The map of the presheaves of torsion cocycles. -/
def cyclesMap :
    v.op ⋙ (torsionCycles S F ∅ u J n).obj ⟶ w.op ⋙ (torsionCycles T F ∅ u J n).obj where
  app p := ModuleCat.ofHom ((φ.torsionApp J n p.unop).restrict fun x hx ↦
    (φ.d_torsionApp J n p.unop x).trans ((congrArg _ hx).trans (map_zero _)))
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Subtype.ext (φ.torsionApp_torsionRestriction J n u f.unop _)

end ChartAlgHom

end WebsterWilliamson.QuotientStack
