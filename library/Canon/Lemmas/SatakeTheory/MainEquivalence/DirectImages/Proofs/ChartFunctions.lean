import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.DirectImage

/-!
# Sections of direct images on charts

A section of the direct image of the structure sheaf on a chart gives a function on the fibre
product with the chart. For affine maps this is a bijection.

## Main results

* `SatakeTheory.MainEquivalence.DirectImage.bijective_restrictFunctional`: base change.
* `SatakeTheory.MainEquivalence.DirectImage.bijective_chartFunction`: the sections on a chart are the
  functions on the fibre product.
* `SatakeTheory.MainEquivalence.DirectImage.chartFunction_comp_restrict`: maps of direct images are
  given by pullback of functions.

-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence.DirectImage

variable {k : Type u} [Field k] [CharZero k] {S S' U V V' Z : Prestack k} {p : S ⟶ Z} {p' : S' ⟶ Z}
  (D : DirectImage p) (D' : DirectImage p') {g : U ⟶ Z} {a : V ⟶ S} {b : V ⟶ U}
  (w : a ≫ p = b ≫ g) {a' : V' ⟶ S'} {b' : V' ⟶ U} (w' : a' ≫ p' = b' ≫ g)

/-- The function on the fibre product given by a section of the direct image on a chart. -/
def chartFunction (s : unitObject U ⟶ (hoPull g).obj D.sheaf) : End (unitObject V) :=
  pullSection b s ≫ eqToHom (hoPull_obj_of_comp (t := b) (p := g) rfl _).symm ≫
    restrictFunctional a w D.counit

/-- Sums. -/
theorem chartFunction_add (s s' : unitObject U ⟶ (hoPull g).obj D.sheaf) :
    D.chartFunction w (s + s') = D.chartFunction w s + D.chartFunction w s' := by
  rw [chartFunction, pullSection_add, Preadditive.add_comp]
  rfl

/-- Multiples by functions on the chart. -/
theorem chartFunction_comp (f : End (unitObject U)) (s : unitObject U ⟶ (hoPull g).obj D.sheaf) :
    D.chartFunction w (f ≫ s) = pullFunction b f ≫ D.chartFunction w s := by
  simp [chartFunction, pullFunction, pullSection]

/-- Images under maps of sheaves. -/
theorem chartFunction_comp_map (s : unitObject U ⟶ (hoPull g).obj D.sheaf)
    (φ : D.sheaf ⟶ D'.sheaf) {a' : V ⟶ S'} (w' : a' ≫ p' = b ≫ g) :
    D'.chartFunction w' (s ≫ (hoPull g).map φ) =
      pullSection b s ≫ eqToHom (hoPull_obj_of_comp (t := b) (p := g) rfl _).symm ≫
        restrictFunctional a' w' ((hoPull p').map φ ≫ D'.counit) := by
  rw [chartFunction, pullSection_comp, restrictFunctional_map_comp,
    hoPull_map_of_comp (t := b) (p := g) rfl]
  simp

/-- Multiples by functions on `S`. -/
theorem chartFunction_comp_scalar (s : unitObject U ⟶ (hoPull g).obj D.sheaf)
    (f : End (unitObject S)) : D.chartFunction w (s ≫ (hoPull g).map (D.scalar f).asHom) =
      D.chartFunction w s ≫ pullFunction a f := by
  rw [chartFunction_comp_map, map_scalar, restrictFunctional_comp_function, chartFunction]
  simp

/-- Maps over `Z`. -/
theorem chartFunction_comp_restrict (s : unitObject U ⟶ (hoPull g).obj D.sheaf) (t : S' ⟶ S)
    (ht : t ≫ p = p') (t' : V' ⟶ V) (h : t' ≫ a = a' ≫ t) (h' : t' ≫ b = b') :
    D'.chartFunction w' (s ≫ (hoPull g).map (D.restrict D' t ht)) =
      pullFunction t' (D.chartFunction w s) := by
  subst h'
  have h₁ : restrictFunctional a' w' (restrictFunctional t ht D.counit) =
      restrictFunctional t' (Category.assoc _ _ _).symm (restrictFunctional a w D.counit) := by
    rw [restrictFunctional_comp, restrictFunctional_comp]
    congr 1
    exact h.symm
  rw [chartFunction_comp_map, map_restrict, h₁, restrictFunctional, chartFunction, pullFunction,
    pullSection, pullSection, pullSection, hoPull_map_of_comp (t := t') (p := b) rfl]
  simp [eqToHom_map]

section Bijective

variable (hp : leftFibrations (Hom.points p)) (ha : IsAffineMorphism (Hom.points p))
  (hsq : IsPullback (Hom.points a) (Hom.points b) (Hom.points p) (Hom.points g))

include hp ha hsq

/-- **Base change of direct images**, as a universal property. -/
theorem bijective_restrictFunctional (N : StableHomotopy (isStableCategory_qcoh U)) :
    Function.Bijective fun f : N ⟶ (hoPull g).obj D.sheaf => (hoPull b).map f ≫
      eqToHom (hoPull_obj_of_comp (t := b) (p := g) rfl _).symm ≫
        restrictFunctional a w D.counit := by
  have hX := (isStableCategory_qcoh Z).quasicategory
  have hU := (isStableCategory_qcoh S).quasicategory
  have := quasicategory_dgAlgebra k
  obtain ⟨G, adj, -, hP, -⟩ := exists_affinePushforward p (leftFibrations_dgPointsMap p hp)
    (isAffineMorphism_dgPointsMap p hp (isEquivalence_toAnimated k) ha) hX hU
  obtain ⟨(M : StableHomotopy (isStableCategory_qcoh Z)), (ε : (hoPull p).obj M ⟶ unitObject S),
    h₁, h₂⟩ := exists_couniversal_of_leftFibration hp hP (isPullback_dgPointsMap_of_points hsq w) w
      (unitObject S)
  replace h₁ : ∀ N, Function.Bijective fun φ : N ⟶ M => (hoPull p).map φ ≫ ε := h₁
  obtain ⟨i, hi⟩ : ∃ i : M ≅ D.sheaf, (hoPull p).map i.hom ≫ D.counit = ε := by
    obtain ⟨r, hr⟩ := (h₁ D.sheaf).2 D.counit
    refine ⟨⟨D.lift ε, r, (h₁ M).1 ?_, D.hom_ext ?_⟩, D.map_lift ε⟩
    · simp only [Functor.map_comp, Category.assoc] at hr ⊢
      rw [hr, map_lift]
      simp
    · rw [Functor.map_comp, Category.assoc, map_lift]
      simpa using hr
  have hb : (hoPull b).map ((hoPull g).map i.inv) =
      eqToHom (hoPull_obj_of_comp (t := b) (p := g) rfl _).symm ≫ (hoPull (b ≫ g)).map i.inv ≫
        eqToHom (hoPull_obj_of_comp (t := b) (p := g) rfl _) := by
    rw [hoPull_map_of_comp (t := b) (p := g) rfl]
    simp
  have ha' : (hoPull a).map ((hoPull p).map i.hom) = eqToHom (hoPull_obj_of_comp w _).symm ≫
      (hoPull (b ≫ g)).map i.hom ≫ eqToHom (hoPull_obj_of_comp w _) := by
    rw [hoPull_map_of_comp w]
    simp
  have h₃ : (fun f : N ⟶ (hoPull g).obj D.sheaf => (hoPull b).map f ≫
      eqToHom (hoPull_obj_of_comp (t := b) (p := g) rfl _).symm ≫ restrictFunctional a w D.counit) =
      ((hoPull g).mapIso i.symm).homToEquiv.trans ((Equiv.ofBijective _ (h₂ N)).trans
        (eqToIso (hoPull_obj_unitObject a)).homToEquiv) := by
    funext f
    change _ = ((hoPull b).map (f ≫ (hoPull g).map i.inv) ≫
      eqToHom ((hoPull_obj_of_comp (t := b) rfl M).symm.trans (hoPull_obj_of_comp w M)) ≫
        (hoPull a).map ε) ≫ eqToHom (hoPull_obj_unitObject a)
    rw [← hi, Functor.map_comp, Functor.map_comp, hb, ha', restrictFunctional]
    simp [← Functor.map_comp_assoc]
  rw [h₃]
  exact Equiv.bijective _

/-- **The sections of the direct image on a chart** are the functions on the fibre product. -/
theorem bijective_chartFunction : Function.Bijective (D.chartFunction w) := by
  have h := (eqToIso (hoPull_obj_unitObject b)).homFromEquiv.bijective.comp
    (D.bijective_restrictFunctional w hp ha hsq (unitObject U))
  exact (congrArg Function.Bijective (funext fun s => by
    rw [chartFunction, pullSection, Category.assoc]
    rfl)).mpr h

end Bijective

end SatakeTheory.MainEquivalence.DirectImage
