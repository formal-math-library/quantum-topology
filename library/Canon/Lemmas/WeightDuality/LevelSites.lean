import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.NextLevel
import Canon.Lemmas.WeightDuality.ChartSite
import Canon.Lemmas.WeightDuality.InducedSheaf

/-!
# Charts of one level

The schemes over an affine scheme `p`, as charts of level `m`, have a left adjoint on the charts
over `p`. So a sheaf on the charts comes from the schemes over `p`, if its transition maps up to the
level `m` are isomorphisms.

## Main results

* `WeightDuality.bijective_whiskerLeft_op`: maps of presheaves and right adjoint functors.
* `WeightDuality.isInducedOver_charts`
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack LisseEtale

noncomputable section

namespace WeightDuality

section

variable {A B E : Type*} [Category* A] [Category* B] [Category* E] {L : A ⥤ B} {R : B ⥤ A}
  (adj : L ⊣ R)

include adj

theorem bijective_map_of_isIso_counit {X Y : B} [IsIso (adj.counit.app X)] :
    Function.Bijective (R.map : (X ⟶ Y) → _) := by
  refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mp
    ((adj.homEquiv (R.obj X) Y).bijective.comp
      (asIso (adj.counit.app X)).homFromEquiv.symm.bijective)
  exact (adj.homEquiv_naturality_right _ f).trans
    ((congrArg (· ≫ R.map f) (adj.right_triangle_components X)).trans (Category.id_comp _))

/-- Maps between presheaves are determined by their restriction along a right adjoint functor, if
the first presheaf takes the unit to isomorphisms. -/
theorem bijective_whiskerLeft_op {M I : Aᵒᵖ ⥤ E} (h : ∀ Y, IsIso (M.map (adj.unit.app Y).op)) :
    Function.Bijective (Functor.whiskerLeft R.op : (M ⟶ I) → _) := by
  have : IsIso ((adj.op.whiskerLeft E).counit.app M) := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _
    fun Y ↦ by
      have := h Y.unop
      exact inferInstanceAs (IsIso (𝟙 _ ≫ M.map (adj.unit.app Y.unop).op ≫ 𝟙 _))
  exact bijective_map_of_isIso_counit (adj.op.whiskerLeft E)

/-- A presheaf takes the unit to an isomorphism, if it does so for a map `t` to a value of the right
adjoint, and the unit factors through `t`. -/
theorem isIso_map_unit {M : Aᵒᵖ ⥤ E} {Y : A} {Z : B} {t : Y ⟶ R.obj Z} (ht : IsIso (M.map t.op))
    {g : Z ⟶ L.obj Y} (hg : t ≫ R.map g = adj.unit.app Y) :
    IsIso (M.map (adj.unit.app Y).op) := by
  let h := (adj.homEquiv Y Z).symm t
  have h₁ : adj.unit.app Y ≫ R.map h = t :=
    (adj.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)
  have h₂ : h ≫ g = 𝟙 _ := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, R.map_comp, ← Category.assoc, h₁, hg, R.map_id]
    exact (Category.comp_id _).symm)
  have h₃ : M.map (R.map g).op ≫ M.map (R.map h).op = 𝟙 _ := by
    rw [← M.map_comp, ← op_comp, ← R.map_comp, h₂, R.map_id, op_id, M.map_id]
  have h₄ : M.map (R.map h).op ≫ M.map (R.map g).op = 𝟙 _ := by
    rw [← cancel_mono (M.map t.op), Category.assoc, ← M.map_comp, ← op_comp, hg, ← M.map_comp,
      ← op_comp, h₁, Category.id_comp]
  have : IsIso (M.map (R.map g).op) := ⟨_, h₃, h₄⟩
  rw [← hg, op_comp, M.map_comp]
  infer_instance

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p : LisseEtale S F} {m : ℕ}

theorem raise_comp_toScheme (q : Chart S F) (h : q.level ≤ m) (n : ℤ) :
    q.raise h ≫ (q.atLevel m).toScheme n le_rfl = q.toScheme n h := by
  have h₁ : (q.raise h).algHom = AlgHom.id k q.ring := Chart.algHom_levelMap (𝟙 q) h
  have h₂ : (q.raise h).power = 0 := Chart.power_levelMap (𝟙 q) h
  have h₃ : (q.raise h).translation = 1 := Chart.translation_levelMap (𝟙 q) h
  exact Chart.Hom.ext (congrArg (fun a ↦ AlgHom.comp a (AlgHom.id k q.ring)) h₁)
    ((congrArg (· + n) h₂).trans (zero_add n))
    ((congrArg (_ * ·) h₃).trans ((mul_one _).trans (map_one _)))

variable {R : Type} [CommRing R] {M : Charts.WeilSheaf S F R}
  (hM : ∀ (q : Chart S F) (h : q.level ≤ m), IsIso (M.obj.map (q.raise h).op))

include hM

theorem isIso_map_toScheme (q : Chart S F) (h : q.level ≤ m) (n : ℤ) :
    IsIso (M.obj.map (q.toScheme n h).op) := by
  have h₁ := (isIso_op_iff _).2 (Chart.isIso_toScheme (p := q.atLevel m) n rfl)
  have h₂ := IsIso.comp_isIso' (M.obj.map_isIso ((q.atLevel m).toScheme n le_rfl).op) (hM q h)
  rwa [← M.obj.map_comp, ← op_comp, raise_comp_toScheme] at h₂

/-- A sheaf on the charts comes from the schemes over `p`, if its transition maps up to the level
`m` are isomorphisms. -/
theorem isInducedOver_charts : IsInducedOver (charts S F m) p M := fun _ ↦ by
  let R' := Over.post (X := p) (charts S F m)
  let adj := Adjunction.ofIsRightAdjoint R'
  refine bijective_whiskerLeft_op adj fun Y ↦ ?_
  let η := adj.unit.app Y
  let n := Y.hom.power
  have h : Y.left.level ≤ m := Y.hom.level_le
  have hη : η.left ≫ chartMap (R'.leftAdjoint.obj Y).hom (le_refl m) = Y.hom := Over.w η
  obtain ⟨a, ha, ha'⟩ := Chart.existsUnique_toScheme_comp Y.hom h rfl
  obtain ⟨g, hg, -⟩ := Chart.existsUnique_toScheme_comp (i := m) η.left h (n := n)
    ((add_zero _).symm.trans congr(Chart.Hom.power $hη))
  let t : Y ⟶ R'.obj (Over.mk a) := Over.homMk (Y.left.toScheme n h) ha
  refine isIso_map_unit adj (t := t) (isIso_map_toScheme hM Y.left h n)
    (g := Over.homMk g (ha' _ ?_)) (Over.OverMorphism.ext hg)
  exact (congrArg (_ ≫ ·) (chartMap_comp g _ (le_refl m) (le_refl m)).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans hη))

end WeightDuality
