import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Canon.Lemmas.LanglandsStatement.RationalPointModules
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.CompactDeRham.Restriction

/-!
# The cohomology of a closed subset: the whole variety and the range of degrees

On a smooth proper variety over an algebraically closed field of characteristic zero the
cohomology of the whole variety is `Ext^a(O, O)`, one factor for each dimension, and for every
closed subset it vanishes above twice the dimension.  So the degree of a class is that of the
cohomology of the constant sheaf, not shifted by the dimension.

## Main results

* `SatakeTheory.bijective_equivariantOfExt_univ`
* `SatakeTheory.nonempty_linearEquiv_closedCohomology_univ`
* `SatakeTheory.closedCohomology_apply_eq_zero`
* `SatakeTheory.exists_closedCohomology_projectiveLine_ne_zero`
-/

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section Whole

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]

/-- The degree `a` classes of `O_n` restrict bijectively to the degree `a` cohomology of the
components of dimension `n`. -/
theorem bijective_equivariantOfExt_univ {Z : Set X.left} (hZ : IsClosed Z) (hZu : Z = Set.univ)
    (n : ℕ) (e : ℤ) :
    Function.Bijective ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X)
      (structureModuleOfDim X n) hZ n e).app (structureModuleOfDim X n)).hom := by
  classical
  have h := bijective_deRhamRestriction_univ X
    (isHolonomicDModule_structureModuleOfDim (X := X) n) hZ hZu e
  let F : ℕ → Type u := fun p =>
    IntExt (structureModuleOfDim X p) (structureModuleOfDim X n) ((p : ℤ) + e)
  let G : ℕ → Type u := fun p => SupportDual.equivariant (k := k) (structureModuleOfDim X p)
    (structureModuleOfDim X n) hZ.isLocallyClosed p e
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have key := h.1 (a₁ := (Pi.single n x : ∀ p, F p)) (a₂ := (Pi.single n y : ∀ p, F p))
      (funext fun p => ?_)
    · exact ((Pi.single_eq_same (M := F) n x).symm.trans (congrFun key n)).trans
        (Pi.single_eq_same (M := F) n y)
    · by_cases hp : p = n
      · subst hp
        exact ((congrArg _ (Pi.single_eq_same (M := F) p x)).trans hxy).trans
          (congrArg _ (Pi.single_eq_same (M := F) p y).symm)
      · exact congrArg ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X)
          (structureModuleOfDim X p) hZ p e).app (structureModuleOfDim X n)).hom
          ((Pi.single_eq_of_ne (M := F) hp x).trans
          (Pi.single_eq_of_ne (M := F) hp y).symm)
  · obtain ⟨w, hw⟩ := h.2 (Pi.single n z : ∀ p, G p)
    exact ⟨w n, (congrFun hw n).trans (Pi.single_eq_same (M := G) n z)⟩

/-- **The cohomology of the whole variety** is `Ext^a(O_n, O_n)` on the components of each
dimension `n`. -/
theorem nonempty_linearEquiv_closedCohomology_univ {Z : Set X.left} (hZ : IsClosed Z)
    (hZu : Z = Set.univ) (a : ℕ) :
    Nonempty ((∀ n, Ext (structureModuleOfDim X n) (structureModuleOfDim X n) a) ≃ₗ[k]
      Paired.closedCohomology X hZ a) := by
  let e : ∀ n : ℕ, Ext (structureModuleOfDim X n) (structureModuleOfDim X n) a ≃ₗ[k]
      IntExt (structureModuleOfDim X n) (structureModuleOfDim X n) ((n : ℤ) + ((a : ℤ) - n)) :=
    fun n =>
      { toFun := fun c m => (show a = m.1 by have := m.2; omega) ▸ c
        invFun := fun b => b ⟨a, by omega⟩
        left_inv := fun c => rfl
        right_inv := fun b => funext fun ⟨m, hm⟩ => by
          obtain rfl : m = a := by omega
          rfl
        map_add' := fun c c' => funext fun ⟨m, hm⟩ => by
          obtain rfl : m = a := by omega
          rfl
        map_smul' := fun r c => funext fun ⟨m, hm⟩ => by
          obtain rfl : m = a := by omega
          rfl }
  exact ⟨LinearEquiv.piCongrRight fun n => (e n).trans
    (LinearEquiv.ofBijective _ (bijective_equivariantOfExt_univ X hZ hZu n _))⟩

/-- The top class of a part of the structure module that is not zero is not zero. -/
theorem nontrivial_ext_top {n : ℕ} (h : 𝟙 (structureModuleOfDim X n) ≠ 0) :
    Nontrivial (Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n)) := by
  by_contra hc
  rw [not_nontrivial_iff_subsingleton] at hc
  refine h (Ext.mk₀_bijective _ _ |>.1 ?_)
  have hi := (bijective_equivariantOfExt_univ X (isClosed_univ (X := X.left)) rfl n (-(n : ℤ))).1
  let c (φ : Ext (structureModuleOfDim X n) (structureModuleOfDim X n) 0) :
      IntExt (structureModuleOfDim X n) (structureModuleOfDim X n) ((n : ℤ) + -(n : ℤ)) :=
    fun m => (show 0 = m.1 by have := m.2; omega) ▸ φ
  exact congrFun (hi (a₁ := c (Ext.mk₀ (𝟙 _))) (a₂ := c (Ext.mk₀ 0))
    (Subtype.ext (LinearMap.ext fun b => hc.elim _ _))) ⟨0, by omega⟩

omit [IsAlgClosed k] [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- The part of the dimension of a non-empty variety of pure dimension is not zero. -/
theorem id_structureModuleOfDim_ne_zero {d : ℕ} [SmoothOfRelativeDimension d X.hom]
    [Nonempty X.left] : 𝟙 (structureModuleOfDim X d) ≠ 0 := by
  have := isIso_sectionsSupportedInι (structureModule X)
    (dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := X) d)
  intro h
  have hι : sectionsSupportedInι (structureModule X) (dimensionLocus X d) = 0 :=
    (Category.id_comp _).symm.trans (by rw [h, Limits.zero_comp])
  have hO : 𝟙 (structureModule X) = 0 := by
    rw [← IsIso.inv_hom_id (sectionsSupportedInι (structureModule X) (dimensionLocus X d))]
    exact (congrArg (inv (sectionsSupportedInι (structureModule X) (dimensionLocus X d)) ≫ ·)
      hι).trans Limits.comp_zero
  have h1 : (1 : Γ(X.left, ⊤)) = 0 :=
    congrArg (fun f : structureModule X ⟶ structureModule X =>
      ((f.val.app (Opposite.op ⊤)).hom (1 : Γ(X.left, ⊤)) : Γ(X.left, ⊤))) hO
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact one_ne_zero h1

variable (k) in
/-- **The projective line has cohomology in degree two.** -/
theorem exists_closedCohomology_projectiveLine_ne_zero :
    haveI : Smooth (projectiveLine k).hom := SmoothOfRelativeDimension.smooth 1 _
    ∃ x : Paired.closedCohomology (projectiveLine k)
        (isClosed_univ (X := (projectiveLine k).left)) 2,
      x ≠ 0 := by
  have : Smooth (projectiveLine k).hom := SmoothOfRelativeDimension.smooth 1 _
  have : Nonempty (projectiveLine k).left :=
    ⟨projectiveLine.chart k 0 (Classical.arbitrary _)⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_closedCohomology_univ (projectiveLine k)
    (isClosed_univ (X := (projectiveLine k).left)) rfl 2
  have : Nontrivial (Ext (structureModuleOfDim (projectiveLine k) 1)
      (structureModuleOfDim (projectiveLine k) 1) 2) :=
    nontrivial_ext_top (projectiveLine k) (id_structureModuleOfDim_ne_zero (projectiveLine k))
  obtain ⟨c, hc⟩ := exists_ne (0 : Ext (structureModuleOfDim (projectiveLine k) 1)
    (structureModuleOfDim (projectiveLine k) 1) 2)
  classical
  let F : ℕ → Type u := fun n =>
    Ext (structureModuleOfDim (projectiveLine k) n) (structureModuleOfDim (projectiveLine k) n) 2
  refine ⟨e (Pi.single 1 c : ∀ n, F n), fun h => hc ?_⟩
  exact (Pi.single_eq_same (M := F) 1 c).symm.trans (congrFun (e.map_eq_zero_iff.1 h) 1)

end Whole

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- **No cohomology above twice the dimension**, on any closed subset. -/
theorem closedCohomology_apply_eq_zero {a n : ℕ} (h : 2 * n < a)
    (x : Paired.closedCohomology X hZ a) :
    x n = 0 :=
  Subtype.ext (LinearMap.ext fun b => by
    obtain rfl : b = 0 := funext fun m => absurd m.2 (by omega)
    exact (map_zero _).trans (map_zero _).symm)

end SatakeTheory

end
