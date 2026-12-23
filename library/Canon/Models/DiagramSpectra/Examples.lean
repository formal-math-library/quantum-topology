import Canon.Models.DiagramSpectra.Shift
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Field.ZMod

/-!
# Small examples of diagram spectra

A monoid as a module over itself, the prespectrum with `S⁰` at level zero and points above, the
sequence underlying a spectrum over `N`, and a functor on a topologized category with one object
that is continuous for the discrete topology only.
-/

open CategoryTheory MonoidalCategory Limits KTop KTopStar Topology OnePoint DiagramSpectra

noncomputable section

namespace DiagramSpectraModels

universe w

/-- A monoid in `D`-spaces as a spectrum over itself. -/
def selfSpectrum {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)]
    [MonoidalCategory D] (S : DMonoid D) : Spectra S where
  space := S.space
  isDSpace := S.isDSpace
  σ := S.mul
  σ_natural := S.mul_natural
  σ_one := S.mul_one
  σ_assoc := S.mul_assoc

attribute [local instance] homTopology

/-- `S⁰` at level zero and points above. -/
def skyObj : ℕ → TObj.{0}
  | 0 => sphereObj 0
  | _ + 1 => pointObj

/-- `S⁰` at level zero and points above, with the constant structure maps. -/
def skySeq : Seq where
  X := skyObj
  s n := ContinuousMap.const _ (base (skyObj (n + 1)).obj)
  s_base _ _ := rfl
  s_infty _ _ := rfl

/-- The spaces of positive index are points. -/
theorem subsingleton_skyObj (n : ℕ) :
    Subsingleton (skySeq.spectrum.space.obj ⟨n + 1⟩).obj.right :=
  subsingleton_pointObj

/-- The non-base point of level zero. -/
def skyPoint : (skyObj 0).obj.right :=
  toK ((Fin.elim0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))

/-- The two points of level zero are not joined. -/
theorem not_joined_skyPoint : ¬ Joined (base (skyObj 0).obj) skyPoint := fun ⟨γ⟩ => by
  have : DiscreteTopology (OnePoint (Fin 0 → ℝ)) := discreteTopology_of_subsingleton
  exact infty_ne_coe (Fin.elim0 : Fin 0 → ℝ) (Joined.eq_in_totallyDisconnectedSpace
    ⟨γ.map (kifyCounit (OnePoint (Fin 0 → ℝ))).continuous⟩)

/-- The sequence of spaces and structure maps underlying a spectrum over `N`. -/
def underlying (X : Spectra sphereMonoid) : Seq where
  X n := X.space.obj ⟨n⟩
  s n := ⟨fun p => (adjointStructureMap (𝟭 _) theta X n p.1).1 p.2,
    (continuous_subtype_val.comp
      ((adjointStructureMap (𝟭 _) theta X n).continuous.comp continuous_fst)).eval continuous_snd⟩
  s_base n v := congrArg (fun φ : NextLoops X n => φ.1 v) (adjoint_base X n)
  s_infty n x := (adjointStructureMap (𝟭 _) theta X n x).2

/-- The category with one object and the monoid `(ℤ/2, ·)` of endomorphisms. -/
abbrev Toggle : Type :=
  SingleObj (ZMod 2)

/-- `0` acts on `S⁰` by the constant map and `1` by the identity. -/
def toggle : Toggle ⥤ TObj.{0} where
  obj _ := ⟨S0, isWH_S0⟩
  map {_ _} (m : ZMod 2) := if m = 0 then ObjectProperty.homMk
    (bmk (fun _ => base S0) continuous_const rfl) else 𝟙 _
  map_id _ := if_neg one_ne_zero
  map_comp {_ _ _} (f g : ZMod 2) := by
    by_cases hf : f = 0
    · subst hf
      simp only [SingleObj.comp_as_mul, mul_zero, if_true]
      exact ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (hom_ext' fun _ => by
        by_cases hg : g = 0
        · subst hg; rfl
        · rw [if_neg hg]; rfl))
    · by_cases hg : g = 0
      · subst hg
        simp only [SingleObj.comp_as_mul, zero_mul, if_true]
        rw [if_neg hf]
        exact (Category.id_comp _).symm
      · simp only [SingleObj.comp_as_mul, if_neg hf, if_neg hg, if_neg (mul_ne_zero hg hf)]
        exact (Category.id_comp _).symm

end DiagramSpectraModels
