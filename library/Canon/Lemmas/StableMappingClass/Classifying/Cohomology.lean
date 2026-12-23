import Canon.Lemmas.SSet.Cochain
import Canon.Lemmas.SSet.ContractibleCompact
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The cohomology of a simplicial set

The cohomology of the complex of cochains of a simplicial set with values in a commutative ring,
with its functoriality, and the section of a trivial fibration with its homotopy to the identity.

## Main results

* `StableMappingClass.Classifying.cohomologyMap`: the map on cohomology.
* `StableMappingClass.Classifying.exists_section_cylinder`: trivial fibrations are homotopy
  equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat

noncomputable section

namespace StableMappingClass.Classifying

variable (k : Type u) [CommRing k] (X : SSet.{u})

/-- The coboundary of cochains with values in `k`, as a linear map. -/
def dCochain (n : ℕ) : (X _⦋n⦌ → k) →ₗ[k] (X _⦋n + 1⦌ → k) where
  toFun c := SSet.coboundary c
  map_add' a b := map_add (SSet.coboundaryHom X n) a b
  map_smul' r a := by
    funext s
    simp [SSet.coboundary, Finset.mul_sum, mul_left_comm]

/-- The value of the coboundary. -/
theorem dCochain_apply (n : ℕ) (c : X _⦋n⦌ → k) (s : X _⦋n + 1⦌) :
    dCochain k X n c s = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c (X.δ i s) :=
  rfl

/-- The cocycles of degree `n`. -/
def cocycles (n : ℕ) : Submodule k (X _⦋n⦌ → k) :=
  LinearMap.ker (dCochain k X n)

/-- The coboundaries of degree `n`, none but zero in degree zero. -/
def coboundaries (n : ℕ) : Submodule k (X _⦋n⦌ → k) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range (dCochain k X m)

/-- The cohomology `H^n(X; k)` of a simplicial set. -/
abbrev cohomology (n : ℕ) : Type u :=
  cocycles k X n ⧸ (coboundaries k X n).submoduleOf (cocycles k X n)

variable {k X}

/-- A cochain is a cocycle when its coboundary vanishes. -/
theorem mem_cocycles {n : ℕ} {c : X _⦋n⦌ → k} : c ∈ cocycles k X n ↔ dCochain k X n c = 0 :=
  Iff.rfl

/-- A cochain of positive degree is a coboundary when it is the coboundary of a cochain. -/
theorem mem_coboundaries_succ {n : ℕ} {c : X _⦋n + 1⦌ → k} :
    c ∈ coboundaries k X (n + 1) ↔ ∃ a, dCochain k X n a = c :=
  Iff.rfl

/-- The class of a cocycle. -/
def classOf {n : ℕ} (a : cocycles k X n) : cohomology k X n :=
  Submodule.Quotient.mk a

/-- Every class is that of a cocycle. -/
theorem classOf_surjective {n : ℕ} : Function.Surjective (classOf (k := k) (X := X) (n := n)) :=
  Submodule.Quotient.mk_surjective _

/-- Two cocycles have the same class when their difference is a coboundary. -/
theorem classOf_eq_iff {n : ℕ} {a b : cocycles k X n} :
    classOf a = classOf b ↔ a.1 - b.1 ∈ coboundaries k X n :=
  (Submodule.Quotient.eq _).trans Iff.rfl

/-- A cocycle has class zero when it is a coboundary. -/
theorem classOf_eq_zero_iff {n : ℕ} {a : cocycles k X n} :
    classOf a = 0 ↔ a.1 ∈ coboundaries k X n :=
  (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

section Map

variable {Y Z : SSet.{u}}

variable (k) in
/-- The pullback of cochains along a map of simplicial sets. -/
def cochainMap (f : X ⟶ Y) (n : ℕ) : (Y _⦋n⦌ → k) →ₗ[k] (X _⦋n⦌ → k) :=
  LinearMap.funLeft k k fun x => f.app _ x

/-- The pullback of cochains commutes with the coboundary. -/
theorem dCochain_cochainMap (f : X ⟶ Y) (n : ℕ) (c : Y _⦋n⦌ → k) :
    dCochain k X n (cochainMap k f n c) = cochainMap k f (n + 1) (dCochain k Y n c) :=
  SSet.coboundary_pullCochain f c

/-- The pullback of cocycles. -/
def cocycleMap (f : X ⟶ Y) (n : ℕ) : cocycles k Y n →ₗ[k] cocycles k X n :=
  (cochainMap k f n).restrict fun c hc => by
    rw [mem_cocycles] at hc ⊢
    rw [dCochain_cochainMap, hc, map_zero]

/-- The pullback of cochains takes coboundaries to coboundaries. -/
theorem cochainMap_mem_coboundaries (f : X ⟶ Y) {n : ℕ} {c : Y _⦋n⦌ → k}
    (hc : c ∈ coboundaries k Y n) : cochainMap k f n c ∈ coboundaries k X n := by
  cases n with
  | zero =>
    rw [(Submodule.mem_bot k).1 hc, map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨a, rfl⟩ := mem_coboundaries_succ.1 hc
    exact mem_coboundaries_succ.2 ⟨cochainMap k f m a, dCochain_cochainMap f m a⟩

variable (k) in
/-- The map `f^* : H^n(Y; k) → H^n(X; k)`. -/
def cohomologyMap (f : X ⟶ Y) (n : ℕ) : cohomology k Y n →ₗ[k] cohomology k X n :=
  Submodule.mapQ _ _ (cocycleMap f n) fun c hc => by
    exact cochainMap_mem_coboundaries f hc

/-- The pullback of the class of a cocycle. -/
theorem cohomologyMap_classOf (f : X ⟶ Y) (n : ℕ) (c : cocycles k Y n) :
    cohomologyMap k f n (classOf c) = classOf (cocycleMap f n c) :=
  rfl

/-- A composite induces the composite. -/
theorem cohomologyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : cohomology k Z n) :
    cohomologyMap k (f ≫ g) n a = cohomologyMap k f n (cohomologyMap k g n a) := by
  obtain ⟨c, rfl⟩ := classOf_surjective a
  rfl

/-- A trivial fibration has a section such that the composite on its source is one end of a
homotopy whose other end is the identity. -/
theorem exists_section_cylinder {f : X ⟶ Y} (hf : SSet.trivialFibrations f) :
    ∃ (s : Y ⟶ X) (H : X ⊗ Δ[1] ⟶ X),
      s ≫ f = 𝟙 Y ∧ SSet.ι₀ ≫ H = f ≫ s ∧ SSet.ι₁ ≫ H = 𝟙 X := by
  have := hf (⊥ : Y.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sqs : CommSq (SSet.Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι f (𝟙 Y) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_glueEnds (⊥ : X.Subcomplex)
    (fst _ _ ≫ (⊥ : X.Subcomplex).ι) (f ≫ sqs.lift) (𝟙 X)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  let A := (⊥ : X.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have := hf A.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq g A.ι f (fst X Δ[1] ≫ f) := ⟨by
    ext d y
    change f.app d (g.app d y) = f.app d y.1.1
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases j
      · rw [hg₀ d y hj]
        exact congrArg (fun φ : Y ⟶ Y => φ.app d (f.app d y.1.1)) sqs.fac_right
      · rw [hg₁ d y hj]
        rfl
    · exact absurd h (by simp)⟩
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d) (j : Fin 2),
      (x, endSimplex d j) ∈ A.obj d := fun d x j =>
    (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [SSet.boundary_obj_eq_univ])))
  refine ⟨sqs.lift, sq.lift, sqs.fac_right, ?_, ?_⟩
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hends d x 0⟩) sq.fac_left).trans
      (hg₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hends d x 1⟩) sq.fac_left).trans
      (hg₁ d _ rfl)

end Map

end StableMappingClass.Classifying
