/-
Chains on unions of components of spaces of morphisms.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Summand
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedFunctor

/-!
# Parts of spaces of morphisms

The chains on a union of components of a space are a direct summand of the chains on the space.  If
the morphisms of a category to a given object have such parts that are closed under composition with
earlier morphisms, the chains on them are a contravariant dg functor.

## Main definitions

* `StatementNotions.OpenModuli.OrientedSimplicialSet.Part`: a union of components.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.Part.proj`: the projection to its chains.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.Part.projection`: the same, of complexes.
* `StatementNotions.OpenModuli.OrientedCategory.Sieve`: parts of the morphisms to an object.
* `StatementNotions.OpenModuli.OrientedCategory.Sieve.summand`: their chains.
-/

open CategoryTheory Simplicial ChainFactorization ChainFactorization.DerivedExtension

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace OrientedSimplicialSet

variable (K : Type u) [CommRing K] (d : ℤ) in
/-- The chains on an oriented simplicial set as a complex. -/
@[reducible]
def complex (X : OrientedSimplicialSet.{u}) : GComplex.{u, u} K where
  carrier := .of K (X.Chains K d)
  deg := X.ofDegree K d
  decomposition := inferInstance
  d := boundary K d X
  d_mem := boundary_mem
  d_d := boundary_boundary

/-- A union of components of an oriented simplicial set. -/
structure Part (X : OrientedSimplicialSet.{u}) where
  /-- The simplices of the part. -/
  mem : ∀ {n : ℕ}, X.simplices _⦋n⦌ → Prop
  mem_map_iff : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : X.simplices _⦋n⦌),
    mem (X.simplices.map θ.op σ) ↔ mem σ
  mem_reverse_iff : ∀ {n : ℕ} (σ : X.simplices _⦋n⦌), mem (X.reverse σ) ↔ mem σ

/-- The whole of an oriented simplicial set. -/
def Part.all (X : OrientedSimplicialSet.{u}) : X.Part where
  mem _ := True
  mem_map_iff _ _ := .rfl
  mem_reverse_iff _ := .rfl

namespace Part

variable {X Y Z : OrientedSimplicialSet.{u}} (A : X.Part) {K : Type u} [CommRing K] {d : ℤ}

variable (K d) in
open scoped Classical in
/-- The projection to the chains on a union of components. -/
def proj : X.Chains K d →ₗ[K] X.Chains K d :=
  lift (fun _ σ => if A.mem σ then chain K d σ else 0)
    (fun _ σ => by
      simp only [A.mem_reverse_iff]
      split_ifs
      exacts [chain_reverse σ, (smul_zero _).symm])
    fun _ σ h => by rw [chain_degenerate h, ite_self]

variable {A}

theorem proj_chain {n : ℕ} {σ : X.simplices _⦋n⦌} (h : A.mem σ) :
    A.proj K d (chain K d σ) = chain K d σ :=
  (lift_chain _ _ _ σ).trans (if_pos h)

theorem proj_chain_of_not {n : ℕ} {σ : X.simplices _⦋n⦌} (h : ¬ A.mem σ) :
    A.proj K d (chain K d σ) = 0 :=
  (lift_chain _ _ _ σ).trans (if_neg h)

variable (A)

theorem proj_all (x : X.Chains K d) : (all X).proj K d x = x :=
  LinearMap.congr_fun (f := (all X).proj K d) (g := .id) (chains_ext fun _ => proj_chain trivial) x

theorem proj_proj (x : X.Chains K d) : A.proj K d (A.proj K d x) = A.proj K d x :=
  LinearMap.congr_fun (f := A.proj K d ∘ₗ A.proj K d) (chains_ext fun σ => by
    rw [LinearMap.comp_apply]
    by_cases h : A.mem σ
    · rw [proj_chain h, proj_chain h]
    · rw [proj_chain_of_not h, map_zero]) x

theorem proj_mem {m : ℤ} {x : X.Chains K d} (hx : x ∈ X.ofDegree K d m) :
    A.proj K d x ∈ X.ofDegree K d m :=
  mem_of_mem_ofDegree _ _ (fun n σ e => by
    by_cases h : A.mem σ
    · rw [proj_chain h, ← e]
      exact chain_mem σ
    · rw [proj_chain_of_not h]
      exact zero_mem _) hx

theorem boundary_proj (x : X.Chains K d) :
    boundary K d X (A.proj K d x) = A.proj K d (boundary K d X x) := by
  refine LinearMap.congr_fun (f := boundary K d X ∘ₗ A.proj K d)
    (g := A.proj K d ∘ₗ boundary K d X) (chains_ext fun {n} σ => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_chain]
  by_cases h : A.mem σ
  · rw [proj_chain h, boundary_chain]
    cases n with
    | zero => exact (map_zero _).symm
    | succ n =>
      rw [faceSum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul]
        exact congrArg _ (proj_chain ((A.mem_map_iff (SimplexCategory.δ i) σ).2 h)).symm
  · rw [proj_chain_of_not h, map_zero]
    cases n with
    | zero => exact (map_zero _).symm
    | succ n =>
      rw [faceSum, map_sum]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [map_smul]
      exact (congrArg _ (proj_chain_of_not (mt (A.mem_map_iff (SimplexCategory.δ i) σ).1 h))).trans
        (smul_zero _)

variable (K d) in
/-- The projection of the complex of chains. -/
@[reducible]
def projection : (X.complex K d).Projection where
  proj := A.proj K d
  proj_proj := A.proj_proj
  proj_mem := A.proj_mem
  d_proj := A.boundary_proj

/-- Maps that respect two parts commute with the projections. -/
theorem proj_mapChains (B : Y.Part) (φ : X.Hom Y)
    (h : ∀ {n : ℕ} (σ : X.simplices _⦋n⦌), B.mem (φ.toFun n σ) ↔ A.mem σ) (x : X.Chains K d) :
    φ.mapChains K d (A.proj K d x) = B.proj K d (φ.mapChains K d x) :=
  LinearMap.congr_fun (f := φ.mapChains K d ∘ₗ A.proj K d) (g := B.proj K d ∘ₗ φ.mapChains K d)
    (chains_ext fun σ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, φ.mapChains_chain]
      by_cases hσ : A.mem σ
      · rw [proj_chain hσ, φ.mapChains_chain, proj_chain ((h σ).2 hσ)]
      · rw [proj_chain_of_not hσ, map_zero, proj_chain_of_not (mt (h σ).1 hσ)]) x

/-- Pairings that respect parts respect their chains. -/
theorem proj_cross (B : Y.Part) (C : Z.Part) (P : OrientedPairing X Y Z)
    (h : ∀ {n : ℕ} (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌), A.mem a → B.mem b →
      C.mem (P.toFun n a b)) (x : X.Chains K d) (y : Y.Chains K d) :
    C.proj K d (P.cross K d (A.proj K d x) (B.proj K d y)) =
      P.cross K d (A.proj K d x) (B.proj K d y) := by
  refine LinearMap.congr_fun₂ (f := ((P.cross K d).compl₁₂ (A.proj K d) (B.proj K d)).compr₂
    (C.proj K d)) (g := (P.cross K d).compl₁₂ (A.proj K d) (B.proj K d))
    (chains_ext fun {p} a => chains_ext fun {q} b => ?_) x y
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  by_cases ha : A.mem a
  · by_cases hb : B.mem b
    · rw [proj_chain ha, proj_chain hb, P.cross_chain, OrientedPairing.shuffle, map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
      rw [map_smul, proj_chain]
      exact h _ _ ((A.mem_map_iff _ _).2 ha) ((B.mem_map_iff _ _).2 hb)
    · rw [proj_chain_of_not hb, map_zero, map_zero]
  · rw [proj_chain_of_not ha, map_zero, LinearMap.zero_apply, map_zero]

end Part

end OrientedSimplicialSet

namespace OrientedCategory

open OrientedSimplicialSet

variable {L : Type u}

/-- A sieve: parts of the spaces of morphisms to an object that are closed under composition with
earlier morphisms. -/
structure Sieve (S : OrientedCategory L) (β : OpenBoundary L) where
  /-- The part of the morphisms from an object. -/
  part : ∀ α : OpenBoundary L, (S.hom α β).Part
  mem_comp : ∀ {α α' : OpenBoundary L} {n : ℕ} {y : (S.hom α' β).simplices _⦋n⦌}
    (x : (S.hom α α').simplices _⦋n⦌), (part α').mem y → (part α).mem ((S.comp α α' β).toFun n y x)

variable {S : OrientedCategory L} {β β' : OpenBoundary L}

/-- The third sieve contains the unions of the morphisms in the first two. -/
def Sieve.HasUnions (I : S.Sieve β) (I' : S.Sieve β') (I'' : S.Sieve (β.union β')) : Prop :=
  ∀ {α α' : OpenBoundary L} {n : ℕ} {a : (S.hom α β).simplices _⦋n⦌}
    {b : (S.hom α' β').simplices _⦋n⦌}, (I.part α).mem a → (I'.part α').mem b →
      (I''.part (α.union α')).mem ((S.union α β α' β').toFun n a b)

variable (I : S.Sieve β) {K : Type u} [Field K]
  {d : ℤ} {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A] [ChainDGCategory K A]
  [DGSymmetricMonoidalCategory K A]

/-- The chains on the parts, as a summand of the chains on all morphisms. -/
def Sieve.summand (f : DGSymmetricMonoidalFunctor K A (ChainCategory S K d)) :
    Summand (homFunctor f ⟨β⟩) where
  proj a := (I.part (f.obj a).boundary).proj K d
  proj_proj := Part.proj_proj _
  proj_mem := Part.proj_mem _
  d_proj := Part.boundary_proj _
  proj_act {a a'} φ x := by
    have := (I.part (f.obj a').boundary).proj_cross (.all _) (I.part (f.obj a).boundary)
      (S.comp _ _ _) (fun y x hy _ => I.mem_comp x hy) x (f.map φ)
    rwa [Part.proj_all] at this

end OrientedCategory

end StatementNotions.OpenModuli
