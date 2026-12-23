/-
Restriction of scalars of complexes that compute étale cohomology.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Flasque
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionEquiv

/-!
# Restriction of scalars

A resolution of the units of `k`-algebras is a resolution of the units of `R`-algebras for every
`k`-algebra `R`.

## Main definitions

* `EtaleCohomology.UnitsResolution.restrictScalars`: the resolution of units of `R`-algebras.
* `EtaleCohomology.FlasqueComplex.restrictScalarsEquiv`: its values.

## Main results

* `EtaleCohomology.FlasqueComplex.isTorsionEquiv_restrictScalars_iff`: the equivalences of torsion
  cohomology are the same.
-/

universe u v

open CategoryTheory

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]

namespace FlasqueComplex

variable (J : FlasqueComplex.{u, v} k)

/-- A flasque complex of functors on `k`-algebras as a complex of functors on `R`-algebras. -/
def restrictScalars : FlasqueComplex.{u, v} R where
  X n := EtaleCohomology.restrictScalars k R ⋙ J.X n
  differential n := Functor.whiskerLeft _ (J.differential n)
  differential_comp n := by
    rw [← Functor.whiskerLeft_comp, J.differential_comp]
    rfl
  isFlasque n := (J.isFlasque n).restrictScalars R

variable {J R} {N : ℕ} {A B : Type u} [CommRing A] [CommRing B] [i : Algebra k A] [j : Algebra k B]
  [Algebra R A] [Algebra R B] [IsScalarTower k R A] [IsScalarTower k R B]

omit [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] in
private lemma toAlgebra_eq : ((algebraMap R A).comp (algebraMap k R)).toAlgebra = i :=
  Algebra.algebra_ext _ _ fun r ↦ (IsScalarTower.algebraMap_apply k R A r).symm

/-- Restriction of scalars does not change the equivalences of torsion cohomology. -/
theorem isTorsionEquiv_restrictScalars_iff {f : A →ₐ[R] B} :
    (J.restrictScalars R).IsTorsionEquiv N f ↔ J.IsTorsionEquiv N (f.restrictScalars k) := by
  have hi := toAlgebra_eq (k := k) (R := R) (A := A)
  have hj := toAlgebra_eq (k := k) (R := R) (A := B)
  let i' : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  let j' : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  obtain rfl : i' = i := hi
  obtain rfl : j' = j := hj
  have hA (n : ℕ) (x : J.obj n A) :
      (J.restrictScalars R).IsTorsionBoundary N n (R := A) x ↔ J.IsTorsionBoundary N n x := by
    cases n <;> rfl
  have hB (n : ℕ) (x : J.obj n B) :
      (J.restrictScalars R).IsTorsionBoundary N n (R := B) x ↔ J.IsTorsionBoundary N n x := by
    cases n <;> rfl
  exact ⟨fun h ↦ ⟨fun n x hNx hx hf ↦ (hA n x).1 (h.injective n x hNx hx ((hB n _).2 hf)),
    fun n y hNy hy ↦ (h.surjective n y hNy hy).imp fun x h ↦ ⟨h.1, h.2.1, (hB n _).1 h.2.2⟩⟩,
    fun h ↦ ⟨fun n x hNx hx hf ↦ (hA n x).2 (h.injective n x hNx hx ((hB n _).1 hf)),
    fun n y hNy hy ↦ (h.surjective n y hNy hy).imp fun x h ↦ ⟨h.1, h.2.1, (hB n _).2 h.2.2⟩⟩⟩

end FlasqueComplex

/-- A resolution of the units of `k`-algebras as a resolution of the units of `R`-algebras. -/
def UnitsResolution.restrictScalars (J : UnitsResolution.{u, v} k) : UnitsResolution.{u, v} R where
  toFlasqueComplex := J.toFlasqueComplex.restrictScalars R
  ε A _ _ := letI := ((algebraMap R A).comp (algebraMap k R)).toAlgebra; J.ε A
  map_ε {A B} _ _ _ _ f a :=
    letI := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
    letI := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    J.map_ε { f.toRingHom with commutes' := fun r ↦ f.commutes (algebraMap k R r) } a
  ε_injective A _ _ := letI := ((algebraMap R A).comp (algebraMap k R)).toAlgebra; J.ε_injective A
  d_eq_zero_iff {A} _ _ x :=
    letI := ((algebraMap R A).comp (algebraMap k R)).toAlgebra; J.d_eq_zero_iff x
  exists_cover {n A} _ _ x hx := by
    let := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
    obtain ⟨S, _, i, _, _, _, _, y, hy⟩ := J.exists_cover x hx
    let : Algebra R S := ((algebraMap A S).comp (algebraMap R A)).toAlgebra
    have hi : ((algebraMap R S).comp (algebraMap k R)).toAlgebra = i :=
      Algebra.algebra_ext _ _ fun r ↦ (IsScalarTower.algebraMap_apply k A S r).symm
    subst hi
    exact ⟨S, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq' rfl, inferInstance,
      inferInstance, y, hy⟩
  exists_nsmul_eq {N} hN {n A} _ _ x :=
    letI := ((algebraMap R A).comp (algebraMap k R)).toAlgebra; J.exists_nsmul_eq hN x

section Values

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra R A]
  [Algebra R B] [IsScalarTower k R A] [IsScalarTower k R B]

namespace FlasqueComplex

variable (J : FlasqueComplex.{u, v} k) {n : ℕ}

variable (A) (n) in
/-- The values of the restriction of scalars. -/
noncomputable def restrictScalarsEquiv : (J.restrictScalars R).obj n A ≃+ J.obj n A :=
  ((J.X n).mapIso (restrictScalarsIso R A)).addCommGroupIsoToAddEquiv

variable {R J}

theorem restrictScalarsEquiv_map (f : A →ₐ[R] B) (x : (J.restrictScalars R).obj n A) :
    J.restrictScalarsEquiv R B n ((J.restrictScalars R).map n f x) =
      J.map n (f.restrictScalars k) (J.restrictScalarsEquiv R A n x) := by
  change ((J.X n).map _ ≫ (J.X n).map _) x = ((J.X n).map _ ≫ (J.X n).map _) x
  rw [← (J.X n).map_comp, ← (J.X n).map_comp]
  rfl

theorem restrictScalarsEquiv_d (x : (J.restrictScalars R).obj n A) :
    J.restrictScalarsEquiv R A (n + 1) ((J.restrictScalars R).d n A x) =
      J.d n A (J.restrictScalarsEquiv R A n x) := by
  exact congr($((J.differential n).naturality (restrictScalarsIso R A).hom).hom x).symm

theorem IsTorsionBoundary.restrictScalarsEquiv {N : ℕ} {x : (J.restrictScalars R).obj n A}
    (hx : (J.restrictScalars R).IsTorsionBoundary N n x) :
    J.IsTorsionBoundary N n (J.restrictScalarsEquiv R A n x) := by
  cases n with
  | zero => exact (congrArg _ hx).trans (map_zero _)
  | succ n =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨_, (map_nsmul _ _ _).symm.trans ((congrArg _ hy).trans (map_zero _)),
      (restrictScalarsEquiv_d y).symm⟩

end FlasqueComplex

theorem UnitsResolution.restrictScalarsEquiv_ε (J : UnitsResolution.{u, v} k) (a : Aˣ) :
    J.restrictScalarsEquiv R A 0 ((J.restrictScalars R).ε A (.ofMul a)) = J.ε A (.ofMul a) :=
  J.map_ε (restrictScalarsIso R A).hom.hom a

end Values

end StatementNotions.EtaleCohomology
