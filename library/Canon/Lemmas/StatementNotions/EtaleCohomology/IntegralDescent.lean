/-
Descent of torsion cohomology along integral extensions of scalars.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.ConeDescent
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalEquiv
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Acyclic

/-!
# Integral descent

Let `A'` be an integral `A`-algebra. The iterated mapping cones of the complex of torsion elements
along `E → E ⊗ A'` are exact in negative degrees, for every `A`-algebra `E` such that
`E → E ⊗ A'` is onto on prime spectra. So torsion cohomology satisfies descent along `A'`.

## Main results

* `EtaleCohomology.UnitsResolution.isExactAt_cones`: exactness of the iterated mapping cones.
* `EtaleCohomology.UnitsResolution.exists_of_integralEquivs`: descent.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct

namespace StatementNotions

open PrimeSpectrum in
/-- The points of an algebra over `B` lie over points of `B`. -/
theorem PrimeSpectrum.range_comap_algebraMap_subset (A B C : Type*) [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    Set.range (comap (algebraMap A C)) ⊆ Set.range (comap (algebraMap A B)) := by
  rintro _ ⟨q, rfl⟩
  exact ⟨comap (algebraMap B C) q, by rw [IsScalarTower.algebraMap_eq A B C]; rfl⟩

/-- An integral algebra has points in an algebraically closed field if it has a point over the same
prime. -/
theorem IsAlgClosed.nonempty_algHom_of_isIntegral {A : Type*} (A' K : Type*) [CommRing A]
    [CommRing A'] [Algebra A A'] [Algebra.IsIntegral A A'] [Field K] [IsAlgClosed K] [Algebra A K]
    (h : Set.range (PrimeSpectrum.comap (algebraMap A K)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A A'))) : Nonempty (A' →ₐ[A] K) := by
  let p := RingHom.ker (algebraMap A K)
  obtain ⟨q, hq⟩ := h ⟨⊥, rfl⟩
  have : q.asIdeal.LiesOver p := ⟨(congr_arg PrimeSpectrum.asIdeal hq).symm⟩
  let : Algebra (A ⧸ p) K := (RingHom.kerLift (algebraMap A K)).toAlgebra
  have : IsScalarTower A (A ⧸ p) K := .of_algebraMap_eq' rfl
  have : FaithfulSMul (A ⧸ p) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective _)
  have : p.IsPrime := RingHom.ker_isPrime _
  exact ⟨((IsAlgClosed.lift : A' ⧸ q.asIdeal →ₐ[A ⧸ p] K).restrictScalars A).comp
    (Ideal.Quotient.mkₐ A _)⟩

namespace EtaleCohomology

namespace FunctorComplex

variable {A : Type u} [CommRing A] {G : FunctorComplex.{v} (CommAlgCat.{u} A)}
  (A' : CommAlgCat.{u} A)

lemma isFlasque_cones (hG : ∀ n, IsFlasque (G.X n)) (m : ℕ) (n : ℤ) :
    IsFlasque ((G.cones (toTensorRight A') m).X n) := by
  induction m generalizing n with
  | zero => exact hG n
  | succ m ih => exact isFlasque_cone ih A' n

variable (hG : ∀ n < 0, ∀ (E) (x : G.obj n E), x = 0)

include hG

lemma cones_eq_zero (m : ℕ) {n : ℤ} (hn : n + m < 0) (E : CommAlgCat.{u} A)
    (x : (G.cones (toTensorRight A') m).obj n E) : x = 0 := by
  induction m generalizing n E with
  | zero => exact hG n (by simpa using hn) E x
  | succ m ih =>
    push_cast at hn
    exact Prod.ext (ih (by omega) _ x.1) (ih (by omega) _ x.2)

variable {A'}

/-- Iterated mapping cones are exact in negative degrees at algebras over `A'`. -/
lemma isExactAt_cones_of_hom {E : CommAlgCat.{u} A} (σ : A' ⟶ E) (m : ℕ) {n : ℤ} (hn : n + 1 < 0) :
    (G.cones (toTensorRight A') m).IsExactAt n E := by
  induction m generalizing E with
  | zero => exact fun x _ ↦ ⟨0, (map_zero _).trans (hG _ hn _ x).symm⟩
  | succ m ih =>
    refine isExactAt_cone_of_retraction (toTensorRight A')
      (CommAlgCat.ofHom (Algebra.TensorProduct.lift (.id A E) σ.hom fun _ _ ↦ .all _ _)) ?_
      (ih (CommAlgCat.ofHom Algebra.TensorProduct.includeRight))
    exact CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ ↦ .all _ _)

omit hG

variable (G) in
/-- The morphisms that are equivalences in degrees up to `n` after every integral extension of
scalars. -/
def integralEquivs (n : ℤ) : MorphismProperty (CommAlgCat.{u} A) := fun _ _ f ↦
  ∀ D : CommAlgCat.{u} A, Algebra.IsIntegral A D → ∀ j ≤ n, G.IsEquivAt j (f ▷ D)

variable (A') in
/-- The multiplication of `A'` on extensions of scalars. -/
def tensorRightMul (E : CommAlgCat.{u} A) :
    (tensorRight A').obj ((tensorRight A').obj E) ⟶ (tensorRight A').obj E :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift (.id A (E ⊗[A] A'))
    Algebra.TensorProduct.includeRight fun _ _ ↦ .all _ _)

variable {n : ℤ} {E E' : CommAlgCat.{u} A} {f : E ⟶ E'}

lemma toObj_tensorRightMul :
    toObj (toTensorRight A') ((tensorRight A').obj E) ≫ tensorRightMul A' E = 𝟙 _ :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ ↦ .all _ _)

variable (f) in
lemma tensorRightMul_naturality : tensorRightMul A' E ≫ (tensorRight A').map f =
    (tensorRight A').map ((tensorRight A').map f) ≫ tensorRightMul A' E' :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext (AlgHom.ext fun x ↦ by simp [tensorRightMul])
    (AlgHom.ext fun x ↦ by simp [tensorRightMul]))

lemma integralEquivs.whiskerRight [Algebra.IsIntegral A A'] (hf : G.integralEquivs n f) :
    G.integralEquivs n (f ▷ A') := fun D _ j hj ↦
  (hf (A' ⊗ D) (Algebra.IsIntegral.trans (A := A') (B := A' ⊗[A] D)) j hj).of_iso
    (α_ _ _ _).symm (α_ _ _ _).symm (associator_inv_naturality_left f A' D).symm

lemma integralEquivs.isEquivAt (hf : G.integralEquivs n f) {j : ℤ} (hj : j ≤ n) :
    G.IsEquivAt j f :=
  (hf (𝟙_ _) (inferInstanceAs (Algebra.IsIntegral A A)) j hj).of_iso (ρ_ _) (ρ_ _)
    (rightUnitor_naturality f).symm

end FunctorComplex

open FunctorComplex

namespace UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k) {N : ℕ} {A : Type u} [CommRing A]
  [Algebra k A]

/-- Integral algebras have the same torsion cohomology over a strictly local ring and over a field
that is integral over it. -/
lemma isEquivAt_whiskerRight (C K : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C]
    [Algebra A C] [Field K] [Algebra C K] [Algebra.IsIntegral C K] [Algebra A K]
    [IsScalarTower A C K] (D : CommAlgCat.{u} A) [Algebra.IsIntegral A D] (hN0 : N ≠ 0)
    (hN : IsUnit (N : C)) (n : ℤ) : ((J.torsionComplex N).restrictScalars A).IsEquivAt n
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom A C K) ▷ D) := by
  let := ((algebraMap A C).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq' rfl
  let := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A K := .of_algebraMap_eq' rfl
  have : IsScalarTower k C K := .of_algebraMap_eq fun c ↦
    IsScalarTower.algebraMap_apply A C K (algebraMap k A c)
  let e : (C ⊗[A] D) ⊗[C] K ≃ₐ[k] K ⊗[A] D := ((Algebra.TensorProduct.comm C (C ⊗[A] D) K).trans
    (Algebra.TensorProduct.cancelBaseChange A C C K D)).restrictScalars k
  have h := (FlasqueComplex.isTorsionEquiv_algEquiv (N := N) e).comp
    (J.isTorsionEquiv_tensorProduct C K (C ⊗[A] D) hN0 hN)
  refine (FlasqueComplex.isTorsionEquiv_iff.1 h n).of_iso (restrictScalarsIso A (C ⊗[A] D)).symm
    (restrictScalarsIso A (K ⊗[A] D)).symm (CommAlgCat.hom_ext (AlgHom.ext fun (x : C ⊗[A] D) ↦ ?_))
  change Algebra.TensorProduct.map (IsScalarTower.toAlgHom A C K) (.id A D) x = e (x ⊗ₜ 1)
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, TensorProduct.add_tmul, map_add]
  | tmul c d => simp [e, Algebra.algebraMap_eq_smul_one]

/-- Iterated mapping cones along an integral algebra `A'` are exact in negative degrees at the
algebras `E` such that `E → E ⊗ A'` is onto on prime spectra. -/
theorem isExactAt_cones (A' : CommAlgCat.{u} A) [Algebra.IsIntegral A A'] (hN0 : N ≠ 0)
    (hN : IsUnit (N : A)) (m : ℕ) {n : ℤ} (hn : n + 1 < 0) {E : CommAlgCat.{u} A}
    (hE : Set.range (PrimeSpectrum.comap (algebraMap A E)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A A'))) :
    (((J.torsionComplex N).restrictScalars A).cones (toTensorRight A') m).IsExactAt n E := by
  let G := (J.torsionComplex N).restrictScalars A
  have hG (n : ℤ) (hn : n < 0) (E) (x : G.obj n E) : x = 0 :=
    FlasqueComplex.torsionComplex_eq_zero hn _ x
  refine isExactAt_of_isStrictLocalization (R := E) (isFlasque_cones A' (G := G)
    (fun n ↦ (J.isFlasque_torsionComplex N n).restrictScalars A) m) (n₀ := -m - 1)
    (fun n hn ↦ cones_eq_zero A' hG m (by omega)) fun B C _ _ _ _ _ _ _ _ _ hC _ _ _ j hj ↦ ?_
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  let K := AlgebraicClosure (IsLocalRing.ResidueField C)
  have : Algebra.IsIntegral C K := .trans (IsLocalRing.ResidueField C)
  have hNC : IsUnit (N : C) := by simpa using hN.map (algebraMap A C)
  let f : CommAlgCat.of A C ⟶ .of A K := CommAlgCat.ofHom (IsScalarTower.toAlgHom A C K)
  have key (j : ℤ) : (G.cones (toTensorRight A') m).IsEquivAt j f :=
    IsEquivAt.cones (P := G.integralEquivs (j + m)) (toTensorRight A')
      (fun _ _ _ h ↦ h.whiskerRight) (fun _ _ _ h _ hj ↦ h.isEquivAt hj) m le_rfl
      fun D _ j _ ↦ J.isEquivAt_whiskerRight C K D hN0 hNC j
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨σ⟩ := IsAlgClosed.nonempty_algHom_of_isIntegral A' K
    ((PrimeSpectrum.range_comap_algebraMap_subset A C K).trans
      ((PrimeSpectrum.range_comap_algebraMap_subset A B C).trans
        ((PrimeSpectrum.range_comap_algebraMap_subset A E B).trans hE)))
  exact (key i).isExactAt (isExactAt_cones_of_hom hG (CommAlgCat.ofHom σ) m (by omega))

variable {J}

/-- **Descent along integral extensions**: let `f : E → E'` be a morphism of `A`-algebras and `A'`
an integral `A`-algebra such that `E → E ⊗ A'` and `E' → E' ⊗ A'` are onto on prime spectra. If the
base changes of `f` to integral `A'`-algebras are equivalences in degrees up to `n + 1`, then a
class of `f` in degree `n + 2` that dies over `A'` is zero. -/
theorem exists_of_integralEquivs (A' : CommAlgCat.{u} A) [Algebra.IsIntegral A A'] (hN0 : N ≠ 0)
    (hN : IsUnit (N : A)) {G : FunctorComplex.{v} (CommAlgCat.{u} A)}
    (hG : G = (J.torsionComplex N).restrictScalars A) {E E' : CommAlgCat.{u} A}
    (hE : Set.range (PrimeSpectrum.comap (algebraMap A E)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A A')))
    (hE' : Set.range (PrimeSpectrum.comap (algebraMap A E')) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A A'))) {f : E ⟶ E'} {n : ℤ}
    (hf : G.integralEquivs n (f ▷ A')) {x : G.obj (n + 1 + 1 + 1) E} {y : G.obj (n + 1 + 1) E'}
    (hx : G.d _ _ x = 0) (hy : G.map _ f x = G.d _ _ y) {u : G.obj (n + 1 + 1) (E ⊗ A')}
    {v : G.obj (n + 1) (E' ⊗ A')} (hu : G.d _ _ u = G.map _ (toObj (toTensorRight A') E) x)
    (hv : G.map _ (f ▷ A') u - G.d _ _ v = G.map _ (toObj (toTensorRight A') E') y) :
    ∃ w v, G.d _ _ w = x ∧ G.map _ f w - G.d _ _ v = y := by
  subst hG
  exact exists_of_isEquivAt (toTensorRight A') (tensorRightMul A') (fun _ ↦ toObj_tensorRightMul)
    (fun _ _ ↦ tensorRightMul_naturality) (fun _ _ _ h ↦ h.whiskerRight)
    (fun _ _ _ h _ hj ↦ h.isEquivAt hj) hf (n₀ := -3) (fun m j hj ↦
      (J.isExactAt_cones A' hN0 hN m (by omega) hE).isEquivAt
        (J.isExactAt_cones A' hN0 hN m (by omega) hE') f) hx hy hu hv

end UnitsResolution

end EtaleCohomology

end StatementNotions
