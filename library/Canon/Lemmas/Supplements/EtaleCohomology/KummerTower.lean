import Canon.Lemmas.StatementNotions.EtaleCohomology.PuncturedLine
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The tower of Kummer coverings of the punctured line

Let `k` be an algebraically closed field and `N` an integer that is invertible in `k`. The maps
`T ↦ T ^ N` make copies of the punctured line into a tower. The limit of the tower has no cohomology
of `N`-th roots of unity in positive degrees, also over strictly local algebras.

## Main definitions

* `EtaleCohomology.kummerTower k N`: the tower of Kummer coverings.
* `EtaleCohomology.towerLimit k N`: the functions on the limit.
* `EtaleCohomology.towerMap k N i`: the inclusion of the functions on a member of the tower.

## Main results

* `EtaleCohomology.isTorsionAcyclic_towerLimit`: vanishing of the cohomology.
* `EtaleCohomology.exists_rotation`: an automorphism of the limit over the punctured line.
-/

universe u v

open CategoryTheory Limits MonoidalCategory LaurentPolynomial TensorProduct Algebra.TensorProduct
open StatementNotions StatementNotions.EtaleCohomology

noncomputable section

namespace Supplements.EtaleCohomology

section Tower

variable {k : Type u} [Field k]

/-- The homomorphism of algebras from Laurent polynomials with `T ↦ u`. -/
def laurentHom {R : Type*} [CommRing R] [Algebra k R] (u : Rˣ) : k[T;T⁻¹] →ₐ[k] R :=
  { LaurentPolynomial.eval₂ (algebraMap k R) u with
    commutes' := LaurentPolynomial.eval₂_C _ _ }

theorem laurentHom_T {R : Type*} [CommRing R] [Algebra k R] (u : Rˣ) :
    laurentHom (k := k) u (T 1) = u :=
  (LaurentPolynomial.eval₂_T _ _ _).trans (by rw [zpow_one])

variable (k) in
/-- The coordinate of the punctured line. -/
def coordinate : k[T;T⁻¹]ˣ := (isUnit_T 1).unit

variable (k) in
/-- The Kummer covering `T ↦ T ^ N` of the punctured line. -/
def kummerHom (N : ℕ) : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹] := laurentHom (coordinate k ^ N)

variable (k) in
/-- The tower of the Kummer coverings `T ↦ T ^ N` of the punctured line. -/
def kummerTower (N : ℕ) : ULift.{u} ℕ ⥤ CommAlgCat.{u} k :=
  Monotone.functor (f := ULift.down) (fun _ _ h ↦ h) ⋙
    Functor.ofSequence fun _ ↦ CommAlgCat.ofHom (kummerHom k N)

variable (k) in
/-- The functions on the limit of the tower. -/
def towerLimit (N : ℕ) : CommAlgCat.{u} k := colimit (kummerTower k N)

variable (k) in
/-- The map from the functions on a member of the tower to the functions on the limit. -/
def towerMap (N i : ℕ) : k[T;T⁻¹] →ₐ[k] towerLimit k N := (colimit.ι (kummerTower k N) ⟨i⟩).hom

variable {N : ℕ}

theorem towerMap_succ (i : ℕ) : (towerMap k N (i + 1)).comp (kummerHom k N) = towerMap k N i := by
  have h := colimit.w (kummerTower k N)
    (homOfLE (Nat.le_add_right i 1) : (⟨i⟩ : ULift.{u} ℕ) ⟶ ⟨i + 1⟩)
  refine Eq.trans ?_ (congr_arg CommAlgCat.Hom.hom h)
  refine congr_arg (fun f : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹] ↦ (towerMap k N (i + 1)).comp f) ?_
  exact (congr_arg CommAlgCat.Hom.hom (Functor.ofSequence_map_homOfLE_succ
    (fun _ ↦ CommAlgCat.ofHom (kummerHom k N)) i)).symm

/-- A sequence of roots gives a homomorphism from the functions on the limit. -/
theorem exists_towerLimit_hom {R : Type u} [CommRing R] [Algebra k R] (u : ℕ → Rˣ)
    (hu : ∀ i, u (i + 1) ^ N = u i) :
    ∃ f : towerLimit k N →ₐ[k] R, ∀ i, f (towerMap k N i (T 1)) = u i := by
  let α : Functor.ofSequence (fun _ ↦ CommAlgCat.ofHom (kummerHom k N)) ⟶
      (Functor.const ℕ).obj (CommAlgCat.of k R) :=
    NatTrans.ofSequence (fun i ↦ CommAlgCat.ofHom (laurentHom (u i))) fun i ↦ by
      rw [Functor.ofSequence_map_homOfLE_succ]
      refine CommAlgCat.hom_ext (laurentPolynomial_algHom_ext ?_)
      change laurentHom (u (i + 1)) (laurentHom (coordinate k ^ N) (T 1)) = laurentHom (u i) (T 1)
      rw [laurentHom_T, laurentHom_T, Units.val_pow_eq_pow_val, map_pow]
      exact (congr_arg (· ^ N) (laurentHom_T (u (i + 1)))).trans (congr_arg Units.val (hu i))
  let c : Cocone (kummerTower k N) :=
    ⟨.of k R, Functor.whiskerLeft (Monotone.functor (f := ULift.down) fun _ _ h ↦ h) α⟩
  refine ⟨(colimit.desc _ c).hom, fun i ↦ ?_⟩
  have h := colimit.ι_desc c ⟨i⟩
  exact (DFunLike.congr_fun (CommAlgCat.hom_ext_iff.1 h) (T 1)).trans (laurentHom_T (u i))

instance : Nontrivial (towerLimit k N) := by
  obtain ⟨f, -⟩ := exists_towerLimit_hom (k := k) (N := N) (R := k) 1 fun _ ↦ one_pow N
  exact f.toRingHom.domain_nontrivial

variable (k N) in
/-- The coordinate of a member of the tower. -/
def towerCoordinate (i : ℕ) : (towerLimit k N)ˣ :=
  Units.map (towerMap k N i : k[T;T⁻¹] →* towerLimit k N) (coordinate k)

theorem towerCoordinate_succ_pow (i : ℕ) :
    towerCoordinate k N (i + 1) ^ N = towerCoordinate k N i := by
  refine Units.ext ?_
  rw [towerCoordinate, ← map_pow]
  refine Eq.trans ?_ (DFunLike.congr_fun (towerMap_succ i) (T 1))
  exact congr_arg (towerMap k N (i + 1)) (laurentHom_T (coordinate k ^ N)).symm

variable (N) in
/-- The map from the functions on a member of the tower over `C`. -/
def baseTowerMap (C : Type u) [CommRing C] [Algebra k C] (i : ℕ) :
    C ⊗[k] k[T;T⁻¹] →ₐ[k] C ⊗[k] towerLimit k N :=
  Algebra.TensorProduct.map (.id k C) (towerMap k N i)

end Tower

section Constant

variable {k : Type u} [Field k] (J : UnitsResolution.{u, v} k)

/-- The sections of a resolution of units that are given by constants. -/
def constant (R : Type u) [CommRing R] [Algebra k R] : Additive kˣ →+ J.obj 0 R :=
  (J.ε R).comp (Units.map (algebraMap k R : k →* R)).toAdditive

variable {J} {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

theorem map_constant (f : R →ₐ[k] S) (ξ : Additive kˣ) :
    J.map 0 f (constant J R ξ) = constant J S ξ :=
  (J.map_ε f _).trans (congr_arg (fun u ↦ J.ε S (.ofMul u)) (Units.ext (f.commutes _)))

theorem d_constant (ξ : Additive kˣ) : J.d 0 R (constant J R ξ) = 0 :=
  (J.d_eq_zero_iff _).2 ⟨_, rfl⟩

theorem constant_injective [Nontrivial R] : Function.Injective (constant J R) :=
  (J.ε_injective R).comp (Units.map_injective (algebraMap k R).injective)

end Constant

section Colimit

open FunctorComplex

variable {k : Type u} [CommRing k] {G : FunctorComplex.{v} (CommAlgCat.{u} k)}
  (hG : ∀ n, IsFlasque (G.X n)) {I : Type u} [SmallCategory I] [IsFiltered I]
  {K : I ⥤ CommAlgCat.{u} k} {c : Cocone K} (hc : IsColimit c)

include hG hc

/-- Cocycles at a filtered colimit come from cocycles at a member. -/
theorem exists_cocycle_of_isColimit {n : ℤ} {x : G.obj n c.pt} (hx : G.d n _ x = 0) :
    ∃ i, ∃ y : G.obj n (K.obj i), G.d n _ y = 0 ∧ G.map n (c.ι.app i) y = x := by
  have hF (m : ℤ) := (hG m).preservesFilteredColimits
  obtain ⟨i, x, rfl⟩ := exists_map_eq_of_isColimit hc x
  obtain ⟨j, f, hf⟩ := exists_map_eq_zero_of_isColimit hc (y := G.d _ _ x)
    ((d_map ..).symm.trans hx)
  refine ⟨j, G.map _ (K.map f) x, (d_map ..).trans hf, ?_⟩
  rw [← G.map_comp, c.w]
  rfl

end Colimit

section Limit

variable {k : Type u} [Field k] {J : UnitsResolution.{u, v} k} {N : ℕ} {C : Type u} [CommRing C]
  [Algebra k C]

/-- Torsion cocycles at the limit come from cocycles at a member of the tower. -/
theorem exists_baseTowerMap_eq {n : ℕ} {x : J.obj n (C ⊗[k] towerLimit k N)} (hNx : N • x = 0)
    (hx : J.d n _ x = 0) : ∃ (i : ℕ) (y : J.obj n (C ⊗[k] k[T;T⁻¹])), N • y = 0 ∧ J.d n _ y = 0 ∧
      J.map n (baseTowerMap N C i) y = x := by
  have : PreservesColimitsOfShape (ULift.{u} ℕ) (tensorLeft (CommAlgCat.of k C)) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _).symm
  obtain ⟨i, y, hy, h⟩ := exists_cocycle_of_isColimit (J.isFlasque_torsionComplex N)
    (isColimitOfPreserves (tensorLeft (CommAlgCat.of k C)) (colimit.isColimit (kummerTower k N)))
    (n := n) (x := ⟨x, hNx⟩) (Subtype.ext hx)
  exact ⟨i.down, y.1, y.2, congr_arg Subtype.val hy, congr_arg Subtype.val h⟩

variable (N) in
/-- The difference of two roots of the coordinate, for a root `v` on a member of the tower. -/
def rootDifference (v : J.obj 0 k[T;T⁻¹]) (i : ℕ) : J.obj 0 (towerLimit k N) :=
  J.map 0 (towerMap k N i) v - J.ε _ (.ofMul (towerCoordinate k N (i + 1)))

theorem nsmul_rootDifference {v : J.obj 0 k[T;T⁻¹]} (hv : N • v = J.ε _ (.ofMul (coordinate k)))
    (i : ℕ) : N • rootDifference N v i = 0 := by
  rw [rootDifference, smul_sub, ← map_nsmul, hv, J.map_ε, ← map_nsmul, ← ofMul_pow,
    towerCoordinate_succ_pow]
  exact sub_self _

/-- The Kummer class of the coordinate vanishes at the limit. -/
theorem map_baseTowerMap_d (v : J.obj 0 k[T;T⁻¹]) (i : ℕ) :
    J.map 1 (baseTowerMap N C i) (J.d 0 _ (J.map 0 includeRight v)) =
      J.d 0 _ (J.map 0 includeRight (rootDifference N v i)) := by
  rw [J.d_map _ _ (rootDifference N v i), rootDifference, map_sub,
    (J.d_eq_zero_iff (J.ε _ _)).2 ⟨_, rfl⟩, sub_zero, ← J.d_map, ← J.d_map, ← J.map_comp,
    ← J.map_comp]
  congr 2

end Limit

section StrictlyLocal

variable {k : Type u} [Field k] [IsAlgClosed k] {J : UnitsResolution.{u, v} k} {N : ℕ}
  (hN : (N : k) ≠ 0) {C : Type u} [CommRing C] [IsLocalRing C] [HasEtaleSections C] [Algebra k C]

include hN

/-- Torsion cocycles of degree zero on the punctured line over `C` are constants. -/
theorem exists_constant_eq_laurent {x : J.obj 0 (C ⊗[k] k[T;T⁻¹])} (hNx : N • x = 0)
    (hx : J.d 0 _ x = 0) : ∃ ξ : Additive kˣ, N • ξ = 0 ∧ constant J _ ξ = x := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  obtain ⟨y, hNy, hy, h⟩ :=
    (J.isTorsionEquiv_includeRight_laurentPolynomial hN C).surjective 0 x hNx hx
  obtain rfl := sub_eq_zero.1 h
  obtain ⟨a, ha, rfl⟩ := J.exists_ε_eq_of_nsmul_eq_zero hNy hy
  obtain ⟨ξ, hξ, h⟩ := IsIntegrallyClosed.exists_isRoot_algebraMap_eq k k
    (Polynomial.monic_X_pow_sub_C 1 hN0) (x := (a : k[T;T⁻¹])) (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
        ← Units.val_pow_eq_pow_val, ha, Units.val_one, sub_self])
  have hξ : ξ ^ N = 1 := by simpa [sub_eq_zero] using hξ
  refine ⟨.ofMul (.ofPowEqOne ξ N hξ hN0), Units.pow_ofPowEqOne hξ hN0, ?_⟩
  rw [← map_constant (includeRight : k[T;T⁻¹] →ₐ[k] C ⊗[k] k[T;T⁻¹])]
  exact congr_arg (fun u ↦ J.map 0 _ (J.ε _ (.ofMul u))) (Units.ext h)

/-- Torsion cocycles of degree one on the punctured line over `C` are cohomologous to multiples of
the Kummer class of the coordinate. -/
theorem exists_d_add_zsmul_eq_laurent {v : J.obj 0 k[T;T⁻¹]}
    (hv : N • v = J.ε _ (.ofMul (coordinate k))) {x : J.obj 1 (C ⊗[k] k[T;T⁻¹])} (hNx : N • x = 0)
    (hx : J.d 1 _ x = 0) : ∃ (m : ℤ) (y : J.obj 0 (C ⊗[k] k[T;T⁻¹])), N • y = 0 ∧
      J.d 0 _ (y + m • J.map 0 includeRight v) = x := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  obtain ⟨x', hNx', hx', y, hNy, hy⟩ :=
    (J.isTorsionEquiv_includeRight_laurentPolynomial hN C).surjective 1 x hNx hx
  have hσ : (coordinate k : k[T;T⁻¹]) = algebraMap (Polynomial k) _ Polynomial.X := by
    simp [coordinate]
  obtain ⟨m, z, hNz, rfl⟩ := J.exists_torsion_add_zsmul_eq hN0 hσ hv hNx' (J.exists_d_eq_away k hx')
  refine ⟨m, y + J.map 0 includeRight z, ?_, ?_⟩
  · rw [smul_add, hNy, ← map_nsmul, hNz, map_zero, add_zero]
  · rw [add_assoc, ← map_zsmul, ← map_add, map_add, hy, J.d_map, sub_add_cancel]

/-- Torsion classes of degree at least two on the punctured line over `C` vanish. -/
theorem isTorsionBoundary_laurent {n : ℕ} {x : J.obj (n + 2) (C ⊗[k] k[T;T⁻¹])} (hNx : N • x = 0)
    (hx : J.d (n + 2) _ x = 0) : J.IsTorsionBoundary N (n + 2) x :=
  (J.isTorsionEquiv_includeRight_laurentPolynomial hN C).isTorsionBoundary
    (fun _ ↦ J.isTorsionBoundary_of_etale_polynomial hN) hNx hx

/-- Torsion cocycles of degree zero at the limit of the tower over `C` are constants. -/
theorem exists_constant_eq_towerLimit {x : J.obj 0 (C ⊗[k] towerLimit k N)} (hNx : N • x = 0)
    (hx : J.d 0 _ x = 0) : ∃ ξ : Additive kˣ, N • ξ = 0 ∧ constant J _ ξ = x := by
  obtain ⟨i, y, hNy, hy, rfl⟩ := exists_baseTowerMap_eq hNx hx
  obtain ⟨ξ, hξ, rfl⟩ := exists_constant_eq_laurent hN hNy hy
  exact ⟨ξ, hξ, (map_constant _ ξ).symm⟩

/-- **The limit of the tower has no cohomology of roots of unity.** -/
theorem isTorsionAcyclic_towerLimit : J.IsTorsionAcyclic N (C ⊗[k] towerLimit k N) := by
  intro n x hNx hx
  obtain ⟨i, y, hNy, hy, rfl⟩ := exists_baseTowerMap_eq hNx hx
  cases n with
  | succ n => exact (isTorsionBoundary_laurent hN hNy hy).map _
  | zero =>
    have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
    obtain ⟨v, hv⟩ := J.exists_nsmul_eq hN0 (J.ε k[T;T⁻¹] (.ofMul (coordinate k)))
    obtain ⟨m, z, hNz, rfl⟩ := exists_d_add_zsmul_eq_laurent hN hv hNy hy
    refine ⟨J.map 0 (baseTowerMap N C i) z + m • J.map 0 includeRight (rootDifference N v i),
      ?_, ?_⟩
    · rw [smul_add, ← map_nsmul, hNz, map_zero, zero_add, smul_comm, ← map_nsmul,
        nsmul_rootDifference hv i, map_zero, smul_zero]
    · rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_baseTowerMap_d, J.d_map]

end StrictlyLocal

/-- A root of unity acts on the limit of the tower over the punctured line, and on the roots of the
coordinate. -/
theorem exists_rotation {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k)
    {N : ℕ} (hN0 : N ≠ 0) {ζ : kˣ} (hζ : ζ ^ N = 1) :
    ∃ γ : towerLimit k N →ₐ[k] towerLimit k N, γ.comp (towerMap k N 0) = towerMap k N 0 ∧
      ∀ v : J.obj 0 k[T;T⁻¹],
        J.map 0 γ (rootDifference N v 0) = rootDifference N v 0 - constant J _ (.ofMul ζ) := by
  have hr (c : kˣ) : ∃ w : kˣ, w ^ N = c := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) (Nat.pos_of_ne_zero hN0)
    exact ⟨.mk0 w fun h ↦ c.ne_zero (by rw [← hw, h, zero_pow hN0]), Units.ext hw⟩
  choose r hr using hr
  let ξ : ℕ → kˣ := fun i ↦ i.casesOn 1 fun i ↦ r^[i] ζ
  have hξ (i : ℕ) : ξ (i + 1) ^ N = ξ i := by
    cases i with
    | zero => exact hζ
    | succ i => exact (congr_arg (· ^ N) (Function.iterate_succ_apply' r i ζ)).trans (hr _)
  let c : kˣ →* (towerLimit k N)ˣ := Units.map (algebraMap k (towerLimit k N) : k →* towerLimit k N)
  obtain ⟨γ, hγ⟩ := exists_towerLimit_hom (k := k) (N := N)
    (fun i ↦ c (ξ i) * towerCoordinate k N i) fun i ↦ by
      rw [mul_pow, ← map_pow, hξ, towerCoordinate_succ_pow]
  have h : γ.comp (towerMap k N 0) = towerMap k N 0 := laurentPolynomial_algHom_ext (by
    refine (hγ 0).trans ?_
    rw [Units.val_mul]
    exact (congr_arg (· * _) (map_one (algebraMap k _))).trans (one_mul _))
  have h' : Units.map (γ : towerLimit k N →* towerLimit k N) (towerCoordinate k N (0 + 1)) =
      c ζ * towerCoordinate k N (0 + 1) := Units.ext (hγ 1)
  refine ⟨γ, h, fun v ↦ ?_⟩
  rw [rootDifference, map_sub, ← J.map_comp, h, J.map_ε, h', ofMul_mul, map_add, ← sub_sub,
    sub_right_comm]
  rfl

end Supplements.EtaleCohomology
