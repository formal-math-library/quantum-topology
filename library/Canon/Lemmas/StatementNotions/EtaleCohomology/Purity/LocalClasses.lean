/-
Cohomology of roots of unity on étale neighbourhoods, where a smooth coordinate is invertible.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.BaseChange
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.LocalToCover
import Canon.Lemmas.StatementNotions.EtaleCohomology.FilteredColimits
import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.StrictlyLocal
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Closed

/-!
# Purity on étale neighbourhoods

Let `c` be a smooth coordinate of `R`. Near every point of the spectrum of `R`, the torsion classes
of the localisation of `R` where `c` is invertible are constant in degree zero, multiples of the
Kummer class of `c` in degree one, and zero in the higher degrees.

## Main definitions

* `EtaleCohomology.FlasqueComplex.IsTorsionBoundaryAt`: a class vanishes near a point.

## Main results

* `EtaleCohomology.UnitsResolution.exists_isTorsionBoundaryAt_sub`,
  `EtaleCohomology.UnitsResolution.exists_isTorsionBoundaryAt_sub_zsmul`,
  `EtaleCohomology.UnitsResolution.isTorsionBoundaryAt`: the classes in degree zero, in degree one
  and in the higher degrees.
-/

universe u v

open CategoryTheory Limits TensorProduct Algebra.TensorProduct Polynomial

namespace StatementNotions.EtaleCohomology

namespace FlasqueComplex

variable {k R R' : Type u} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R'] [Algebra R R']
  (J : FlasqueComplex.{u, v} k) {n N : ℕ}

/-- A torsion class that vanishes over a filtered colimit vanishes over a member. -/
lemma exists_isTorsionBoundary_of_isColimit {I : Type u} [SmallCategory I] [IsFiltered I]
    {K : I ⥤ CommAlgCat.{u} R} {c : Cocone K} (hc : IsColimit c) {x : J.obj n R'}
    (h : J.IsTorsionBoundary N n (J.map n (includeLeft : R' →ₐ[k] R' ⊗[R] c.pt) x)) :
    ∃ i, J.IsTorsionBoundary N n (J.map n (includeLeft : R' →ₐ[k] R' ⊗[R] K.obj i) x) := by
  have hJ (n : ℕ) := (J.isFlasque n).preservesFilteredColimits
  have := hJ n
  let T {E E' : CommAlgCat.{u} R} (f : E ⟶ E') : R' ⊗[R] E →ₐ[k] R' ⊗[R] E' :=
    (Algebra.TensorProduct.map (AlgHom.id R' R') f.hom).restrictScalars k
  have hT {E E' : CommAlgCat.{u} R} (f : E ⟶ E') (x : J.obj n R') :
      J.map n (T f) (J.map n includeLeft x) = J.map n includeLeft x := by
    rw [← J.map_comp]
    exact congr_arg (fun φ ↦ J.map n φ x) (AlgHom.ext fun a ↦ by simp [T])
  have hT' {E E' E'' : CommAlgCat.{u} R} (f : E ⟶ E') (g : E' ⟶ E'') :
      T (f ≫ g) = (T g).comp (T f) :=
    congr_arg (AlgHom.restrictScalars k) (Algebra.TensorProduct.map_id_comp _ _)
  cases n with
  | zero =>
    obtain ⟨i⟩ := IsFiltered.nonempty (C := I)
    obtain ⟨j, f, hf⟩ : ∃ (j : I) (f : i ⟶ j), J.map 0 (T (K.map f)) (J.map 0 includeLeft x) = 0 :=
      exists_map_eq_zero_of_isColimit (F := baseChange k R R' ⋙ J.X 0) hc
        ((hT (c.ι.app i) x).trans h)
    exact ⟨j, (hT _ x).symm.trans hf⟩
  | succ n =>
    have := hJ n
    obtain ⟨y, hNy, hy⟩ := h
    obtain ⟨i, y, rfl⟩ : ∃ (i : I) (y' : J.obj n (R' ⊗[R] K.obj i)),
        J.map n (T (c.ι.app i)) y' = y :=
      exists_map_eq_of_isColimit (F := baseChange k R R' ⋙ J.X n) hc y
    obtain ⟨j, f, hf⟩ : ∃ (j : I) (f : i ⟶ j), J.map n (T (K.map f)) (N • y) = 0 :=
      exists_map_eq_zero_of_isColimit (F := baseChange k R R' ⋙ J.X n) hc
        ((map_nsmul (J.map n (T (c.ι.app i))) N y).trans hNy)
    obtain ⟨l, g, hg⟩ : ∃ (l : I) (g : i ⟶ l), J.map (n + 1) (T (K.map g))
        (J.d n _ y - J.map (n + 1) includeLeft x) = 0 :=
      exists_map_eq_zero_of_isColimit (F := baseChange k R R' ⋙ J.X (n + 1)) hc
        ((map_sub (J.map (n + 1) (T (c.ι.app i))) _ _).trans (sub_eq_zero.2
          ((J.d_map n (T (c.ι.app i)) y).symm.trans (hy.trans (hT (c.ι.app i) x).symm))))
    obtain ⟨m, a, b, hab⟩ := IsFiltered.span f g
    refine ⟨m, J.map n (T (K.map (f ≫ a))) y, ?_, ?_⟩
    · rw [← map_nsmul, K.map_comp, hT', J.map_comp, hf, map_zero]
    · rw [map_sub, sub_eq_zero, hT] at hg
      rw [J.d_map, hab, K.map_comp, hT', J.map_comp, hg, hT]

variable (N) in
/-- A torsion class of an `R`-algebra vanishes on an étale neighbourhood of a point of the spectrum
of `R`. -/
def IsTorsionBoundaryAt (P : PrimeSpectrum R) (x : J.obj n R') : Prop :=
  ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E), Algebra.Etale R E ∧
    P ∈ Set.range (PrimeSpectrum.comap (algebraMap R E)) ∧
      ∀ {S : Type u} [CommRing S] [Algebra k S] (φ : R' →ₐ[k] S) (ψ : E →+* S),
        (∀ r, φ (algebraMap R R' r) = ψ (algebraMap R E r)) → J.IsTorsionBoundary N n (J.map n φ x)

variable {J} in
/-- A torsion class that vanishes over the strict localisation at a point vanishes on an étale
neighbourhood of the point. -/
theorem IsTorsionBoundary.isTorsionBoundaryAt {C : Type u} [CommRing C] [Algebra R C]
    (hC : IsStrictLocalization R C) {P : PrimeSpectrum R}
    (hP : ∀ r, IsUnit (algebraMap R C r) ↔ r ∉ P.asIdeal) {x : J.obj n R'}
    (h : J.IsTorsionBoundary N n (J.map n (includeLeft : R' →ₐ[k] R' ⊗[R] C) x)) :
    J.IsTorsionBoundaryAt N P x := by
  obtain ⟨E, _, hE, hP⟩ := hC.exists_etale (P := fun E ↦ J.IsTorsionBoundary N n
    (J.map n (includeLeft : R' →ₐ[k] R' ⊗[R] E) x)) hP
    (fun hc h ↦ J.exists_isTorsionBoundary_of_isColimit hc h) h
  refine ⟨E, inferInstance, inferInstance, inferInstance, hP, fun {S} _ _ φ ψ hφ ↦ ?_⟩
  let : Algebra R S := (ψ.comp (algebraMap R E)).toAlgebra
  let φ' : R' →ₐ[R] S := { φ with commutes' := hφ }
  let ψ' : E →ₐ[R] S := { ψ with commutes' := fun r ↦ rfl }
  let χ : R' ⊗[R] E →ₐ[R] S := Algebra.TensorProduct.lift φ' ψ' fun _ _ ↦ .all _ _
  let χ' : R' ⊗[R] E →ₐ[k] S := { χ.toRingHom with
    commutes' := fun a ↦ by
      change χ (algebraMap k R' a ⊗ₜ 1) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact φ.commutes a }
  convert hE.map χ'
  rw [← J.map_comp]
  refine congr_arg (fun f ↦ J.map n f x) (AlgHom.ext fun a ↦ ?_)
  change _ = χ (a ⊗ₜ 1)
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

end FlasqueComplex

namespace UnitsResolution

variable {k F R R' : Type u} [CommRing k] [Field F] [CommRing R] [CommRing R'] [Algebra k F]
  [Algebra k R] [Algebra F R] [IsScalarTower k F R] [Algebra k R'] [Algebra R R']
  [IsScalarTower k R R'] (J : UnitsResolution.{u, v} k) {N : ℕ}

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
variable (F R') in
/-- The strict localisation at a point detects the torsion classes that vanish near the point. -/
private lemma exists_strictLocalization (P : PrimeSpectrum R) :
    ∃ (T T' : Type u) (_ : CommRing T) (_ : CommRing T') (_ : Algebra k T) (_ : Algebra F T)
      (_ : IsScalarTower k F T) (_ : Algebra R T) (_ : IsScalarTower k R T)
      (_ : IsScalarTower F R T) (_ : Algebra k T') (_ : Algebra T T') (_ : IsScalarTower k T T')
      (_ : IsLocalRing T) (_ : HasEtaleSections T) (φ : R' →ₐ[k] T'),
      (∀ r, φ (algebraMap R R' r) = algebraMap T T' (algebraMap R T r)) ∧
        ∀ {n : ℕ} {x : J.obj n R'}, J.IsTorsionBoundary N n (J.map n φ x) →
          J.IsTorsionBoundaryAt N P x := by
  obtain ⟨T, _, _, hC, hP⟩ := exists_isStrictLocalization P.asIdeal
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  let : Algebra k T := Algebra.compHom T (algebraMap k R)
  let : Algebra F T := Algebra.compHom T (algebraMap F R)
  have : IsScalarTower k R T := .of_algebraMap_eq' rfl
  have : IsScalarTower F R T := .of_algebraMap_eq' rfl
  have : IsScalarTower k F T := .of_algebraMap_eq fun a ↦
    congr_arg (algebraMap R T) (IsScalarTower.algebraMap_apply k F R a)
  have h (r : R) : algebraMap R R' r ⊗ₜ 1 = algebraMap T (R' ⊗[R] T) (algebraMap R T r) :=
    Algebra.TensorProduct.tmul_one_eq_one_tmul r
  have : IsScalarTower k T (R' ⊗[R] T) := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k R T, ← h, ← IsScalarTower.algebraMap_apply]
    rfl
  exact ⟨T, R' ⊗[R] T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, includeLeft, h, fun {_ _} hx ↦ hx.isTorsionBoundaryAt hC hP⟩

variable {c : R} [IsLocalization.Away c R'] (hc : IsSmoothCoordinate F c) (hN0 : N ≠ 0)
  (hN : IsUnit (N : R))
  (hT : ∀ (T : Type u) [CommRing T] [IsLocalRing T] [HasEtaleSections T] [Algebra k T] [Algebra F T]
    [IsScalarTower k F T], J.IsLineAcyclic N T) (P : PrimeSpectrum R)

include hc hN0 hN hT

/-- Torsion cocycles of degree zero where a smooth coordinate is invertible extend near every point.
-/
theorem exists_isTorsionBoundaryAt_sub [IsAlgClosed F] {x : J.obj 0 R'} (hNx : N • x = 0)
    (hx : J.d 0 R' x = 0) : ∃ y : J.obj 0 R, N • y = 0 ∧ J.d 0 R y = 0 ∧
      J.IsTorsionBoundaryAt N P (x - J.map 0 (IsScalarTower.toAlgHom k R R') y) := by
  obtain ⟨T, T', _, _, _, _, _, _, _, _, _, _, _, _, _, φ, hφ, h⟩ :=
    J.exists_strictLocalization (N := N) F R' P
  have hNT : IsUnit (N : T) := by simpa using hN.map (algebraMap R T)
  obtain ⟨z, hNz, hz, hzx⟩ := exists_map_eq_of_isLineAcyclic hc
    (hφ c ▸ (IsLocalization.Away.algebraMap_isUnit (S := R') c).map φ) φ hφ hN0 (hT T) hNx hx
  obtain ⟨ζ, rfl⟩ := (J.d_eq_zero_iff z).1 hz
  obtain ⟨ζ, rfl⟩ := Additive.ofMul.surjective ζ
  have hζ : ζ ^ N = 1 := Additive.ofMul.injective (J.ε_injective T (by
    rw [ofMul_pow, map_nsmul, hNz, ofMul_one, map_zero]))
  have hζ' : (ζ : T) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
  obtain ⟨ω, hω, hωζ⟩ := IsIntegrallyClosed.exists_isRoot_algebraMap_eq F F
    (monic_X_pow_sub_C 1 hN0) (x := IsLocalRing.residue T ζ) (by
      rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← map_pow, hζ', map_one, sub_self])
  replace hω : ω ^ N = 1 := by simpa [sub_eq_zero] using hω
  let ω' : Fˣ := .ofPowEqOne ω N hω hN0
  have hωζ' : algebraMap F T ω = ζ := by
    refine eq_of_pow_eq_one_of_sub_mem_jacobson hN0 hNT (by rw [← map_pow, hω, map_one]) hζ' ?_
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, ← Ideal.Quotient.eq]
    exact hωζ
  let y := J.ε R (.ofMul (Units.map (algebraMap F R) ω'))
  have hNy : N • y = 0 := by
    rw [← map_nsmul, ← ofMul_pow, ← map_pow, show ω' ^ N = 1 from Units.ext hω, map_one, ofMul_one,
      map_zero]
  have hy : J.d 0 R y = 0 := (J.d_eq_zero_iff y).2 ⟨_, rfl⟩
  let i : R →ₐ[k] R' := IsScalarTower.toAlgHom k R R'
  have hyx : J.IsTorsionBoundary N 0 (J.map 0 φ (x - J.map 0 i y)) := by
    refine (map_sub _ _ _).trans (sub_eq_zero.2 (hzx.symm.trans ?_))
    rw [← J.map_comp, J.map_ε, J.map_ε]
    refine congr_arg (fun a ↦ J.ε T' (.ofMul a)) (Units.ext ?_)
    change algebraMap T T' ζ = φ (algebraMap R R' (algebraMap F R ω))
    rw [hφ, ← IsScalarTower.algebraMap_apply F R T, hωζ']
  exact ⟨y, hNy, hy, h hyx⟩

/-- Torsion classes where a smooth coordinate is invertible vanish near every point, in the degrees
after the first one. -/
theorem isTorsionBoundaryAt {n : ℕ} {x : J.obj (n + 2) R'} (hNx : N • x = 0)
    (hx : J.d (n + 2) R' x = 0) : J.IsTorsionBoundaryAt N P x := by
  obtain ⟨T, T', _, _, _, _, _, _, _, _, _, _, _, _, _, φ, hφ, h⟩ :=
    J.exists_strictLocalization (N := N) F R' P
  exact h (isTorsionBoundary_map_of_isLineAcyclic hc
    (hφ c ▸ (IsLocalization.Away.algebraMap_isUnit (S := R') c).map φ) φ hφ hN0
    (by simpa using hN.map (algebraMap R T)) (hT T) hNx hx)

/-- Torsion classes of degree one where a smooth coordinate is invertible are, near every point, a
multiple of its Kummer class. -/
theorem exists_isTorsionBoundaryAt_sub_zsmul {x : J.obj 1 R'} (hNx : N • x = 0)
    (hx : J.d 1 R' x = 0) {τ : R'ˣ} (hτ : (τ : R') = algebraMap R R' c) {u : J.obj 0 R'}
    (hu : N • u = J.ε R' (.ofMul τ)) :
    ∃ m : ℤ, J.IsTorsionBoundaryAt N P (x - m • J.d 0 R' u) := by
  obtain ⟨T, T', _, _, _, _, _, _, _, _, _, _, _, _, _, φ, hφ, h⟩ :=
    J.exists_strictLocalization (N := N) F R' P
  obtain ⟨m, hm⟩ := exists_zsmul_of_isLineAcyclic hc
    (hφ c ▸ (IsLocalization.Away.algebraMap_isUnit (S := R') c).map φ) φ hφ hN0
    (by simpa using hN.map (algebraMap R T)) (hT T) hNx hx (v := J.map 0 φ u) (by
      rw [← map_nsmul, hu, J.map_ε]
      exact congr_arg (fun a ↦ J.ε T' (.ofMul a)) (Units.ext
        ((congr_arg φ hτ).trans (hφ c))))
  exact ⟨m, h (by rwa [map_sub, map_zsmul, ← J.d_map])⟩

end UnitsResolution

end StatementNotions.EtaleCohomology
