import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.ModuleCategory
import Canon.Lemmas.Hadic.TensorCommute
import Canon.Lemmas.Links3.Hadic.TripleRMatrix
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalTensorPower
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.DrinfeldJimbo

/-!
# Universal R-matrices of the quantum group over formal power series

`Canon.FormalQuantumGroup.IsUniversalRMatrixFor` is about series over the tensor powers of a free
algebra, modulo the relations.  The second completed tensor power is the completed tensor square of
the quantum group, the triple completed tensor products embed in the third one, and there it says
what the official `Hadic.IsUniversalRMatrix` says.

## Main definitions and results

* `tensorPlace`: the legs of a completed tensor power, placed in those of another one.
* `isUniversalRMatrixFor_iff`: the two notions of a universal R-matrix agree.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries Canon Canon.FormalQuantumGroup

open scoped TensorProduct

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {m n : ℕ}

/-- The legs of a completed tensor power, placed in those of another one. -/
def tensorPlace (σ : Fin m ↪ Fin n) : TensorPower a d m →ₐ[k⟦X⟧] TensorPower a d n :=
  powerLift (fun i => tensorLeg a d (σ i)) fun _ _ hij =>
    commute_tensorLeg_of_ne (σ.injective.ne hij)

/-- The placement of a leg. -/
@[simp]
theorem tensorPlace_tensorLeg (σ : Fin m ↪ Fin n) (i : Fin m) (x : Canon.FormalQuantumGroup a d) :
    tensorPlace σ (tensorLeg a d i x) = tensorLeg a d (σ i) x :=
  powerLift_tensorLeg _ _ i x

/-- The placement of the class of a series. -/
theorem tensorPlace_tensorMk (σ : Fin m ↪ Fin n) (u : PowerSeries (⨂[k] _ : Fin m, Free I k)) :
    tensorPlace σ (tensorMk a d u) = tensorMk a d (mapAlgHom (placeLegs σ) u) := by
  refine DFunLike.congr_fun (seriesHom_ext
    (f := (tensorPlace σ).toRingHom.comp (tensorMk a d).toRingHom)
    (g := (tensorMk a d).toRingHom.comp (mapAlgHom (placeLegs σ)).toRingHom) ?_ ?_
      (fun c => ?_) fun i u => ?_) u
  · simp [tensorMk_X]
  · simp [mapAlgHom_apply, tensorMk_X]
  · simp [mapAlgHom_apply, tensorMk_C_algebraMap]
  · change tensorPlace σ (tensorLeg a d i (mk a d u)) =
      tensorMk a d (mapAlgHom (placeLegs σ) (legSeries i u))
    rw [HAdic.mapAlgHom_placeLegs_legSeries, tensorPlace, powerLift_tensorLeg, tensorLeg_mk]

/-- A leg commutes with what is placed in the others. -/
theorem commute_tensorPlace (σ : Fin m ↪ Fin n) {l : Fin n} (hl : ∀ i, σ i ≠ l)
    (x : TensorPower a d m) (y : Canon.FormalQuantumGroup a d) :
    Commute (tensorPlace σ x) (tensorLeg a d l y) := by
  obtain ⟨u, rfl⟩ := tensorMk_surjective x
  obtain ⟨v, rfl⟩ := mk_surjective y
  rw [tensorPlace_tensorMk, tensorLeg_mk]
  refine (HAdic.commute_of_coeff fun p q => ?_).map (tensorMk a d)
  rw [legSeries, mapAlgHom_apply, mapAlgHom_apply, coeff_map, coeff_map]
  exact commute_placeLegs_single hl _ _

/-! ### A comultiplication in one of two legs -/

omit [Algebra ℚ k] in
/-- The extension of the inclusion of the constant series. -/
theorem extend_constSeries {A : Type*} [Ring A] [Algebra k A] (u : PowerSeries A) :
    HAdic.extend (constSeries k A) u = u := by
  have h := HAdic.extend_constSeries_comp (AlgHom.id k A) u
  rw [AlgHom.comp_id] at h
  rw [h]
  ext m
  simp [mapAlgHom_apply]

section

variable (Δ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] TensorPower a d 2)

/-- The map `Δ ⊗ id` between the completed tensor powers. -/
def firstHom : TensorPower a d 2 →ₐ[k⟦X⟧] TensorPower a d 3 :=
  powerLift ![(tensorPlace ⟨![(0 : Fin 3), 1], by decide⟩).comp Δ, tensorLeg a d 2]
    fun i j h x y => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact commute_tensorPlace _ (by decide) _ _
      · exact (commute_tensorPlace _ (by decide) _ _).symm
      · exact absurd rfl h

/-- The map `id ⊗ Δ` between the completed tensor powers. -/
def secondHom : TensorPower a d 2 →ₐ[k⟦X⟧] TensorPower a d 3 :=
  powerLift ![tensorLeg a d 0, (tensorPlace ⟨![(1 : Fin 3), 2], by decide⟩).comp Δ]
    fun i j h x y => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact (commute_tensorPlace _ (by decide) _ _).symm
      · exact commute_tensorPlace _ (by decide) _ _
      · exact absurd rfl h

end

variable {Δ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] TensorPower a d 2}
  {Δ₀ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k)}

/-- A map out of the second completed tensor power, on the class of a series. -/
theorem map_tensorMk_eq {f : TensorPower a d 2 →ₐ[k⟦X⟧] TensorPower a d 3}
    {g : (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin 3, Free I k)}
    (h : ∀ i u, f (tensorLeg a d i (mk a d u)) = tensorMk a d (HAdic.extend (g.comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => Free I k) i)) u))
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    f (tensorMk a d u) = tensorMk a d (HAdic.extend g u) := by
  refine DFunLike.congr_fun (seriesHom_ext (f := f.toRingHom.comp (tensorMk a d).toRingHom)
    (g := (tensorMk a d).toRingHom.comp (HAdic.extend g).toRingHom) ?_ ?_ (fun c => ?_)
      fun i u => ?_) u
  · simp [tensorMk_X]
  · simp [HAdic.extend_X, tensorMk_X]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, HAdic.extend_apply_C,
      tensorMk_C_algebraMap, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply k k⟦X⟧ (TensorPower a d 3) c).symm
  · exact (h i u).trans (congrArg (tensorMk a d) (HAdic.extend_map_right _ _ _).symm)

section

variable (hΔ : ∀ u, Δ (mk a d u) = tensorMk a d (HAdic.extend Δ₀ u))

include hΔ

/-- The map `Δ ⊗ id` on the class of a series. -/
theorem firstHom_tensorMk (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    firstHom Δ (tensorMk a d u) = tensorMk a d (HAdic.extend (comulFirst Δ₀) u) := by
  refine map_tensorMk_eq (fun i u => ?_) u
  rw [firstHom, powerLift_tensorLeg]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [comulFirst_comp_zero, HAdic.extend_map_left, ← tensorPlace_tensorMk, ← hΔ]
    rfl
  · simp only [Fin.mk_one]
    rw [comulFirst_comp_one, legSeries, HAdic.extend_map_left, extend_constSeries]
    rfl

/-- The map `id ⊗ Δ` on the class of a series. -/
theorem secondHom_tensorMk (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    secondHom Δ (tensorMk a d u) = tensorMk a d (HAdic.extend (comulSecond Δ₀) u) := by
  refine map_tensorMk_eq (fun i u => ?_) u
  rw [secondHom, powerLift_tensorLeg]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [comulSecond_comp_zero, legSeries, HAdic.extend_map_left, extend_constSeries]
    rfl
  · simp only [Fin.mk_one]
    rw [comulSecond_comp_one, HAdic.extend_map_left, ← tensorPlace_tensorMk, ← hΔ]
    rfl

end

/-! ### The completed tensor square -/

/-- Three commuting maps out of the quantum group extend to the third completed tensor power. -/
theorem exists_tripleLift {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (f₀ f₁ f₂ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] B) (h₀₁ : ∀ x y, Commute (f₀ x) (f₁ y))
    (h₀₂ : ∀ x y, Commute (f₀ x) (f₂ y)) (h₁₂ : ∀ x y, Commute (f₁ x) (f₂ y)) :
    ∃ F : TensorPower a d 3 →ₐ[k⟦X⟧] B, ∀ x, F (tensorLeg a d 0 x) = f₀ x ∧
      F (tensorLeg a d 1 x) = f₁ x ∧ F (tensorLeg a d 2 x) = f₂ x := by
  have h : ∀ i j, i ≠ j → ∀ x y, Commute (![f₀, f₁, f₂] i x) (![f₀, f₁, f₂] j y) := by
    intro i j hij x y
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h₀₁ x y, h₀₂ x y, (h₀₁ y x).symm, absurd rfl hij, h₁₂ x y,
      (h₀₂ y x).symm, (h₁₂ y x).symm, absurd rfl hij]
  exact ⟨powerLift ![f₀, f₁, f₂] h, fun x => ⟨powerLift_tensorLeg _ h 0 x,
    powerLift_tensorLeg _ h 1 x, powerLift_tensorLeg _ h 2 x⟩⟩

/-- A pair of legs on the completed tensor square. -/
def pairHom (σ : Fin 2 ↪ Fin n) : Hadic.completedTensor k (Canon.FormalQuantumGroup a d)
    (Canon.FormalQuantumGroup a d) →ₐ[k⟦X⟧] TensorPower a d n :=
  (tensorPlace σ).comp (square a d).toAlgHom

/-- The values of a pair of legs on the two factors. -/
theorem pairHom_inl_inr (σ : Fin 2 ↪ Fin n) (x : Canon.FormalQuantumGroup a d) :
    pairHom σ (Hadic.inl k _ _ x) = tensorLeg a d (σ 0) x ∧
      pairHom σ (Hadic.inr k _ _ x) = tensorLeg a d (σ 1) x :=
  ⟨(congrArg (tensorPlace σ) (square_inl x)).trans (tensorPlace_tensorLeg σ 0 x),
    (congrArg (tensorPlace σ) (square_inr x)).trans (tensorPlace_tensorLeg σ 1 x)⟩

variable (Δ)

/-- A pair of legs of a comultiplication. -/
private theorem pairHom_symm (σ : Fin 2 ↪ Fin n) (x : Canon.FormalQuantumGroup a d) :
    pairHom σ (((square a d).symm.toAlgHom.comp Δ) x) = tensorPlace σ (Δ x) :=
  congrArg (tensorPlace σ) ((square a d).apply_symm_apply (Δ x))

/-- The values of `Δ ⊗ id` on the two factors. -/
private theorem firstHom_square (x : Canon.FormalQuantumGroup a d) :
    ((firstHom Δ).comp (square a d).toAlgHom) (Hadic.inl k _ _ x) =
        pairHom ⟨![(0 : Fin 3), 1], by decide⟩ (((square a d).symm.toAlgHom.comp Δ) x) ∧
      ((firstHom Δ).comp (square a d).toAlgHom) (Hadic.inr k _ _ x) = tensorLeg a d 2 x := by
  rw [pairHom_symm]
  exact ⟨(congrArg (firstHom Δ) (square_inl x)).trans (powerLift_tensorLeg _ _ 0 x),
    (congrArg (firstHom Δ) (square_inr x)).trans (powerLift_tensorLeg _ _ 1 x)⟩

/-- The values of `id ⊗ Δ` on the two factors. -/
private theorem secondHom_square (x : Canon.FormalQuantumGroup a d) :
    ((secondHom Δ).comp (square a d).toAlgHom) (Hadic.inl k _ _ x) = tensorLeg a d 0 x ∧
      ((secondHom Δ).comp (square a d).toAlgHom) (Hadic.inr k _ _ x) =
        pairHom ⟨![(1 : Fin 3), 2], by decide⟩ (((square a d).symm.toAlgHom.comp Δ) x) := by
  rw [pairHom_symm]
  exact ⟨(congrArg (secondHom Δ) (square_inl x)).trans (powerLift_tensorLeg _ _ 0 x),
    (congrArg (secondHom Δ) (square_inr x)).trans (powerLift_tensorLeg _ _ 1 x)⟩

/-- Universal R-matrices of the completed tensor square, in the completed tensor powers. -/
private theorem isUniversalRMatrix_iff_square (R : Hadic.completedTensor k
    (Canon.FormalQuantumGroup a d) (Canon.FormalQuantumGroup a d)) :
    Hadic.IsUniversalRMatrix k ((square a d).symm.toAlgHom.comp Δ) R ↔ IsUnit R ∧
      (∀ x, R * ((square a d).symm.toAlgHom.comp Δ) x =
        Hadic.completedTensorComm k (Canon.FormalQuantumGroup a d) (Canon.FormalQuantumGroup a d)
          (((square a d).symm.toAlgHom.comp Δ) x) * R) ∧
      ((firstHom Δ).comp (square a d).toAlgHom) R = pairHom ⟨![(0 : Fin 3), 2], by decide⟩ R *
        pairHom ⟨![(1 : Fin 3), 2], by decide⟩ R ∧
      ((secondHom Δ).comp (square a d).toAlgHom) R = pairHom ⟨![(0 : Fin 3), 2], by decide⟩ R *
        pairHom ⟨![(0 : Fin 3), 1], by decide⟩ R :=
  Hadic.isUniversalRMatrix_iff_of_legs (A := Canon.FormalQuantumGroup a d) (T := TensorPower a d 3)
    (ℓ₀ := tensorLeg a d 0) (ℓ₁ := tensorLeg a d 1) (ℓ₂ := tensorLeg a d 2)
    (P₀₁ := pairHom ⟨![(0 : Fin 3), 1], by decide⟩)
    (P₀₂ := pairHom ⟨![(0 : Fin 3), 2], by decide⟩) (P₁₂ := pairHom ⟨![(1 : Fin 3), 2], by decide⟩)
    (G₁ := (firstHom Δ).comp (square a d).toAlgHom)
    (G₂ := (secondHom Δ).comp (square a d).toAlgHom) (Δ := (square a d).symm.toAlgHom.comp Δ)
    (fun _ => exists_tripleLift) (pairHom_inl_inr ⟨![(0 : Fin 3), 1], by decide⟩)
    (pairHom_inl_inr ⟨![(0 : Fin 3), 2], by decide⟩)
    (pairHom_inl_inr ⟨![(1 : Fin 3), 2], by decide⟩)
    (fun _ _ => commute_tensorPlace _ (by decide) _ _)
    (fun _ _ => (commute_tensorPlace _ (by decide) _ _).symm)
    (firstHom_square Δ) (secondHom_square Δ) R

/-! ### Universal R-matrices -/

/-- The exchange of the two factors is that of the two legs. -/
theorem square_completedTensorComm (z : Hadic.completedTensor k (Canon.FormalQuantumGroup a d)
    (Canon.FormalQuantumGroup a d)) :
    square a d (Hadic.completedTensorComm k (Canon.FormalQuantumGroup a d)
      (Canon.FormalQuantumGroup a d) z) = pairHom ⟨![(1 : Fin 2), 0], by decide⟩ z :=
  DFunLike.congr_fun (f := (square a d).toAlgHom.comp (Hadic.completedTensorComm k
      (Canon.FormalQuantumGroup a d) (Canon.FormalQuantumGroup a d)))
    (g := pairHom ⟨![(1 : Fin 2), 0], by decide⟩)
    (Hadic.completedTensor_algHom_ext k
      (fun x => (congrArg (square a d) (Hadic.completedTensorComm_tmul k x 1)).trans
        ((square_inr x).trans (pairHom_inl_inr ⟨![(1 : Fin 2), 0], by decide⟩ x).1.symm))
      fun x => (congrArg (square a d) (Hadic.completedTensorComm_tmul k 1 x)).trans
        ((square_inl x).trans (pairHom_inl_inr ⟨![(1 : Fin 2), 0], by decide⟩ x).2.symm)) z

/-- A universal R-matrix of the completed tensor square, in the completed tensor powers. -/
theorem isUniversalRMatrix_iff (R : TensorPower a d 2) :
    Hadic.IsUniversalRMatrix k ((square a d).symm.toAlgHom.comp Δ) ((square a d).symm R) ↔
      IsUnit R ∧ (∀ x, R * Δ x = tensorPlace ⟨![(1 : Fin 2), 0], by decide⟩ (Δ x) * R) ∧
        firstHom Δ R = tensorPlace ⟨![(0 : Fin 3), 2], by decide⟩ R *
          tensorPlace ⟨![(1 : Fin 3), 2], by decide⟩ R ∧
        secondHom Δ R = tensorPlace ⟨![(0 : Fin 3), 2], by decide⟩ R *
          tensorPlace ⟨![(0 : Fin 3), 1], by decide⟩ R := by
  obtain ⟨z, rfl⟩ := (square a d).surjective R
  rw [AlgEquiv.symm_apply_apply]
  refine (isUniversalRMatrix_iff_square Δ z).trans (and_congr ?_ (and_congr ?_ Iff.rfl))
  · exact ⟨fun h => h.map (square a d), fun h => by simpa using h.map (square a d).symm⟩
  · refine forall_congr' fun x => ?_
    rw [← (square a d).injective.eq_iff, map_mul, map_mul, square_completedTensorComm, pairHom_symm]
    exact Iff.of_eq (congrArg (fun y => square a d z * y = _)
      ((square a d).apply_symm_apply (Δ x)))

section

variable {Δ} (hΔ : ∀ u, Δ (mk a d u) = tensorMk a d (HAdic.extend Δ₀ u))

include hΔ

/-- The first hexagon rule, on the class of a series. -/
theorem firstHom_eq_iff (R : TensorPower a d 2) :
    firstHom Δ R = tensorPlace ⟨![(0 : Fin 3), 2], by decide⟩ R *
        tensorPlace ⟨![(1 : Fin 3), 2], by decide⟩ R ↔
      ∀ r, tensorMk a d r = R → tensorMk a d (HAdic.extend (comulFirst Δ₀) r) =
        tensorMk a d (HAdic.leg13 r) * tensorMk a d (HAdic.leg23 r) := by
  have h : ∀ r, firstHom Δ (tensorMk a d r) =
      tensorPlace ⟨![(0 : Fin 3), 2], by decide⟩ (tensorMk a d r) *
        tensorPlace ⟨![(1 : Fin 3), 2], by decide⟩ (tensorMk a d r) ↔
      tensorMk a d (HAdic.extend (comulFirst Δ₀) r) =
        tensorMk a d (HAdic.leg13 r) * tensorMk a d (HAdic.leg23 r) := fun r => by
    rw [firstHom_tensorMk hΔ, tensorPlace_tensorMk, tensorPlace_tensorMk]
    rfl
  obtain ⟨r, rfl⟩ := tensorMk_surjective R
  exact ⟨fun hr s hs => (h s).1 (hs ▸ hr), fun hr => (h r).2 (hr r rfl)⟩

/-- The second hexagon rule, on the class of a series. -/
theorem secondHom_eq_iff (R : TensorPower a d 2) :
    secondHom Δ R = tensorPlace ⟨![(0 : Fin 3), 2], by decide⟩ R *
        tensorPlace ⟨![(0 : Fin 3), 1], by decide⟩ R ↔
      ∀ r, tensorMk a d r = R → tensorMk a d (HAdic.extend (comulSecond Δ₀) r) =
        tensorMk a d (HAdic.leg13 r) * tensorMk a d (HAdic.leg12 r) := by
  have h : ∀ r, secondHom Δ (tensorMk a d r) =
      tensorPlace ⟨![(0 : Fin 3), 2], by decide⟩ (tensorMk a d r) *
        tensorPlace ⟨![(0 : Fin 3), 1], by decide⟩ (tensorMk a d r) ↔
      tensorMk a d (HAdic.extend (comulSecond Δ₀) r) =
        tensorMk a d (HAdic.leg13 r) * tensorMk a d (HAdic.leg12 r) := fun r => by
    rw [secondHom_tensorMk hΔ, tensorPlace_tensorMk, tensorPlace_tensorMk]
    rfl
  obtain ⟨r, rfl⟩ := tensorMk_surjective R
  exact ⟨fun hr s hs => (h s).1 (hs ▸ hr), fun hr => (h r).2 (hr r rfl)⟩

/-- The exchange of the comultiplication and its opposite, on the class of a series. -/
theorem mul_comul_iff (R : TensorPower a d 2) :
    (∀ x, R * Δ x = tensorPlace ⟨![(1 : Fin 2), 0], by decide⟩ (Δ x) * R) ↔
      ∀ u : PowerSeries (Free I k), tensorMk a d (HAdic.flip (HAdic.extend Δ₀ u)) * R =
        R * tensorMk a d (HAdic.extend Δ₀ u) := by
  refine mk_surjective.forall.trans (forall_congr' fun u => ?_)
  rw [hΔ, tensorPlace_tensorMk]
  exact eq_comm

end

/-- **Universal R-matrices.**  For a comultiplication `Δ` given on the symbols by `Δ₀`, the two
notions of a universal R-matrix agree, in the completed tensor square. -/
theorem isUniversalRMatrixFor_iff (R : TensorPower a d 2) :
    IsUniversalRMatrixFor a d Δ₀ R Δ ↔ (∀ u, Δ (mk a d u) = tensorMk a d (HAdic.extend Δ₀ u)) ∧
      Hadic.IsUniversalRMatrix k ((square a d).symm.toAlgHom.comp Δ) ((square a d).symm R) := by
  rw [isUniversalRMatrix_iff]
  constructor
  · intro h
    exact ⟨h.comul_mk, h.isUnit, (mul_comul_iff h.comul_mk R).2 h.flip_comul_mul,
      (firstHom_eq_iff h.comul_mk R).2 h.comul_first,
      (secondHom_eq_iff h.comul_mk R).2 h.comul_second⟩
  · rintro ⟨hΔ, h₁, h₂, h₃, h₄⟩
    exact ⟨hΔ, h₁, (mul_comul_iff hΔ R).1 h₂, (firstHom_eq_iff hΔ R).1 h₃,
      (secondHom_eq_iff hΔ R).1 h₄⟩

end Published3.Links.FormalQuantumGroup
