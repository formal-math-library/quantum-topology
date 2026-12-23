import Canon.Lemmas.Soergel.MinimalEquiv
import Canon.Published3.Soergel.CrossingAbsorption

/-!
# The absorption of a crossing

Some proofs cancel a summand of `(B_i → R(1)) ⊗ B_i ⊗ Y`, for any complex `Y`, by the deformation
retraction `Soergel.BimoduleComplex.absorb`, written out on pairs and triples of elements.
Officially `(B_i → R(1)) ⊗ B_i` is homotopy equivalent to `B_i(-1)`.  Tensored with `Y` and shifted,
the official homotopy equivalence is the retraction of the proofs.

## Main results

* `Published3.Links.Absorption.exists_equiv_absorb`: the isomorphisms that identify the two.
-/

noncomputable section

open scoped TensorProduct
open Soergel BimoduleComplex Published3.CrossingAbsorption

namespace Published3.Links.Absorption

variable {k : Type} [CommRing k] {n : ℕ} {M N P X Y : BimoduleComplex k n}

/-- The linear equivalence `e` is an isomorphism of complexes of graded bimodules. -/
structure IsIso (M N : BimoduleComplex k n) (e : M.carrier ≃ₗ[k] N.carrier) : Prop where
  isBimodHom : IsBimodHom M N 0 0 e.toLinearMap
  d : ∀ m, e (M.d m) = N.d (e m)

namespace IsIso

/-- Isomorphisms can be composed. -/
theorem trans {e : M.carrier ≃ₗ[k] N.carrier} {e' : N.carrier ≃ₗ[k] P.carrier} (h : IsIso M N e)
    (h' : IsIso N P e') : IsIso M P (e.trans e') :=
  ⟨(h'.isBimodHom.comp h.isBimodHom).congr_deg (by simp) (by simp), fun m => by simp [h.d, h'.d]⟩

/-- Isomorphisms can be inverted. -/
theorem symm {e : M.carrier ≃ₗ[k] N.carrier} (h : IsIso M N e) : IsIso N M e.symm :=
  ⟨IsBimodHom.symm e h.isBimodHom, fun m => by
    rw [LinearEquiv.symm_apply_eq, h.d, LinearEquiv.apply_symm_apply]⟩

/-- Isomorphisms can be shifted. -/
theorem shift {e : M.carrier ≃ₗ[k] N.carrier} (h : IsIso M N e) (a b : ℤ) :
    IsIso (M.shift a b) (N.shift a b) (shiftEquiv e a b) :=
  ⟨shiftEquiv_isBimodHom a b e h.isBimodHom, shiftEquiv_d a b e h.d⟩

end IsIso

/-- The equivalence of tensor products that an equivalence of the second factors gives. -/
def tensorCongr (P : BimoduleComplex k n) {e : X.carrier ≃ₗ[k] Y.carrier} (h : IsIso X Y e) :
    (P.tensor X).carrier ≃ₗ[k] (P.tensor Y).carrier :=
  LinearEquiv.ofLinearMap
    (tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) h.isBimodHom.xl)
    (tensorMap LinearMap.id e.symm.toLinearMap (fun _ _ => rfl) h.symm.isBimodHom.xl)
    (tensor_ext P Y fun p y => by simp) (tensor_ext P X fun p x => by simp)

/-- Tensoring with a complex respects isomorphisms. -/
theorem isIso_tensorCongr (P : BimoduleComplex k n) {e : X.carrier ≃ₗ[k] Y.carrier}
    (h : IsIso X Y e) : IsIso (P.tensor X) (P.tensor Y) (tensorCongr P h) := by
  refine ⟨((IsBimodHom.id P).tensorMap h.isBimodHom).congr_deg (by simp) (by simp), fun t => ?_⟩
  change tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) h.isBimodHom.xl _ =
    (P.tensor Y).d (tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) h.isBimodHom.xl t)
  induction t using tensor_induction with
  | tmul p x => simp [tensor_d_tmul, h.d]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (i : Fin (n - 1)) (X Y)

/-- The model of `B_i ⊗ X` is isomorphic to it. -/
theorem isIso_soergelTensorEquiv : IsIso (Bfun (lo n i) (hi n i) X) ((soergel k n i).tensor X)
    (soergelTensorEquiv i X) :=
  ⟨soergelTensorEquiv_isBimodHom i X, soergelTensorEquiv_d i X⟩

/-- The isomorphism of `(B_i → R(1)) ⊗ X` with its model. -/
def toFp : ((positiveEH k n i).tensor X).carrier ≃ₗ[k] (Fp (lo n i) (hi n i) X).carrier :=
  (coneTensorEquiv _ _ X _ _ _).trans (coneTwistEquiv _ _ _ (fpMap (lo n i) (hi n i) X)
    (soergelTensorEquiv i X).symm (shiftRegularTensorEquiv X (-1) 1))

/-- The isomorphism with the model on the term `B_i ⊗ X`. -/
theorem toFp_fromBimodule (b : (soergel k n i).carrier) (x : X.carrier) :
    toFp X i (tmul _ _ (fromBimodule k n i b) x) =
      ((soergelTensorEquiv i X).symm (tmul _ _ b x), (0 : X.carrier)) := by
  refine Prod.ext (add_zero _) ((zero_add _).trans ?_)
  change lact X (ofPoly.symm 0) x = 0
  rw [map_zero, map_zero, LinearMap.zero_apply]

/-- The isomorphism with the model on the term `R(1) ⊗ X`. -/
theorem toFp_fromRing (f : MvPolynomial (Fin n) k) (x : X.carrier) :
    toFp X i (tmul _ _ (fromRing k n i (ofPoly f)) x) =
      ((0 : (Bfun (lo n i) (hi n i) X).carrier), lact X f x) := by
  refine Prod.ext ((add_zero _).trans ?_) (zero_add _)
  change (soergelTensorEquiv i X).symm (tmul _ _ 0 x) = 0
  rw [zero_tmul, map_zero]

/-- The isomorphism with the model is one of complexes of graded bimodules. -/
theorem isIso_toFp : IsIso ((positiveEH k n i).tensor X) (Fp (lo n i) (hi n i) X) (toFp X i) := by
  refine IsIso.trans
    ⟨coneTensorEquiv_isBimodHom _ _ X _ _ _, coneTensorEquiv_d _ _ X _ _ _⟩
    ⟨coneTwistEquiv_isBimodHom _ _ _ _ _ _ (isIso_soergelTensorEquiv X i).symm.isBimodHom
      (shiftRegularTensorEquiv_isBimodHom X (-1) 1), coneTwistEquiv_d _ _ _ _ _ _
        (isIso_soergelTensorEquiv X i).symm.d (shiftRegularTensorEquiv_d X (-1) 1) fun m => ?_⟩
  obtain ⟨u, rfl⟩ := (soergelTensorEquiv i X).surjective m
  have h (f : MvPolynomial (Fin n) k) (x : X.carrier) :
      lact X (mulMap k n i (f ⊗ₜ 1)) x = lact X f x := by
    rw [mulMap_tmul, mul_one]
  rw [LinearEquiv.symm_apply_apply, soergelTensorEquiv_apply, map_add, map_add]
  refine (congrArg₂ (· + ·) ((h _ _).trans ?_) ((h _ _).trans ?_)).symm
  · rw [map_one]; rfl
  · rw [lact, polyAct_X]; rfl

/-- The isomorphism of `(B_i → R(1)) ⊗ B_i ⊗ Y`, shifted, with the model of the proofs. -/
def toFh : ((((positiveEH k n i).tensor (soergel k n i)).tensor Y).shift 1 (-1)).carrier ≃ₗ[k]
    (Fh (lo n i) (hi n i) (Bfun (lo n i) (hi n i) Y)).carrier :=
  (shiftEquiv ((assocEquiv _ _ Y).trans ((tensorCongr _ (isIso_soergelTensorEquiv Y i).symm).trans
    (toFp _ i))) 1 (-1)).trans (fhEquiv (lo n i) (hi n i) _)

/-- The isomorphism with the model of the proofs is one of complexes of graded bimodules. -/
theorem isIso_toFh : IsIso ((((positiveEH k n i).tensor (soergel k n i)).tensor Y).shift 1 (-1))
    (Fh (lo n i) (hi n i) (Bfun (lo n i) (hi n i) Y)) (toFh Y i) :=
  IsIso.trans (IsIso.shift (IsIso.trans ⟨assocEquiv_isBimodHom _ _ Y, assocEquiv_d _ _ Y⟩
    ((isIso_tensorCongr _ (isIso_soergelTensorEquiv Y i).symm).trans (isIso_toFp _ i))) 1 (-1))
      ⟨fhEquiv_isBimodHom _ _ _, fhEquiv_d _ _ _⟩

/-- The isomorphism on the term `B_i ⊗ B_i`. -/
theorem toFh_fromBimodule (b b' : (soergel k n i).carrier) (y : Y.carrier) :
    toFh Y i ((unshift _ _ _).symm (tmul _ _ (tmul _ _ (fromBimodule k n i b) b') y)) =
      (-(soergelTensorEquiv i _).symm (tmul _ _ b ((soergelTensorEquiv i Y).symm (tmul _ _ b' y))),
        (0 : (Bfun (lo n i) (hi n i) Y).carrier)) :=
  congrArg (fhEquiv (lo n i) (hi n i) (Bfun (lo n i) (hi n i) Y)) (toFp_fromBimodule _ i b _)

/-- The isomorphism on the term `R(1) ⊗ B_i`. -/
theorem toFh_fromRing (b : (soergel k n i).carrier) (y : Y.carrier) :
    toFh Y i ((unshift _ _ _).symm (tmul _ _ (tmul _ _ (fromRing k n i (ofPoly 1)) b) y)) =
      ((0 : (Bfun (lo n i) (hi n i) (Bfun (lo n i) (hi n i) Y)).carrier),
        (soergelTensorEquiv i Y).symm (tmul _ _ b y)) := by
  refine (congrArg (fhEquiv (lo n i) (hi n i) (Bfun (lo n i) (hi n i) Y))
    (toFp_fromRing _ i 1 _)).trans (Prod.ext neg_zero ?_)
  rw [map_one]
  rfl

/-- Two shifts of the model of `B_i ⊗ Y` are one shift of `Y`. -/
theorem isIso_refl : IsIso (((Bfun (lo n i) (hi n i) Y).shift 1 0).shift 1 (-1))
    (Bfun (lo n i) (hi n i) (Y.shift 2 (-1))) (LinearEquiv.refl k (Y.carrier × Y.carrier)) where
  isBimodHom :=
    { xl := fun _ _ => rfl
      xr := fun _ _ => rfl
      mem := fun p q m hm => by
        have h1 : m.1 ∈ Y.piece (p - 1 - 1 + 1) (q - -1 - 0) := hm.1
        have h2 : m.2 ∈ Y.piece (p - 1 - 1 - 1) (q - -1 - 0) := hm.2
        rw [show p - 1 - 1 + 1 = p + 0 + 1 - 2 by ring, show q - -1 - 0 = q + 0 - -1 by ring] at h1
        rw [show p - 1 - 1 - 1 = p + 0 - 1 - 2 by ring, show q - -1 - 0 = q + 0 - -1 by ring] at h2
        exact ⟨h1, h2⟩ }
  d m := by
    refine Prod.ext ?_ ?_
    · change (((-1 : ℤ).negOnePow : ℤ) : k) • (((0 : ℤ).negOnePow : ℤ) : k) • Y.d m.1 =
        (((-1 : ℤ).negOnePow : ℤ) : k) • Y.d m.1
      simp
    · change (((-1 : ℤ).negOnePow : ℤ) : k) • (((0 : ℤ).negOnePow : ℤ) : k) • Y.d m.2 =
        (((-1 : ℤ).negOnePow : ℤ) : k) • Y.d m.2
      simp

/-- The isomorphism of `B_i(-1) ⊗ Y`, shifted, with the model of the proofs. -/
def toBfun : ((((soergel k n i).shift 1 0).tensor Y).shift 1 (-1)).carrier ≃ₗ[k]
    (Bfun (lo n i) (hi n i) (Y.shift 2 (-1))).carrier :=
  (shiftEquiv ((shiftTensorEquiv (soergel k n i) Y 1 0).trans
    (shiftEquiv (soergelTensorEquiv i Y).symm 1 0)) 1 (-1)).trans
      (LinearEquiv.refl k (Y.carrier × Y.carrier))

/-- The isomorphism with the model of the proofs is one of complexes of graded bimodules. -/
theorem isIso_toBfun : IsIso ((((soergel k n i).shift 1 0).tensor Y).shift 1 (-1))
    (Bfun (lo n i) (hi n i) (Y.shift 2 (-1))) (toBfun Y i) :=
  (IsIso.shift (IsIso.trans ⟨shiftTensorEquiv_isBimodHom _ Y 1 0, shiftTensorEquiv_d _ Y 1 0⟩
    ((isIso_soergelTensorEquiv Y i).symm.shift 1 0)) 1 (-1)).trans (isIso_refl Y i)

/-- The isomorphism on pure tensors. -/
theorem toBfun_tmul (b : (soergel k n i).carrier) (y : Y.carrier) :
    toBfun Y i ((unshift _ _ _).symm (tmul _ _ ((unshift _ _ _).symm b) y)) =
      (soergelTensorEquiv i Y).symm (tmul _ _ b y) :=
  rfl

/-- The basis `1`, `x` of the polynomials over the invariant ones. -/
def elt : Fin 2 → MvPolynomial (Fin n) k := ![1, MvPolynomial.X (lo n i)]

/-- The two coordinates of the model of `B_i ⊗ X`. -/
def coord : Fin 2 → X.carrier →ₗ[k] (Bfun (lo n i) (hi n i) X).carrier := ![Bfun.inl, Bfun.inr]

/-- The coordinates of `(1 ⊗ 1) ⊗ x` and `(x ⊗ 1) ⊗ x`. -/
theorem soergelTensorEquiv_symm_elt (s : Fin 2) (x : X.carrier) :
    (soergelTensorEquiv i X).symm (tmul _ _ (soergelMk k n i (elt i s) 1) x) = coord X i s x := by
  rw [LinearEquiv.symm_apply_eq, soergelTensorEquiv_apply]
  match s with
  | 0 => exact ((congrArg _ (tmul_zero _ _ _)).trans (add_zero _)).symm
  | 1 => exact ((congrArg (· + _) (tmul_zero _ _ _)).trans (zero_add _)).symm

variable {X Y i}

/-- Two linear maps on the model of `B_i ⊗ X` agree if they do so on both coordinates. -/
theorem coord_ext {V : Type*} [AddCommGroup V] [Module k V]
    {F G : (Bfun (lo n i) (hi n i) X).carrier →ₗ[k] V}
    (h : ∀ s x, F (coord X i s x) = G (coord X i s x)) : F = G :=
  LinearMap.prod_ext (LinearMap.ext (h 0)) (LinearMap.ext (h 1))

variable (Y i)

/-- The element `(b ⊗ b') ⊗ y` of `(B_i → R(1)) ⊗ B_i ⊗ Y`, for `b` and `b'` among `1 ⊗ 1` and
`x ⊗ 1`. -/
def gen (s t : Fin 2) (y : Y.carrier) :
    ((((positiveEH k n i).tensor (soergel k n i)).tensor Y).shift 1 (-1)).carrier :=
  (unshift _ _ _).symm (tmul _ _ (tmul _ _ (fromBimodule k n i (soergelMk k n i (elt i s) 1))
    (soergelMk k n i (elt i t) 1)) y)

/-- The element `(1 ⊗ b) ⊗ y` of `(B_i → R(1)) ⊗ B_i ⊗ Y`, for `b` among `1 ⊗ 1` and `x ⊗ 1`. -/
def genRing (s : Fin 2) (y : Y.carrier) :
    ((((positiveEH k n i).tensor (soergel k n i)).tensor Y).shift 1 (-1)).carrier :=
  (unshift _ _ _).symm (tmul _ _ (tmul _ _ (fromRing k n i (ofPoly 1))
    (soergelMk k n i (elt i s) 1)) y)

/-- The coordinates of `(b ⊗ b') ⊗ y`. -/
theorem toFh_gen (s t : Fin 2) (y : Y.carrier) : toFh Y i (gen Y i s t y) =
    (coord _ i s (coord Y i t (-y)), (0 : (Bfun (lo n i) (hi n i) Y).carrier)) := by
  rw [gen, toFh_fromBimodule, soergelTensorEquiv_symm_elt, soergelTensorEquiv_symm_elt, map_neg,
    map_neg]

/-- The coordinates of `(1 ⊗ b) ⊗ y`. -/
theorem toFh_genRing (s : Fin 2) (y : Y.carrier) : toFh Y i (genRing Y i s y) =
    ((0 : (Bfun (lo n i) (hi n i) (Bfun (lo n i) (hi n i) Y)).carrier), coord Y i s y) := by
  rw [genRing, toFh_fromRing, soergelTensorEquiv_symm_elt]

variable {Y i}

/-- Two linear maps on `(B_i → R(1)) ⊗ B_i ⊗ Y` agree if they do so on the elements `(b ⊗ b') ⊗ y`
and `(1 ⊗ b) ⊗ y`. -/
theorem gen_ext {V : Type*} [AddCommGroup V] [Module k V]
    {F G : ((((positiveEH k n i).tensor (soergel k n i)).tensor Y).shift 1 (-1)).carrier →ₗ[k] V}
    (h : ∀ s t y, F (gen Y i s t y) = G (gen Y i s t y))
    (h' : ∀ s y, F (genRing Y i s y) = G (genRing Y i s y)) : F = G := by
  have e s t y : (toFh Y i).symm (coord _ i s (coord Y i t y),
      (0 : (Bfun (lo n i) (hi n i) Y).carrier)) = gen Y i s t (-y) :=
    (toFh Y i).symm_apply_eq.2 (by rw [toFh_gen, neg_neg]; rfl)
  have e' s y := (toFh Y i).symm_apply_eq.2 (toFh_genRing Y i s y).symm
  refine (LinearMap.cancel_right (toFh Y i).symm.surjective).1 (LinearMap.prod_ext
    (LinearMap.prod_ext ?_ ?_) ?_)
  · exact coord_ext (X := Y) fun t y =>
      (congrArg F (e 0 t y)).trans ((h 0 t _).trans (congrArg G (e 0 t y)).symm)
  · exact coord_ext (X := Y) fun t y =>
      (congrArg F (e 1 t y)).trans ((h 1 t _).trans (congrArg G (e 1 t y)).symm)
  · exact coord_ext (X := Y) fun s y =>
      (congrArg F (e' s y)).trans ((h' s _).trans (congrArg G (e' s y)).symm)

variable (Y i)

/-- The official homotopy equivalence, tensored with `Y` and shifted as in the proofs. -/
def official : HtpyData ((((positiveEH k n i).tensor (soergel k n i)).tensor Y).shift 1 (-1))
    ((((soergel k n i).shift 1 0).tensor Y).shift 1 (-1)) :=
  ((crossingAbsorption k n i).tensorRight Y).shift 1 (-1)

/-- The projection in the proofs on the coordinates. -/
theorem rhoLin_coord (s t : Fin 2) (y : Y.carrier) :
    rhoLin Y (coord (Bfun (lo n i) (hi n i) Y) i s (coord Y i t (-y))) =
      coord Y i s ((![0, y] : Fin 2 → Y.carrier) t) :=
  match s, t with
  | 0, 0 | 1, 0 => Prod.ext neg_zero neg_zero
  | 0, 1 => Prod.ext (neg_neg y) neg_zero
  | 1, 1 => Prod.ext neg_zero (neg_neg y)

/-- The official projection on the coordinates. -/
theorem mergeMap_elt (s t : Fin 2) (y : Y.carrier) :
    (soergelTensorEquiv i Y).symm (tmul _ _ (mergeMap k n i (tmul _ _ (soergelMk k n i (elt i s) 1)
      (soergelMk k n i (elt i t) 1))) y) = coord Y i s ((![0, y] : Fin 2 → Y.carrier) t) := by
  rw [mergeMap_tmul, one_mul, mul_one]
  match t with
  | 0 =>
    change (soergelTensorEquiv i Y).symm (tmul _ _ (soergelMk k n i (elt i s)
      (demazure (lo n i) (hi n i) 1)) y) = coord Y i s 0
    rw [demazure_one (lo_ne_hi n i), map_zero, zero_tmul, map_zero, map_zero]
  | 1 =>
    change (soergelTensorEquiv i Y).symm (tmul _ _ (soergelMk k n i (elt i s)
      (demazure (lo n i) (hi n i) (MvPolynomial.X (lo n i)))) y) = coord Y i s y
    rw [demazure_X_left (lo_ne_hi n i), soergelTensorEquiv_symm_elt]

/-- The two projections agree. -/
theorem proj_toFh (t) : (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).proj (toFh Y i t) =
    toBfun Y i ((official Y i).f t) := by
  refine LinearMap.congr_fun (f := (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).proj ∘ₗ
    (toFh Y i).toLinearMap) (g := (toBfun Y i).toLinearMap ∘ₗ (official Y i).f)
      (gen_ext (fun s t y => ?_) fun s y => ?_) t
  · exact (congrArg (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).proj (toFh_gen Y i s t y)).trans
      ((rhoLin_coord Y i s t y).trans (mergeMap_elt Y i s t y).symm)
  · refine (congrArg (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).proj
      (toFh_genRing Y i s y)).trans ((map_zero (rhoLin Y)).trans ?_)
    change _ = (soergelTensorEquiv i Y).symm
      (tmul _ _ (mergeMap k n i (tmul _ _ 0 (soergelMk k n i (elt i s) 1))) y)
    rw [zero_tmul, map_zero, zero_tmul, map_zero]
    rfl

/-- The official homotopy on pure tensors. -/
theorem official_h (m : ((positiveEH k n i).tensor (soergel k n i)).carrier) (y : Y.carrier) :
    (official Y i).h ((unshift _ _ _).symm (tmul _ _ m y)) =
      (unshift _ _ _).symm (tmul _ _ (cancelMap k n i m) y) := by
  change (((-1 : ℤ).negOnePow : ℤ) : k) • (unshift _ _ _).symm (tmul _ _ (-cancelMap k n i m) y) = _
  simp [neg_tmul]

/-- The official homotopy vanishes on the term `B_i ⊗ B_i`. -/
theorem official_h_gen (s t : Fin 2) (y : Y.carrier) : (official Y i).h (gen Y i s t y) = 0 := by
  rw [gen, official_h]
  change (unshift _ _ _).symm (tmul _ _ (onFirst k n i _ (isBimodHom_fromBimodule k n i)
    (splitMap k n i (leftUnitInv _ (tmul _ _ 0 (soergelMk k n i (elt i t) 1))))) y) = 0
  rw [zero_tmul, map_zero, map_zero, map_zero, zero_tmul, map_zero]

/-- The official homotopy on the term `R(1) ⊗ B_i`. -/
theorem official_h_genRing (s : Fin 2) (y : Y.carrier) :
    (official Y i).h (genRing Y i s y) = gen Y i s 0 y := by
  rw [genRing, official_h]
  change (unshift _ _ _).symm (tmul _ _ (onFirst k n i _ (isBimodHom_fromBimodule k n i)
    (splitMap k n i (leftUnitInv _ (tmul _ _ (ofPoly 1) (soergelMk k n i (elt i s) 1))))) y) = _
  rw [leftUnitInv_tmul, map_one, Module.End.one_apply, splitMap_mk]
  rfl

/-- The two homotopies agree. -/
theorem h_toFh (t) : (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).h (toFh Y i t) =
    toFh Y i ((official Y i).h t) := by
  refine LinearMap.congr_fun (f := (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).h ∘ₗ
    (toFh Y i).toLinearMap) (g := (toFh Y i).toLinearMap ∘ₗ (official Y i).h)
      (gen_ext (fun s t y => ?_) fun s y => ?_) t
  · refine (congrArg (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).h (toFh_gen Y i s t y)).trans
      (Eq.trans ?_ (congrArg (toFh Y i) (official_h_gen Y i s t y)).symm)
    rw [map_zero]
    exact (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).h_incl 0
  · refine (congrArg (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).h (toFh_genRing Y i s y)).trans
      (Eq.trans ?_ ((congrArg (toFh Y i) (official_h_genRing Y i s y)).trans
        (toFh_gen Y i s 0 y)).symm)
    match s with
    | 0 => exact Prod.ext (Prod.ext rfl (Prod.ext neg_zero rfl)) rfl
    | 1 => exact Prod.ext (Prod.ext (Prod.ext neg_zero rfl) rfl) rfl

attribute [local instance] lmod lmod_isScalarTower

/-- The inclusion in the proofs on the coordinates. -/
theorem kapLin_coord (s : Fin 2) (y : Y.carrier) : kapLin (lo n i) (hi n i) Y (coord Y i s y) =
    (Bfun (lo n i) (hi n i) (Bfun (lo n i) (hi n i) Y)).xl (lo n i) (coord _ i s (coord Y i 0 y)) -
      coord _ i s ((Bfun (lo n i) (hi n i) Y).xl (lo n i) (coord Y i 0 y)) := by
  match s with
  | 0 =>
    change kapLin (lo n i) (hi n i) Y (y, 0) = bfunLL (lo n i) (hi n i) Y (lo n i) ((y, 0), 0) -
      ((bfunL (lo n i) (hi n i) Y (lo n i) (y, 0), 0) :
        (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier))
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    all_goals simp [kapLin, bfunL, bfunLL, bfunOp, eps_left (lo_ne_hi n i)]
  | 1 =>
    change kapLin (lo n i) (hi n i) Y (0, y) = bfunLL (lo n i) (hi n i) Y (lo n i) (0, (y, 0)) -
      ((0, bfunL (lo n i) (hi n i) Y (lo n i) (y, 0)) :
        (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier))
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    all_goals
      simp [kapLin, bfunL, bfunLL, bfunOp, eps_left (lo_ne_hi n i), eps_right (lo_ne_hi n i)]
    all_goals
      simp only [xl_eq_smul]
      module

/-- The official inclusion on the coordinates. -/
theorem toFh_official_g (s : Fin 2) (y : Y.carrier) :
    toFh Y i ((official Y i).g ((toBfun Y i).symm (coord Y i s y))) =
      (kapLin (lo n i) (hi n i) Y (coord Y i s y), (0 : (Bfun (lo n i) (hi n i) Y).carrier)) := by
  have h : (toBfun Y i).symm (coord Y i s y) = (unshift _ _ _).symm
      (tmul _ _ ((unshift _ _ _).symm (soergelMk k n i (elt i s) 1)) y) :=
    (toBfun Y i).symm_apply_eq.2 (by rw [toBfun_tmul, soergelTensorEquiv_symm_elt])
  rw [h, kapLin_coord]
  change toFh Y i ((unshift _ _ _).symm (tmul _ _ (onFirst k n i _ (isBimodHom_fromBimodule k n i)
    (inclusionMap k n i (soergelMk k n i (elt i s) 1))) y)) = _
  have h₁ : soergelMk k n i (elt i s) (MvPolynomial.X (lo n i)) =
      soergelMk k n i (elt i s) (MvPolynomial.X (lo n i) * 1) := by rw [mul_one]
  rw [inclusionMap_mk, onFirst_tmul, toFh_fromBimodule, show soergelMk k n i 1 1 =
    soergelMk k n i (elt i 0) 1 from rfl, soergelTensorEquiv_symm_elt, sub_tmul, map_sub, neg_sub,
    h₁, tmul_soergelMk_mul, soergelTensorEquiv_symm_elt, ← xl_soergelMk, ← tensor_xl_tmul,
    soergelTensorEquiv_symm_xl, soergelTensorEquiv_symm_elt, lact, polyAct_X]
  rfl

/-- The two inclusions agree. -/
theorem incl_toBfun (b) : (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).incl (toBfun Y i b) =
    toFh Y i ((official Y i).g b) := by
  obtain ⟨u, rfl⟩ := (toBfun Y i).symm.surjective b
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.congr_fun (f := (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).incl)
    (g := (toFh Y i).toLinearMap ∘ₗ (official Y i).g ∘ₗ (toBfun Y i).symm.toLinearMap)
      (coord_ext (X := Y) (i := i) fun s y => ?_) u
  exact (toFh_official_g Y i s y).symm

/-- **The absorption of a crossing** in the proofs is the official one, tensored with `Y` and
shifted: two isomorphisms of complexes of graded bimodules identify their projections, their
inclusions and their homotopies. -/
theorem exists_equiv_absorb :
    ∃ (e : ((((positiveEH k n i).tensor (soergel k n i)).tensor Y).shift 1 (-1)).carrier ≃ₗ[k]
        (Fh (lo n i) (hi n i) (Bfun (lo n i) (hi n i) Y)).carrier)
      (e' : ((((soergel k n i).shift 1 0).tensor Y).shift 1 (-1)).carrier ≃ₗ[k]
        (Bfun (lo n i) (hi n i) (Y.shift 2 (-1))).carrier), IsIso _ _ e ∧ IsIso _ _ e' ∧
      (∀ t, (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).proj (e t) =
        e' ((((crossingAbsorption k n i).tensorRight Y).shift 1 (-1)).f t)) ∧
      (∀ b, (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).incl (e' b) =
        e ((((crossingAbsorption k n i).tensorRight Y).shift 1 (-1)).g b)) ∧
      ∀ t, (absorb (lo n i) (hi n i) Y (lo_ne_hi n i)).h (e t) =
        e ((((crossingAbsorption k n i).tensorRight Y).shift 1 (-1)).h t) :=
  ⟨toFh Y i, toBfun Y i, isIso_toFh Y i, isIso_toBfun Y i, proj_toFh Y i, incl_toBfun Y i,
    h_toFh Y i⟩

end Published3.Links.Absorption
