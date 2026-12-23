import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.LinearAlgebra.TensorProduct.Pi

noncomputable section

namespace LaurentFrobenius

open CategoryTheory Polynomial LaurentPolynomial

/-- Base change of a ring to itself: `B ⊗_A A ≅ B`, `b ⊗ a ↦ g(a) b`, along any ring map
`g : A → B`. -/
theorem extendScalars_self_iso {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) :
    ∃ e : (ModuleCat.extendScalars g).obj (ModuleCat.of A A) ≅ ModuleCat.of B B,
      ∀ x : A, e.hom.hom (TensorProduct.tmul A (M := (ModuleCat.restrictScalars
        g).obj (ModuleCat.of _ B)) (1 : B) x) = g x := by
  let := g.toAlgebra
  refine ⟨(TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso, fun x => ?_⟩
  show x • (1 : B) = g x
  rw [Algebra.smul_def, mul_one]
  rfl

/-- The Frobenius lift `X ↦ X²` on `ℚ[X]`. -/
def frobPoly : ℚ[X] →+* ℚ[X] := (expand ℚ 2).toRingHom

/-- The Frobenius lift `T n ↦ T (2 n)` on `ℚ[X, X⁻¹]`. -/
def frobLaurent : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (AddMonoidHom.mulLeft (2 : ℤ))

/-- The Frobenius lift sends `T n` to `T (2 n)`. -/
theorem frobLaurent_T (n : ℤ) : frobLaurent (T n) = T (2 * n) := by
  rw [frobLaurent, AddMonoidAlgebra.mapDomainRingHom_apply, T, AddMonoidAlgebra.mapDomain_single]
  rfl

/-- Restriction to the punctured disc commutes with the Frobenius lifts. -/
theorem toLaurent_frob : (toLaurent : ℚ[X] →+* ℚ[T;T⁻¹]).comp frobPoly =
    frobLaurent.comp toLaurent := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, frobPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      expand_C, Polynomial.toLaurent_C]
    rw [frobLaurent, AddMonoidAlgebra.mapDomainRingHom_apply, LaurentPolynomial.C,
      AddMonoidAlgebra.singleZeroRingHom_apply]
    exact (AddMonoidAlgebra.mapDomain_single (f := AddMonoidHom.mulLeft (2 : ℤ))
      (a := (0 : ℤ)) (r := a)).symm
  · simp only [RingHom.comp_apply, frobPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      expand_X, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X, frobLaurent_T]
    rfl

/-- `n ↦ ℚ[X]`, transition maps the Frobenius lift. -/
def ring : ℕᵒᵖ ⥤ CommRingCat.{0} :=
  Functor.ofOpSequence (X := fun _ => CommRingCat.of ℚ[X]) fun _ => CommRingCat.ofHom frobPoly

/-- `n ↦ ℚ[X, X⁻¹]`, transition maps the Frobenius lift. -/
def ringη : ℕᵒᵖ ⥤ CommRingCat.{0} :=
  Functor.ofOpSequence (X := fun _ => CommRingCat.of ℚ[T;T⁻¹]) fun _ =>
    CommRingCat.ofHom frobLaurent

/-- Restriction `ℚ[X] → ℚ[X, X⁻¹]` at every stage. -/
def res : ring ⟶ ringη :=
  NatTrans.ofOpSequence (fun _ => CommRingCat.ofHom Polynomial.toLaurent) fun _ => by
    simp only [ring, ringη, Functor.ofOpSequence_map_homOfLE_succ]
    ext1
    exact toLaurent_frob

/-- The Frobenius lift on `ℚ[X]` at every stage. -/
def frobInv : ring ⟶ ring :=
  NatTrans.ofOpSequence (fun _ => CommRingCat.ofHom frobPoly) fun _ => by
    simp only [ring, Functor.ofOpSequence_map_homOfLE_succ]
    rfl

/-- The Frobenius lift on `ℚ[X, X⁻¹]` at every stage. -/
def frobInvη : ringη ⟶ ringη :=
  NatTrans.ofOpSequence (fun _ => CommRingCat.ofHom frobLaurent) fun _ => by
    simp only [ringη, Functor.ofOpSequence_map_homOfLE_succ]
    rfl

/-- Restriction commutes with the Frobenius lifts. -/
theorem res_frobInvη : res ≫ frobInvη = frobInv ≫ res := by
  refine NatTrans.ext (funext fun n => CommRingCat.hom_ext ?_)
  exact toLaurent_frob.symm

/-- The sections `n ↦ ℚ[X, X⁻¹]` of the rank-one module, as abelian groups. -/
def sections : ℕᵒᵖ ⥤ AddCommGrpCat.{0} :=
  ringη ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- `ℚ[X, X⁻¹]` acting on the sections by multiplication. -/
scoped instance module (S : ℕᵒᵖ) : Module (ringη.obj S) (sections.obj S) :=
  (Semiring.toModule : Module (ringη.obj S) (ringη.obj S))

/-- The Frobenius structure `Φ` of the rank-one module: the Frobenius lift itself. -/
def frob : sections ⟶ sections :=
  Functor.whiskerRight frobInvη (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

/-- Restriction `ℚ[X] → ℚ[X, X⁻¹]` is injective at every stage. -/
theorem res_injective (S : ℕᵒᵖ) : Function.Injective (res.app S).hom :=
  Polynomial.toLaurent_injective

/-- Pullbacks of sections are semilinear. -/
theorem map_smul {S S' : ℕᵒᵖ} (f : S ⟶ S') (a : ringη.obj S) (x : sections.obj S) :
    (sections.map f).hom (a • x) = (ringη.map f).hom a • (sections.map f).hom x :=
  map_mul (ringη.map f).hom a x

/-- `Φ` is semilinear over the Frobenius lift. -/
theorem frob_smul (S : ℕᵒᵖ) (a : ringη.obj S) (x : sections.obj S) :
    (frob.app S).hom (a • x) = (frobInvη.app S).hom a • (frob.app S).hom x :=
  map_mul (frobInvη.app S).hom a x

/-- The linearization of `Φ` is an isomorphism: `extendScalars_self_iso`, true of any ring map. -/
theorem frob_linearization (S : ℕᵒᵖ) :
    ∃ e : (ModuleCat.extendScalars (frobInvη.app S).hom).obj
      (ModuleCat.of (ringη.obj S) (sections.obj S)) ≅ ModuleCat.of (ringη.obj S) (sections.obj S),
    ∀ x : sections.obj S,
      e.hom.hom (TensorProduct.tmul (ringη.obj S) (M := (ModuleCat.restrictScalars
        (frobInvη.app S).hom).obj (ModuleCat.of _ (ringη.obj S))) (1 : ringη.obj S) x) =
          (frob.app S).hom x :=
  extendScalars_self_iso (frobInvη.app S).hom

/-- The sections are cartesian: base change along a transition map is an isomorphism, by
`extendScalars_self_iso`. -/
theorem sections_cartesian {S S' : ℕᵒᵖ} (f : S ⟶ S') :
    ∃ e : (ModuleCat.extendScalars (ringη.map f).hom).obj
      (ModuleCat.of (ringη.obj S) (sections.obj S)) ≅ ModuleCat.of (ringη.obj S') (sections.obj S'),
    ∀ x : sections.obj S,
      e.hom.hom (TensorProduct.tmul (ringη.obj S) (M := (ModuleCat.restrictScalars
        (ringη.map f).hom).obj (ModuleCat.of _ (ringη.obj S'))) (1 : ringη.obj S') x) =
          (sections.map f).hom x :=
  extendScalars_self_iso (ringη.map f).hom

/-- `X⁻¹` is not the restriction of a polynomial: restriction to the punctured disc is not
surjective. -/
theorem T_neg_one_not_mem_range (p : ℚ[X]) : Polynomial.toLaurent p ≠ T (-1) := by
  intro h
  have h1 : Polynomial.toLaurent (Polynomial.X * p) = Polynomial.toLaurent (1 : ℚ[X]) := by
    rw [map_mul, h, Polynomial.toLaurent_X, ← T_add, map_one]
    rfl
  exact Polynomial.not_isUnit_X
    (isUnit_iff_exists_inv.mpr ⟨p, Polynomial.toLaurent_injective h1⟩)

/-- The Frobenius lift moves `X`: it sends `T 1` to `T 2 ≠ T 1`. -/
theorem frobLaurent_T_one_ne : frobLaurent (T 1) ≠ T 1 := by
  rw [frobLaurent_T]
  intro h
  unfold LaurentPolynomial.T at h
  have := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 h
  omega

/-- `Φ(a X) = φ⁻¹(a) X²`. -/
theorem frobLaurent_toLaurent_mul_T (a : ℚ[X]) :
    frobLaurent (toLaurent a * T 1) = toLaurent (frobPoly a) * T 2 := by
  rw [map_mul, frobLaurent_T, ← RingHom.comp_apply, ← toLaurent_frob]
  rfl

/-- `X` is not a polynomial multiple of `X²` in `ℚ[X, X⁻¹]`. -/
theorem toLaurent_mul_T_two_ne (a : ℚ[X]) : toLaurent a * T 2 ≠ T 1 := by
  intro ha
  apply T_neg_one_not_mem_range a
  calc toLaurent a = toLaurent a * T 2 * T (-2) := by
        rw [mul_assoc, ← T_add, show (2 : ℤ) + -2 = 0 by norm_num, T_zero, mul_one]
    _ = T (-1) := by
        rw [ha, ← T_add]
        norm_num

/-- `t⁻¹` is not the restriction of a polynomial, over any nontrivial coefficient ring. -/
theorem toLaurent_ne_T_neg_one {R : Type} [CommRing R] [Nontrivial R] (p : R[X]) :
    Polynomial.toLaurent p ≠ T (-1) := by
  intro h
  have h1 : Polynomial.toLaurent (Polynomial.X * p) = Polynomial.toLaurent (1 : R[X]) := by
    rw [map_mul, h, Polynomial.toLaurent_X, ← T_add, map_one]
    rfl
  exact Polynomial.not_isUnit_X
    (isUnit_iff_exists_inv.mpr ⟨p, Polynomial.toLaurent_injective h1⟩)

/-- The Frobenius lift on `ℚ[X][t]`: `X ↦ X²` on the coefficients, `t` fixed. -/
def frobPolyT : Polynomial ℚ[X] →+* Polynomial ℚ[X] := Polynomial.mapRingHom frobPoly

/-- The Frobenius lift on `ℚ[X][t, t⁻¹]`: `X ↦ X²` on the coefficients, `t` fixed. -/
def frobLaurentT : LaurentPolynomial ℚ[X] →+* LaurentPolynomial ℚ[X] :=
  AddMonoidAlgebra.mapRingHom ℤ frobPoly

/-- The Frobenius lift on `ℚ[X][t, t⁻¹]` fixes every power of `t`. -/
theorem frobLaurentT_T (n : ℤ) : frobLaurentT (T n) = T n := by
  rw [frobLaurentT, T, AddMonoidAlgebra.mapRingHom_single, map_one]

/-- On constants the Frobenius lift of `ℚ[X][t, t⁻¹]` is `X ↦ X²`. -/
theorem frobLaurentT_C (a : ℚ[X]) :
    frobLaurentT (LaurentPolynomial.C a) = LaurentPolynomial.C (frobPoly a) := by
  rw [← LaurentPolynomial.single_eq_C, ← LaurentPolynomial.single_eq_C, frobLaurentT,
    AddMonoidAlgebra.mapRingHom_single]

/-- Restriction `ℚ[X][t] → ℚ[X][t, t⁻¹]` commutes with the Frobenius lifts. -/
theorem toLaurent_frobT :
    (toLaurent : Polynomial ℚ[X] →+* LaurentPolynomial ℚ[X]).comp frobPolyT =
      frobLaurentT.comp toLaurent := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, frobPolyT, Polynomial.coe_mapRingHom,
      Polynomial.map_C, Polynomial.toLaurent_C, Polynomial.toLaurent_C, frobLaurentT_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, frobPolyT, Polynomial.coe_mapRingHom,
      Polynomial.map_X, Polynomial.toLaurent_X, frobLaurentT_T]

/-- `n ↦ ℚ[X][t]`, transition maps the Frobenius lift. -/
def ringT : ℕᵒᵖ ⥤ CommRingCat.{0} :=
  Functor.ofOpSequence (X := fun _ => CommRingCat.of (Polynomial ℚ[X])) fun _ =>
    CommRingCat.ofHom frobPolyT

/-- `n ↦ ℚ[X][t, t⁻¹]`, transition maps the Frobenius lift. -/
def ringTη : ℕᵒᵖ ⥤ CommRingCat.{0} :=
  Functor.ofOpSequence (X := fun _ => CommRingCat.of (LaurentPolynomial ℚ[X])) fun _ =>
    CommRingCat.ofHom frobLaurentT

/-- Restriction `ℚ[X][t] → ℚ[X][t, t⁻¹]` at every stage. -/
def resT : ringT ⟶ ringTη :=
  NatTrans.ofOpSequence (fun _ => CommRingCat.ofHom Polynomial.toLaurent) fun _ => by
    simp only [ringT, ringTη, Functor.ofOpSequence_map_homOfLE_succ]
    ext1
    exact toLaurent_frobT

/-- The Frobenius lift on `ℚ[X][t]` at every stage. -/
def frobInvT : ringT ⟶ ringT :=
  NatTrans.ofOpSequence (fun _ => CommRingCat.ofHom frobPolyT) fun _ => by
    simp only [ringT, Functor.ofOpSequence_map_homOfLE_succ]
    rfl

/-- The Frobenius lift on `ℚ[X][t, t⁻¹]` at every stage. -/
def frobInvTη : ringTη ⟶ ringTη :=
  NatTrans.ofOpSequence (fun _ => CommRingCat.ofHom frobLaurentT) fun _ => by
    simp only [ringTη, Functor.ofOpSequence_map_homOfLE_succ]
    rfl

/-- Restriction commutes with the Frobenius lifts. -/
theorem resT_frobInvTη : resT ≫ frobInvTη = frobInvT ≫ resT := by
  refine NatTrans.ext (funext fun n => CommRingCat.hom_ext ?_)
  exact toLaurent_frobT.symm

/-- Restriction `ℚ[X][t] → ℚ[X][t, t⁻¹]` is injective at every stage. -/
theorem resT_injective (S : ℕᵒᵖ) : Function.Injective (resT.app S).hom :=
  Polynomial.toLaurent_injective

/-- A commutative ring `R ↦ R²`, as an abelian group. -/
def pairs : CommRingCat.{0} ⥤ AddCommGrpCat.{0} where
  obj R := AddCommGrpCat.of (Fin 2 → R)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compLeft (f.hom : _ →+ _) (Fin 2))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sections `n ↦ ℚ[X][t, t⁻¹]²` of the rank-two module, as abelian groups. -/
def sectionsT : ℕᵒᵖ ⥤ AddCommGrpCat.{0} := ringTη ⋙ pairs

/-- `ℚ[X][t, t⁻¹]` acting on pairs componentwise. -/
scoped instance moduleT (S : ℕᵒᵖ) : Module (ringTη.obj S) (sectionsT.obj S) :=
  (Pi.module (Fin 2) (fun _ => ringTη.obj S) (ringTη.obj S) :
    Module (ringTη.obj S) (Fin 2 → ringTη.obj S))

/-- The matrix `b = [[1, 1], [0, 1]]` on pairs: `(x, y) ↦ (x + y, y)`, inverse
`(x, y) ↦ (x - y, y)`. -/
def shear (R : Type) [CommRing R] : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun v := ![v 0 + v 1, v 1]
  invFun v := ![v 0 - v 1, v 1]
  map_add' v w := funext (Fin.forall_fin_two.2 ⟨by
    simp only [Matrix.cons_val_zero, Pi.add_apply]; ring, by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply]⟩)
  map_smul' a v := funext (Fin.forall_fin_two.2 ⟨by
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring, by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, RingHom.id_apply]⟩)
  left_inv v := funext (Fin.forall_fin_two.2 ⟨by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring, by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]⟩)
  right_inv v := funext (Fin.forall_fin_two.2 ⟨by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring, by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]⟩)

/-- `Φ = b ∘ φ⁻¹` on `ℚ[X][t, t⁻¹]²`: `(x, y) ↦ (φ⁻¹ x + φ⁻¹ y, φ⁻¹ y)`. -/
def frobPair : (Fin 2 → LaurentPolynomial ℚ[X]) →+ (Fin 2 → LaurentPolynomial ℚ[X]) :=
  (shear (LaurentPolynomial ℚ[X])).toLinearMap.toAddMonoidHom.comp
    (AddMonoidHom.compLeft (frobLaurentT : _ →+ _) (Fin 2))

/-- `Φ` commutes with the Frobenius lift applied componentwise. -/
theorem frobPair_comm (x : Fin 2 → LaurentPolynomial ℚ[X]) :
    frobPair (fun i => frobLaurentT (x i)) = fun i => frobLaurentT (frobPair x i) :=
  funext (Fin.forall_fin_two.2 ⟨(map_add frobLaurentT _ _).symm, rfl⟩)

/-- `Φ` is semilinear over the Frobenius lift. -/
theorem frobPair_smul (a : LaurentPolynomial ℚ[X]) (x : Fin 2 → LaurentPolynomial ℚ[X]) :
    frobPair (a • x) = frobLaurentT a • frobPair x :=
  funext (Fin.forall_fin_two.2 ⟨by
    show frobLaurentT (a * x 0) + frobLaurentT (a * x 1) =
      frobLaurentT a * (frobLaurentT (x 0) + frobLaurentT (x 1))
    rw [map_mul, map_mul, mul_add], map_mul frobLaurentT a (x 1)⟩)

/-- `Φ` on `t^n` times the restriction of a pair of polynomials. -/
theorem frobPair_T_mul (n : ℤ) (a : Fin 2 → Polynomial ℚ[X]) :
    frobPair (fun i => T n * toLaurent (a i)) =
      fun i => T n * toLaurent (![frobPolyT (a 0) + frobPolyT (a 1), frobPolyT (a 1)] i) := by
  have h (p : Polynomial ℚ[X]) :
      frobLaurentT (T n * toLaurent p) = T n * toLaurent (frobPolyT p) := by
    rw [map_mul, frobLaurentT_T, ← RingHom.comp_apply, ← toLaurent_frobT, RingHom.comp_apply]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · show frobLaurentT (T n * toLaurent (a 0)) + frobLaurentT (T n * toLaurent (a 1)) = _
    rw [h, h, Matrix.cons_val_zero, map_add, mul_add]
  · show frobLaurentT (T n * toLaurent (a 1)) = _
    rw [h, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The Frobenius structure `Φ = b ∘ φ⁻¹` of the rank-two module at every stage. -/
def frobT : sectionsT ⟶ sectionsT :=
  NatTrans.ofOpSequence (fun _ => AddCommGrpCat.ofHom frobPair) fun _ => by
    simp only [sectionsT, Functor.comp_map, ringTη, Functor.ofOpSequence_map_homOfLE_succ]
    ext x : 2
    exact frobPair_comm x

/-- Pullbacks of pairs are semilinear. -/
theorem map_smulT {S S' : ℕᵒᵖ} (f : S ⟶ S') (a : ringTη.obj S) (x : sectionsT.obj S) :
    (sectionsT.map f).hom (a • x) = (ringTη.map f).hom a • (sectionsT.map f).hom x :=
  funext fun i => map_mul (ringTη.map f).hom a (x i)

/-- `Φ` is semilinear over the Frobenius lift. -/
theorem frobT_smul (S : ℕᵒᵖ) (a : ringTη.obj S) (x : sectionsT.obj S) :
    (frobT.app S).hom (a • x) = (frobInvTη.app S).hom a • (frobT.app S).hom x :=
  frobPair_smul a x

/-- Base change of pairs along any ring map `g : A → B`, followed by an automorphism `u` of
`B²`: `B ⊗_A A² ≅ B²`, `1 ⊗ x ↦ u (g ∘ x)`. -/
theorem extendScalars_pair_iso {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (u : (Fin 2 → B) ≃ₗ[B] (Fin 2 → B)) :
    ∃ e : (ModuleCat.extendScalars g).obj (ModuleCat.of A (Fin 2 → A)) ≅
        ModuleCat.of B (Fin 2 → B),
      ∀ x : Fin 2 → A, e.hom.hom (TensorProduct.tmul A (M := (ModuleCat.restrictScalars
        g).obj (ModuleCat.of _ B)) (1 : B) x) = u (fun i => g (x i)) := by
  let := g.toAlgebra
  refine ⟨((TensorProduct.piScalarRight A B B (Fin 2)).trans u).toModuleIso, fun x => ?_⟩
  show u (TensorProduct.piScalarRight A B B (Fin 2) ((1 : B) ⊗ₜ x)) = u (fun i => g (x i))
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  congr 1
  funext i
  rw [Algebra.smul_def, mul_one]
  rfl

/-- The linearization of `Φ = b ∘ φ⁻¹` is an isomorphism; it needs `b⁻¹`. -/
theorem frobT_linearization (S : ℕᵒᵖ) :
    ∃ e : (ModuleCat.extendScalars (frobInvTη.app S).hom).obj
      (ModuleCat.of (ringTη.obj S) (sectionsT.obj S)) ≅
        ModuleCat.of (ringTη.obj S) (sectionsT.obj S),
    ∀ x : sectionsT.obj S,
      e.hom.hom (TensorProduct.tmul (ringTη.obj S) (M := (ModuleCat.restrictScalars
        (frobInvTη.app S).hom).obj (ModuleCat.of _ (ringTη.obj S))) (1 : ringTη.obj S) x) =
          (frobT.app S).hom x :=
  extendScalars_pair_iso (frobInvTη.app S).hom (shear _)

/-- The pairs are cartesian: base change along a transition map is an isomorphism, true of any
ring map. -/
theorem sectionsT_cartesian {S S' : ℕᵒᵖ} (f : S ⟶ S') :
    ∃ e : (ModuleCat.extendScalars (ringTη.map f).hom).obj
      (ModuleCat.of (ringTη.obj S) (sectionsT.obj S)) ≅
        ModuleCat.of (ringTη.obj S') (sectionsT.obj S'),
    ∀ x : sectionsT.obj S,
      e.hom.hom (TensorProduct.tmul (ringTη.obj S) (M := (ModuleCat.restrictScalars
        (ringTη.map f).hom).obj (ModuleCat.of _ (ringTη.obj S'))) (1 : ringTη.obj S') x) =
          (sectionsT.map f).hom x :=
  extendScalars_pair_iso (ringTη.map f).hom (LinearEquiv.refl _ _)

/-- The twist `Φ = t · φ⁻¹` on `ℚ[X][t, t⁻¹]`. -/
def frobTwist : LaurentPolynomial ℚ[X] →+ LaurentPolynomial ℚ[X] :=
  (AddMonoidHom.mulLeft (T 1)).comp (frobLaurentT : _ →+ _)

/-- The sections `n ↦ ℚ[X][t, t⁻¹]` of the twisted rank-one module, as abelian groups. -/
def sectionsU : ℕᵒᵖ ⥤ AddCommGrpCat.{0} :=
  ringTη ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- `ℚ[X][t, t⁻¹]` acting on the sections by multiplication. -/
scoped instance moduleU (S : ℕᵒᵖ) : Module (ringTη.obj S) (sectionsU.obj S) :=
  (Semiring.toModule : Module (ringTη.obj S) (ringTη.obj S))

/-- The twist `Φ = t · φ⁻¹` at every stage. -/
def frobU : sectionsU ⟶ sectionsU :=
  NatTrans.ofOpSequence (fun _ => AddCommGrpCat.ofHom frobTwist) fun _ => by
    simp only [sectionsU, Functor.comp_map, ringTη, Functor.ofOpSequence_map_homOfLE_succ]
    ext x : 2
    show T 1 * frobLaurentT (frobLaurentT x) = frobLaurentT (T 1 * frobLaurentT x)
    rw [map_mul frobLaurentT, frobLaurentT_T]

/-- Pullbacks of sections of the twist are semilinear. -/
theorem map_smulU {S S' : ℕᵒᵖ} (f : S ⟶ S') (a : ringTη.obj S) (x : sectionsU.obj S) :
    (sectionsU.map f).hom (a • x) = (ringTη.map f).hom a • (sectionsU.map f).hom x :=
  map_mul (ringTη.map f).hom a x

/-- The twist is semilinear over the Frobenius lift. -/
theorem frobU_smul (S : ℕᵒᵖ) (a : ringTη.obj S) (x : sectionsU.obj S) :
    (frobU.app S).hom (a • x) = (frobInvTη.app S).hom a • (frobU.app S).hom x := by
  show T 1 * frobLaurentT ((show LaurentPolynomial ℚ[X] from a) *
      (show LaurentPolynomial ℚ[X] from x)) =
    frobLaurentT a * (T 1 * frobLaurentT (show LaurentPolynomial ℚ[X] from x))
  rw [map_mul, mul_left_comm]

/-- Base change of a ring to itself followed by an automorphism `u`: `B ⊗_A A ≅ B`,
`1 ⊗ a ↦ u (g a)`, along any ring map `g : A → B`. -/
theorem extendScalars_self_iso_comp {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (u : B ≃ₗ[B] B) :
    ∃ e : (ModuleCat.extendScalars g).obj (ModuleCat.of A A) ≅ ModuleCat.of B B,
      ∀ x : A, e.hom.hom (TensorProduct.tmul A (M := (ModuleCat.restrictScalars
        g).obj (ModuleCat.of _ B)) (1 : B) x) = u (g x) := by
  let := g.toAlgebra
  refine ⟨((TensorProduct.AlgebraTensorModule.rid A B B).trans u).toModuleIso, fun x => ?_⟩
  show u (x • (1 : B)) = u (g x)
  rw [Algebra.smul_def, mul_one]
  rfl

/-- The linearization of the twist is an isomorphism: multiplication by the unit `t`. -/
theorem frobU_linearization (S : ℕᵒᵖ) :
    ∃ e : (ModuleCat.extendScalars (frobInvTη.app S).hom).obj
      (ModuleCat.of (ringTη.obj S) (sectionsU.obj S)) ≅
        ModuleCat.of (ringTη.obj S) (sectionsU.obj S),
    ∀ x : sectionsU.obj S,
      e.hom.hom (TensorProduct.tmul (ringTη.obj S) (M := (ModuleCat.restrictScalars
        (frobInvTη.app S).hom).obj (ModuleCat.of _ (ringTη.obj S))) (1 : ringTη.obj S) x) =
          (frobU.app S).hom x :=
  extendScalars_self_iso_comp (frobInvTη.app S).hom
    (LinearEquiv.smulOfUnit (show IsUnit (show ringTη.obj S from T 1) from isUnit_T 1).unit)

/-- The sections of the twist are cartesian, by `extendScalars_self_iso`. -/
theorem sectionsU_cartesian {S S' : ℕᵒᵖ} (f : S ⟶ S') :
    ∃ e : (ModuleCat.extendScalars (ringTη.map f).hom).obj
      (ModuleCat.of (ringTη.obj S) (sectionsU.obj S)) ≅
        ModuleCat.of (ringTη.obj S') (sectionsU.obj S'),
    ∀ x : sectionsU.obj S,
      e.hom.hom (TensorProduct.tmul (ringTη.obj S) (M := (ModuleCat.restrictScalars
        (ringTη.map f).hom).obj (ModuleCat.of _ (ringTη.obj S'))) (1 : ringTη.obj S') x) =
          (sectionsU.map f).hom x :=
  extendScalars_self_iso (ringTη.map f).hom

/-- `tᵏ ℚ[X][t] ⊆ tᵏ' ℚ[X][t]` for `k' ≤ k`. -/
theorem T_mul_toLaurent_of_le {k k' : ℤ} (h : k' ≤ k) (p : Polynomial ℚ[X]) :
    ∃ q : Polynomial ℚ[X], T k * toLaurent p = T k' * toLaurent q := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = k' + n := ⟨(k - k').toNat, by omega⟩
  refine ⟨Polynomial.X ^ n * p, ?_⟩
  rw [hn, T_add, map_mul, Polynomial.toLaurent_X_pow, mul_assoc]

/-- Every element of `ℚ[X][t, t⁻¹]` is `t⁻ⁿ` times a polynomial. -/
theorem exists_T_mul_toLaurent (y : LaurentPolynomial ℚ[X]) :
    ∃ n : ℕ, ∃ p : Polynomial ℚ[X], y = T (-n) * toLaurent p := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow y
  refine ⟨n, p, ?_⟩
  rw [hp, mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]

/-- An element of `tᵏ ℚ[X][t]` for every `k` is zero. -/
theorem eq_zero_of_forall_T_mul (y : LaurentPolynomial ℚ[X])
    (h : ∀ k : ℤ, ∃ p : Polynomial ℚ[X], y = T k * toLaurent p) : y = 0 := by
  obtain ⟨p0, hp0⟩ := h 0
  rw [T_zero, one_mul] at hp0
  subst hp0
  by_contra hne
  have hp0 : p0 ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  obtain ⟨q, hq⟩ := h ((p0.natDegree + 1 : ℕ) : ℤ)
  rw [← Polynomial.toLaurent_X_pow, ← map_mul] at hq
  have hdvd : Polynomial.X ^ (p0.natDegree + 1) ∣ p0 := ⟨q, Polynomial.toLaurent_injective hq⟩
  have := Polynomial.natDegree_le_of_dvd hdvd hp0
  rw [Polynomial.natDegree_X_pow] at this
  omega

/-- The twist raises the order in `t` by one: `t · φ⁻¹ (tᵏ p) = tᵏ⁺¹ φ⁻¹(p)`. -/
theorem T_one_mul_frob_T_mul (k : ℤ) (p : Polynomial ℚ[X]) :
    T 1 * frobLaurentT (T k * toLaurent p) = T (k + 1) * toLaurent (frobPolyT p) := by
  rw [map_mul, frobLaurentT_T, ← RingHom.comp_apply, ← toLaurent_frobT, RingHom.comp_apply,
    ← mul_assoc, ← T_add, add_comm 1 k]

/-- The sections `ℚ[X, X⁻¹]` of the rank-one module are finite over `ℚ[X, X⁻¹]`: the module is
the ring itself. -/
theorem sections_finite (S : ℕᵒᵖ) : Module.Finite (ringη.obj S) (sections.obj S) :=
  inferInstanceAs (Module.Finite (ringη.obj S) (ringη.obj S))

/-- The sections `ℚ[X, X⁻¹]` of the rank-one module are projective over `ℚ[X, X⁻¹]`: the module
is the ring itself, free of rank one. -/
theorem sections_projective (S : ℕᵒᵖ) : Module.Projective (ringη.obj S) (sections.obj S) :=
  inferInstanceAs (Module.Projective (ringη.obj S) (ringη.obj S))

/-- The sections `ℚ[X][t, t⁻¹]²` of the rank-two module are finite over `ℚ[X][t, t⁻¹]`. -/
theorem sectionsT_finite (S : ℕᵒᵖ) : Module.Finite (ringTη.obj S) (sectionsT.obj S) :=
  inferInstanceAs (Module.Finite (ringTη.obj S) (Fin 2 → ringTη.obj S))

/-- The sections `ℚ[X][t, t⁻¹]²` of the rank-two module are projective over `ℚ[X][t, t⁻¹]`:
free of rank two. -/
theorem sectionsT_projective (S : ℕᵒᵖ) : Module.Projective (ringTη.obj S) (sectionsT.obj S) :=
  inferInstanceAs (Module.Projective (ringTη.obj S) (Fin 2 → ringTη.obj S))

/-- The sections `ℚ[X][t, t⁻¹]` of the twisted rank-one module are finite over
`ℚ[X][t, t⁻¹]`: the module is the ring itself. -/
theorem sectionsU_finite (S : ℕᵒᵖ) : Module.Finite (ringTη.obj S) (sectionsU.obj S) :=
  inferInstanceAs (Module.Finite (ringTη.obj S) (ringTη.obj S))

/-- The sections `ℚ[X][t, t⁻¹]` of the twisted rank-one module are projective over
`ℚ[X][t, t⁻¹]`: the module is the ring itself, free of rank one. -/
theorem sectionsU_projective (S : ℕᵒᵖ) : Module.Projective (ringTη.obj S) (sectionsU.obj S) :=
  inferInstanceAs (Module.Projective (ringTη.obj S) (ringTη.obj S))

end LaurentFrobenius
