/-
An action that is associative up to homotopy but not up to coherent homotopy.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Associativity
import Canon.StatementNotions.CoherentAction
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.Homotopy

/-!
# A homotopy associative action that is not coherent

A chain map `f` whose square is null-homotopic gives an action of the dual numbers that is
associative up to homotopy.  It is coherent only if some null-homotopy of the square commutes with
`f` up to homotopy.  For the composite of `2 : ℤ → ℤ`, the projection to the complex `2 : ℤ → ℤ` and
the projection of that to `ℤ` in degree one, no null-homotopy does: this is a Toda bracket.

## Main definitions

* `PLBlob.DualNumbers.action f`: the action of the dual numbers in which `ε` acts as `f`.

## Main results

* `PLBlob.DualNumbers.homotopic_assoc`: it is associative up to homotopy.
* `PLBlob.DualNumbers.exists_homotopies`: a necessary condition for coherence.
* `PLBlob.DualNumbers.not_isCoherentAction_step`: an action that is not coherent.
-/

open CategoryTheory Limits MonoidalCategory DirectSum
open ChainFactorization FieldTheoryResults.BlobAction StatementNotions.ChainPairing
open scoped DualNumber MonObj

noncomputable section

namespace PLBlob.DualNumbers

variable (R : Type) [CommRing R]

/-- The dual numbers as a complex in degree zero. -/
def dualNumbers : ChainComplex (ModuleCat.{0} R) ℕ where
  X
    | 0 => .of R R[ε]
    | _ + 1 => .of R PUnit
  d _ _ := 0

theorem dualNumbers_d (i j : ℕ) : (dualNumbers R).d i j = 0 := rfl

instance (p : ℕ) : Subsingleton ((dualNumbers R).X (p + 1)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Their product on homogeneous elements. -/
def dualMul : ∀ {p q n : ℕ}, p + q = n →
    (dualNumbers R).X p →ₗ[R] (dualNumbers R).X q →ₗ[R] (dualNumbers R).X n
  | 0, 0, 0, _ => LinearMap.mul R R[ε]
  | _, _, _, _ => 0

/-- The product of the dual numbers. -/
def dualProduct : dualNumbers R ⊗ dualNumbers R ⟶ dualNumbers R :=
  pairingHom (dualMul R) fun h _ x y => by simp [dualNumbers_d]

theorem degreeMul_dualProduct {p q n : ℕ} (h : p + q = n) (x : (dualNumbers R).X p)
    (y : (dualNumbers R).X q) : degreeMul (dualProduct R) h x y = dualMul R h x y :=
  pairing_pairingHom _ _ h x y

instance : MonObj (dualNumbers R) where
  one := unitHom (X := dualNumbers R) (1 : R[ε])
  mul := dualProduct R
  one_mul := one_mul_of_apply _ _ fun {n} h x => by
    refine (degreeMul_dualProduct R h _ x).trans ?_
    rcases n with _ | n
    · exact one_mul (M := R[ε]) x
    · exact Subsingleton.elim _ _
  mul_one := mul_one_of_apply _ _ fun {n} h x => by
    refine (degreeMul_dualProduct R h x _).trans ?_
    rcases n with _ | n
    · exact mul_one (M := R[ε]) x
    · exact Subsingleton.elim _ _
  mul_assoc := mul_assoc_of_apply _ fun {p q r n} h h' x y z => by
    rcases n with _ | n
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (p = 0 ∧ q = 0) ∧ r = 0 := by omega
      simp only [degreeMul_dualProduct]
      exact mul_assoc (G := R[ε]) x y z
    · exact Subsingleton.elim _ _

variable {R}

/-- The coefficient of one. -/
def re : (dualNumbers R).X 0 →ₗ[R] R := LinearMap.fst R R R

/-- The coefficient of `ε`. -/
def im : (dualNumbers R).X 0 →ₗ[R] R := LinearMap.snd R R R

variable {B : ChainComplex (ModuleCat.{0} R) ℕ}

/-- A functional on the dual numbers times the identity of a complex, on homogeneous elements. -/
def scaleMap (B : ChainComplex (ModuleCat.{0} R) ℕ) (φ : (dualNumbers R).X 0 →ₗ[R] R) :
    ∀ {p q n : ℕ}, p + q = n → (dualNumbers R).X p →ₗ[R] B.X q →ₗ[R] B.X n
  | 0, _, _, h => φ.smulRight (B.XIsoOfEq ((zero_add _).symm.trans h)).hom.hom
  | _ + 1, _, _, _ => 0

theorem scaleMap_apply (φ : (dualNumbers R).X 0 →ₗ[R] R) {n : ℕ} (h : 0 + n = n)
    (x : (dualNumbers R).X 0) (y : B.X n) : scaleMap B φ h x y = φ x • y := by
  simp [scaleMap]

/-- A functional on the dual numbers times the identity of a complex. -/
def scale (B : ChainComplex (ModuleCat.{0} R) ℕ) (φ : (dualNumbers R).X 0 →ₗ[R] R) :
    dualNumbers R ⊗ B ⟶ B :=
  pairingHom (scaleMap B φ) fun {p q n m} h hm x y => by
    rcases p with _ | p
    · obtain rfl : q = n := by omega
      subst hm
      rw [dif_neg (by simp), dif_pos (by simp), zero_add, pow_zero, one_smul, scaleMap_apply,
        map_smul]
      exact (scaleMap_apply φ _ x _).symm
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      simp

theorem pairing_scale (φ : (dualNumbers R).X 0 →ₗ[R] R) {n : ℕ} (h : 0 + n = n)
    (x : (dualNumbers R).X 0) (y : B.X n) : pairing (scale B φ) h x y = φ x • y :=
  (pairing_pairingHom _ _ h x y).trans (scaleMap_apply φ h x y)

/-- The action of the dual numbers in which `ε` acts as `f`. -/
def action (f : B ⟶ B) : dualNumbers R ⊗ B ⟶ B := scale B re + scale B im ≫ f

theorem pairing_action (f : B ⟶ B) {n : ℕ} (h : 0 + n = n) (x : (dualNumbers R).X 0) (y : B.X n) :
    pairing (action f) h x y = re x • y + im x • (f.f n).hom y := by
  rw [← map_smul]
  exact congrArg₂ (· + ·) (pairing_scale _ h x y) (congrArg (f.f n).hom (pairing_scale _ h x y))

/-- Acting twice is acting with the product, up to the square of `f`. -/
theorem action_assoc (f : B ⟶ B) :
    (α_ _ _ _).hom ≫ dualNumbers R ◁ action f ≫ action f = dualProduct R ▷ B ≫ action f +
      ((α_ _ _ _).hom ≫ dualNumbers R ◁ scale B im ≫ scale B im) ≫ f ≫ f := by
  rw [← (assoc_iff (𝟙 _) _ (action f) (action f)).2, id_whiskerRight, Category.id_comp]
  intro p q r n h h' x y z
  have h₁ : pairing (dualProduct R ▷ B ≫ action f) h (pairing (𝟙 _) rfl x y) z =
      pairing (action f) h (dualMul R rfl x y) z := by
    rw [← tensorHom_id, pairing_tensorHom]
    exact congrArg (pairing (action f) h · z) (degreeMul_dualProduct R rfl x y)
  refine (congrArg₂ (fun u v => u + (f.f n).hom ((f.f n).hom v)) h₁ ((assoc_iff (𝟙 _)
    ((α_ _ _ _).hom ≫ dualNumbers R ◁ scale B im ≫ scale B im) (scale B im) (scale B im)).1
      (by simp) h h' x y z)).trans ?_
  rcases p with _ | p
  · rcases q with _ | q
    · obtain rfl : r = n := by omega
      suffices H : ∀ {m : ℕ} (hm : 0 + r = m) (h' : 0 + m = r),
          pairing (action f) h (dualMul R (rfl : 0 + 0 = 0) x y) z +
            (f.f r).hom ((f.f r).hom (pairing (scale B im) h' x (pairing (scale B im) hm y z))) =
              pairing (action f) h' x (pairing (action f) hm y z) from H rfl h'
      intro m hm h'
      obtain rfl : r = m := by omega
      have h₂ : re (dualMul R (rfl : 0 + 0 = 0) x y) = re x * re y := TrivSqZeroExt.fst_mul x y
      have h₃ : im (dualMul R (rfl : 0 + 0 = 0) x y) = re x * im y + im x * re y :=
        TrivSqZeroExt.snd_mul x y
      rw [pairing_action, pairing_action, pairing_action, pairing_scale, pairing_scale, h₂, h₃]
      simp only [map_smul, map_add]
      module
    · obtain rfl : y = 0 := Subsingleton.elim _ _
      simp
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    simp

/-- If the square of `f` is null-homotopic, then `ε` acts by `f` associatively up to homotopy. -/
theorem homotopic_assoc (f : B ⟶ B) (hf : Nonempty (Homotopy (f ≫ f) 0)) :
    Nonempty (Homotopy (μ[dualNumbers R] ▷ B ≫ action f)
      ((α_ _ _ _).hom ≫ dualNumbers R ◁ action f ≫ action f)) := by
  obtain ⟨hf⟩ := hf
  rw [action_assoc]
  exact ⟨(Homotopy.ofEq (by rw [comp_zero, add_zero]; rfl)).trans
    ((Homotopy.refl _).add (hf.compLeft _)).symm⟩

variable (R) in
/-- The element `ε`. -/
def eps : (dualNumbers R).X 0 := (ε : R[ε])

variable (R) in
/-- The element `ε` in the total module. -/
def totalEps : totalModule (dualNumbers R) := lof R ℕ (fun i => (dualNumbers R).X i) 0 (eps R)

theorem totalMul_eps : totalMul (.mk (dualNumbers R)) (totalEps R) (totalEps R) = 0 := by
  refine (totalPairing_lof (dualProduct R) (rfl : 0 + 0 = 0) (eps R) (eps R)).trans ?_
  rw [show pairing (dualProduct R) (rfl : 0 + 0 = 0) (eps R) (eps R) = 0 from
    (degreeMul_dualProduct R (rfl : 0 + 0 = 0) (eps R) (eps R)).trans DualNumber.eps_mul_eps]
  exact map_zero _

/-- The relations of an A∞ module over the dual numbers for the inputs `ε`. -/
theorem relation_eps (m : AInfinityModule (.mk (dualNumbers R)) B) (j : ℕ) (y : totalModule B) :
    ∑ r : Fin (j + 2), (-1 : R) ^ (r : ℕ) •
      m.op r (fun _ => totalEps R) (m.op (j + 1 - r) (fun _ => totalEps R) y) = 0 := by
  have h := m.relation j (fun _ => 0) (fun _ => totalEps R) (fun _ => ⟨eps R, rfl⟩) y
  have hd : totalD (dualNumbers R) (totalEps R) = 0 := by
    rw [totalEps, totalD_lof, (dualNumbers R).shape 0 _ (by simp)]
    exact map_zero _
  have hc (i : Fin j) : m.op j (Fin.contractNth i.castSucc (totalMul (.mk (dualNumbers R)) · ·)
      fun _ => totalEps R) = 0 :=
    (m.op j).map_coord_zero i (by
      rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]; exact totalMul_eps)
  simpa [hd, hc] using h

/-- If the action of `f` is coherent, then some null-homotopy of the square of `f` commutes with `f`
up to a higher homotopy. -/
theorem exists_homotopies {f : B ⟶ B}
    (h : IsCoherentAction (A := .mk (dualNumbers R)) (action f)) :
    ∃ (H : B.X 0 →ₗ[R] B.X 1) (K : B.X 0 →ₗ[R] B.X 2),
      (∀ y, (B.d 1 0).hom (H y) = (f.f 0).hom ((f.f 0).hom y)) ∧
        ∀ y, (f.f 1).hom (H y) - H ((f.f 0).hom y) = (B.d 2 1).hom (K y) := by
  obtain ⟨m, hm⟩ := h
  have r₁ := relation_eps m 1
  have r₂ := relation_eps m 2
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
    Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceSub, pow_zero, one_smul, zero_add,
    pow_one] at r₁ r₂
  let T (j : ℕ) : totalModule B →ₗ[R] totalModule B := m.op j fun _ => totalEps R
  let L (n : ℕ) : B.X n →ₗ[R] totalModule B := lof R ℕ (fun i => B.X i) n
  let P (j : ℕ) : B.X 0 →ₗ[R] B.X j := component R ℕ (fun i => B.X i) j ∘ₗ T (j + 1) ∘ₗ L 0
  have hP (j : ℕ) (y : B.X 0) : T (j + 1) (L 0 y) = L j (P j y) := by
    have h := m.degree (j + 1) (fun _ => 0) (fun _ => eps R) 0 y
    rw [show ∑ i : Fin (j + 1), 0 + 0 + (j + 1) - 1 = j by simp] at h
    obtain ⟨w, hw⟩ := h
    have hw' : T (j + 1) (L 0 y) = L j w := hw.symm
    have : P j y = w := (congrArg (component R ℕ (fun i => B.X i) j) hw').trans
      (component.lof_self ..)
    rw [hw', this]
  have hD (y) : T 0 y = totalD B y := by
    rw [← m.op_zero]
    exact congrArg (m.op 0 · y) (Subsingleton.elim _ _)
  have h₀ (y : B.X 0) : T 0 (L 0 y) = 0 := by
    rw [hD, totalD_lof, B.shape 0 _ (by simp)]
    exact map_zero _
  have h₁ (n : ℕ) (y : B.X (n + 1)) : T 0 (L (n + 1) y) = L n ((B.d (n + 1) n).hom y) :=
    (hD _).trans (totalD_lof y)
  have hf (n : ℕ) (y : B.X n) : T 1 (L n y) = L n ((f.f n).hom y) := by
    have hv : (fun _ : Fin 1 => totalEps R) = ![totalEps R] := by
      funext i; fin_cases i; rfl
    have he : pairing (action f) (zero_add n) (eps R) y = (f.f n).hom y :=
      (pairing_action f _ _ _).trans
        ((congrArg₂ _ (zero_smul R y) (one_smul R _)).trans (zero_add _))
    rw [← he]
    exact (congrArg (m.op 1 · (L n y)) hv).trans <| (hm 0 n (eps R) y).trans <|
      (totalPairing_lof _ _ _ _).symm.trans (totalPairing_lof _ (zero_add n) _ _)
  refine ⟨P 1, P 2, fun y => ?_, fun y => ?_⟩
  · have e : T 0 (T 2 (L 0 y)) - T 1 (T 1 (L 0 y)) + T 2 (T 0 (L 0 y)) = 0 := by
      rw [← r₁ (L 0 y)]
      module
    rw [h₀, map_zero, add_zero, hP 1, h₁, hf, hf, sub_eq_zero] at e
    exact of_injective (β := fun i => B.X i) 0 e
  · have e : T 0 (T 3 (L 0 y)) - T 1 (T 2 (L 0 y)) + T 2 (T 1 (L 0 y)) - T 3 (T 0 (L 0 y)) = 0 := by
      rw [← r₂ (L 0 y)]
      module
    rw [h₀, map_zero, sub_zero, hP 2, h₁, hP 1, hf, hf, hP 1] at e
    have hL : Function.Injective (L 1) := of_injective (β := fun i => B.X i) 1
    apply hL
    rw [map_sub, eq_comm, ← sub_eq_zero, ← e]
    module

/-- The modules of the sum of `ℤ`, `ℤ`, the complex `2 : ℤ → ℤ` and `ℤ` in degree one. -/
def towerModule : ℕ → ModuleCat.{0} ℤ
  | 0 => .of ℤ (ℤ × ℤ × ℤ)
  | 1 => .of ℤ (ℤ × ℤ)
  | _ + 2 => .of ℤ PUnit

instance (p : ℕ) : Subsingleton (towerModule (p + 2)) := inferInstanceAs (Subsingleton PUnit)

/-- Its differential. -/
def towerD : ∀ n : ℕ, towerModule (n + 1) ⟶ towerModule n
  | 0 => ModuleCat.ofHom ((LinearMap.inr ℤ ℤ (ℤ × ℤ) ∘ₗ LinearMap.inr ℤ ℤ ℤ) ∘ₗ
      ((2 : ℤ) • LinearMap.fst ℤ ℤ ℤ))
  | _ + 1 => 0

/-- The sum of `ℤ`, `ℤ`, the complex `2 : ℤ → ℤ` and `ℤ` in degree one. -/
def tower : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  .of towerModule towerD fun n => by rcases n <;> exact zero_comp

/-- The steps from each summand to the next. -/
def stepMap : ∀ n : ℕ, towerModule n ⟶ towerModule n
  | 0 => ModuleCat.ofHom (LinearMap.inr ℤ ℤ (ℤ × ℤ) ∘ₗ
      ((2 : ℤ) • LinearMap.fst ℤ ℤ (ℤ × ℤ)).prod
        (LinearMap.fst ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ (ℤ × ℤ)))
  | 1 => ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ)
  | _ + 2 => 0

theorem tower_d (n : ℕ) : tower.d (n + 1) n = towerD n := ChainComplex.of_d ..

/-- The steps as a chain map. -/
def step : tower ⟶ tower :=
  ChainComplex.ofHom stepMap fun n => by
    rw [tower_d]
    rcases n with _ | n
    · refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      change ((0 : ℤ), (0 : ℤ), (2 * (0 : ℤ))) = ((0 : ℤ), 2 * (0 : ℤ), (0 : ℤ))
      rfl
    · exact comp_zero.trans zero_comp.symm

/-- A null-homotopy of the square of `step`. -/
def stepHomotopy : Homotopy (step ≫ step) 0 where
  hom
    | 0, 1 => ModuleCat.ofHom ((LinearMap.fst ℤ ℤ (ℤ × ℤ)).prod 0)
    | _, _ => 0
  zero i j h := by
    rcases i with _ | i <;> rcases j with _ | _ | j
    all_goals first | rfl | exact absurd rfl h
  comm i := by
    rcases i with _ | _ | i
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, tower_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      change ((0 : ℤ), 2 * (0 : ℤ), 2 * (show ℤ × ℤ × ℤ from v).1) =
        0 + ((0 : ℤ), (0 : ℤ), 2 * (show ℤ × ℤ × ℤ from v).1) + 0
      simp
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, tower_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      change ((0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ)) + 0 + 0
      simp
    · exact ModuleCat.hom_ext (LinearMap.ext fun v =>
        Subsingleton.elim (α := towerModule (i + 2)) _ _)

/-- The action in which `ε` acts by `step` is associative up to homotopy, but not coherent. -/
theorem not_isCoherentAction_step :
    ¬ IsCoherentAction (A := .mk (dualNumbers ℤ)) (action step) := by
  intro h
  obtain ⟨H, K, h₁, h₂⟩ := exists_homotopies h
  let H' : (ℤ × ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ := H
  have e₁ := h₁ ((1, 0, 0) : ℤ × ℤ × ℤ)
  have e₂ := h₂ ((1, 0, 0) : ℤ × ℤ × ℤ)
  rw [tower_d] at e₁ e₂
  have e₃ : 2 * (H' (1, 0, 0)).1 = 2 * 1 := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) e₁
  have e₄ : (H' (1, 0, 0)).1 - (H' ((2 : ℤ) • (0, 1, 0))).2 = 0 :=
    congrArg (fun v : ℤ × ℤ => v.2) e₂
  rw [map_smul, Prod.smul_snd, smul_eq_mul] at e₄
  omega

end PLBlob.DualNumbers

end
