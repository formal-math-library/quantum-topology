import Canon.Lemmas.Soergel.Yified.RegularPair
import Canon.Lemmas.Soergel.Yified.TranslationCrossing

/-!
# Simultaneous translation of all the variables

On the Rouquier complex of a word the sum over all strands of the translations is an exact
translation: a locally nilpotent endomorphism of bidegree `(-2, 0)` that commutes with the
differential and whose commutator with every variable, on either side, is the identity. Over a
`ℚ`-algebra it makes every variable injective on Hochschild cohomology and on the homology of
Hochschild cohomology.

## Main definitions

* `Soergel.BimoduleComplex.DiagonalTranslation M`.

## Main results

* `Soergel.nonempty_diagonalTranslation_rouquierEH`.
* `Soergel.BimoduleComplex.DiagonalTranslation.injective_hochschildX`, `injective_act_hochschildX`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A locally nilpotent endomorphism of bidegree `(-2, 0)` that commutes with the differential and
whose commutator with every variable, on either side, is the identity. -/
structure DiagonalTranslation (M : BimoduleComplex k n) where
  /-- The endomorphism. -/
  Δ : Module.End k M.carrier
  hasBidegree : M.HasBidegree Δ (-2) 0
  mul_xl : ∀ l m, Δ (M.xl l m) = M.xl l (Δ m) + m
  mul_xr : ∀ l m, Δ (M.xr l m) = M.xr l (Δ m) + m
  map_d : ∀ m, Δ (M.d m) = M.d (Δ m)
  locallyNilpotent : ∀ m, ∃ N : ℕ, (Δ ^ N) m = 0

namespace DiagonalTranslation

/-- On a two-term complex whose map commutes with the translations of the terms there is one. -/
theorem nonempty_cone {A B : BimoduleComplex k n} {φ : A.carrier →ₗ[k] B.carrier}
    {hφ : A.IsHom B 1 φ} {hd : B.d ∘ₗ φ + φ ∘ₗ A.d = 0} (a : DiagonalTranslation A)
    (b : DiagonalTranslation B) (h : ∀ m, b.Δ (φ m) = φ (a.Δ m)) :
    Nonempty (DiagonalTranslation (cone A B φ hφ hd)) := by
  refine ⟨⟨a.Δ.prodMap b.Δ,
    fun p q m hm => ⟨a.hasBidegree p q m.1 hm.1, b.hasBidegree p q m.2 hm.2⟩,
    fun l m => Prod.ext (a.mul_xl l m.1) (b.mul_xl l m.2),
    fun l m => Prod.ext (a.mul_xr l m.1) (b.mul_xr l m.2),
    fun m => Prod.ext (a.map_d m.1) ?_, fun m => ?_⟩⟩
  · change b.Δ (φ m.1 + B.d m.2) = φ (a.Δ m.1) + B.d (b.Δ m.2)
    rw [map_add, h, b.map_d]
  · obtain ⟨p, hp⟩ := a.locallyNilpotent m.1
    obtain ⟨q, hq⟩ := b.locallyNilpotent m.2
    have key : ∀ (N : ℕ) (x : A.carrier × B.carrier),
        ((a.Δ.prodMap b.Δ) ^ N) x = ((a.Δ ^ N) x.1, (b.Δ ^ N) x.2) := by
      intro N x
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply,
          Module.End.mul_apply]
        rfl
    exact ⟨p + q, (key _ m).trans (Prod.ext (pow_apply_eq_zero_of_le (Nat.le_add_right p q) hp)
      (pow_apply_eq_zero_of_le (Nat.le_add_left q p) hq))⟩

/-- A translation of a complex is one of its shifts. -/
def shift {M : BimoduleComplex k n} (t : DiagonalTranslation M) (s u : ℤ) :
    DiagonalTranslation (M.shift s u) where
  Δ := t.Δ
  hasBidegree a b m hm := by
    have h := t.hasBidegree _ _ m hm
    change t.Δ m ∈ M.piece (a + -2 - s) (b + 0 - u)
    rwa [show a + -2 - s = a - s + -2 by ring, show b + 0 - u = b - u + 0 by ring]
  mul_xl := t.mul_xl
  mul_xr := t.mul_xr
  map_d m := (map_smul t.Δ ((u.negOnePow : ℤ) : k) _).trans (congrArg _ (t.map_d m))
  locallyNilpotent := t.locallyNilpotent

/-- On a tensor product the sum of two translations is a translation. -/
theorem nonempty_tensor {X L : BimoduleComplex k n} (a : DiagonalTranslation X)
    (b : DiagonalTranslation L) : Nonempty (DiagonalTranslation (X.tensor L)) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Module.End k (X.tensor L).carrier, ∀ u v,
      Δ (tmul X L u v) = tmul X L (a.Δ u) v + tmul X L u (b.Δ v) := by
    refine ⟨tensorLift X L (tmulₗ X L ∘ₗ a.Δ + (tmulₗ X L).compl₂ b.Δ) fun j u v => ?_,
      fun u v => rfl⟩
    show tmul X L (a.Δ (X.xr j u)) v + tmul X L (X.xr j u) (b.Δ v) =
      tmul X L (a.Δ u) (L.xl j v) + tmul X L u (b.Δ (L.xl j v))
    rw [a.mul_xr, b.mul_xl, add_tmul, tmul_add, xr_tmul, xr_tmul]
    abel
  have hsign : ∀ u, X.sign (a.Δ u) = a.Δ (X.sign u) :=
    LinearMap.congr_fun (a.hasBidegree.commute_sign (by decide)).eq
  have hnil : ∀ (p q : ℕ) u v, (a.Δ ^ p) u = 0 → (b.Δ ^ q) v = 0 →
      (Δ ^ (p + q)) (tmul X L u v) = 0 := by
    intro p
    induction p with
    | zero => intro q u v hu _; rw [show u = 0 from hu, zero_tmul, map_zero]
    | succ p ihp =>
      intro q
      induction q with
      | zero => intro u v _ hv; rw [show v = 0 from hv, tmul_zero, map_zero]
      | succ q ihq =>
        intro u v hu hv
        rw [show p + 1 + (q + 1) = p + (q + 1) + 1 by ring, pow_succ Δ, Module.End.mul_apply, hΔ,
          map_add, ihp (q + 1) (a.Δ u) v (by rwa [← Module.End.mul_apply, ← pow_succ]) hv,
          zero_add, show p + (q + 1) = p + 1 + q by ring]
        exact ihq u (b.Δ v) hu (by rwa [← Module.End.mul_apply, ← pow_succ])
  refine ⟨⟨Δ, fun p q t ht => ?_, fun l => LinearMap.congr_fun (f := Δ * (X.tensor L).xl l)
      (g := (X.tensor L).xl l * Δ + 1) (tensor_ext X L fun u v => ?_),
    fun l => LinearMap.congr_fun (f := Δ * (X.tensor L).xr l)
      (g := (X.tensor L).xr l * Δ + 1) (tensor_ext X L fun u v => ?_),
    LinearMap.congr_fun (f := Δ * (X.tensor L).d) (g := (X.tensor L).d * Δ)
      (tensor_ext X L fun u v => ?_), fun t => ?_⟩⟩
  · refine tensor_piece_induction X L (motive := fun t => Δ t ∈ (X.tensor L).piece (p + -2) (q + 0))
      ?_ (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) t ht
    intro r s u v hu hv
    rw [hΔ]
    refine add_mem ?_ ?_
    · have := tmul_mem_piece X L (a.hasBidegree r s u hu) hv
      rwa [show r + -2 + (p - r) = p + -2 by ring,
        show s + 0 + (q - s) = q + 0 by ring] at this
    · have := tmul_mem_piece X L hu (b.hasBidegree _ _ v hv)
      rwa [show r + (p - r + -2) = p + -2 by ring,
        show s + (q - s + 0) = q + 0 by ring] at this
  · simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, tensor_xl_tmul,
      hΔ, map_add, a.mul_xl, add_tmul]
    abel
  · simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, tensor_xr_tmul,
      hΔ, map_add, b.mul_xr, tmul_add]
    abel
  · simp only [Module.End.mul_apply, tensor_d_tmul, hΔ, map_add, a.map_d, b.map_d, hsign]
    abel
  · refine tensor_induction X L (motive := fun t => ∃ N : ℕ, (Δ ^ N) t = 0) ?_ ?_ t
    · intro u v
      obtain ⟨p, hp⟩ := a.locallyNilpotent u
      obtain ⟨q, hq⟩ := b.locallyNilpotent v
      exact ⟨p + q, hnil p q u v hp hq⟩
    · exact fun _ _ => exists_pow_apply_add_eq_zero

end DiagonalTranslation

end BimoduleComplex

open BimoduleComplex MvPolynomial

variable (k : Type) [CommRing k] (n : ℕ)

/-- The sum of the partial derivatives. -/
def totalPderiv : Module.End k (MvPolynomial (Fin n) k) :=
  ∑ s, (pderiv s).toLinearMap

theorem totalPderiv_apply (f : MvPolynomial (Fin n) k) : totalPderiv k n f = ∑ s, pderiv s f := by
  simp [totalPderiv]

theorem totalPderiv_X_mul (j : Fin n) (f : MvPolynomial (Fin n) k) :
    totalPderiv k n (X j * f) = X j * totalPderiv k n f + f := by
  rw [totalPderiv_apply, totalPderiv_apply, Finset.mul_sum]
  simp [Finset.sum_add_distrib, Pi.single_apply]

theorem exists_totalPderiv_pow_eq_zero (f : MvPolynomial (Fin n) k) :
    ∃ N : ℕ, (totalPderiv k n ^ N) f = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, by rw [pow_one, totalPderiv_apply]; simp⟩
  | add p q hp hq => exact exists_pow_apply_add_eq_zero hp hq
  | mul_X p j hp =>
    obtain ⟨N, hN⟩ := hp
    refine ⟨N + 1, ?_⟩
    have h := LinearMap.congr_fun (pow_succ_mul_of_commutator
      (a := LinearMap.mulLeft k (X j : MvPolynomial (Fin n) k)) (Δ := totalPderiv k n)
      (LinearMap.ext (totalPderiv_X_mul k n j)) N) p
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      pow_apply_eq_zero_of_le N.le_succ hN, hN, map_zero, add_zero] at h
    rwa [mul_comm p]

theorem totalPderiv_mem {a b : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ (if b = 0 then polyPiece k n a else ⊥)) :
    totalPderiv k n f ∈ (if b + 0 = 0 then polyPiece k n (a + -2) else ⊥) := by
  rw [add_zero, ← sub_eq_add_neg]
  split_ifs at hf ⊢
  · rw [totalPderiv_apply]
    exact sum_mem fun s _ => Crossing.pderiv_mem_polyPiece k n s hf
  · rw [(Submodule.mem_bot k).mp hf, map_zero]
    exact zero_mem _

/-- The translation of the regular bimodule: the sum of the partial derivatives. -/
def regularTranslation : DiagonalTranslation (regular k n) where
  Δ := totalPderiv k n
  hasBidegree _ _ _ hf := totalPderiv_mem k n hf
  mul_xl := totalPderiv_X_mul k n
  mul_xr := totalPderiv_X_mul k n
  map_d _ := map_zero _
  locallyNilpotent := exists_totalPderiv_pow_eq_zero k n

namespace Crossing

variable (i : Fin (n - 1))

/-- The sum over all strands of the derivatives in the coordinates. -/
def totalCoordDeriv :
    Module.End k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  ∑ s, coordDeriv k n i s

/-- The coefficients of a crossing add up to zero. -/
theorem sum_crossingCoeff : ∑ s, crossingCoeff i s = 0 := by
  rw [Finset.sum_eq_add (lo n i) (hi n i) (lo_ne_hi n i)]
  · simp [crossingCoeff, (lo_ne_hi n i).symm]
  · intro c _ hc
    simp [crossingCoeff, hc.1, hc.2]
  · simp
  · simp

theorem totalCoordDeriv_tmul_one_mul (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    totalCoordDeriv k n i ((X j ⊗ₜ[invariants k n i] 1) * t) =
      (X j ⊗ₜ[invariants k n i] 1) * totalCoordDeriv k n i t + t := by
  rw [totalCoordDeriv, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum,
    ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  simp [coordDeriv_tmul_one_mul]

theorem totalCoordDeriv_one_tmul_mul (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    totalCoordDeriv k n i ((1 ⊗ₜ[invariants k n i] X j) * t) =
      (1 ⊗ₜ[invariants k n i] X j) * totalCoordDeriv k n i t + t := by
  rw [totalCoordDeriv, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum,
    ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  simp only [coordDeriv_one_tmul_mul, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
    sum_crossingCoeff, zero_mul, zero_smul, add_zero]
  rw [Equiv.sum_comp (Braid.BraidGroup.adjSwap n i) fun s => if s = j then (1 : ℤ) else 0,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), one_smul]

theorem totalCoordDeriv_incl (f : MvPolynomial (Fin n) k) :
    totalCoordDeriv k n i (incl k n i f) = incl k n i (totalPderiv k n f) := by
  rw [totalCoordDeriv, LinearMap.sum_apply, totalPderiv_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coordDeriv_apply, mulMap_incl, incl_apply k n i f, nu_tmul, demazure_one (lo_ne_hi n i),
    mul_zero, map_zero, map_zero, mul_zero, sub_zero]

theorem totalCoordDeriv_xi_mul (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    totalCoordDeriv k n i (xi k n i j * t) = xi k n i j * totalCoordDeriv k n i t := by
  rw [xi, sub_mul, map_sub, totalCoordDeriv_tmul_one_mul, totalCoordDeriv_one_tmul_mul, sub_mul]
  abel

theorem exists_totalCoordDeriv_pow_eq_zero
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    ∃ N : ℕ, (totalCoordDeriv k n i ^ N) t = 0 := by
  have h1 : ∀ (N : ℕ) f, (totalCoordDeriv k n i ^ N) (incl k n i f) =
      incl k n i ((totalPderiv k n ^ N) f) := by
    intro N
    induction N with
    | zero => exact fun _ => rfl
    | succ N ih =>
      intro f
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, totalCoordDeriv_incl, ih]
  have h2 : ∀ (N : ℕ) u, (totalCoordDeriv k n i ^ N) (xi k n i (lo n i) * u) =
      xi k n i (lo n i) * (totalCoordDeriv k n i ^ N) u := by
    intro N
    induction N with
    | zero => exact fun _ => rfl
    | succ N ih =>
      intro u
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, totalCoordDeriv_xi_mul, ih]
  obtain ⟨p, hp⟩ := exists_totalPderiv_pow_eq_zero k n (mulMap k n i t)
  obtain ⟨q, hq⟩ := exists_totalPderiv_pow_eq_zero k n (nu k n i t)
  refine ⟨p + q, ?_⟩
  rw [eq_incl_mulMap_sub k n i t, map_sub, h2, h1, h1,
    pow_apply_eq_zero_of_le (Nat.le_add_right p q) hp,
    pow_apply_eq_zero_of_le (Nat.le_add_left q p) hq, map_zero, mul_zero, sub_zero]

theorem totalCoordDeriv_mem {a b : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥)) :
    totalCoordDeriv k n i t ∈ (if b + 0 = 0 then soergelPiece k n i (a + -2 + 1) else ⊥) := by
  rw [add_zero]
  split_ifs at ht ⊢
  · rw [totalCoordDeriv, LinearMap.sum_apply, show a + -2 + 1 = a + 1 - 2 by ring]
    exact sum_mem fun s _ => coordDeriv_mem k n i s ht
  · rw [(Submodule.mem_bot k).mp ht, map_zero]
    exact zero_mem _

/-- The translation of the bimodule of a crossing. -/
def soergelTranslation : DiagonalTranslation (soergel k n i) where
  Δ := totalCoordDeriv k n i
  hasBidegree _ _ _ ht := totalCoordDeriv_mem k n i ht
  mul_xl := totalCoordDeriv_tmul_one_mul k n i
  mul_xr := totalCoordDeriv_one_tmul_mul k n i
  map_d _ := map_zero _
  locallyNilpotent := exists_totalCoordDeriv_pow_eq_zero k n i

theorem totalPderiv_mulMap
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    totalPderiv k n (mulMap k n i t) = mulMap k n i (totalCoordDeriv k n i t) := by
  rw [totalCoordDeriv, LinearMap.sum_apply, map_sum, totalPderiv_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coordDeriv_apply, map_sub, mulMap_incl, mulMap_xi_mul, sub_zero]

theorem totalCoordDeriv_unitMap (f : MvPolynomial (Fin n) k) :
    totalCoordDeriv k n i (unitMap k n i f) = unitMap k n i (totalPderiv k n f) := by
  rw [unitMap_apply, unitMap_apply, ← incl_apply, ← incl_apply, mul_comm (incl k n i f),
    mul_comm (incl k n i (totalPderiv k n f)), unitElement, sub_mul, sub_mul, map_sub,
    totalCoordDeriv_tmul_one_mul, totalCoordDeriv_one_tmul_mul, totalCoordDeriv_incl]
  abel

end Crossing

/-- The complex of every letter has a simultaneous translation. -/
theorem nonempty_diagonalTranslation_letter (a : Fin (n - 1) × Bool) :
    Nonempty (DiagonalTranslation (if a.2 then positiveEH k n a.1 else negativeEH k n a.1)) := by
  obtain ⟨i, _ | _⟩ := a
  · change Nonempty (DiagonalTranslation (negativeEH k n i))
    rw [negativeEH]
    exact DiagonalTranslation.nonempty_cone ((regularTranslation k n).shift 1 (-1))
      (Crossing.soergelTranslation k n i) (Crossing.totalCoordDeriv_unitMap k n i)
  · change Nonempty (DiagonalTranslation (positiveEH k n i))
    rw [positiveEH]
    exact DiagonalTranslation.nonempty_cone (Crossing.soergelTranslation k n i)
      ((regularTranslation k n).shift (-1) 1) (Crossing.totalPderiv_mulMap k n i)

/-- The Rouquier complex of every word has a simultaneous translation. -/
theorem nonempty_diagonalTranslation_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    Nonempty (DiagonalTranslation (rouquierEH k n w)) := by
  induction w with
  | nil => exact ⟨regularTranslation k n⟩
  | cons a w ih =>
    obtain ⟨t⟩ := ih
    obtain ⟨s⟩ := nonempty_diagonalTranslation_letter k n a
    exact DiagonalTranslation.nonempty_tensor s t

namespace BimoduleComplex.DiagonalTranslation

open TwistedAction

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} (t : DiagonalTranslation M)
  (S : Finset (Fin n))

/-- The translation commutes with the Koszul differential. -/
theorem commute_koszulOn : Commute (M.koszulOn S) (M.componentwise S t.Δ) := by
  refine (Commute.sum_right _ _ _ fun i _ => ?_).symm
  refine (Commute.map (LinearMap.ext fun m => ?_) _).mul_right (M.commute_componentwise_wedge S _ i)
  simp only [Module.End.mul_apply, theta_apply, map_sub, t.mul_xl, t.mul_xr]
  abel

/-- The translation on Hochschild cohomology. -/
def hochschildΔ : Module.End k (M.HochschildTotal S) :=
  OperatorHomology.act (M.componentwise S t.Δ) (t.commute_koszulOn S)

theorem hochschildΔ_mul_hochschildX (i : Fin n) :
    t.hochschildΔ S * hochschildX M S i = hochschildX M S i * t.hochschildΔ S + 1 :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (funext fun I => t.mul_xl i (v.1 I))))

theorem commute_hochschildDifferential :
    Commute (M.hochschildDifferential S) (t.hochschildΔ S) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (funext fun I => (t.map_d (v.1 I)).symm)))

theorem exists_hochschildΔ_pow_eq_zero (z : M.HochschildTotal S) :
    ∃ N : ℕ, (t.hochschildΔ S ^ N) z = 0 := by
  refine OperatorHomology.exists_act_pow_apply_eq_zero (t.commute_koszulOn S) (fun φ => ?_) z
  choose N hN using fun I => t.locallyNilpotent (φ I)
  refine ⟨Finset.univ.sup N, funext fun I => ?_⟩
  rw [← map_pow, componentwise_apply]
  exact pow_apply_eq_zero_of_le (Finset.le_sup (Finset.mem_univ I)) (hN I)

variable [Algebra ℚ k]

include t in
/-- The variables are injective on Hochschild cohomology. -/
theorem injective_hochschildX (i : Fin n) : Function.Injective (hochschildX M S i) :=
  injective_of_commutator (t.hochschildΔ_mul_hochschildX S i) (t.exists_hochschildΔ_pow_eq_zero S)

include t in
/-- The variables are injective on the homology of Hochschild cohomology. -/
theorem injective_act_hochschildX (i : Fin n)
    (h : Commute (M.hochschildDifferential S) (hochschildX M S i)) :
    Function.Injective (OperatorHomology.act (hochschildX M S i) h) := by
  refine injective_of_commutator
    (Δ := OperatorHomology.act (t.hochschildΔ S) (t.commute_hochschildDifferential S)) ?_
    (OperatorHomology.exists_act_pow_apply_eq_zero _ (t.exists_hochschildΔ_pow_eq_zero S))
  rw [OperatorHomology.act_mul_act, OperatorHomology.act_mul_act]
  exact Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (LinearMap.congr_fun (t.hochschildΔ_mul_hochschildX S i) v.1)))

end BimoduleComplex.DiagonalTranslation

end Soergel
