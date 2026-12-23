import Canon.Lemmas.Soergel.MellitCochains
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.RestrictVariables
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The cochains on Mellit's space in the basis `e_1, …, e_{n-1}`

The space `V = ⊕ k e_i / ∑ e_i` has the basis formed by the classes of `e_1, …, e_{n-1}`. An
alternating `p`-linear map from `V` is determined by its values on the increasing `p`-tuples of
basis vectors, which are arbitrary balanced elements, and the differential becomes the Koszul
differential of the operators `m ↦ x_i m - m x_i` with `i < n`.

## Main results

* `Soergel.mellitSpaceEquiv`: the coordinates of `V` in the basis `e_1, …, e_{n-1}`.
* `Soergel.BimoduleComplex.mellitEval`: the values of a cochain on the basis.
* `Soergel.BimoduleComplex.mellitEval_mellitD_apply`: the differential in terms of these values.
-/

open Module

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- The last coordinate of a tuple, and zero on the empty tuple. -/
def lastCoord (k : Type) [CommRing k] (n : ℕ) : (Fin n → k) →ₗ[k] k :=
  if h : 0 < n then LinearMap.proj ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0

/-- The tuple of length `n` with the given first `n - 1` coordinates and the last one zero. -/
def mellitExtend (k : Type) [CommRing k] (n : ℕ) : (Fin (n - 1) → k) →ₗ[k] (Fin n → k) where
  toFun d i := if h : (i : ℕ) < n - 1 then d ⟨i, h⟩ else 0
  map_add' d d' := by funext i; by_cases h : (i : ℕ) < n - 1 <;> simp [h]
  map_smul' c d := by funext i; by_cases h : (i : ℕ) < n - 1 <;> simp [h]

/-- The first `n - 1` coordinates of the extended tuple are the given ones. -/
theorem mellitExtend_castLE (d : Fin (n - 1) → k) (i : Fin (n - 1)) :
    mellitExtend k n d (Fin.castLE (Nat.sub_le n 1) i) = d i := by
  simp [mellitExtend]

/-- The last coordinate of the extended tuple is zero. -/
theorem lastCoord_mellitExtend (d : Fin (n - 1) → k) : lastCoord k n (mellitExtend k n d) = 0 := by
  unfold lastCoord
  split_ifs with h
  · simp [mellitExtend]
  · rfl

/-- The coordinates of `V` in the basis formed by the classes of `e_1, …, e_{n-1}`: the class of
`c` has the coordinates `c_i - c_n`. -/
def mellitSpaceEquiv (k : Type) [CommRing k] (n : ℕ) : mellitSpace k n ≃ₗ[k] (Fin (n - 1) → k) where
  toLinearMap := Submodule.liftQ _
    (LinearMap.pi fun i : Fin (n - 1) =>
      (LinearMap.proj (Fin.castLE (Nat.sub_le n 1) i) - lastCoord k n : (Fin n → k) →ₗ[k] k))
    (by
      rw [Submodule.span_le]
      rintro c rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext i
      have hi : 0 < n := by have := i.isLt; omega
      simp [lastCoord, hi])
  invFun d := Submodule.Quotient.mk (mellitExtend k n d)
  left_inv v := by
    induction v using Submodule.Quotient.induction_on with
    | _ c =>
      change Submodule.Quotient.mk (mellitExtend k n fun i : Fin (n - 1) =>
        c (Fin.castLE (Nat.sub_le n 1) i) - lastCoord k n c) = Submodule.Quotient.mk c
      rw [Submodule.Quotient.eq]
      refine Submodule.mem_span_singleton.mpr ⟨-lastCoord k n c, ?_⟩
      funext i
      have hn : 0 < n := i.pos
      by_cases h : (i : ℕ) < n - 1
      · simp [mellitExtend, h]
      · have hi : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
          Fin.ext (show (i : ℕ) = n - 1 by have := i.isLt; omega)
        simp [mellitExtend, lastCoord, hn, hi]
  right_inv d := by
    funext i
    change mellitExtend k n d (Fin.castLE (Nat.sub_le n 1) i) -
      lastCoord k n (mellitExtend k n d) = d i
    rw [mellitExtend_castLE, lastCoord_mellitExtend, sub_zero]

/-- The basis of `V` formed by the classes of `e_1, …, e_{n-1}`. -/
noncomputable def mellitBasis (k : Type) [CommRing k] (n : ℕ) :
    Basis (Fin (n - 1)) k (mellitSpace k n) :=
  Basis.ofEquivFun (mellitSpaceEquiv k n)

/-- The `i`-th basis vector of `V` is the class of `e_i`. -/
theorem mellitBasis_apply (i : Fin (n - 1)) :
    mellitBasis k n i = Submodule.Quotient.mk (mellitExtend k n (Pi.single i 1)) := by
  rw [mellitBasis, Basis.coe_ofEquivFun]
  rfl

/-- The sign of the Koszul differential at the `q`-th element of a set, in increasing order. -/
theorem BimoduleComplex.koszulSign_orderEmbOfFin {m p : ℕ} (I : Finset (Fin m))
    (h : I.card = p + 1) (q : Fin (p + 1)) :
    BimoduleComplex.koszulSign I (I.orderEmbOfFin h q) = (-1) ^ (q : ℕ) := by
  unfold BimoduleComplex.koszulSign
  congr 1
  have hI : I.filter (fun i' => i' < I.orderEmbOfFin h q) =
      (Finset.Iio q).map (I.orderEmbOfFin h).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hi, hlt⟩
      have hi' : i ∈ Finset.map (I.orderEmbOfFin h).toEmbedding Finset.univ := by
        rw [Finset.map_orderEmbOfFin_univ]; exact hi
      obtain ⟨q', -, rfl⟩ := Finset.mem_map.mp hi'
      exact ⟨q', (I.orderEmbOfFin h).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨q', hq', rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem I h q', (I.orderEmbOfFin h).lt_iff_lt.mpr hq'⟩
  rw [hI, Finset.card_map, Fin.card_Iio]

/-- The increasing enumeration of a set without its `q`-th element is the increasing enumeration
of the set with the `q`-th place left out. -/
theorem orderEmbOfFin_succAbove {m p : ℕ} (I : Finset (Fin m)) (h : I.card = p + 1)
    (q : Fin (p + 1)) (h' : (I.erase (I.orderEmbOfFin h q)).card = p) (x : Fin p) :
    I.orderEmbOfFin h (q.succAbove x) = (I.erase (I.orderEmbOfFin h q)).orderEmbOfFin h' x := by
  have := Finset.orderEmbOfFin_unique (s := I.erase (I.orderEmbOfFin h q)) h'
    (f := fun x => I.orderEmbOfFin h (q.succAbove x))
    (fun x => Finset.mem_erase.mpr
      ⟨fun hx => Fin.succAbove_ne q x ((I.orderEmbOfFin h).injective hx),
        Finset.orderEmbOfFin_mem I h _⟩)
    (fun x y hxy => (I.orderEmbOfFin h).lt_iff_lt.mpr (Fin.strictMono_succAbove q hxy))
  exact congrFun this x

namespace BimoduleComplex

variable (M : BimoduleComplex k n)

/-- On a complex all of whose terms are modules over `R ⊗_{R^S} R` every element is balanced. -/
theorem balancedPart_eq_top
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) :
    M.balancedPart = ⊤ :=
  eq_top_iff.mpr fun m _ f hf => LinearMap.congr_fun (hM f hf) m

/-- On such a complex the sum of the variables acts in the same way on both sides. -/
theorem sum_xl_eq_sum_xr
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) :
    ∑ i, M.xl i = ∑ i, M.xr i := by
  refine LinearMap.ext fun m => ?_
  have h := M.sum_theta_of_mem_balancedPart
    (m := m) (by rw [M.balancedPart_eq_top hM]; exact Submodule.mem_top)
  simp only [theta, LinearMap.sub_apply, Finset.sum_sub_distrib, sub_eq_zero] at h
  simpa [LinearMap.sum_apply] using h

/-- The `i`-th basis vector of `V` acts by `m ↦ x_i m - m x_i`. -/
theorem coe_mellitTheta_mellitBasis (i : Fin (n - 1)) (m : M.balancedPart) :
    (M.mellitTheta (mellitBasis k n i) m : M.carrier) =
      M.theta (Fin.castLE (Nat.sub_le n 1) i) m := by
  rw [mellitBasis_apply, coe_mellitTheta_mk,
    Finset.sum_eq_single (Fin.castLE (Nat.sub_le n 1) i)]
  · rw [mellitExtend_castLE, Pi.single_eq_same, one_smul]
  · intro l _ hl
    have h0 : mellitExtend k n (Pi.single i 1) l = 0 := by
      unfold mellitExtend
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · rw [Pi.single_eq_of_ne]
        intro h'
        exact hl (Fin.ext (by simp [← h']))
      · rfl
    rw [h0, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The values of a cochain on the increasing tuples of basis vectors: a family of elements
indexed by the sets of basis vectors. -/
noncomputable def mellitEval : M.MellitCochains →ₗ[k] (Finset (Fin (n - 1)) → M.carrier) where
  toFun φ I := (φ I.card fun q => mellitBasis k n (I.orderEmbOfFin rfl q) : M.balancedPart)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a cochain at a set with `p` elements is the value of its component of
degree `p`. -/
theorem mellitEval_apply_of_card (φ : M.MellitCochains) (I : Finset (Fin (n - 1))) {p : ℕ}
    (h : I.card = p) :
    M.mellitEval φ I =
      ((φ p fun q => mellitBasis k n (I.orderEmbOfFin h q) : M.balancedPart) : M.carrier) := by
  subst h
  rfl

/-- The linear map from the exterior power that an alternating map from `V` induces, on the
basis of the exterior power. -/
theorem alternatingMapLinearEquiv_mellitBasis (p : ℕ)
    (f : mellitSpace k n [⋀^Fin p]→ₗ[k] M.balancedPart) (s : Set.powersetCard (Fin (n - 1)) p) :
    exteriorPower.alternatingMapLinearEquiv f ((mellitBasis k n).exteriorPower p s) =
      f fun q => mellitBasis k n (s.val.orderEmbOfFin s.prop q) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- A cochain is determined by its values on the increasing tuples of basis vectors. -/
theorem mellitEval_injective : Function.Injective M.mellitEval := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  funext p
  apply exteriorPower.alternatingMapLinearEquiv.injective
  refine ((mellitBasis k n).exteriorPower p).ext fun s => Subtype.ext ?_
  rw [M.alternatingMapLinearEquiv_mellitBasis, ← M.mellitEval_apply_of_card φ s.val s.prop, hφ]
  simp

/-- Every family of balanced elements indexed by the sets of basis vectors consists of the values
of a cochain. -/
theorem exists_mellitEval_eq {ψ : Finset (Fin (n - 1)) → M.carrier}
    (hψ : ∀ I, ψ I ∈ M.balancedPart) : ∃ φ, M.mellitEval φ = ψ := by
  refine ⟨fun p => exteriorPower.alternatingMapLinearEquiv.symm
    (((mellitBasis k n).exteriorPower p).constr k fun s => ⟨ψ s.val, hψ s.val⟩), ?_⟩
  funext I
  have h := M.alternatingMapLinearEquiv_mellitBasis I.card
    (exteriorPower.alternatingMapLinearEquiv.symm
      (((mellitBasis k n).exteriorPower I.card).constr k fun s =>
        (⟨ψ s.val, hψ s.val⟩ : M.balancedPart))) ⟨I, rfl⟩
  rw [LinearEquiv.apply_symm_apply, Basis.constr_basis] at h
  exact (congrArg Subtype.val h).symm

/-- If every element is balanced, every family of elements indexed by the sets of basis vectors
is the family of values of a cochain. -/
theorem mellitEval_surjective
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) :
    Function.Surjective M.mellitEval :=
  fun _ => M.exists_mellitEval_eq fun _ => M.balancedPart_eq_top hM ▸ Submodule.mem_top

/-- Evaluation on the basis turns the differential of the cochains into the Koszul differential
of the operators of all the variables but the last one. -/
theorem mellitEval_mellitD_apply (φ : M.MellitCochains) (I : Finset (Fin (n - 1))) :
    M.mellitEval (M.mellitD φ) I =
      ∑ i ∈ I, koszulSign I i •
        M.theta (Fin.castLE (Nat.sub_le n 1) i) (M.mellitEval φ (I.erase i)) := by
  rcases Nat.eq_zero_or_eq_succ_pred I.card with h0 | hp
  · have hI : I = ∅ := Finset.card_eq_zero.mp h0
    subst hI
    rw [M.mellitEval_apply_of_card _ ∅ Finset.card_empty]
    simp [mellitD]
  · rw [M.mellitEval_apply_of_card _ I hp]
    change ((∑ q : Fin (I.card.pred + 1), (-1) ^ (q : ℕ) •
      M.mellitTheta (mellitBasis k n (I.orderEmbOfFin hp q)) (φ I.card.pred
        (q.removeNth fun q => mellitBasis k n (I.orderEmbOfFin hp q))) : M.balancedPart) :
      M.carrier) = _
    rw [Submodule.coe_sum]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ I hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h' : (I.erase (I.orderEmbOfFin hp q)).card = I.card.pred := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hp q)]; rfl
    rw [Finset.map_orderEmbOfFin_univ I hp]
    change _ = koszulSign I (I.orderEmbOfFin hp q) •
      M.theta (Fin.castLE (Nat.sub_le n 1) (I.orderEmbOfFin hp q))
        (M.mellitEval φ (I.erase (I.orderEmbOfFin hp q)))
    rw [koszulSign_orderEmbOfFin I hp q, M.mellitEval_apply_of_card φ _ h',
      Submodule.coe_smul_of_tower,
      coe_mellitTheta_mellitBasis]
    congr 4
    funext x
    change mellitBasis k n (I.orderEmbOfFin hp (q.succAbove x)) = _
    rw [orderEmbOfFin_succAbove I hp q h' x]

/-- A cochain takes its values in a submodule as soon as its values on the increasing tuples of
basis vectors lie there. -/
theorem apply_mem_of_mellitEval_mem (φ : M.MellitCochains) (P : Submodule k M.carrier) (p : ℕ)
    (h : ∀ I : Finset (Fin (n - 1)), I.card = p → M.mellitEval φ I ∈ P)
    (v : Fin p → mellitSpace k n) : (φ p v : M.carrier) ∈ P := by
  have hv : exteriorPower.alternatingMapLinearEquiv (φ p) (exteriorPower.ιMulti k p v) ∈
      P.comap M.balancedPart.subtype := by
    have htop : (⊤ : Submodule k (⋀[k]^p (mellitSpace k n))) ≤
        (P.comap M.balancedPart.subtype).comap
          (exteriorPower.alternatingMapLinearEquiv (φ p)) := by
      rw [← ((mellitBasis k n).exteriorPower p).span_eq, Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap,
        M.alternatingMapLinearEquiv_mellitBasis, Submodule.subtype_apply,
        ← M.mellitEval_apply_of_card φ s.val s.prop]
      exact h s.val s.prop
    exact htop Submodule.mem_top
  rwa [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hv

/-- The values of a cochain on the basis form a Koszul cochain of the same degrees exactly if the
cochain has these degrees. -/
theorem mellitEval_mem_hochschildCochain_iff (φ : M.MellitCochains) (a j b : ℤ) :
    M.mellitEval φ ∈ (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).hochschildCochain a j b ↔
      φ ∈ M.mellitCochain a j b := by
  constructor
  · intro h p
    refine ⟨M.apply_mem_of_mellitEval_mem φ _ p fun I _ => (h I).1, fun hp => ?_⟩
    have h0 : ∀ v, (φ p v : M.carrier) ∈ (⊥ : Submodule k M.carrier) :=
      M.apply_mem_of_mellitEval_mem φ ⊥ p fun I hI => by
        rw [Submodule.mem_bot]
        exact (h I).2 (by rw [hI]; exact hp)
    ext v
    simpa using h0 v
  · intro h I
    refine ⟨(h I.card).1 _, fun hI => ?_⟩
    change ((φ I.card _ : M.balancedPart) : M.carrier) = 0
    rw [(h I.card).2 hI]
    rfl

/-- There are no cochains but zero of a degree in which the Koszul complex of all the variables
but the last one has none. -/
theorem mellitCochain_eq_bot (a j b : ℤ)
    (h : (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).hochschildCochain a j b = ⊥) :
    M.mellitCochain a j b = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  have h1 := (M.mellitEval_mem_hochschildCochain_iff φ a j b).mpr hφ
  rw [h] at h1
  replace h1 : M.mellitEval φ = 0 := (Submodule.mem_bot k).mp h1
  exact (Submodule.mem_bot k).mpr (M.mellitEval_injective (h1.trans (map_zero _).symm))

end BimoduleComplex

end Soergel
