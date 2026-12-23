import Canon.Lemmas.QuantumAffine.Coefficient
import Canon.Lemmas.QuantumAffine.MonomialSeries
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Module

/-!
# Lowering currents on joint generalised eigenspaces

A bundle of operators with those relations of a quantum loop algebra at central charge one that
the lowering argument uses. Its main result: a lowering current at node `i` connects the joint
generalised eigenspace of a monomial `m` only to those of `m A (i, c)⁻¹`.
-/

open Module

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Index of a Cartan mode: `Sum.inl (j, n)` for `φ⁺ (j, n)` and `Sum.inr (j, n)` for
`φ⁻ (j, -n)`. -/
abbrev CartanIndex (I : Type*) := (I × ℕ) ⊕ (I × ℕ)

/-- The mode `N` of the difference `φ⁺ i - φ⁻ i` of the Cartan series. -/
def cartanDifference (φ : CartanIndex I → End K V) (i : I) (N : ℤ) : End K V :=
  (if 0 ≤ N then φ (.inl (i, N.toNat)) else 0) - if N ≤ 0 then φ (.inr (i, (-N).toNat)) else 0

/-- The exchange relations of the Cartan series with one current `x` whose degree at node `j` is
`t j`. -/
structure ExchangeRelations (φ : CartanIndex I → End K V) (t : I → K) (x : ℤ → End K V) : Prop where
  /-- The zero mode of `φ⁺` moves past a mode of the current. -/
  zero : ∀ j n, φ (.inl (j, 0)) * x n = t j • (x n * φ (.inl (j, 0)))
  /-- The exchange with `φ⁺`. -/
  plus : ∀ j (m : ℕ) n, φ (.inl (j, m + 1)) * x n - t j • (φ (.inl (j, m)) * x (n + 1)) =
    t j • (x n * φ (.inl (j, m + 1))) - x (n + 1) * φ (.inl (j, m))
  /-- The exchange with `φ⁻`. -/
  minus : ∀ j (m : ℕ) n, φ (.inr (j, m)) * x n - t j • (x n * φ (.inr (j, m))) =
    t j • (φ (.inr (j, m + 1)) * x (n + 1)) - x (n + 1) * φ (.inr (j, m + 1))

/-- The operators of a module over a quantum loop algebra with the relations used by the lowering
argument: commuting Cartan modes, their exchange with the currents, and the commutator of raising
and lowering currents. -/
structure LoopAction (C : I → I → ℤ) (d : I → ℕ) (q : Kˣ) (V : Type*) [AddCommGroup V]
    [Module K V] where
  /-- The modes of the raising currents. -/
  xPlus : I → ℤ → End K V
  /-- The modes of the lowering currents. -/
  xMinus : I → ℤ → End K V
  /-- The Cartan modes. -/
  cartan : CartanIndex I → End K V
  /-- The Cartan modes commute. -/
  cartan_comm : ∀ x y, Commute (cartan x) (cartan y)
  /-- The two zero modes are mutually inverse. -/
  cartan_zero_mul : ∀ j, cartan (.inl (j, 0)) * cartan (.inr (j, 0)) = 1
  /-- The exchange of the Cartan series with a lowering current. -/
  lowering_exchange : ∀ i, ExchangeRelations cartan
    (fun j => ((q ^ (-((d j : ℤ) * C j i)) : Kˣ) : K)) (xMinus i)
  /-- The exchange of the Cartan series with a raising current. -/
  raising_exchange : ∀ i, ExchangeRelations cartan
    (fun j => ((q ^ ((d j : ℤ) * C j i) : Kˣ) : K)) (xPlus i)
  /-- Raising and lowering modes at different nodes commute. -/
  commutator_ne : ∀ i j n m, i ≠ j → Commute (xPlus i n) (xMinus j m)
  /-- At each node either both currents are absent or their modes have the commutator of the
  loop algebra. -/
  commutator : ∀ i, (∀ n, xPlus i n = 0 ∧ xMinus i n = 0) ∨
    ∀ n m, ((q : K) ^ d i - ((q : K) ^ d i)⁻¹) •
      (xPlus i n * xMinus i m - xMinus i m * xPlus i n) = cartanDifference cartan i (n + m)

/-- The eigenvalues of the Cartan modes attached to an exponent vector: the coefficients of its
two series at each node. -/
noncomputable def monomialEigen (d : I → ℕ) (q : Kˣ) (m : I × Kˣ →₀ ℤ) : CartanIndex I → K :=
  Sum.elim
    (fun x => PowerSeries.coeff x.2 (((monomialSeries (fun i => q ^ d i) x.1 m).toMul :
      (PowerSeries K)ˣ) : PowerSeries K))
    (fun x => PowerSeries.coeff x.2 (((monomialSeriesInfty (fun i => q ^ d i) x.1 m).toMul :
      (PowerSeries K)ˣ) : PowerSeries K))

/-- Distinct monomials have distinct eigenvalues. -/
theorem monomialEigen_injective {d : I → ℕ} {q : Kˣ} (hd : ∀ i, 0 < d i)
    (hq : ¬ IsOfFinOrder q) : Function.Injective (monomialEigen (K := K) d q) := by
  intro m m' h
  refine monomialSeries_injective (fun i hf => hq (hf.of_pow (hd i).ne')) fun j => ?_
  exact congrArg Additive.ofMul (Units.ext (PowerSeries.ext fun n =>
    congrFun h (.inl (j, n))))

/-- Scalars approximating two mutually inverse commuting operators up to nilpotents are mutually
inverse. -/
theorem mul_eq_one_of_isNilpotent_sub {W : Type*} [AddCommGroup W] [Module K W] [Nontrivial W]
    {f g : End K W} {a b : K} (hf : IsNilpotent (f - algebraMap K _ a))
    (hg : IsNilpotent (g - algebraMap K _ b)) (hc : Commute f g) (h : f * g = 1) : a * b = 1 := by
  have hn : IsNilpotent (algebraMap K (End K W) (1 - a * b)) := by
    rw [show algebraMap K (End K W) (1 - a * b) =
        (f - algebraMap K _ a) * g + algebraMap K _ a * (g - algebraMap K _ b) by
      rw [map_sub, map_one, map_mul, ← h, sub_mul, mul_sub]; abel]
    have h1 : Commute (f - algebraMap K _ a) g := hc.sub_left (Algebra.commutes a g)
    have h2 : Commute (algebraMap K (End K W) a) (g - algebraMap K _ b) := Algebra.commutes a _
    refine Commute.isNilpotent_add ?_ (h1.isNilpotent_mul_right hf) (h2.isNilpotent_mul_left hg)
    have e1 : Commute ((f - algebraMap K _ a) * g) (algebraMap K (End K W) a) :=
      (Algebra.commutes a _).symm
    have e2 : Commute ((f - algebraMap K _ a) * g) (g - algebraMap K (End K W) b) :=
      ((h1.mul_left (Commute.refl g))).sub_right (Algebra.commutes b _).symm
    exact e1.mul_right e2
  rw [IsNilpotent.map_iff (algebraMap K (End K W)).injective] at hn
  exact (sub_eq_zero.mp hn.eq_zero).symm

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V)

/-- The commutator of the loop algebra holds at every node. -/
def IsFull : Prop :=
  ∀ i n m, ((q : K) ^ d i - ((q : K) ^ d i)⁻¹) •
    (A.xPlus i n * A.xMinus i m - A.xMinus i m * A.xPlus i n) =
      cartanDifference A.cartan i (n + m)

/-- The joint generalised eigenspace of the Cartan modes. -/
def lSpace (p : CartanIndex I → K) : Submodule K V :=
  ⨅ x, (A.cartan x).maxGenEigenspace (p x)

/-- Each joint generalised eigenspace is stable under the Cartan modes. -/
theorem mapsTo_lSpace (p : CartanIndex I → K) (x : CartanIndex I) :
    Set.MapsTo (A.cartan x) (A.lSpace p) (A.lSpace p) := by
  intro v hv
  simp only [lSpace, SetLike.mem_coe, Submodule.mem_iInf] at hv ⊢
  exact fun y => End.mapsTo_maxGenEigenspace_of_comm (A.cartan_comm y x) _ (hv y)

/-- Joint generalised eigenspaces are independent. -/
theorem iSupIndep_lSpace : iSupIndep A.lSpace :=
  End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A.cartan fun x y _ =>
    End.mapsTo_maxGenEigenspace_of_comm (A.cartan_comm y x) _

/-- The sum of the eigenspaces other than that of `p`. -/
def otherSpaces (p : CartanIndex I → K) : Submodule K V :=
  ⨆ r ∈ {r | r ≠ p}, A.lSpace r

/-- The joint generalised eigenspaces span a finite-dimensional module over an algebraically
closed field. -/
theorem iSup_lSpace [IsAlgClosed K] [FiniteDimensional K V] : ⨆ p, A.lSpace p = ⊤ :=
  End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo A.cartan
    (fun x y _ => End.mapsTo_maxGenEigenspace_of_comm (A.cartan_comm y x) _)
    fun x => End.iSup_maxGenEigenspace_eq_top (A.cartan x)

/-- An eigenspace and the sum of the others span. -/
theorem lSpace_sup_otherSpaces [IsAlgClosed K] [FiniteDimensional K V]
    (p : CartanIndex I → K) : A.lSpace p ⊔ A.otherSpaces p = ⊤ := by
  rw [eq_top_iff, ← A.iSup_lSpace]
  refine iSup_le fun r => ?_
  rcases eq_or_ne r p with rfl | h
  · exact le_sup_left
  · exact le_trans (le_biSup A.lSpace (show r ∈ {r | r ≠ p} from h)) le_sup_right

/-- A lowering mode at node `i` maps a part of the eigenspace of the monomial `m` only into the
eigenspaces of `m A (i, c)⁻¹`; the constant `c` is the ratio of a nonzero coefficient. -/
theorem exists_rootExponent_of_component [IsAlgClosed K] [FiniteDimensional K V] [Fintype I]
    [DecidableEq I] (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q) (i : I) {m : I × Kˣ →₀ ℤ}
    {p' : CartanIndex I → K} (U : Submodule K V) (hU : U ≤ A.lSpace (monomialEigen d q m))
    (hUc : ∀ x, Set.MapsTo (A.cartan x) U U)
    (h : ∃ n, ∃ v ∈ U, A.xMinus i n v ∉ A.otherSpaces p') :
    ∃ (c : Kˣ) (v : V) (l : Dual K V), v ∈ U ∧ l (A.xMinus i 0 v) ≠ 0 ∧
      (∀ n : ℤ, l (A.xMinus i n v) = (c : K) ^ n * l (A.xMinus i 0 v)) ∧
      p' = monomialEigen d q (m - rootExponent C d q i c) := by
  set R := A.otherSpaces p' with hR
  set p := monomialEigen d q m with hp
  have hRc : ∀ x, R ≤ R.comap (A.cartan x) := fun x => iSup₂_le fun r hr v hv =>
    (le_biSup A.lSpace hr) (A.mapsTo_lSpace r x hv)
  let φ : CartanIndex I → End K (V ⧸ R) := fun x => R.mapQ R (A.cartan x) (hRc x)
  let ψ : CartanIndex I → End K U := fun x => (A.cartan x).restrict (hUc x)
  let f : ℤ → U →ₗ[K] V ⧸ R := fun n => R.mkQ ∘ₗ A.xMinus i n ∘ₗ U.subtype
  have hφn : ∀ x, IsNilpotent (φ x - algebraMap K _ (p' x)) := by
    intro x
    refine ⟨finrank K V, LinearMap.ext fun w => ?_⟩
    have hpow : ∀ (k : ℕ) (u : V), ((φ x - algebraMap K _ (p' x)) ^ k) (R.mkQ u) =
        R.mkQ (((A.cartan x - p' x • 1) ^ k) u) := by
      intro k
      induction k with
      | zero => intro u; rfl
      | succ k ih =>
        intro u
        rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
        rfl
    obtain ⟨u, rfl⟩ := R.mkQ_surjective w
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
      ((A.lSpace_sup_otherSpaces p').symm ▸ Submodule.mem_top : u ∈ A.lSpace p' ⊔ R)
    rw [map_add, map_add, show R.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero R).mpr hb,
      map_zero, add_zero, hpow]
    have := (Submodule.mem_iInf _).mp ha x
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat] at this
    rw [LinearMap.mem_ker.mp this, map_zero]
    rfl
  have hψn : ∀ x, IsNilpotent (ψ x - algebraMap K _ (p x)) := by
    intro x
    refine ⟨finrank K V, LinearMap.ext fun w => Subtype.ext ?_⟩
    have hpow : ∀ (k : ℕ) (u : U), (((ψ x - algebraMap K _ (p x)) ^ k) u : V) =
        ((A.cartan x - p x • 1) ^ k) u := by
      intro k
      induction k with
      | zero => intro u; rfl
      | succ k ih =>
        intro u
        rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ih]
        rfl
    have := (Submodule.mem_iInf _).mp (hU w.2) x
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat] at this
    rw [hpow, LinearMap.mem_ker.mp this]
    rfl
  obtain ⟨v, l, ⟨n₀, hn₀⟩, hl', hl⟩ := exists_scalar_coefficient φ ψ p' p
    (fun x y => LinearMap.ext fun w => by
      obtain ⟨u, rfl⟩ := R.mkQ_surjective w
      exact congrArg R.mkQ (LinearMap.congr_fun (A.cartan_comm x y).eq u))
    (fun x y => LinearMap.ext fun w => Subtype.ext
      (LinearMap.congr_fun (A.cartan_comm x y).eq (w : V)))
    hφn hψn f (by
      obtain ⟨n, v, hv, hnot⟩ := h
      exact ⟨n, fun h0 => hnot ((Submodule.Quotient.mk_eq_zero R).mp
        (LinearMap.congr_fun h0 ⟨v, hv⟩))⟩)
  let l' : Dual K V := l ∘ₗ R.mkQ
  let g : ℤ → K := fun n => l' (A.xMinus i n v)
  have hg₁ : ∀ x n, l' (A.cartan x (A.xMinus i n v)) = p' x * g n := fun x n => hl' x n
  have hg₂ : ∀ x n, l' (A.xMinus i n (A.cartan x v)) = p x * g n := fun x n => hl x n
  have h0 : ∀ j n, p' (.inl (j, 0)) * g n =
      ((q ^ (-((d j : ℤ) * C j i)) : Kˣ) : K) * p (.inl (j, 0)) * g n := fun j n => by
    have := congrArg l' (LinearMap.congr_fun ((A.lowering_exchange i).zero j n) (v : V))
    simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, hg₁, hg₂, smul_eq_mul] at this
    rw [this]; ring
  have hplus : ∀ j (k : ℕ) n,
      (p' (.inl (j, k + 1)) - ((q ^ (-((d j : ℤ) * C j i)) : Kˣ) : K) * p (.inl (j, k + 1))) * g n =
        (((q ^ (-((d j : ℤ) * C j i)) : Kˣ) : K) * p' (.inl (j, k)) - p (.inl (j, k))) *
          g (n + 1) := fun j k n => by
    have := congrArg l' (LinearMap.congr_fun ((A.lowering_exchange i).plus j k n) (v : V))
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_sub, map_smul,
      hg₁, hg₂, smul_eq_mul] at this
    linear_combination this
  have hminus : ∀ j (k : ℕ) n,
      (p' (.inr (j, k)) - ((q ^ (-((d j : ℤ) * C j i)) : Kˣ) : K) * p (.inr (j, k))) * g n =
        (((q ^ (-((d j : ℤ) * C j i)) : Kˣ) : K) * p' (.inr (j, k + 1)) - p (.inr (j, k + 1))) *
          g (n + 1) := fun j k n => by
    have := congrArg l' (LinearMap.congr_fun ((A.lowering_exchange i).minus j k n) (v : V))
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_sub, map_smul,
      hg₁, hg₂, smul_eq_mul] at this
    linear_combination this
  have hWn : Nontrivial (V ⧸ R) :=
    ⟨f n₀ v, 0, fun h0 => hn₀ (by rw [h0, map_zero])⟩
  have hUn : Nontrivial U := ⟨v, 0, fun h0 => hn₀ (by rw [h0, map_zero, map_zero])⟩
  have hcancel : ∀ j, p' (.inl (j, 0)) * p' (.inr (j, 0)) = 1 ∧
      p (.inl (j, 0)) * p (.inr (j, 0)) = 1 := by
    intro j
    refine ⟨mul_eq_one_of_isNilpotent_sub (hφn _) (hφn _) ?_ ?_,
      mul_eq_one_of_isNilpotent_sub (hψn _) (hψn _) ?_ ?_⟩
    · exact LinearMap.ext fun w => by
        obtain ⟨u, rfl⟩ := R.mkQ_surjective w
        exact congrArg R.mkQ (LinearMap.congr_fun (A.cartan_comm _ _).eq u)
    · exact LinearMap.ext fun w => by
        obtain ⟨u, rfl⟩ := R.mkQ_surjective w
        exact congrArg R.mkQ (LinearMap.congr_fun (A.cartan_zero_mul j) u)
    · exact LinearMap.ext fun w => Subtype.ext
        (LinearMap.congr_fun (A.cartan_comm _ _).eq (w : V))
    · exact LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun (A.cartan_zero_mul j) (w : V))
  let t : I → K := fun j => ((q ^ (-((d j : ℤ) * C j i)) : Kˣ) : K)
  have ht : t i * t i ≠ 1 := fun he => by
    have h1 : (q ^ (-((d i : ℤ) * C i i)) * q ^ (-((d i : ℤ) * C i i)) : Kˣ) = q ^ (0 : ℤ) := by
      rw [zpow_zero]; exact Units.ext he
    rw [← zpow_add] at h1
    have := injective_zpow_iff_not_isOfFinOrder.mpr hq h1
    rw [hdiag] at this
    have := hd i
    omega
  have hg : ∃ n, g n ≠ 0 := ⟨n₀, hn₀⟩
  obtain ⟨c₀, hc₀, hgeo, -⟩ := exists_ratio_of_exchange hg ht
    (p' := fun k => p' (.inl (i, k))) (p := fun k => p (.inl (i, k)))
    (left_ne_zero_of_mul_eq_one (hcancel i).2) (h0 i) (hplus i)
  have hstep : g (n₀ + 1) = c₀ * g n₀ := by
    rw [hgeo (n₀ + 1), hgeo n₀, zpow_add_one₀ hc₀]; ring
  have hg0 : g 0 ≠ 0 := fun he => hn₀ (by
    show g n₀ = 0
    rw [hgeo n₀, he, mul_zero])
  refine ⟨Units.mk0 c₀ hc₀, v, l', v.2, hg0, hgeo, ?_⟩
  set c := Units.mk0 c₀ hc₀
  funext x
  rcases x with ⟨j, k⟩ | ⟨j, k⟩
  · have hP := series_eq_of_exchange (p' := fun k => p' (.inl (j, k)))
      (p := fun k => p (.inl (j, k))) hn₀ hstep
      (mul_right_cancel₀ hn₀ (h0 j n₀)) fun k => hplus j k n₀
    have hS : PowerSeries.mk (fun k => p (.inl (j, k))) =
        (((monomialSeries (fun i => q ^ d i) j m).toMul : (PowerSeries K)ˣ) : PowerSeries K) :=
      PowerSeries.ext fun k => by rw [PowerSeries.coeff_mk]; rfl
    have hshift : ((linearUnit (c * q ^ (-((d j : ℤ) * C j i))) : (PowerSeries K)ˣ) : PowerSeries K) *
        PowerSeries.mk (fun k => p' (.inl (j, k))) =
        (constUnit (q ^ (-((d j : ℤ) * C j i))) *
          linearUnit (c * (q ^ (-((d j : ℤ) * C j i)))⁻¹) : (PowerSeries K)ˣ) *
          PowerSeries.mk (fun k => p (.inl (j, k))) := by
      rw [coe_linearUnit, mul_comm c, Units.val_mul, Units.val_mul, coe_constUnit, coe_linearUnit]
      refine hP.trans ?_
      congr 1
      rw [Units.val_mul, mul_sub, mul_one, ← mul_assoc, ← map_mul]
      congr 3
      rw [mul_comm (c : K), ← mul_assoc, Units.mul_inv, one_mul]
      rfl
    rw [hS] at hshift
    have hres : PowerSeries.mk (fun k => p' (.inl (j, k))) =
        (((monomialSeries (fun i => q ^ d i) j (m - rootExponent C d q i c)).toMul :
          (PowerSeries K)ˣ) : PowerSeries K) := by
      rw [map_sub, monomialSeries_rootExponent hdiag hoff, toMul_sub, toMul_ofMul,
        div_eq_mul_inv, ← shiftSeries_inv, ← zpow_neg]
      refine (linearUnit (c * q ^ (-((d j : ℤ) * C j i)))).isUnit.mul_left_cancel ?_
      rw [hshift, ← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [shiftSeries]
      have e : ∀ a b l : (PowerSeries K)ˣ, a * b = l * (b * (a * l⁻¹)) := fun a b l => by
        rw [mul_left_comm l b, mul_left_comm l a, mul_inv_cancel, mul_one, mul_comm]
      exact e _ _ _
    exact (PowerSeries.coeff_mk k fun k => p' (.inl (j, k))).symm.trans
      (congrArg (PowerSeries.coeff k) hres)
  · have hP := series_eq_of_exchange_neg (p' := fun k => p' (.inr (j, k)))
      (p := fun k => p (.inr (j, k))) hn₀ hstep
      (by
        have h1 := mul_right_cancel₀ hn₀ (h0 j n₀)
        have h2 := (hcancel j).1
        have h3 := (hcancel j).2
        rw [h1] at h2
        calc t j * p' (.inr (j, 0))
            = t j * p' (.inr (j, 0)) * (p (.inl (j, 0)) * p (.inr (j, 0))) := by rw [h3, mul_one]
          _ = t j * p (.inl (j, 0)) * p' (.inr (j, 0)) * p (.inr (j, 0)) := by ring
          _ = p (.inr (j, 0)) := by rw [h2, one_mul])
      fun k => hminus j k n₀
    have hS : PowerSeries.mk (fun k => p (.inr (j, k))) =
        (((monomialSeriesInfty (fun i => q ^ d i) j m).toMul : (PowerSeries K)ˣ) :
          PowerSeries K) :=
      PowerSeries.ext fun k => by rw [PowerSeries.coeff_mk]; rfl
    set T := q ^ (-((d j : ℤ) * C j i)) with hT
    have hshift : (constUnit (c * T) * linearUnit (c⁻¹ * T⁻¹) : (PowerSeries K)ˣ) *
        PowerSeries.mk (fun k => p' (.inr (j, k))) =
        (constUnit c * linearUnit (c⁻¹ * T) : (PowerSeries K)ˣ) *
          PowerSeries.mk (fun k => p (.inr (j, k))) := by
      refine Eq.trans ?_ (hP.trans ?_)
      · congr 1
        rw [Units.val_mul, coe_constUnit, coe_linearUnit, mul_sub, mul_one, ← mul_assoc, ← map_mul,
          ← Units.val_mul (c * T), show c * T * (c⁻¹ * T⁻¹) = 1 by
            rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul],
          Units.val_one, map_one, one_mul]
        rfl
      · congr 1
        rw [Units.val_mul, coe_constUnit, coe_linearUnit, mul_sub, mul_one, ← mul_assoc, ← map_mul,
          ← Units.val_mul c, mul_inv_cancel_left]
        rfl
    rw [hS] at hshift
    have hres : PowerSeries.mk (fun k => p' (.inr (j, k))) =
        (((monomialSeriesInfty (fun i => q ^ d i) j (m - rootExponent C d q i c)).toMul :
          (PowerSeries K)ˣ) : PowerSeries K) := by
      rw [map_sub, monomialSeriesInfty_rootExponent hdiag hoff, toMul_sub, toMul_ofMul,
        div_eq_mul_inv, ← shiftSeries_inv]
      refine (constUnit (c * T) * linearUnit (c⁻¹ * T⁻¹)).isUnit.mul_left_cancel ?_
      rw [hshift, ← Units.val_mul, ← Units.val_mul, ← hT]
      congr 1
      rw [shiftSeries, inv_inv, constUnit_mul, constUnit_inv]
      have e : ∀ C T L M b : (PowerSeries K)ˣ, C * M * b = C * T * L * (b * (T⁻¹ * M * L⁻¹)) :=
        fun C T L M b => by
          rw [show C * T * L * (b * (T⁻¹ * M * L⁻¹)) = C * (T * T⁻¹) * (L * L⁻¹) * (M * b) by
            simp only [mul_comm, mul_left_comm, mul_assoc], mul_inv_cancel, mul_inv_cancel,
            mul_one, mul_one, mul_assoc]
      exact e _ _ _ _ _
    exact (PowerSeries.coeff_mk k fun k => p' (.inr (j, k))).symm.trans
      (congrArg (PowerSeries.coeff k) hres)

end LoopAction

end QuantumAffine
