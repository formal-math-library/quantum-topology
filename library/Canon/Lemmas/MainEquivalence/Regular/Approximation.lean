import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwasawa
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.RootMoves

/-!
# Approximation of loops by elements of a Borel subgroup

Let a field `K` be embedded in `k((t))` in finitely many ways such that it is dense in the product.
Then loops at these places are, up to arcs on the right, the values of one element of a Borel
subgroup over `K`. By the Iwasawa decomposition it is enough to approximate translations, which is
a question of orders, and unipotent loops. For the latter one proves that a family `u` of unipotent
loops has, for every family `c` of loops, a unipotent element `m` over `K` with `m⁻¹ u` in
`c G(k⟦t⟧) c⁻¹`: this passes to products, and for root points it is the continuity of conjugation.

## Main results

* `HopfAlgebra.CellDatum.exists_mem_rootSubgroup_forall`: approximation of unipotent loops.
* `HopfAlgebra.CellDatum.exists_forall_inv_mul_mem_range`: loops at finitely many places.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open Polynomial LaurentSeries

universe u

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- A polynomial is bounded on series without polar part. -/
theorem exists_forall_eval_mem_degreeGE (P : (LaurentSeries k)[X]) :
    ∃ n, ∀ r ∈ degreeGE (k := k) 0, P.eval r ∈ degreeGE (k := k) n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨n, hn⟩ := hP
    obtain ⟨m, hm⟩ := hQ
    refine ⟨min n m, fun r hr => ?_⟩
    rw [eval_add]
    exact add_mem (degreeGE_anti (min_le_left _ _) (hn r hr))
      (degreeGE_anti (min_le_right _ _) (hm r hr))
  | monomial j a =>
    refine ⟨a.order, fun r hr => ?_⟩
    have h := mul_mem_degreeGE (n := 0) (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h :
      a ∈ degreeGE a.order) (by simpa using pow_mem_degreeGE hr j)
    simpa using h

/-- A polynomial without polar part at the origin has none near the origin. -/
theorem exists_forall_eval_mem_degreeGE_zero {P : (LaurentSeries k)[X]}
    (h0 : P.eval 0 ∈ degreeGE (k := k) 0) :
    ∃ n, ∀ r ∈ degreeGE (k := k) n, P.eval r ∈ degreeGE (k := k) 0 := by
  obtain ⟨n, hn⟩ := exists_forall_eval_mem_degreeGE P.divX
  refine ⟨max 0 (-n), fun r hr => ?_⟩
  rw [← P.divX_mul_X_add, eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero]
  refine add_mem (degreeGE_anti ?_ (mul_mem_degreeGE
    (hn r (degreeGE_anti (le_max_left _ _) hr)) hr)) h0
  omega

/-- A series close to a monomial has its order. -/
theorem order_eq_of_sub_single_mem {r : LaurentSeries k} {n : ℤ}
    (h : r - HahnSeries.single n 1 ∈ degreeGE (k := k) (n + 1)) : r ≠ 0 ∧ r.order = n := by
  have h1 : r.coeff n = 1 := by simpa [sub_eq_zero] using h n (by omega)
  have h0 : r ≠ 0 := by rintro rfl; simp at h1
  refine ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by simp [h1])) ?_⟩
  by_contra hlt
  have := h r.order (by omega)
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
  exact h0 (HahnSeries.coeff_order_eq_zero.1 this)

/-- A dense field has elements of prescribed orders at finitely many places. -/
theorem exists_forall_order_eq {K : Type*} [Field K] [Algebra k K] {S : Type*} [Finite S]
    {ψ : S → K →ₐ[k] LaurentSeries k}
    (hψ : ∀ (r : S → LaurentSeries k) (n : ℤ), ∃ a, ∀ z, ψ z a - r z ∈ degreeGE n) (d : S → ℤ) :
    ∃ a : Kˣ, ∀ z, (ψ z a).order = d z := by
  rcases isEmpty_or_nonempty S with _ | ⟨⟨z₀⟩⟩
  · exact ⟨1, isEmptyElim⟩
  obtain ⟨N, hN⟩ := (Set.finite_range d).bddAbove
  obtain ⟨a, ha⟩ := hψ (fun z => HahnSeries.single (d z) 1) (N + 1)
  have h (z) := order_eq_of_sub_single_mem (degreeGE_anti
    (add_le_add_left (hN ⟨z, rfl⟩) 1) (ha z))
  exact ⟨Units.mk0 a fun h0 => (h z₀).1 (by rw [h0, map_zero]), fun z => (h z).2⟩

end LaurentSeries

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

section Unipotent

variable [Algebra.FiniteType k H]

/-- Conjugates of root points of high order are arcs. -/
theorem exists_forall_conj_x_mem_range (c : LoopGroup k H k) (i : ι) :
    ∃ n, ∀ r ∈ degreeGE (k := k) n,
      c⁻¹ * D.x i r * c ∈ (ArcGroup.toLoopGroup k H k).range := by
  classical
  let ev (r : LaurentSeries k) : (LaurentSeries k)[X] →ₐ[k] LaurentSeries k :=
    (Polynomial.aeval r).restrictScalars k
  let c' : Points k H (LaurentSeries k)[X] := pointsMap k H CAlgHom c
  let p := c'⁻¹ * D.x i (Polynomial.X : (LaurentSeries k)[X]) * c'
  have hp (r : LaurentSeries k) : pointsMap k H (ev r) p = c⁻¹ * D.x i r * c := by
    have hc : pointsMap k H (ev r) c' = c := by
      rw [pointsMap_pointsMap, show (ev r).comp CAlgHom = AlgHom.id k (LaurentSeries k) from
        AlgHom.ext fun a => by simp [ev]]
      rfl
    simp [p, hc, map_x, ev]
  have hval (a : H) (r : LaurentSeries k) :
      (c⁻¹ * D.x i r * c).toAlgHom a = (p.toAlgHom a).eval r := by
    rw [← hp, Points.toAlgHom_pointsMap]
    simp [ev]
  have h0 (a : H) : (p.toAlgHom a).eval 0 ∈ degreeGE (k := k) 0 := by
    rw [← hval, D.x_zero, mul_one, inv_mul_cancel, Points.toAlgHom_one_apply]
    exact algebraMap_mem_degreeGE _
  choose n hn using fun a => exists_forall_eval_mem_degreeGE_zero (h0 a)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  obtain ⟨N, hN⟩ := (s.image n).exists_le
  refine ⟨N, fun r hr => mem_range_of_forall_degreeGE fun a => ?_⟩
  have hle : Algebra.adjoin k (s : Set H) ≤
      (ofPowerSeriesAlgHom k k).range.comap (c⁻¹ * D.x i r * c).toAlgHom :=
    Algebra.adjoin_le fun a ha => mem_degreeGE_zero_iff.1 <| by
      change (c⁻¹ * D.x i r * c).toAlgHom a ∈ degreeGE 0
      rw [hval]
      exact hn a r (degreeGE_anti (hN _ (Finset.mem_image_of_mem n ha)) hr)
  rw [hs] at hle
  exact mem_degreeGE_zero_iff.2 (hle (Algebra.mem_top (x := a)))

variable {K : Type u} [Field K] [Algebra k K] {S : Type*} [Finite S]
  {ψ : S → K →ₐ[k] LaurentSeries k}
  (hψ : ∀ (r : S → LaurentSeries k) (n : ℤ), ∃ a, ∀ z, ψ z a - r z ∈ degreeGE n)

include hψ in
/-- **Approximation.** Unipotent loops at finitely many places come, up to small ones, from one
element over a dense field. -/
theorem exists_mem_rootSubgroup_forall (I : Set ι) {u : S → LoopGroup k H k}
    (hu : ∀ z, u z ∈ D.rootSubgroup I) (c : S → LoopGroup k H k) :
    ∃ m ∈ D.rootSubgroup (R := K) I, ∀ z,
      (c z)⁻¹ * ((pointsMap k H (ψ z) m)⁻¹ * u z) * c z ∈ (ArcGroup.toLoopGroup k H k).range := by
  classical
  let A : Subgroup (S → LoopGroup k H k) :=
    { carrier := {u | ∀ c : S → LoopGroup k H k, ∃ m ∈ D.rootSubgroup (R := K) I, ∀ z,
        (c z)⁻¹ * ((pointsMap k H (ψ z) m)⁻¹ * u z) * c z ∈ (ArcGroup.toLoopGroup k H k).range}
      one_mem' := fun c => ⟨1, one_mem _, fun z => by simp⟩
      mul_mem' := by
        intro u v hu hv c
        obtain ⟨m, hm, h⟩ := hv c
        obtain ⟨m', hm', h'⟩ := hu fun z => pointsMap k H (ψ z) m * c z
        refine ⟨m' * m, mul_mem hm' hm, fun z => ?_⟩
        convert mul_mem (h' z) (h z) using 1
        simp only [map_mul, Pi.mul_apply]
        group
      inv_mem' := by
        intro u hu c
        obtain ⟨m, hm, h⟩ := hu fun z => (u z)⁻¹ * c z
        refine ⟨m⁻¹, inv_mem hm, fun z => ?_⟩
        convert inv_mem (h z) using 1
        simp only [map_inv, Pi.inv_apply]
        group }
  refine (show u ∈ A from Subgroup.pi_mem_of_mulSingle_mem u fun z => ?_) c
  refine (Subgroup.closure_le (A.comap (MonoidHom.mulSingle (fun _ : S => LoopGroup k H k) z))).2
    ?_ (hu z)
  rintro _ ⟨i, hi, r, rfl⟩ c
  choose n hn using fun z => D.exists_forall_conj_x_mem_range (c z) i
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  obtain ⟨a, ha⟩ := hψ (Pi.single z r) N
  refine ⟨D.x i a, D.x_mem_rootSubgroup hi a, fun w => ?_⟩
  convert hn w (-(ψ w a - (Pi.single z r : S → LaurentSeries k) w))
    (neg_mem (degreeGE_anti (hN ⟨w, rfl⟩) (ha w))) using 3
  have h : (Pi.mulSingle z (D.x i r) : S → LoopGroup k H k) w =
      D.x i ((Pi.single z r : S → LaurentSeries k) w) := by
    rcases eq_or_ne w z with rfl | h
    · simp
    · simp [h, D.x_zero]
  rw [map_x, MonoidHom.mulSingle_apply, h, D.x_inv, ← D.x_add, neg_sub, neg_add_eq_sub]

end Unipotent

variable {K : Type u} [Field K] [Algebra k K] {S : Type*} [Finite S]
  {ψ : S → K →ₐ[k] LaurentSeries k}
  (hψ : ∀ (r : S → LaurentSeries k) (n : ℤ), ∃ a, ∀ z, ψ z a - r z ∈ degreeGE n)
include hψ

omit hψ [Finite S] in
/-- A torus loop of the orders of a translation is this translation times an arc. -/
theorem inv_tpow_mul_tor_mem_torusArcs {t : Multiplicative X →* LaurentSeries k} {y : Y}
    (h : ∀ x, t (ofAdd x) ∈ degreeGE (k := k) (D.P.toLinearMap x y)) :
    (D.tpow (ofAdd y))⁻¹ * D.tor t ∈ D.torusArcs := by
  refine ⟨cocharacterPoint (D.P.toLinearMap.flip y) (unitT k)⁻¹ * t, fun x => ?_, ?_⟩
  · have h2 := mul_mem_degreeGE (single_mem_degreeGE (-D.P.toLinearMap x.toAdd y) (1 : k))
      (h x.toAdd)
    rw [neg_add_cancel] at h2
    rw [← coe_unitT_zpow, zpow_neg, ← inv_zpow] at h2
    simpa [cocharacterPoint] using h2
  · rw [tor, torusPoint_mul]
    refine congrArg₂ (· * ·) (eq_inv_of_mul_eq_one_right ?_) rfl
    change D.tor _ * _ = 1
    rw [tor, ← torusPoint_mul, ← torusPoint_one D.torus]
    refine congrArg _ (MonoidHom.ext fun x => ?_)
    simp [cocharacterPoint, (unitT k).ne_zero, zpow_ne_zero]

/-- Torus points over a dense field have all orders at finitely many places. -/
theorem exists_forall_inv_tor_mul_tpow_mem_range [Module.Finite ℤ X] (y : S → Y) :
    ∃ t : Multiplicative X →* K, ∀ z, (pointsMap k H (ψ z) (D.tor t))⁻¹ * D.tpow (ofAdd (y z)) ∈
      (ArcGroup.toLoopGroup k H k).range := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : IsAddTorsionFree X := .of_isTorsionFree ℤ X
  let e := Module.Free.chooseBasis ℤ X
  choose f hf using fun j => exists_forall_order_eq hψ fun z =>
    D.P.toLinearMap (e j) (y z)
  let t : Multiplicative X →* K := (Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft
    (e.constr ℤ fun j => Additive.ofMul (f j)).toAddMonoidHom)
  refine ⟨t, fun z => D.torusArcs_le_range ?_⟩
  rw [map_tor, ← inv_mem_iff, mul_inv_rev, inv_inv]
  have hne (x) : ψ z (t x) ≠ 0 := fun h => (t.toHomUnits x).ne_zero ((map_eq_zero _).1 h)
  let d : X →ₗ[ℤ] ℤ := ({
    toFun := fun x => (ψ z (t (ofAdd x))).order
    map_zero' := by simp
    map_add' := fun x y => by
      rw [ofAdd_add, map_mul, map_mul, HahnSeries.order_mul (hne _) (hne _)] } :
        X →+ ℤ).toIntLinearMap
  have hd : d = D.P.toLinearMap.flip (y z) := e.ext fun j => Eq.trans (congrArg
    (fun a : Additive Kˣ => (ψ z (Additive.toMul a : Kˣ)).order) (e.constr_basis ℤ _ j)) (hf j z)
  refine D.inv_tpow_mul_tor_mem_torusArcs fun x m hm => HahnSeries.coeff_eq_zero_of_lt_order ?_
  exact hm.trans_eq (LinearMap.congr_fun hd x).symm

/-- **One element of a Borel subgroup over a dense field trivialises loops at finitely many
places**, up to arcs. -/
theorem exists_forall_inv_mul_mem_range [Algebra.FiniteType k H] [Infinite k] [Finite ι]
    [D.P.IsReduced] [Module.Finite ℤ X] (b : D.P.Base) (g : S → LoopGroup k H k) :
    ∃ m ∈ D.rootSubgroup (R := K) {i | b.IsPos i}, ∃ t : Multiplicative X →* K,
      ∀ z, (pointsMap k H (ψ z) (m * D.tor t))⁻¹ * g z ∈ (ArcGroup.toLoopGroup k H k).range := by
  choose u hu y h hg using fun z => D.exists_loopUnipotent_mul b (g z)
  obtain ⟨t, ht⟩ := D.exists_forall_inv_tor_mul_tpow_mem_range hψ y
  have hu' (z) : u z ∈ D.rootSubgroup {i | b.IsPos i} :=
    (Subgroup.closure_le _).2 (by
      rintro _ ⟨i, hi, r, rfl⟩
      exact D.x_mem_rootSubgroup hi r) (hu z)
  obtain ⟨m, hm, hmz⟩ := D.exists_mem_rootSubgroup_forall hψ {i | b.IsPos i} hu'
    fun z => pointsMap k H (ψ z) (D.tor t)
  refine ⟨m, hm, t, fun z => ?_⟩
  convert mul_mem (mul_mem (hmz z) (ht z)) ⟨h z, rfl⟩ using 1
  rw [hg, map_mul]
  group

end HopfAlgebra.CellDatum
