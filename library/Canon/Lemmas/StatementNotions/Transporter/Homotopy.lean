/-
A contraction of a family of elements to the Kostant slice.
-/
import Canon.Lemmas.StatementNotions.Transporter.SliceSpace
import Canon.Lemmas.StatementNotions.Transporter.Time
import Mathlib.Algebra.CharZero.Infinite

/-!
# The homotopy to the Kostant slice

Let `(h, e, f)` be a principal `sl₂`-triple in the Lie algebra of a connected semisimple group.  A
family `e + v + q v` over the slice, with `q` of high order at the origin, is joined to `e + v` by a
polynomial homotopy whose members are multiples of conjugates of members of the family.  The
homotopy is the contraction of the slice by the cocharacter of `h / 2`.

## Main results

* `StatementNotions.exists_adjoint_eq_zpow`: the cocharacter.
* `StatementNotions.exists_homotopy`: the homotopy.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module RootPairing TensorProduct WithConv

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section Order

variable {k V W L : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] {σ : k × V → W} (hσ : IsPolynomialMap k σ)
  (h0 : ∀ v, σ (0, v) = 0)

include hσ h0

/-- The pull-back of a polynomial function of order `n` at the origin along a map that vanishes for
`s = 0` is a multiple of `s ^ n`. -/
theorem exists_evalAt_eq_pow_mul {n : ℕ} {p : FunctionRing k W} (hp : p ∈ originIdeal k W ^ n) :
    ∃ p' : FunctionRing k (k × V), ∀ s v, evalAt (σ (s, v)) p = s ^ n * evalAt (s, v) p' := by
  induction n generalizing p with
  | zero => exact ⟨⟨fun x ↦ p (σ x), hσ.comp_mem p.2⟩, fun s v ↦ by rw [pow_zero, one_mul]; rfl⟩
  | succ n ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb ↦ ?_) fun a b ⟨a', ha⟩ ⟨b', hb⟩ ↦
      ⟨a' + b', fun s v ↦ by rw [map_add, map_add, ha, hb, mul_add]⟩
    obtain ⟨a', ha'⟩ := ih ha
    obtain ⟨N, c, hc, hN⟩ := exists_eq_sum_pow ((isPolynomialMap_valueAt (b ⊗ₜ[k] (1 : k))).comp hσ)
    simp only [valueAt_tmul, smul_eq_mul, mul_one] at hN
    let T : FunctionRing k (k × V) := FunctionRing.linear k (k × V) (LinearMap.fst k k V)
    let C (i : ℕ) : FunctionRing k (k × V) := ⟨fun x ↦ c i x.2,
      (isPolynomialMap_linear (LinearMap.snd k k V)).comp_mem (hc i LinearMap.id)⟩
    refine ⟨a' * ∑ i ∈ Finset.range (N - 1), T ^ i * C (i + 1), fun s v ↦ ?_⟩
    have hC : ∀ i, evalAt (s, v) (C i) = c i v := fun i ↦ rfl
    have h1 : evalAt (σ (s, v)) b = s * ∑ i ∈ Finset.range (N - 1), s ^ i * c (i + 1) v := by
      rcases N with _ | N
      · simp [hN]
      · have h2 : c 0 v = 0 := by
          have h3 := hN 0 v
          rw [h0, show evalAt 0 b = 0 from hb, Finset.sum_range_succ'] at h3
          simpa using h3.symm
        rw [hN, Finset.sum_range_succ', h2, mul_zero, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [map_mul, ha', h1, map_mul, map_sum]
    simp only [map_mul, map_pow, hC]
    have hT : evalAt (s, v) T = s := rfl
    rw [hT]
    ring

/-- The pull-back of a polynomial map of order `n` at the origin along a map that vanishes for
`s = 0` is a multiple of `s ^ n`. -/
theorem exists_valueAt_eq_pow_smul [AddCommGroup L] [Module k L] [FiniteDimensional k L] {n : ℕ}
    {q : FunctionRing k W ⊗[k] L} (hq : q ∈ originIdeal k W ^ n •
      (⊤ : Submodule (FunctionRing k W) (FunctionRing k W ⊗[k] L))) :
    ∃ q' : FunctionRing k (k × V) ⊗[k] L,
      ∀ s v, valueAt (σ (s, v)) q = s ^ n • valueAt (s, v) q' := by
  refine Submodule.smul_induction_on hq (fun p hp m _ ↦ ?_) fun a b ⟨a', ha⟩ ⟨b', hb⟩ ↦
    ⟨a' + b', fun s v ↦ by rw [map_add, map_add, ha, hb, smul_add]⟩
  obtain ⟨p', hp'⟩ := exists_evalAt_eq_pow_mul hσ h0 hp
  obtain ⟨m', hm'⟩ := exists_valueAt_eq ((isPolynomialMap_valueAt m).comp hσ)
  exact ⟨p' • m', fun s v ↦ by rw [valueAt_smul, valueAt_smul, hp', hm', mul_smul]⟩

end Order

section Contraction

variable {k L V : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {h e f : L} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **The contraction.**  A cocharacter that is `s ^ n` on the part of degree `n` joins the family
`e + j v + q v` to `e + j v`, if `j` is the inclusion of a graded space of degree at most zero. -/
theorem exists_contraction (he : e ∈ weightPiece (k := k) (halfNeutral k h) 1)
    (htop : ⨆ n, weightPiece (k := k) (halfNeutral k h) n = ⊤) {Γ : Type*} [Group Γ]
    {ρ : Representation k Γ L} (hρ : ∀ s : k, s ≠ 0 → ∃ g, ∀ n : ℤ,
      ∀ x ∈ weightPiece (k := k) (halfNeutral k h) n, ρ g x = s ^ n • x)
    {j : V →ₗ[k] L} (hj : Function.Injective j)
    (hj0 : ∀ v, j v ∈ lowerPart (k := k) (halfNeutral k h) 0)
    (hjc : ∀ n, ∃ c : V →ₗ[k] V, ∀ v, j (c v) = component (halfNeutral k h) htop n (j v)) :
    ∃ n : ℕ, ∀ q ∈ originIdeal k V ^ n •
        (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] L)),
      ∃ m : FunctionRing k (k × V) ⊗[k] L, (∀ v, valueAt (0, v) m = e + j v) ∧
        (∀ v, valueAt (1, v) m = e + j v + valueAt v q) ∧
        ∀ s v, s ≠ 0 → ∃ (g : Γ) (c : k) (v' : V), c ≠ 0 ∧ e + j v = c • ρ g (e + j v') ∧
          valueAt (s, v) m = c • ρ g (e + j v' + valueAt v' q) := by
  set d := halfNeutral k h
  obtain ⟨S, -, hS⟩ := exists_finset_sum_component d htop
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ S, -(N : ℤ) ≤ n := by
    obtain ⟨M, hM⟩ := S.finite_toSet.bddBelow
    exact ⟨(-M).toNat, fun n hn ↦ by have := hM hn; omega⟩
  choose c hc using hjc
  have hc0 : ∀ n, 0 < n → ∀ v, component d htop n (j v) = 0 := fun n hn v ↦
    component_of_lt d htop hn (hj0 v)
  let T : FunctionRing k (k × V) := FunctionRing.linear k (k × V) (LinearMap.fst k k V)
  have hT : ∀ s v, evalAt (s, v) T = s := fun s v ↦ rfl
  choose E hE using fun n ↦ exists_valueAt_eq
    (isPolynomialMap_linear (k := k) (c n ∘ₗ LinearMap.snd k k V))
  let w := ∑ n ∈ S, T ^ (1 - n).toNat • E n
  have hw : ∀ s v, valueAt (s, v) w = ∑ n ∈ S, s ^ (1 - n).toNat • c n v := fun s v ↦ by
    simp only [w, map_sum, valueAt_smul, map_pow, hT, hE]
    rfl
  have hc0' : ∀ n, 0 < n → ∀ v, c n v = 0 := fun n hn v ↦
    hj (by rw [hc, hc0 n hn, map_zero])
  have hw0 : ∀ v, valueAt (0, v) w = 0 := fun v ↦ by
    rw [hw]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rcases le_or_gt n 0 with hn | hn
    · rw [zero_pow (by omega), zero_smul]
    · rw [hc0' n hn, smul_zero]
  have hw1 : ∀ v, valueAt (1, v) w = v := fun v ↦ hj (by
    simp only [hw, one_pow, one_smul, map_sum, hc]
    exact hS (j v))
  refine ⟨N + 2, fun q hq ↦ ?_⟩
  obtain ⟨q', hq'⟩ := exists_valueAt_eq_pow_smul (isPolynomialMap_valueAt w) hw0 hq
  obtain ⟨x, hx⟩ := exists_valueAt_eq ((isPolynomialMap_const e).add
    (isPolynomialMap_linear (j ∘ₗ LinearMap.snd k k V)))
  choose D hD using fun n ↦ exists_valueAt_eq
    ((isPolynomialMap_linear (component d htop n)).comp (isPolynomialMap_valueAt q'))
  have hm : ∀ s v, valueAt (s, v) (x + ∑ n ∈ S, T ^ (N + 1 + n).toNat • D n) =
      e + j v + ∑ n ∈ S, s ^ (N + 1 + n).toNat • component d htop n (valueAt (s, v) q') :=
    fun s v ↦ by
      simp only [map_add, map_sum, valueAt_smul, map_pow, hT, hD, hx]
      rfl
  refine ⟨_, fun v ↦ (hm 0 v).trans ?_, fun v ↦ (hm 1 v).trans ?_, fun s v hs ↦ ?_⟩
  · rw [Finset.sum_eq_zero fun n hn ↦ ?_, add_zero]
    have := hN n hn
    rw [zero_pow (by omega), zero_smul]
  · simp only [one_pow, one_smul, hS]
    rw [← hw1 v, hq', one_pow, one_smul, hw1]
  · obtain ⟨g, hg⟩ := hρ s hs
    have h1 : ρ g (e + j (valueAt (s, v) w)) = s • (e + j v) := by
      rw [map_add, hg 1 e he, zpow_one, smul_add, hw]
      simp only [map_sum, map_smul, hc]
      nth_rw 2 [← hS (j v)]
      rw [Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun n _ ↦ ?_)
      rcases le_or_gt n 0 with hn | hn
      · rw [hg n _ (component_mem d htop n _), smul_smul, ← zpow_natCast, ← zpow_add₀ hs,
          Int.toNat_of_nonneg (by omega), sub_add_cancel, zpow_one]
      · rw [hc0 n hn, map_zero, smul_zero, smul_zero]
    refine ⟨g, s⁻¹, valueAt (s, v) w, inv_ne_zero hs, by rw [h1, inv_smul_smul₀ hs], ?_⟩
    have h2 : ∀ u, ρ g u = ∑ n ∈ S, s ^ n • component d htop n u := fun u ↦ by
      conv_lhs => rw [← hS u, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ hg n _ (component_mem d htop n u)
    rw [hm, map_add, h1, smul_add, inv_smul_smul₀ hs, hq', map_smul, h2, Finset.smul_sum,
      Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun n hn ↦ ?_)
    have h3 := hN n hn
    have h4 : s ^ (N + 2) * s ^ n = s * s ^ (N + 1 + n).toNat := by
      rw [← zpow_natCast s (N + 2), ← zpow_natCast s (N + 1 + n).toNat, ← zpow_add₀ hs,
        ← zpow_one_add₀ hs, Int.toNat_of_nonneg (by omega)]
      congr 1
      push_cast
      ring
    rw [smul_smul (s ^ (N + 2)), h4, mul_smul, inv_smul_smul₀ hs]

end Contraction

section Cocharacter

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type*} {Y : Type u} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation k (AddMonoidAlgebra k X)} {e : PointDerivation k H}

/-- **The cocharacter of `h / 2`.**  Each scalar `s ≠ 0` acts on the part of degree `n` as `s ^ n`
for some point of the torus. -/
theorem exists_adjoint_eq_zpow (hF : IsPrincipalFrame F b y e) {s : k} (hs : s ≠ 0) :
    ∃ g : WithConv (H →ₐ[k] k), ∀ n : ℤ,
      ∀ x ∈ weightPiece (k := k) (halfNeutral k (PointDerivation.map φ y)) n,
        lieAdjointRepresentation k H g x = s ^ n • x := by
  have := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have hr0 : r ≠ 0 := fun h ↦ hs (by rw [← hr, h, zero_pow two_ne_zero])
  let ν : X →+ ℤ := (R.toLinearMap.flip b.flip.twoRho).toAddMonoidHom
  have hν : ∀ i, ν (R.root i) = 2 * b.height i := fun i ↦
    Int.cast_injective (α := k) (SatakeTheory.twoRhoCheckMap_root i)
  let χ : Multiplicative X →* k :=
    { toFun := fun x ↦ r ^ ν x.toAdd
      map_one' := by rw [toAdd_one, map_zero, zpow_zero]
      map_mul' := fun x x' ↦ by rw [toAdd_mul, map_add, zpow_add₀ hr0] }
  set d := halfNeutral k (PointDerivation.map φ y)
  let g : WithConv (H →ₐ[k] k) :=
    toConv ((AddMonoidAlgebra.lift k k X χ).comp (φ : H →ₐ[k] AddMonoidAlgebra k X))
  have h1 : ∀ (m : ℤ), ∀ x ∈ weightPiece (k := k) d m,
      lieAdjointRepresentation k H g x = s ^ m • x → ∀ n,
        lieAdjointRepresentation k H g (component d hF.iSup_weightPiece_eq_top n x) =
          s ^ n • component d hF.iSup_weightPiece_eq_top n x := fun m x hx h n ↦ by
    rcases eq_or_ne m n with rfl | hmn
    · rw [component_of_mem _ _ hx, h]
    · rw [component_of_mem_of_ne _ _ hmn hx, map_zero, smul_zero]
  have h2 : ∀ n, LinearMap.eqLocus
      (lieAdjointRepresentation k H g ∘ₗ component d hF.iSup_weightPiece_eq_top n)
      (s ^ n • component d hF.iSup_weightPiece_eq_top n) = ⊤ := fun n ↦ by
    rw [eq_top_iff, ← F.span_eq_top, range_torusLieHom]
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact h1 0 _ (IsPrincipalFrame.map_mem_weightPiece_zero x) (by
        rw [zpow_zero, one_smul]
        exact adjoint_comp_map_eq_self _ x) n
    · rintro _ ⟨i, rfl⟩
      refine h1 _ _ (hF.rootVec_mem_weightPiece i) ?_ n
      rw [lieAdjointRepresentation_apply, ofConv_toConv, ← convAction_adjointComodule_point]
      refine (BorelTorus.act_torusPoint (s := χ) (M := adjointComodule k H) (ψ := R.root i)
        (mem_weightSpace_adjointComodule_iff.2 fun l ↦ F.lie_torus l i)).trans ?_
      rw [← hr, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, ← hν]
      rfl
  refine ⟨g, fun n x hx ↦ ?_⟩
  have h3 := LinearMap.mem_eqLocus.1 (h2 n ▸ Submodule.mem_top : x ∈ _)
  rwa [LinearMap.comp_apply, LinearMap.smul_apply, component_of_mem _ _ hx] at h3

end Cocharacter

/-- **The homotopy to the Kostant slice.**  A family `e + v + q v`, with `q` of high order, is
joined to `e + v` by multiples of conjugates of members of the family. -/
theorem exists_homotopy {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) =
      rank k (PointDerivation k H)) :
    ∃ n : ℕ, ∀ q ∈ (originIdeal k (SliceSpace f) ^ n •
        ⊤ : Submodule (FunctionRing k (SliceSpace f)) (FunctionRing k (SliceSpace f) ⊗[k] _)),
      ∃ m : FunctionRing k (k × SliceSpace f) ⊗[k] PointDerivation k H,
        (∀ v : SliceSpace f, valueAt (0, v) m = e + v) ∧
        (∀ v : SliceSpace f, valueAt (1, v) m = e + v + valueAt v q) ∧
        ∀ (s : k) (v : SliceSpace f), s ≠ 0 → ∃ (g : WithConv (H →ₐ[k] k)) (c : k)
          (v' : SliceSpace f), c ≠ 0 ∧ e + v = c • lieAdjointRepresentation k H g (e + v') ∧
            valueAt (s, v) m = c • lieAdjointRepresentation k H g (e + v' + valueAt v' q) := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, y, rfl, hF⟩ := exists_isPrincipalFrame t he
  exact exists_contraction (e_mem_weightPiece t) hF.iSup_weightPiece_eq_top
    (fun s hs ↦ exists_adjoint_eq_zpow hF hs) (j := Submodule.subtype _) Subtype.val_injective
    (fun v ↦ ker_ad_f_le hF.iSup_weightPiece_eq_top t v.2) fun n ↦
      ⟨(component _ hF.iSup_weightPiece_eq_top n).restrict fun x hx ↦
        component_mem_ker_ad_f hF.iSup_weightPiece_eq_top t n hx, fun v ↦ rfl⟩

end StatementNotions
