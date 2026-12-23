import Canon.Lemmas.Links3.Proofs.QuantumGroup.QuantumDeformation
import Canon.Lemmas.Links3.Proofs.QuantumGroup.StandardSeries.Objects
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho
import Mathlib.RingTheory.LaurentSeries

/-!
# Weight representations at a root of unity

At a root of unity the divided powers are no multiples of the powers of `E i` and `F i`, and on the
objects of `Rep_q(G)` high powers of `E i` vanish. A weight representation need not have divided
powers, and no power of `E i` vanishes on all of them.

## Main result

* `Published3.Links.StandardSeries.exists_E_pow_ne_zero`
-/

universe u v w

open CategoryTheory QuantumGroup TensorProduct

noncomputable section

namespace Published3.Links.StandardSeries

section Singular

variable {I : Type w} {D : Canon.CartanDatum I} {X : Type v} [AddCommGroup X]
  {R : Canon.RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}

/-- The action of `E i` on the string of a vector that the `E i` kill. -/
theorem E_F_pow (U : Canon.WeightRepresentation R q) {x : X} {v : U.space}
    (hv : v ∈ U.weightSpace x) {i : I} (hE : U.E i v = 0) (m : ℕ) :
    (U.F i ^ m) v ∈ U.weightSpace (x - m • R.root i) ∧ U.E i ((U.F i ^ (m + 1)) v) =
      (Canon.qInt (q ^ D.d i) (m + 1) * Canon.qInt (q ^ D.d i) (R.coroot i x - m)) •
        (U.F i ^ m) v := by
  induction m with
  | zero =>
    have h := U.E_F_self i x v hv
    rw [hE, map_zero, sub_zero] at h
    simpa [Canon.qInt, Canon.qNat] using And.intro hv h
  | succ m ih =>
    have hmem : (U.F i ^ (m + 1)) v ∈ U.weightSpace (x - (m + 1) • R.root i) := by
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
      exact U.F_mem i _ _ ih.1
    refine ⟨hmem, ?_⟩
    have hF (m : ℕ) : U.F i ((U.F i ^ m) v) = (U.F i ^ (m + 1)) v := by
      rw [pow_succ', Module.End.mul_apply]
    have h := U.E_F_self i _ _ hmem
    rw [ih.2, map_smul, hF, hF, sub_eq_iff_eq_add, ← add_smul] at h
    rw [h, map_sub, map_nsmul, R.coroot_root, D.a_self]
    congr 1
    have e := Canon.qInt_mul_add_qInt_sub (q ^ D.d i) (m + 1) (R.coroot i x - (m + 1))
    rw [show R.coroot i x - ((m : ℤ) + 1) + 1 = R.coroot i x - m by ring,
      show R.coroot i x - (m + 1) - (m + 1 : ℤ) = R.coroot i x - (m + 1) • 2 by
        rw [nsmul_eq_mul]; push_cast; ring] at e
    push_cast
    rw [← e, add_comm]

variable [IsDomain S] (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq in
/-- The string of a nonzero vector that the `E i` kill has at least `⟨x, α_i^∨⟩ + 1` members. -/
theorem F_pow_ne_zero (U : Canon.WeightRepresentation R q) {x : X} {v : U.space}
    (hv : v ∈ U.weightSpace x) {i : I} (hE : U.E i v = 0) (h0 : v ≠ 0) {n : ℕ}
    (hn : n ≤ R.coroot i x) : (U.F i ^ n) v ≠ 0 := by
  have : Module.Free S U.space := U.free
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro h
    have h1 := (E_F_pow U hv hE n).2
    rw [h, map_zero, eq_comm, smul_eq_zero, mul_eq_zero] at h1
    have hne : ∀ k : ℤ, 0 < k → Canon.qInt (q ^ D.d i) k ≠ 0 := fun k hk => by
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      intro h2
      have h3 := Canon.sub_inv_mul_qNat (q ^ D.d i) k
      rw [← Canon.qInt_natCast, h2, mul_zero, eq_comm, sub_eq_zero, Units.val_inj] at h3
      refine hq (D.d i * (k + k)) (Nat.mul_pos (D.d_pos i) (by omega)) ?_
      rw [pow_mul, pow_add, ← zpow_natCast _ k]
      nth_rw 1 [h3]
      simp
    rcases h1 with (h1 | h1) | h1
    · exact hne _ (by omega) h1
    · exact hne _ (by push_cast at hn; omega) h1
    · exact ih (by push_cast at hn; omega) h1

end Singular

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {F : Type u} [Field F]

/-- At every parameter, also at a root of unity, the powers of `E i` do not vanish on all weight
representations: the `F i`, without divided powers, generate a lattice from a highest weight
vector. -/
theorem exists_E_pow_ne_zero (p : Fˣ) (i : I) (n : ℕ) :
    ∃ U : Canon.WeightRepresentation (rootDatum G) p, U.E i ^ n ≠ 0 := by
  classical
  have hD := (G.isReductive_otherRootDatum (Equiv.refl I) (AddEquiv.refl Λ)).finiteType
  let K := LaurentSeries F
  obtain ⟨q, hq⟩ : IsUnit (PowerSeries.C (p : F) + PowerSeries.X : PowerSeries F) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  have hq1 : ∀ m : ℕ, 0 < m → q ^ m ≠ 1 := fun m hm h => by
    have h1 : (((Polynomial.X + Polynomial.C (p : F)) ^ m : Polynomial F) : PowerSeries F) =
        ((1 : Polynomial F) : PowerSeries F) := by
      rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm,
        ← hq, ← Units.val_pow_eq_pow_val, h, Units.val_one, Polynomial.coe_one]
    have h2 := congrArg Polynomial.natDegree (Polynomial.coe_injective F h1)
    rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C,
      Polynomial.natDegree_one, mul_one] at h2
    exact hm.ne' h2
  have hq2 := Canon.WeightRepresentation.baseParameter_pow_ne_one (K := K) hq1
    (IsFractionRing.injective (PowerSeries F) K)
  let x : Λ := n • ∑ j, G.cartan.twoRho j • G.root j
  have hx : ∀ j, G.coroot j x = n * 2 := fun j => by
    rw [map_nsmul, G.coroot_sum_twoRho_smul_root, nsmul_eq_mul]
  obtain ⟨M, h, hw⟩ := exists_highestVector (G := G)
    (Canon.WeightRepresentation.baseParameter K q) (x := x) fun j => by rw [hx]; positivity
  have hword : ∀ a, h.rep.monomialF a h.self.vec = h.self.wordVector a := fun a => by
    induction a with
    | nil => rfl
    | cons j a ih => exact congrArg (h.rep.F j) ih
  obtain ⟨L, u, hu, hE, hgen, hrank⟩ := Canon.WeightRepresentation.exists_lattice K hD h.rep
    h.self.mem h.self.E_eq_zero (by
      simp only [hword]
      exact h.span_self_wordVector)
  have : Module.Free (PowerSeries F) L.space := L.free
  have hu0 : u ≠ 0 := fun h0 => by
    have h1 : (L.weightSpace h.self.weight) = ⊥ := eq_bot_iff.2 fun z _ => by
      have hz : z ∈ (⊤ : Submodule (PowerSeries F) L.space) := Submodule.mem_top
      rw [← hgen, h0] at hz
      simpa using hz
    have h2 := hrank h.self.weight
    rw [h1, finrank_bot] at h2
    have : Module.Finite K h.rep.space := h.rep.finite
    have h3 := Submodule.finrank_eq_zero.1 h2.symm
    exact h.self.ne_zero ((Submodule.eq_bot_iff _).1 h3 _ h.self.mem)
  set z := (L.F i ^ n) u with hz
  have hz0 : z ≠ 0 := F_pow_ne_zero hq1 L hu (hE i) hu0 (by
    change (n : ℤ) ≤ G.coroot i h.weight
    rw [hw, hx]
    omega)
  set ν := h.self.weight - n • (rootDatum G).root i with hν
  have hzν : z ∈ L.weightSpace ν := by
    have h1 := (E_F_pow L hu (hE i) n).1
    exact h1
  have hspan : ∀ y, L.weightProj ν y ∈ Submodule.span (PowerSeries F) {z} := fun y => by
    refine (Submodule.span_le.2 ?_ : Submodule.span (PowerSeries F)
      (Set.range fun a => L.monomialF a u) ≤
        (Submodule.span (PowerSeries F) {z}).comap (L.weightProj ν)) (hgen ▸ Submodule.mem_top)
    rintro _ ⟨a, rfl⟩
    have ha := L.monomialF_mem a hu
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases hne : h.self.weight - (a.map (rootDatum G).root).sum = ν
    · have h' : (rootDatum G).rootHom (Canon.RootDatum.TriangularModel.Pos.wordDegree a) =
          (rootDatum G).rootHom
            (Canon.RootDatum.TriangularModel.Pos.wordDegree (List.replicate n i)) := by
        rw [Canon.WeightRepresentation.rootHom_wordDegree,
          Canon.WeightRepresentation.rootHom_wordDegree, sub_right_injective hne]
        simp
      have h2 : a = List.replicate n i :=
        List.perm_replicate.1 (Canon.wordDegree_eq_iff_perm.1 (rootHom_injective G h'))
      rw [L.weightProj_self (hne ▸ ha), h2]
      simp [Canon.WeightRepresentation.monomialF, hz, Submodule.mem_span_singleton_self]
    · rw [L.weightProj_ne hne ha]
      exact Submodule.zero_mem _
  let f : L.space →ₗ[PowerSeries F] PowerSeries F :=
    (LinearEquiv.toSpanNonzeroSingleton (PowerSeries F) L.space z hz0).symm.toLinearMap ∘ₗ
      (L.weightProj ν).codRestrict _ hspan
  have hf : f z = 1 := by
    change (LinearEquiv.toSpanNonzeroSingleton (PowerSeries F) L.space z hz0).symm _ = 1
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by
      rw [LinearMap.codRestrict_apply, L.weightProj_self hzν,
        LinearEquiv.toSpanNonzeroSingleton_one])
  let _ : Algebra (PowerSeries F) F := (PowerSeries.constantCoeff (R := F)).toAlgebra
  have hp : Canon.WeightRepresentation.baseParameter F q = p := Units.ext (by
    change PowerSeries.constantCoeff (q : PowerSeries F) = p
    simp [hq])
  rw [← hp]
  refine ⟨(L.baseChange F).exchanged, fun h0 => ?_⟩
  have h1 : (L.F i ^ n).baseChange F = 0 :=
    (map_pow (Module.End.baseChangeHom (PowerSeries F) F L.space) (L.F i) n).trans h0
  have h2 := congrArg (f.baseChange F) (LinearMap.congr_fun h1 (1 ⊗ₜ u))
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← hz, hf, LinearMap.zero_apply,
    map_zero] at h2
  have h3 := congrArg (AlgebraTensorModule.rid (PowerSeries F) F F) h2
  simp at h3

end Published3.Links.StandardSeries
