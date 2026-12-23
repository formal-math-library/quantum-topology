/-
Marked ends of certified lattices.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.MarkedEnd
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.CuspImages

/-!
# The ends of a certified lattice

A conjugate of the stabiliser of each cusp of a certified lattice is marked by the toral or the
annular model.
Finitely many identities show that a marking is injective.  The stabilisers are their own
normalisers and distinct ones are not conjugate, so a homomorphism sends a marked end to at most
one end with at most one matrix, and an isomorphism to exactly one.

## Main definitions

* `LowDimensionalTopology.LatticeData.Marks`.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.injective_torusEnd`, `injective_annulusEnd`.
* `LowDimensionalTopology.LatticeData.IsCertificate.actsBy_unique`,
  `LowDimensionalTopology.LatticeData.IsCertificate.exists_actsBy`.
* `LowDimensionalTopology.LatticeData.IsCertificate.marks_transfer`: the marks serve every certificate.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord DihedralGroup
open LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology

namespace LatticeData

variable {G G' J J' : Type*} [Group G] [Group G'] {D : LatticeData G J} {D' : LatticeData G' J'}
  {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  {ρ' : G' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G} {K' : Subgroup G'}

/-- Each listed end marks a conjugate of the stabiliser of a cusp, each cusp up to conjugacy
has a listed end and only one. -/
structure Marks (D : LatticeData G J) (ends : List ℕ) (m : ℕ → MarkedEnd G) : Prop where
  /-- The markings are injective. -/
  injective : ∀ e ∈ ends, (m e).Injective
  /-- Every end marks a conjugate of a stabiliser. -/
  exists_cusp : ∀ e ∈ ends, ∃ (j : J) (x : G), ∀ z, z ∈ (m e).range ↔ x⁻¹ * z * x ∈ D.stab j
  /-- Different ends are not conjugate. -/
  inj : ∀ e ∈ ends, ∀ e' ∈ ends, ∀ x : G,
    (∀ z, z ∈ (m e).range ↔ x⁻¹ * z * x ∈ (m e').range) → e = e'
  /-- Every cusp has an end. -/
  surj : ∀ j, ∃ e ∈ ends, ∃ x : G, ∀ z, z ∈ (m e).range ↔ x⁻¹ * z * x ∈ D.stab j

/-- Ends at one cusp are equal. -/
theorem Marks.eq_of_cusp {ends : List ℕ} {m : ℕ → MarkedEnd G} (hm : D.Marks ends m) {e e' : ℕ}
    (he : e ∈ ends) (he' : e' ∈ ends) {j : J} {x x' : G}
    (hx : ∀ z, z ∈ (m e).range ↔ x⁻¹ * z * x ∈ D.stab j)
    (hx' : ∀ z, z ∈ (m e').range ↔ x'⁻¹ * z * x' ∈ D.stab j) : e = e' :=
  hm.inj e he e' he' (x * x'⁻¹) fun z => by
    rw [hx, hx', show x'⁻¹ * ((x * x'⁻¹)⁻¹ * z * (x * x'⁻¹)) * x' = x⁻¹ * z * x by group]

namespace IsCertificate

/-- The two translations are independent. -/
theorem eq_zero_of_zpow_mul_eq_one (h : D.IsCertificate ρ K) {j : J} {k l : ℤ}
    (hkl : D.fstGen j ^ k * D.sndGen j ^ l = 1) : k = 0 ∧ l = 0 := by
  have htr := (h.isTranslation_zpow_mul j k l).cosh_dist D.center
  rw [hkl, map_one, IsometryEquiv.coe_one, id_eq, dist_self, cosh_zero] at htr
  set b := D.fstVec j
  set c := D.sndVec j
  have hq : lorentzProd ((k : ℝ) • b + (l : ℝ) • c) ((k : ℝ) • b + (l : ℝ) • c) = 0 :=
    (mul_eq_zero.1 (by linarith : level D.center (D.null j) ^ 2 *
      lorentzProd ((k : ℝ) • b + (l : ℝ) • c) ((k : ℝ) • b + (l : ℝ) • c) = 0)).resolve_left
      (pow_ne_zero 2 ((h.isFutureNull j).level_pos _).ne')
  have hg := h.gram_pos j
  have h1 := gram_mul_sq_le b c k l
  have h2 := gram_mul_sq_le c b l k
  rw [hq, neg_zero, zero_mul] at h1
  rw [gram_comm, add_comm ((l : ℝ) • c), hq, neg_zero, zero_mul] at h2
  constructor
  · exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1
      (le_antisymm (nonpos_of_mul_nonpos_right h1 hg) (sq_nonneg (k : ℝ)))
  · exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1
      (le_antisymm (nonpos_of_mul_nonpos_right h2 hg) (sq_nonneg (l : ℝ)))

/-- The two translations commute. -/
theorem commute_gen (h : D.IsCertificate ρ K) (j : J) :
    Commute (D.fstGen j) (D.sndGen j) := by
  refine h.injective (linearRep_injective (DFunLike.ext _ _ fun z => ?_))
  have hn := (h.isFutureNull j).1
  have hb := h.fstVec_perp j
  have hc := h.sndVec_perp j
  rw [map_mul ρ, map_mul ρ, (h.isTranslation_fst j).mul hn hb hc (h.isTranslation_snd j) z,
    (h.isTranslation_snd j).mul hn hc hb (h.isTranslation_fst j) z, add_comm (D.fstVec j)]

/-- An element that carries one stabiliser onto another is in the second, and the cusps are
equal. -/
theorem eq_of_conj_stab (h : D.IsCertificate ρ K) {i j : J} {x : G}
    (hx : ∀ z ∈ D.stab i, x⁻¹ * z * x ∈ D.stab j) : i = j ∧ x ∈ D.stab j :=
  h.eq_of_conj_fst (hx _ (Subgroup.subset_closure (.inl (.inl rfl))))

/-- A stabiliser is its own normaliser. -/
theorem mem_stab_of_normalizes (h : D.IsCertificate ρ K) {j : J} {x : G}
    (hx : ∀ z, z ∈ D.stab j ↔ x * z * x⁻¹ ∈ D.stab j) : x ∈ D.stab j :=
  (D.stab j).inv_mem_iff.1 (h.eq_of_conj_stab (i := j) fun z hz => by
    rw [inv_inv]; exact (hx z).1 hz).2

/-- A toral marking that meets the translations in a sublattice of full rank is injective. -/
theorem injective_torusEnd (h : D.IsCertificate ρ K) {j : J} (m : TorusEnd →* G)
    {v w : Fin 2 → ℤ} (hv : m (Multiplicative.ofAdd v) = D.fstGen j)
    (hw : m (Multiplicative.ofAdd w) = D.sndGen j) (hdet : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    Function.Injective m := by
  refine (injective_iff_map_eq_one m).2 fun x hx => ?_
  set a := x.toAdd 0 * w 1 - x.toAdd 1 * w 0 with ha
  set b := x.toAdd 1 * v 0 - x.toAdd 0 * v 1 with hb
  set d := v 0 * w 1 - v 1 * w 0 with hd
  have e : x ^ d = Multiplicative.ofAdd v ^ a * Multiplicative.ofAdd w ^ b := by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    fin_cases i <;> simp [ha, hb, hd] <;> ring
  obtain ⟨ha0, hb0⟩ := h.eq_zero_of_zpow_mul_eq_one (k := a) (l := b) (j := j)
    (by rw [← hv, ← hw, ← map_zpow m, ← map_zpow m, ← map_mul m, ← e, map_zpow, hx, one_zpow])
  rw [ha0, hb0, zpow_zero, zpow_zero, one_mul] at e
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  have e' := congrFun (congrArg Multiplicative.toAdd e) i
  simp only [toAdd_zpow, Pi.smul_apply, smul_eq_mul, toAdd_one, Pi.zero_apply] at e'
  exact (mul_eq_zero.1 e').resolve_left hdet

/-- An annular marking that meets the translations in a sublattice of full rank and does not send
a reflection to the identity is injective. -/
theorem injective_annulusEnd (h : D.IsCertificate ρ K) {j : J} (m : AnnulusEnd →* G)
    {v w : ℤ × ℤ} (hv : m (Multiplicative.ofAdd v.1, r (Int.cast v.2)) = D.fstGen j)
    (hw : m (Multiplicative.ofAdd w.1, r (Int.cast w.2)) = D.sndGen j)
    (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0) (hne : m (1, sr 0) ≠ 1) : Function.Injective m := by
  set d := v.1 * w.2 - v.2 * w.1 with hd
  have hrot : ∀ (t i k : ℤ), ((Multiplicative.ofAdd t, r (Int.cast i)) : AnnulusEnd) ^ k =
      (Multiplicative.ofAdd (k * t), r (Int.cast (k * i))) := fun t i k => by
    refine Prod.ext (by simp [← ofAdd_zsmul]) ?_
    show (r (Int.cast i) : DihedralGroup 0) ^ k = r (Int.cast (k * i))
    rw [← r_one_zpow, ← r_one_zpow, ← zpow_mul, mul_comm]
  have hker : ∀ (t i : ℤ), m (Multiplicative.ofAdd t, r (Int.cast i)) = 1 → t = 0 ∧ i = 0 := by
    intro t i ht
    set a := t * w.2 - i * w.1 with ha
    set b := i * v.1 - t * v.2 with hb
    have e : ((Multiplicative.ofAdd t, r (Int.cast i)) : AnnulusEnd) ^ d =
        (Multiplicative.ofAdd v.1, r (Int.cast v.2)) ^ a *
          (Multiplicative.ofAdd w.1, r (Int.cast w.2)) ^ b := by
      rw [hrot, hrot, hrot, Prod.mk_mul_mk, ← ofAdd_add, r_mul_r, ← Int.cast_add]
      congr 2
      · rw [ha, hb, hd]; ring
      · rw [ha, hb, hd]; push_cast; ring
    obtain ⟨ha0, hb0⟩ := h.eq_zero_of_zpow_mul_eq_one (k := a) (l := b) (j := j)
      (by rw [← hv, ← hw, ← map_zpow m, ← map_zpow m, ← map_mul m, ← e, map_zpow, ht, one_zpow])
    rw [ha0, hb0, zpow_zero, zpow_zero, one_mul, hrot, ← Prod.one_eq_mk.symm, Prod.ext_iff] at e
    refine ⟨(mul_eq_zero.1 (ofAdd_eq_one.1 e.1)).resolve_left hdet, ?_⟩
    have e2 := e.2
    rw [one_def, DihedralGroup.r.injEq] at e2
    exact (mul_eq_zero.1 (show d * i = 0 from e2)).resolve_left hdet
  refine (injective_iff_map_eq_one m).2 fun ⟨t, y⟩ hy => ?_
  obtain ⟨t, rfl⟩ : ∃ k : ℤ, Multiplicative.ofAdd k = t := ⟨t.toAdd, rfl⟩
  rcases y with i | i <;> obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
  · obtain ⟨rfl, rfl⟩ := hker t i hy
    simp
  · exfalso
    have hsq : m (Multiplicative.ofAdd (t + t), r (Int.cast (0 : ℤ))) = 1 := by
      rw [show ((Multiplicative.ofAdd (t + t), r (Int.cast (0 : ℤ))) : AnnulusEnd) =
        (Multiplicative.ofAdd t, sr (Int.cast i)) * (Multiplicative.ofAdd t, sr (Int.cast i)) by
          simp [← ofAdd_add], map_mul, hy, one_mul]
    obtain rfl : t = 0 := by have := (hker _ _ hsq).1; omega
    set R := m (1, r (Int.cast i)) with hR
    have h0i : m (1, sr 0) * R = 1 := by
      rw [hR, ← map_mul, show ((1, sr 0) : AnnulusEnd) * (1, r (Int.cast i)) =
        (Multiplicative.ofAdd 0, sr (Int.cast i)) by simp, hy]
    have hinv : m (1, sr 0) * m (1, sr 0) = 1 := by
      rw [← map_mul, show ((1, sr 0) : AnnulusEnd) * (1, sr 0) = 1 by simp, map_one]
    have he : m (1, sr 0) = R := by
      rw [eq_inv_of_mul_eq_one_left hinv, ← eq_inv_of_mul_eq_one_right h0i]
    have hn0 : i = 0 := by
      have hRR : m (Multiplicative.ofAdd (0 : ℤ), r (Int.cast (i + i))) = 1 := by
        rw [show ((Multiplicative.ofAdd (0 : ℤ), r (Int.cast (i + i))) : AnnulusEnd) =
          (1, r (Int.cast i)) * (1, r (Int.cast i)) by simp, map_mul, ← hR, ← he, hinv]
      have := (hker _ _ hRR).2
      omega
    refine hne ?_
    rw [he, hR, hn0, Int.cast_zero, r_zero, ← Prod.one_eq_mk, map_one]

variable {ends ends' : List ℕ} {m : ℕ → MarkedEnd G} {m' : ℕ → MarkedEnd G'}

/-- A marked end is its own normaliser. -/
theorem mem_range_of_normalizes (h : D.IsCertificate ρ K) (hm : D.Marks ends m) {e : ℕ}
    (he : e ∈ ends) {y : G} (hy : ∀ z, z ∈ (m e).range ↔ y * z * y⁻¹ ∈ (m e).range) :
    y ∈ (m e).range := by
  obtain ⟨j, x, hx⟩ := hm.exists_cusp e he
  refine (hx y).2 (h.mem_stab_of_normalizes fun z => ?_)
  have := hy (x * z * x⁻¹)
  rw [hx, hx, show x⁻¹ * (x * z * x⁻¹) * x = z by group] at this
  rw [this]
  group

/-- **A homomorphism sends an end to at most one end, with at most one matrix.** -/
theorem actsBy_unique (h' : D'.IsCertificate ρ' K') (hm' : D'.Marks ends' m') {ψ : G →* G'}
    {a : MarkedEnd G} {e e' : ℕ} (he : e ∈ ends') (he' : e' ∈ ends')
    {M N : Matrix (Fin 2) (Fin 2) ℤ} (hM : a.ActsBy ψ (m' e) M) (hN : a.ActsBy ψ (m' e') N) :
    e = e' ∧ M = N := by
  obtain ⟨x, hx⟩ := hM.exists_map_range
  obtain ⟨y, hy⟩ := hN.exists_map_range
  have hee : e = e' := hm'.inj e he e' he' (x⁻¹ * y) fun z => by
    have h1 := hx (x * z * x⁻¹)
    rw [hy, show x⁻¹ * (x * z * x⁻¹) * x = z by group] at h1
    rw [← h1]
    group
  subst hee
  exact ⟨rfl, hM.unique (hm'.injective e he) (fun _ => h'.mem_range_of_normalizes hm' he) hN⟩

/-- **An isomorphism sends every end to an end.** -/
theorem exists_actsBy [Finite J] [Finite J'] [K.Normal] [K.FiniteIndex] [K'.Normal]
    [K'.FiniteIndex] (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ K', IsOfFinOrder g → g = 1) (h : D.IsCertificate ρ K)
    (h' : D'.IsCertificate ρ' K') (hm : D.Marks ends m) (hm' : D'.Marks ends' m')
    (φ : G ≃* G') (hK : K.map φ.toMonoidHom = K') {e : ℕ} (he : e ∈ ends) :
    ∃ e' ∈ ends', ∃ M, (m e).ActsBy φ.toMonoidHom (m' e') M := by
  obtain ⟨j, x, hx⟩ := hm.exists_cusp e he
  obtain ⟨j', γ, hγ⟩ := h.exists_map_stab htf htf' h' φ hK j
  obtain ⟨e', he', y, hy⟩ := hm'.surj j'
  refine ⟨e', he', MarkedEnd.exists_actsBy φ.injective (hm.injective e he) (hm'.injective e' he')
    (φ x * γ * y⁻¹) fun z => ?_⟩
  obtain ⟨g, rfl⟩ := φ.surjective z
  rw [show φ g = φ.toMonoidHom g from rfl,
      Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective,
    hx, hγ, hy, MulEquiv.coe_toMonoidHom, map_mul, map_mul, map_inv]
  group

/-- **Marks for one certificate are marks for every certificate.** -/
theorem marks_transfer {I : Type*} {E : LatticeData G I}
    {ρ₁ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} [Finite J]
    [Finite I] [K.Normal] [K.FiniteIndex] (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1)
    (h : D.IsCertificate ρ K) (hE : E.IsCertificate ρ₁ K) (hm : D.Marks ends m) :
    E.Marks ends m := by
  have hK : K.map (MulEquiv.refl G).toMonoidHom = K := Subgroup.map_id K
  refine ⟨hm.injective, fun e he => ?_, hm.inj, fun i => ?_⟩
  · obtain ⟨j, x, hx⟩ := hm.exists_cusp e he
    obtain ⟨i, γ, hγ⟩ := h.exists_map_stab htf htf hE (MulEquiv.refl G) hK j
    exact ⟨i, x * γ, fun z => by rw [hx, hγ, MulEquiv.refl_apply]; group⟩
  · obtain ⟨j, γ, hγ⟩ := hE.exists_map_stab htf htf h (MulEquiv.refl G) hK i
    obtain ⟨e, he, x, hx⟩ := hm.surj j
    exact ⟨e, he, x * γ⁻¹, fun z => by rw [hx, hγ, MulEquiv.refl_apply]; group⟩

end IsCertificate

end LatticeData

end LowDimensionalTopology
