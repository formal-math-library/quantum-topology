import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwasawa
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RootFiltration

/-!
# Unipotent loops on the tangent vectors of a Borel subgroup

Unipotent loops keep the tangent vectors of the Borel subgroup, and they move the root vector of a
negative simple root by such a vector.

## Main definitions and results

* `HopfAlgebra.CellDatum.borelTangent`: the tangent vectors of the Borel subgroup.
* `HopfAlgebra.CellDatum.tangentAdjoint_mem_borelTangent`: unipotent loops keep them.
* `HopfAlgebra.CellDatum.exists_tangentAdjoint_rootTangent`: negative simple root vectors.
-/

noncomputable section

open LaurentPolynomial Multiplicative
open AlgebraicGeometry (LoopGroup)

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) [Fintype ι]
  {R : Type*} [CommRing R] [Algebra k R]

/-- Coordinates of tangent vectors are unique. -/
theorem bigCellTangent_injective : Function.Injective
    (bigCellTangent D.isRootHom : (X →+ R) × (ι → R) →ₗ[R] tangentSpace k H R) :=
  (bigCellTangent_bijective D.isRootHom D.lneg_nodup D.lpos_nodup D.mem_lneg_iff D.cell).1

/-- Tangent vectors have coordinates. -/
theorem exists_bigCellTangent_eq (v : tangentSpace k H R) :
    ∃ c a, bigCellTangent D.isRootHom (c, a) = v := by
  obtain ⟨⟨c, a⟩, h⟩ := (bigCellTangent_bijective D.isRootHom D.lneg_nodup D.lpos_nodup
    D.mem_lneg_iff D.cell).2 v
  exact ⟨c, a, h⟩

/-- The value of a character at the sum of the positive coroots. -/
def level : X →+ ℤ :=
  (D.P.toLinearMap.flip (∑ᶠ (i) (_ : b.IsPos i), D.P.coroot i)).toAddMonoidHom

theorem level_root (i : ι) : D.level b (D.P.root i) = 2 * b.height i :=
  b.toLinearMap_root_sum_posCoroot i

/-- A positive root point keeps the coordinates of a tangent vector in its lowest degree. -/
theorem coord_tangentAdjoint_x {i : ι} (hi : b.IsPos i) (r : R) {c₀ : X →+ R} {a₀ : ι → R} {w : ℤ}
    (hc : w ≠ 0 → c₀ = 0) (ha : ∀ j, 2 * b.height j ≠ w → a₀ j = 0) {c : X →+ R} {a : ι → R}
    (h : tangentAdjoint (D.x i r) (bigCellTangent D.isRootHom (c₀, a₀)) =
      bigCellTangent D.isRootHom (c, a)) {j : ι} (hj : 2 * b.height j ≤ w) : a j = a₀ j := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := 2 * b.height i) (by
    have : 0 < b.height i := hi
    omega)
  let g' : Points k H (Polynomial R) := D.x i (Polynomial.X ^ m * Polynomial.C r)
  let L := IsScalarTower.toAlgHom k R R[T;T⁻¹]
  obtain ⟨c', a', h'⟩ := D.exists_bigCellTangent_eq
    (tangentAdjoint g' (tangentBaseChange (IsScalarTower.toAlgHom k R (Polynomial R))
      (bigCellTangent D.isRootHom (c₀, a₀))))
  have hg : pointsMap k H (toLaurentHom k R) g' =
      torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k X) (laurentCharacter (D.level b)) *
        pointsMap k H L (D.x i r) *
        (torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k X) (laurentCharacter (D.level b)))⁻¹ := by
    rw [D.map_x, D.map_x]
    refine Eq.trans ?_ (D.tor_x _ i _).symm
    congr 1
    have h1 : laurentCharacter (R := R) (D.level b) (ofAdd (D.P.root i)) = T m := by
      show T (D.level b (D.P.root i)) = _
      rw [D.level_root, hm]
    rw [h1]
    simp [toLaurentHom, L]
  have hD : tangentAdjoint (torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k X)
      (laurentCharacter (D.level b))) (tangentBaseChange L (bigCellTangent D.isRootHom (c₀, a₀))) =
        (T w : R[T;T⁻¹]) • tangentBaseChange L (bigCellTangent D.isRootHom (c₀, a₀)) := by
    rw [tangentMap_bigCellTangent, tangentAdjoint_torusPoint_bigCellTangent, ← map_smul,
      Prod.smul_mk]
    congr 2
    · by_cases hw : w = 0
      · rw [hw, T_zero, one_smul]
      · rw [hc hw]
        ext
        simp
    · funext l
      change T (D.level b (D.P.root l)) * L (a₀ l) = T w * L (a₀ l)
      by_cases hl : 2 * b.height l = w
      · rw [D.level_root, hl]
      · rw [ha l hl, map_zero, mul_zero, mul_zero]
  have key := (coord_tangentAdjoint_of_limit D.isRootHom D.bigCellTangent_injective (D.level b)
    hg w hD h h'.symm).2 j
  rw [D.level_root] at key
  obtain hj | hj := hj.lt_or_eq
  · rw [key.1 hj, ha j hj.ne]
  · rw [← key.2 hj]
    let e : Polynomial R →ₐ[k] R := (Polynomial.aeval (0 : R)).restrictScalars k
    have h1 := congrArg (tangentBaseChange e) h'
    have he : e.comp (IsScalarTower.toAlgHom k R (Polynomial R)) = AlgHom.id k R :=
      AlgHom.ext fun x ↦ by simp [e]
    have hg1 : pointsMap k H e g' = 1 := by
      have hm0 : m ≠ 0 := by
        have : 0 < b.height i := hi
        omega
      rw [D.map_x, ← D.x_zero i]
      congr 1
      simp [e, hm0]
    rw [tangentMap_bigCellTangent, tangentMap_tangentAdjoint, tangentMap_tangentMap, he, hg1,
      tangentAdjoint_one] at h1
    have h2 := congrArg (fun p ↦ p.2 j) (D.bigCellTangent_injective h1)
    simpa [e, Polynomial.coeff_zero_eq_eval_zero] using h2

variable (R) in
/-- The tangent vectors of the Borel subgroup of the positive roots. -/
def borelTangent : Submodule R (tangentSpace k H R) :=
  Submodule.map (bigCellTangent D.isRootHom)
    { carrier := {p | ∀ i, ¬ b.IsPos i → p.2 i = 0}
      add_mem' := fun {p q} hp hq i hi ↦ by simp [hp i hi, hq i hi]
      zero_mem' := fun i hi ↦ rfl
      smul_mem' := fun r p hp i hi ↦ by simp [hp i hi] }

/-- Tangent vectors of the Borel subgroup in coordinates. -/
theorem bigCellTangent_mem_borelTangent_iff {c : X →+ R} {a : ι → R} :
    bigCellTangent D.isRootHom (c, a) ∈ D.borelTangent b R ↔ ∀ i, ¬ b.IsPos i → a i = 0 :=
  ⟨fun ⟨p, hp, h⟩ ↦ by
    obtain rfl := D.bigCellTangent_injective h
    exact hp, fun h ↦ ⟨(c, a), h, rfl⟩⟩

/-- Positive root points keep the tangent vectors of the Borel subgroup. -/
theorem tangentAdjoint_x_mem_borelTangent {i : ι} (hi : b.IsPos i) (r : R)
    {v : tangentSpace k H R} (hv : v ∈ D.borelTangent b R) :
    tangentAdjoint (D.x i r) v ∈ D.borelTangent b R := by
  classical
  obtain ⟨⟨c, a⟩, ha, rfl⟩ := hv
  have key {w : ℤ} {c₀ : X →+ R} {a₀ : ι → R} (hw : 0 ≤ w) (hc : w ≠ 0 → c₀ = 0)
      (h : ∀ j, 2 * b.height j ≠ w → a₀ j = 0) (h0 : ∀ j, ¬ b.IsPos j → a₀ j = 0) :
      tangentAdjoint (D.x i r) (bigCellTangent D.isRootHom (c₀, a₀)) ∈ D.borelTangent b R := by
    obtain ⟨c', a', h'⟩ := D.exists_bigCellTangent_eq
      (tangentAdjoint (D.x i r) (bigCellTangent D.isRootHom (c₀, a₀)))
    rw [← h', bigCellTangent_mem_borelTangent_iff]
    intro j hj
    rw [D.coord_tangentAdjoint_x b hi r hc h h'.symm, h0 j hj]
    have : ¬ 0 < b.height j := hj
    omega
  have hsum : (c, a) = (c, 0) + ∑ j, ((0 : X →+ R), Pi.single j (a j)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_add, Prod.snd_sum, zero_add]
      exact (Finset.univ_sum_single a).symm
  rw [hsum, map_add, map_sum, map_add, map_sum]
  refine add_mem (key le_rfl (fun h ↦ (h rfl).elim) (fun _ _ ↦ rfl) fun _ _ ↦ rfl)
    (sum_mem fun j _ ↦ ?_)
  by_cases hj : b.IsPos j
  · refine key (w := 2 * b.height j) ?_ (fun _ ↦ rfl) (fun l hl ↦ ?_) fun l hl ↦ ?_
    · have : 0 < b.height j := hj
      omega
    · exact Pi.single_eq_of_ne (by rintro rfl; exact hl rfl) _
    · exact Pi.single_eq_of_ne (by rintro rfl; exact hl hj) _
  · rw [show a j = 0 from ha j hj, Pi.single_zero]
    exact key le_rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Positive root points move negative simple root vectors by tangent vectors of the Borel
subgroup. -/
theorem exists_tangentAdjoint_x_rootTangent {i : ι} (hi : b.IsPos i) (r : R) {j : ι}
    (hj : b.height j = -1) (a : R) : ∃ v ∈ D.borelTangent b R,
    tangentAdjoint (D.x i r) (a • (D.isRootHom j).rootTangent R) =
      a • (D.isRootHom j).rootTangent R + v := by
  classical
  have hv : a • (D.isRootHom j).rootTangent R =
      bigCellTangent D.isRootHom ((0 : X →+ R), Pi.single j a) := by
    rw [bigCellTangent_apply, map_zero, zero_add, Finset.sum_eq_single j
      (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, zero_smul]) fun h ↦ (h (Finset.mem_univ _)).elim,
      Pi.single_eq_same]
  obtain ⟨c', a', h'⟩ := D.exists_bigCellTangent_eq
    (tangentAdjoint (D.x i r) (a • (D.isRootHom j).rootTangent R))
  refine ⟨bigCellTangent D.isRootHom (c', a' - Pi.single j a),
    (D.bigCellTangent_mem_borelTangent_iff b).2 fun l hl ↦ ?_, ?_⟩
  · rw [hv] at h'
    rw [Pi.sub_apply, D.coord_tangentAdjoint_x b hi r (w := -2) (fun _ ↦ rfl) (fun m hm ↦ ?_)
      h'.symm, sub_self]
    · have h1 : ¬ 0 < b.height l := hl
      have h2 := b.height_ne_zero l
      omega
    · exact Pi.single_eq_of_ne (by rintro rfl; omega) _
  · rw [← h', hv, ← map_add, Prod.mk_add_mk, zero_add, add_sub_cancel]

variable {b} {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b)

include hu

omit [Fintype ι] in
/-- Unipotent loops are built from positive root points. -/
theorem loopUnipotent_induction {p : LoopGroup k H k → Prop} (one : p 1)
    (mul : ∀ i (r : LaurentSeries k) u, b.IsPos i → p u → p (D.x i r * u)) : p u := by
  have h : ∀ v, p v → p (u * v) := by
    induction hu using Subgroup.closure_induction'' with
    | mem x hx =>
      obtain ⟨i, hi, r, rfl⟩ := hx
      exact fun v hv ↦ mul i r v hi hv
    | inv_mem x hx =>
      obtain ⟨i, hi, r, rfl⟩ := hx
      rw [D.x_inv]
      exact fun v hv ↦ mul i (-r) v hi hv
    | one => exact fun v hv ↦ by rwa [one_mul]
    | mul x y _ _ hx hy => exact fun v hv ↦ by rw [mul_assoc]; exact hx _ (hy v hv)
  simpa using h 1 one

/-- Unipotent loops keep the tangent vectors of the Borel subgroup. -/
theorem tangentAdjoint_mem_borelTangent {v : tangentSpace k H (LaurentSeries k)}
    (hv : v ∈ D.borelTangent b (LaurentSeries k)) :
    tangentAdjoint u v ∈ D.borelTangent b (LaurentSeries k) := by
  refine D.loopUnipotent_induction hu
    (p := fun u ↦ tangentAdjoint u v ∈ D.borelTangent b (LaurentSeries k))
    (by rwa [tangentAdjoint_one]) fun i r u hi h ↦ ?_
  rw [tangentAdjoint_mul]
  exact D.tangentAdjoint_x_mem_borelTangent b hi r h

/-- Unipotent loops move negative simple root vectors by tangent vectors of the Borel subgroup. -/
theorem exists_tangentAdjoint_rootTangent {j : ι} (hj : b.height j = -1) (a : LaurentSeries k) :
    ∃ v ∈ D.borelTangent b (LaurentSeries k),
      tangentAdjoint u (a • (D.isRootHom j).rootTangent (LaurentSeries k)) =
        a • (D.isRootHom j).rootTangent (LaurentSeries k) + v := by
  refine D.loopUnipotent_induction hu (p := fun u ↦ ∃ v ∈ D.borelTangent b (LaurentSeries k),
    tangentAdjoint u (a • (D.isRootHom j).rootTangent (LaurentSeries k)) =
      a • (D.isRootHom j).rootTangent (LaurentSeries k) + v)
    ⟨0, zero_mem _, by rw [tangentAdjoint_one, add_zero]; rfl⟩ fun i r u hi ⟨v, hv, h⟩ ↦ ?_
  obtain ⟨v', hv', h'⟩ := D.exists_tangentAdjoint_x_rootTangent b hi r hj a
  refine ⟨v' + tangentAdjoint (D.x i r) v,
    add_mem hv' (D.tangentAdjoint_x_mem_borelTangent b hi r hv), ?_⟩
  rw [tangentAdjoint_mul, LinearMap.comp_apply, h, map_add, h', add_assoc]

end HopfAlgebra.CellDatum
