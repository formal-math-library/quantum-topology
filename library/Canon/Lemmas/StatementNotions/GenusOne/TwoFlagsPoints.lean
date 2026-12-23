/-
The number of parameters of a point of a reductive group with two flags.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.TangentMatrix
import Canon.Lemmas.StatementNotions.GenusOne.BorelDecomposition
import Canon.Lemmas.StatementNotions.GenusOne.CommutingDimension

/-!
# Parameters of a point with two flags

Lemmas only.  Let `x` be a point of a split reductive group over a field, with two flags that it
keeps.  By the decomposition of Bruhat the flags are those of `g` and `g w`, where `w` represents a
member of the Weyl group.  So `x` and the two flags have at most as many parameters as the group,
and fewer if the eigenvalues of `x` are not general.

## Main results

* `HopfAlgebra.CellDatum.exists_conj_tor_eq`: Weyl representatives normalise the torus.
* `StatementNotions.GenusOne.range_tangentMat`: the Lie algebra over a larger field, as matrices.
* `StatementNotions.GenusOne.finrank_derivation_add_finrank_le`: the number of parameters.
-/

noncomputable section

open HopfAlgebra Module StatementNotions.SurfaceRelations
open Multiplicative (ofAdd)

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}

/-- Weyl representatives normalise the torus. -/
theorem HopfAlgebra.CellDatum.exists_conj_tor_eq {w : Points k H k} (hw : w ∈ D.weylPoints b)
    {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) :
    ∃ s : Multiplicative X →* R, (pointsMap k H (Algebra.ofId k R) w)⁻¹ * D.tor t *
      pointsMap k H (Algebra.ofId k R) w = D.tor s := by
  have hr (j : ι) (t : Multiplicative X →* R) : D.reflect j (D.reflect j t) = t :=
    MonoidHom.ext fun x => congrArg (fun y => t (ofAdd y)) (D.P.reflection_same j x.toAdd)
  induction hw using Subgroup.closure_induction'' generalizing t with
  | mem w h =>
    obtain ⟨j, -, rfl⟩ := h
    refine ⟨D.reflect j t, ?_⟩
    rw [D.map_w, mul_assoc, inv_mul_eq_iff_eq_mul, D.w_tor, hr]
  | inv_mem w h =>
    obtain ⟨j, -, rfl⟩ := h
    refine ⟨D.reflect j t, ?_⟩
    rw [map_inv, inv_inv, D.map_w, D.w_tor, mul_inv_cancel_right]
  | one => exact ⟨t, by simp⟩
  | mul v w _ _ hv hw =>
    obtain ⟨s, hs⟩ := hv t
    obtain ⟨s', hs'⟩ := hw s
    refine ⟨s', ?_⟩
    rw [← hs', ← hs, map_mul]
    group

namespace StatementNotions.GenusOne

variable {E : Type u} [Field E] [Algebra k E]

/-- The inverse of an invertible member of a subalgebra of finite dimension is a member. -/
theorem inv_mem_of_mem {A : Type*} [Ring A] [Algebra E A] [FiniteDimensional E A]
    {S : Subalgebra E A} {u : Aˣ} (hu : u.val ∈ S) : (u⁻¹).val ∈ S := by
  have h : Function.Injective (LinearMap.mulLeft E (⟨u.val, hu⟩ : S)) := fun a b hab =>
    Subtype.ext (u.mul_right_inj.1 (congrArg Subtype.val hab))
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 h 1
  rw [Units.inv_eq_of_mul_eq_one_right (congrArg Subtype.val ha)]
  exact a.2

variable {n : ℕ} (V : WeightRep D.torus n)

/-- The matrices of the tangent vectors over a larger field are the span of those of the Lie
algebra. -/
theorem range_tangentMat : LinearMap.range (V.tangentMat (R := E)) = extendScalars E
    (LinearMap.range
      ((formMatrix V.isComatrix).comp (AffineGroup.lieAlgebra k H).incl).toLinearMap) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    exact mem_extendScalars_iff.2 fun φ =>
      ⟨⟨WithConv.toConv (φ ∘ₗ v.1), comp_mem_tangentSpace φ v⟩, rfl⟩
  · rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
    exact ⟨⟨_, comp_mem_tangentSpace (Algebra.linearMap k E) ⟨δ.1.ofConv, δ.2⟩⟩, rfl⟩

/-- The rank of the tangent space over a larger field. -/
theorem finrank_range_tangentMat : finrank E (LinearMap.range (V.tangentMat (R := E))) =
    finrank k (AffineGroup.lieAlgebra k H) := by
  rw [range_tangentMat, finrank_extendScalars]
  refine LinearMap.finrank_range_of_inj fun δ δ' h => Subtype.ext (WithConv.ofConv_injective ?_)
  exact congrArg Subtype.val (V.tangentMat_injective (R := k) (a₁ := ⟨δ.1.ofConv, δ.2⟩)
    (a₂ := ⟨δ'.1.ofConv, δ'.2⟩) h)

/-- Weyl representatives keep the tangent vectors of the torus diagonal. -/
theorem isDiag_conj_torusTangent {w : Points k H k} (hw : w ∈ D.weylPoints b) (s : X →+ E) :
    (V.mat (pointsMap k H (Algebra.ofId k E) w)⁻¹ * V.tangentMat (torusTangent D.torus s) *
      V.mat (pointsMap k H (Algebra.ofId k E) w)).IsDiag := by
  obtain ⟨t, ht⟩ := CellDatum.exists_conj_tor_eq hw (dualCharacter s)
  have h := V.tangentMat_tangentAdjoint (pointsMap k H (Algebra.ofId k E) w)⁻¹
    (torusTangent D.torus s)
  rw [inv_inv, ← V.map_snd_mat_tangentPoint, tangentPoint_tangentAdjoint, map_inv, inv_inv,
    pointsMap_pointsMap, Subsingleton.elim ((inlAlgHom k E).comp (Algebra.ofId k E))
      (Algebra.ofId k (DualNumber E)), tangentPoint_torusTangent] at h
  rw [← h]
  refine (congrArg (fun g => (V.mat g).map TrivSqZeroExt.snd) ht).symm ▸ ?_
  rw [V.mat_tor, Matrix.diagonal_map rfl]
  exact Matrix.isDiag_diagonal _

/-- The rank of the tangent space of the torus. -/
theorem finrank_range_torusTangent [Finite ι] [Module.Finite ℤ X] :
    finrank E (LinearMap.range (V.tangentMat ∘ₗ torusTangent (R := E) D.torus)) = finrank ℤ X := by
  have := Fintype.ofFinite ι
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have h : Function.Injective (torusTangent (R := E) D.torus) := fun s t hst =>
    congrArg Prod.fst ((bigCellTangent_bijective (R := E) D.isRootHom D.lneg_nodup D.lpos_nodup
      D.mem_lneg_iff D.cell).1 (a₁ := (s, 0)) (a₂ := (t, 0)) (by
        rw [bigCellTangent_apply, bigCellTangent_apply, hst]))
  have h' : Function.Injective (V.tangentMat ∘ₗ torusTangent (R := E) D.torus) :=
    V.tangentMat_injective.comp h
  rw [LinearMap.finrank_range_of_inj h', (addMonoidHomLequivInt E).finrank_eq,
    ← ((Module.finBasis ℤ X).constr E (M' := E)).finrank_eq, finrank_fintype_fun_eq_card,
    Fintype.card_fin]

variable (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) {r : Y}
  (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {i₀ : Fin n} {J : Set (Fin n)}
  (hJ : ∀ i ∉ J, ∀ j ∈ J, V.c i j = 0) (h₀ : i₀ ∈ J)
  (hi₀ : ∀ i ∈ J, i ≠ i₀ → V.exps r i < V.exps r i₀)

include hJ h₀ hi₀

/-- A derivation that keeps the flag of a point keeps its highest line. -/
theorem exists_derivation_eq_mul {g : Points k H E} {d : Derivation k E E}
    (h : V.mat g⁻¹ * (V.mat g).map d ∈ flagAlgebra E (V.exps r)) :
    ∃ a, ∀ i, d (V.mat g i i₀) = V.mat g i i₀ * a := by
  have h1 (l : Fin n) (hl : l ≠ i₀) : (V.mat g⁻¹ * (V.mat g).map d) l i₀ = 0 := by
    by_cases hlJ : l ∈ J
    · exact h l i₀ hl (hi₀ l hlJ hl).le
    · refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun q _ => ?_)
      by_cases hq : q ∈ J
      · exact mul_eq_zero_of_left ((congrArg _ (hJ l hlJ q hq)).trans (map_zero (g⁻¹).toAlgHom)) _
      · exact mul_eq_zero_of_right _ ((congrArg d ((congrArg _ (hJ q hq i₀ h₀)).trans
          (map_zero g.toAlgHom))).trans (map_zero d))
  refine ⟨(V.mat g⁻¹ * (V.mat g).map d) i₀ i₀, fun i => ?_⟩
  have h2 : (V.mat g).map d = V.mat g * (V.mat g⁻¹ * (V.mat g).map d) := by
    rw [← mul_assoc, V.mat_mul_inv, one_mul]
  refine (congrFun (congrFun h2 i) i₀).trans ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun l _ hl => by rw [h1 l hl, mul_zero]) (by simp)]

include hV hr

/-- **The number of parameters of a point with two flags.** -/
theorem finrank_derivation_add_finrank_le [CharZero k] [Finite ι] [D.P.IsReduced]
    [Module.Finite ℤ X] {x g₁ g₂ : Points k H E} {t₁ t₂ : Multiplicative X →* E}
    (h₁ : V.IsFlagged r (g₁⁻¹ * x * g₁) t₁) (h₂ : V.IsFlagged r (g₂⁻¹ * x * g₂) t₂)
    (hE : ∀ d : Derivation k E E, (∀ f, d (x.toAlgHom f) = 0) →
      (∀ i j, V.mat g₁ i i₀ * d (V.mat g₁ j i₀) = V.mat g₁ j i₀ * d (V.mat g₁ i i₀)) →
      (∀ i j, V.mat g₂ i i₀ * d (V.mat g₂ j i₀) = V.mat g₂ j i₀ * d (V.mat g₂ i i₀)) → d = 0) :
    finrank E (Derivation k E E) + finrank ℤ X ≤ finrank k (AffineGroup.lieAlgebra k H) +
      finrank E (LinearMap.range (torusDerivative (AddMonoidAlgebra.lift k E X t₁))) := by
  let M : Points k H E →* GL (Fin n) E := MonoidHom.toHomUnits ⟨⟨V.mat, V.mat_one⟩, V.mat_mul⟩
  obtain ⟨u, hu, w, hw, v, hv, h⟩ := D.exists_borel_mul_mul b (g₁⁻¹ * g₂)
  let m := pointsMap k H (Algebra.ofId k E) w
  let g := g₁ * u
  let y := g⁻¹ * x * g
  have hgm : g * m = g₂ * v⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, ← mul_assoc u, ← h, mul_inv_cancel_left]
  obtain ⟨s, hs⟩ := V.exists_isFlagged hr hu
  obtain ⟨s', hs'⟩ := V.exists_isFlagged hr (inv_mem hu)
  obtain ⟨q, hq⟩ := V.exists_isFlagged hr hv
  have hq' : V.mat v⁻¹ ∈ flagAlgebra E (V.exps r) := inv_mem_of_mem (u := M v) hq.1
  have hy : V.IsFlagged r y t₁ := by
    have h3 := (hs'.mul h₁).mul hs
    rw [show u⁻¹ * (g₁⁻¹ * x * g₁) * u = y by simp only [y, g]; group] at h3
    refine ⟨h3.1, fun i => (h3.2 i).trans ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, mul_right_comm, ← hs'.2, ← hs.2,
      ← mul_apply_self_of_mem hs'.1 hs.1, V.mat_inv_mul, Matrix.one_apply_eq, one_mul]
  have hmy : ((M m)⁻¹ * M y * M m).val ∈ flagAlgebra E (V.exps r) := by
    have h3 : m⁻¹ * y * m = v * (g₂⁻¹ * x * g₂) * v⁻¹ := by
      rw [show m⁻¹ * y * m = (g * m)⁻¹ * x * (g * m) by simp only [y]; group, hgm]
      group
    rw [← map_inv, ← map_mul, ← map_mul, h3, map_mul, map_mul]
    exact mul_mem (mul_mem hq.1 h₂.1) hq'
  have hW {z p : Points k H E} (hp : V.mat p ∈ flagAlgebra E (V.exps r)) {d : Derivation k E E}
      (hd : logDerivative (M (z * p)) d ∈ flagAlgebra E (V.exps r)) (i j : Fin n) :
      V.mat z i i₀ * d (V.mat z j i₀) = V.mat z j i₀ * d (V.mat z i i₀) := by
    have hp' : ((M p)⁻¹).val ∈ flagAlgebra E (V.exps r) := inv_mem_of_mem hp
    have h3 : logDerivative (M p) d ∈ flagAlgebra E (V.exps r) :=
      mul_mem hp' fun i j hij h => (congrArg d (hp i j hij h)).trans (map_zero d)
    have h4 : logDerivative (M z) d ∈ flagAlgebra E (V.exps r) := by
      have h5 := mul_mem (mul_mem hp (sub_mem hd h3)) hp'
      rwa [map_mul, logDerivative_mul, add_sub_cancel_right, mul_assoc ((M p)⁻¹).val,
        show V.mat p = (M p).val from rfl, Units.mul_inv_cancel_left, Units.mul_inv_cancel_right]
        at h5
    obtain ⟨a, ha⟩ := exists_derivation_eq_mul V hJ h₀ hi₀ (g := z) h4
    rw [ha, ha, mul_left_comm]
  have hlie (z : Points k H E) (d : Derivation k E E) :
      logDerivative (M z) d ∈ LinearMap.range (V.tangentMat (R := E)) := by
    rw [range_tangentMat]
    exact logDerivative_mem V.isComatrix rfl d
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : FiniteDimensional E (X →ₗ[ℤ] E) := ((Module.finBasis ℤ X).constr E).finiteDimensional
  have key := finrank_derivation_add_le_of_flags (k := k) (g := M g) (y := M y) (n := M m)
    (𝔤 := LinearMap.range (V.tangentMat (R := E))) (LinearMap.range_comp_le_range
      (torusTangent D.torus) _) ?_ ?_ (fun d => Matrix.ext fun i j => d.map_algebraMap _) (hlie g)
    (hlie y) ?_ hy.1 (inv_mem_of_mem hy.1) hmy (inv_mem_of_mem hmy) (fun d hx hg hm => ?_)
    (torusDerivative (AddMonoidAlgebra.lift k E X t₁)) fun d hd i => ?_
  · rwa [finrank_range_torusTangent, finrank_range_tangentMat] at key
  · rintro _ ⟨c, rfl⟩
    exact (V.tangentMat_torusTangent c).symm ▸ Matrix.isDiag_diagonal _
  · rintro _ ⟨c, rfl⟩
    exact isDiag_conj_torusTangent V hw c
  · rintro _ ⟨c, rfl⟩
    exact ⟨tangentAdjoint y⁻¹ c, by rw [V.tangentMat_tangentAdjoint, inv_inv]; rfl⟩
  · refine hE d (derivation_apply_eq_zero x.toAlgHom d hV ?_) (hW hs.1 hg) (hW hq' ?_)
    · rw [← map_mul, ← map_inv, ← map_mul, show g * y * g⁻¹ = x by simp only [y]; group] at hx
      rintro _ ⟨p, rfl⟩
      exact congrFun (congrFun (logDerivative_eq_zero_iff.1 hx) p.1) p.2
    · rwa [← map_mul, hgm] at hm
  · have h3 := derivation_eq_zero_of_torusDerivative hd (V.χ i)
    rwa [AddMonoidAlgebra.lift_single, one_smul, ← hy.2] at h3

end StatementNotions.GenusOne

end
