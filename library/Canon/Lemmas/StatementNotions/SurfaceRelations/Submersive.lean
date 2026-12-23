/-
The relation of a surface group is submersive at many representations.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.NonZeroDivisor

/-!
# The relation of a surface group is submersive

A representation of the fundamental group of a closed surface in an affine group `G` is a tuple of
points of `G` whose product of commutators is the identity.  Let the common kernel of the characters
of `G` have a Killing Lie algebra `L`.  If the representation fixes no element of `L`, the
derivative of the product of commutators has all of `L` as its values: an element of `L` that is
orthogonal to the values commutes with all points, one handle after another from the last to the
first.

## Main definitions

* `StatementNotions.SurfaceRelations.derivationValues`: the values of the derivations at a matrix.

## Main results

* `StatementNotions.SurfaceRelations.exists_derivation_momentMap`: the derivative of the relation.
-/

noncomputable section

open Module AffineGroup ChainFactorization.ClassicalCharacterVariety TensorProduct
open scoped commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {N : ℕ}

section Values

variable {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra k K]

/-- The values at a matrix of the derivations along a map to a field. -/
def derivationValues (φ : A →ₐ[k] K) (m : Matrix (Fin N) (Fin N) A) :
    Submodule K (Matrix (Fin N) (Fin N) K) where
  carrier := {U | ∃ D : A →ₗ[k] K, (∀ a b, D (a * b) = φ a * D b + D a * φ b) ∧ m.map D = U}
  zero_mem' := ⟨0, by simp, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨D, hD, rfl⟩ ⟨D', hD', rfl⟩
    exact ⟨D + D', fun a b => by simp only [LinearMap.add_apply, hD, hD']; ring, by ext; simp⟩
  smul_mem' := by
    rintro r _ ⟨D, hD, rfl⟩
    exact ⟨r • D, fun a b => by simp only [LinearMap.smul_apply, hD, smul_eq_mul]; ring,
      by ext; simp⟩

/-- A map to the dual numbers gives a derivation along its first part. -/
theorem map_snd_mem (F : A →ₐ[k] DualNumber K) (m : Matrix (Fin N) (Fin N) A) :
    m.map (fun a => (F a).snd) ∈ derivationValues ((TrivSqZeroExt.fstHom k K K).comp F) m :=
  ⟨(TrivSqZeroExt.sndHom K K).restrictScalars k ∘ₗ F.toLinearMap, fun a b => by
    simp [mul_comm], rfl⟩

end Values

section Tangent

variable {k H K : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  {c : Fin N → Fin N → H}

/-- The matrices of the kernel of the characters are the values of derivations at the unit. -/
theorem exists_tangentMatrix_eq (hc : FDComod.IsComatrix (k := k) c)
    {U : Matrix (Fin N) (Fin N) K} (hU : U ∈ kernelMatrices hc K) :
    ∃ t : Points k H (DualNumber K), Points.map (TrivSqZeroExt.fstHom k K K) t = 1 ∧
      tangentMatrix c t = U := by
  have h : (kernelMatrices hc K).toSubmodule ≤
      derivationValues (1 : Points k H K).hom (Matrix.of c) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
    refine ⟨Algebra.linearMap k K ∘ₗ δ.1.ofConv, fun a b => ?_, rfl⟩
    have h₁ : δ.1.ofConv (a * b) = _ := δ.2.1 a b
    simp [h₁]
  obtain ⟨d, hd, rfl⟩ := h hU
  refine ⟨tangentPoint 1 d hd, map_fst_tangentPoint 1 d hd, ?_⟩
  ext i j
  exact snd_tangentPoint 1 d hd _

/-- Near the unit the second parts of the matrices add up. -/
theorem tangentMatrix_mul (hc : FDComod.IsComatrix (k := k) c) {p q : Points k H (DualNumber K)}
    (hp : Points.map (TrivSqZeroExt.fstHom k K K) p = 1)
    (hq : Points.map (TrivSqZeroExt.fstHom k K K) q = 1) :
    tangentMatrix c (p * q) = tangentMatrix c p + tangentMatrix c q := by
  have h1 {r : Points k H (DualNumber K)} (hr : Points.map (TrivSqZeroExt.fstHom k K K) r = 1)
      (i j : Fin N) : (r.hom (c i j)).fst = if i = j then 1 else 0 := by
    have h2 : (r.hom (c i j)).fst = (1 : Points k H K).hom (c i j) :=
      congrArg (fun x : Points k H K => x.hom (c i j)) hr
    rw [h2, Points.one_hom_apply, hc.2]
    split_ifs <;> simp
  ext i j
  have h := congrFun (congrFun (map_mul_hom hc p q) i) j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply] at h
  simp [tangentMatrix, h, h1 hp, h1 hq, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, add_comm]

theorem tangentMatrix_inv (hc : FDComod.IsComatrix (k := k) c) {p : Points k H (DualNumber K)}
    (hp : Points.map (TrivSqZeroExt.fstHom k K K) p = 1) :
    tangentMatrix c p⁻¹ = -tangentMatrix c p := by
  have h1 := tangentMatrix_mul (K := K) hc (map_one _) (map_one _)
  rw [mul_one, left_eq_add, ← mul_inv_cancel p,
    tangentMatrix_mul hc hp (by rw [map_inv, hp, inv_one])] at h1
  exact eq_neg_of_add_eq_zero_right h1

end Tangent

section Commutators

variable {Γ : Type*} [Group Γ] {g : ℕ} {l l' : List (Fin g)} {n : Fin g}

/-- The product of the commutators when the points of one handle change. -/
theorem commutatorProduct_eq (hl : List.finRange g = l ++ n :: l') {ρ ρ' : Loops g → Γ}
    (hρ : commutatorProduct ρ = 1)
    (h : ∀ j, j ≠ n → ρ' (.inl j) = ρ (.inl j) ∧ ρ' (.inr j) = ρ (.inr j)) :
    commutatorProduct ρ' =
      (⁅ρ (.inl n), ρ (.inr n)⁆ * (l'.map fun j => ⁅ρ (.inl j), ρ (.inr j)⁆).prod)⁻¹ *
        ⁅ρ' (.inl n), ρ' (.inr n)⁆ * (l'.map fun j => ⁅ρ (.inl j), ρ (.inr j)⁆).prod := by
  have hn := List.nodup_finRange g
  rw [hl, List.nodup_append, List.nodup_cons] at hn
  have h1 {s : List (Fin g)} (hs : ∀ j ∈ s, j ≠ n) :
      s.map (fun j => ⁅ρ' (.inl j), ρ' (.inr j)⁆) = s.map fun j => ⁅ρ (.inl j), ρ (.inr j)⁆ :=
    List.map_congr_left fun j hj => by rw [(h j (hs j hj)).1, (h j (hs j hj)).2]
  have h2 (σ : Loops g → Γ) : commutatorProduct σ =
      (l.map fun j => ⁅σ (.inl j), σ (.inr j)⁆).prod * ⁅σ (.inl n), σ (.inr n)⁆ *
        (l'.map fun j => ⁅σ (.inl j), σ (.inr j)⁆).prod := by
    rw [commutatorProduct, List.ofFn_eq_map, hl, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons, mul_assoc]
  rw [h2, mul_assoc] at hρ
  rw [h2, h1 fun j hj h0 => hn.2.2 _ hj n (List.mem_cons_self ..) h0,
    h1 fun j hj h0 => hn.2.1.1 (h0 ▸ hj), eq_inv_of_mul_eq_one_left hρ]

end Commutators

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H} {K : Type*} [Field K]
  [Algebra ℂ K] {g : ℕ}

/-- The derivatives of the product of the commutators. -/
theorem tangentMatrix_commutatorProduct_mem {φ : FramedRing H g →ₐ[ℂ] K}
    {ρ : Loops g → Points ℂ H (DualNumber K)}
    (h : ∀ i, Points.map (TrivSqZeroExt.fstHom ℂ K K) (ρ i) = Points.map φ (universalPoint H g i)) :
    tangentMatrix c (commutatorProduct ρ) ∈
      derivationValues φ ((Matrix.of c).map (momentMap H g)) := by
  have h1 : (TrivSqZeroExt.fstHom ℂ K K).comp (framedLift ρ) = φ :=
    PiTensorProduct.algHom_ext fun i => by
      have h2 := h i
      rw [← map_framedLift_universalPoint ρ i] at h2
      exact congrArg Points.hom h2
  have h3 := map_snd_mem (framedLift ρ) ((Matrix.of c).map (momentMap H g))
  rw [h1] at h3
  convert h3 using 1
  ext i j
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (framedLift_comp_momentMap ρ) (c i j)).symm

/-- The second part of the matrix of a point over the dual numbers, conjugated by a point. -/
theorem tangentMatrix_conj (hc : FDComod.IsComatrix (k := ℂ) c) (x : Points ℂ H K)
    (p : Points ℂ H (DualNumber K)) :
    tangentMatrix c ((constPoint x)⁻¹ * p * constPoint x) =
      ((pointMatrix hc K x)⁻¹).val * tangentMatrix c p * (pointMatrix hc K x).val := by
  rw [← map_inv, tangentMatrix_mul_constPoint hc, tangentMatrix_constPoint_mul hc, ← map_inv]
  rfl

/-- The kernel of the characters consists of derivatives of the product of the commutators, if the
representation fixes none of its elements. -/
theorem kernelMatrices_le_derivationValues (hc : FDComod.IsComatrix (k := ℂ) c)
    (hL : LieAlgebra.IsKilling K (kernelMatrices hc K))
    (hx : ∀ x : Points ℂ H K, ∀ y ∈ kernelMatrices hc K,
      ((pointMatrix hc K x)⁻¹).val * y * (pointMatrix hc K x).val ∈ kernelMatrices hc K)
    {φ : FramedRing H g →ₐ[ℂ] K}
    (hφ : commutatorProduct (fun i => Points.map φ (universalPoint H g i)) = 1)
    (hfix : ∀ z ∈ kernelMatrices hc K,
      (∀ i, Commute (pointMatrix hc K (Points.map φ (universalPoint H g i))).val z) → z = 0) :
    (kernelMatrices hc K).toSubmodule ≤
      derivationValues φ ((Matrix.of c).map (momentMap H g)) := by
  set L := kernelMatrices hc K
  set W := derivationValues φ ((Matrix.of c).map (momentMap H g))
  let x : Loops g → Points ℂ H K := fun i => Points.map φ (universalPoint H g i)
  let M := pointMatrix hc K
  let V : Submodule K L := W.comap L.toSubmodule.subtype
  suffices hV : (killingForm K L).orthogonal V = ⊥ by
    have h1 := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := killingForm K L) V
    rw [hV, finrank_bot, add_zero] at h1
    have h2 : V = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm V.finrank_le ((Nat.le_add_right _ _).trans h1.ge))
    exact fun y hy => (h2 ▸ Submodule.mem_top : (⟨y, hy⟩ : L) ∈ V)
  refine (Submodule.eq_bot_iff _).2 fun z hz => Subtype.ext (hfix z z.2 ?_)
  let T : Subgroup (Points ℂ H K) :=
    { carrier := {y | Commute (M y).val z.1}
      one_mem' := by
        change Commute (M 1).val z.1
        rw [map_one]
        exact Commute.one_left _
      mul_mem' := fun {y y'} hy hy' => by
        change Commute (M (y * y')).val z.1
        rw [map_mul]
        exact Commute.mul_left hy hy'
      inv_mem' := fun {y} hy => by
        change Commute (M y⁻¹).val z.1
        rw [map_inv]
        exact Commute.units_inv_left hy }
  have step (P q : Points ℂ H K) (h : ∀ U ∈ L, ((M P)⁻¹).val *
      (((M q)⁻¹).val * U * (M q).val - U) * (M P).val ∈ W) : P⁻¹ * q * P ∈ T := by
    obtain ⟨e, he⟩ := exists_conjugation (M P) (hx P)
    obtain ⟨f, hf⟩ := exists_conjugation (M q) (hx q)
    obtain ⟨w, rfl⟩ := e.surjective z
    have h1 : f w = w := eq_of_forall_killingForm_eq_zero f fun U => by
      rw [← LieAlgebra.killingForm_of_equiv_apply e]
      refine hz _ ?_
      change (e (f U - U)).1 ∈ W
      rw [he]
      have h2 := h U U.2
      rw [← hf] at h2
      exact h2
    have h2 : (M q).val * w.1 = w.1 * (M q).val := by
      nth_rw 1 [← h1]
      rw [hf]
      simp only [mul_assoc, Units.mul_inv_cancel_left]
    change (M (P⁻¹ * q * P)).val * (e w).1 = (e w).1 * (M (P⁻¹ * q * P)).val
    rw [he, map_mul, map_mul, map_inv]
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc (M q).val, h2, mul_assoc]
  have main (l' : List (Fin g)) : ∀ l, List.finRange g = l ++ l' →
      ∀ j ∈ l', x (.inl j) ∈ T ∧ x (.inr j) ∈ T := by
    induction l' with
    | nil => exact fun l hl j hj => absurd hj List.not_mem_nil
    | cons n l' ih =>
      intro l hl
      have h1 := ih (l ++ [n]) (by rw [hl, List.append_assoc, List.singleton_append])
      suffices h2 : x (.inl n) ∈ T ∧ x (.inr n) ∈ T from fun j hj =>
        (List.mem_cons.1 hj).elim (fun h => h ▸ h2) (h1 j)
      set B := (l'.map fun j => ⁅x (.inl j), x (.inr j)⁆).prod with hB
      have hBT : B ∈ T := T.list_prod_mem fun y hy => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
        exact Subgroup.commutator_le_self _
          (Subgroup.commutator_mem_commutator (h1 j hj).1 (h1 j hj).2)
      have hB' : (l'.map fun j => ⁅constPoint (x (.inl j)), constPoint (x (.inr j))⁆).prod =
          constPoint B := by
        simp [hB, map_list_prod, Function.comp_def, map_commutatorElement]
      have vary (i : Loops g) (hi : i = .inl n ∨ i = .inr n) {t : Points ℂ H (DualNumber K)}
          (ht : Points.map (TrivSqZeroExt.fstHom ℂ K K) t = 1) :
          let ρ := Function.update (fun j => constPoint (x j)) i (constPoint (x i) * t)
          tangentMatrix c ((⁅constPoint (x (.inl n)), constPoint (x (.inr n))⁆ * constPoint B)⁻¹ *
            ⁅ρ (.inl n), ρ (.inr n)⁆ * constPoint B) ∈ W := by
        intro ρ
        rw [← hB', ← commutatorProduct_eq hl (ρ := fun j => constPoint (x j)) (ρ' := ρ)
          (by rw [← map_commutatorProduct, hφ, map_one]) fun j hj => ?_]
        · refine tangentMatrix_commutatorProduct_mem fun j => ?_
          by_cases hj : j = i
          · subst hj
            simp only [ρ, Function.update_self, map_mul, ht, mul_one]
            exact map_fst_constPoint _
          · simp only [ρ, Function.update_of_ne hj]
            exact map_fst_constPoint _
        · obtain rfl | rfl := hi <;> simp [ρ, hj]
      set a := x (.inl n)
      set b := x (.inr n)
      let P := a⁻¹ * b⁻¹ * B
      have hb : P⁻¹ * b * P ∈ T := step P b fun U hU => by
        obtain ⟨t, ht, rfl⟩ := exists_tangentMatrix_eq hc hU
        have h2 := vary (.inl n) (.inl rfl) ht
        simp only [Function.update_self, Function.update_of_ne (Sum.inr_ne_inl)] at h2
        rw [show (⁅constPoint a, constPoint b⁆ * constPoint B)⁻¹ *
            ⁅constPoint a * t, constPoint b⁆ * constPoint B =
              (constPoint P)⁻¹ * ((constPoint b)⁻¹ * t * constPoint b * t⁻¹) * constPoint P by
          simp only [P, map_mul, map_inv, commutatorElement_def]
          group, tangentMatrix_conj hc, tangentMatrix_mul hc (by
            rw [map_mul, map_mul, ht, mul_one, map_inv, inv_mul_cancel]) (by
            rw [map_inv, ht, inv_one]), tangentMatrix_conj hc, tangentMatrix_inv hc ht,
          ← sub_eq_add_neg] at h2
        exact h2
      have ha : P⁻¹ * a * P ∈ T := step P a fun U hU => by
        obtain ⟨t, ht, rfl⟩ := exists_tangentMatrix_eq hc hU
        have ht' : Points.map (TrivSqZeroExt.fstHom ℂ K K) t⁻¹ = 1 := by rw [map_inv, ht, inv_one]
        have h2 := vary (.inr n) (.inr rfl) ht'
        simp only [Function.update_self, Function.update_of_ne (Sum.inl_ne_inr)] at h2
        rw [show (⁅constPoint a, constPoint b⁆ * constPoint B)⁻¹ *
            ⁅constPoint a, constPoint b * t⁻¹⁆ * constPoint B =
              (constPoint P)⁻¹ * (t⁻¹ * ((constPoint a)⁻¹ * t * constPoint a)) * constPoint P by
          simp only [P, map_mul, map_inv, commutatorElement_def]
          group, tangentMatrix_conj hc, tangentMatrix_mul hc ht' (by
            rw [map_mul, map_mul, ht, mul_one, map_inv, inv_mul_cancel]), tangentMatrix_conj hc,
          tangentMatrix_inv hc ht, neg_add_eq_sub] at h2
        exact h2
      have hP : P ∈ T := by
        have h2 := T.mul_mem hBT (T.mul_mem (T.inv_mem ha) (T.inv_mem hb))
        have h3 : B * ((P⁻¹ * a * P)⁻¹ * (P⁻¹ * b * P)⁻¹) = P := by
          simp only [P]
          group
        rwa [h3] at h2
      have h2 (q : Points ℂ H K) (hq : P⁻¹ * q * P ∈ T) : q ∈ T := by
        have h3 := T.mul_mem (T.mul_mem hP hq) (T.inv_mem hP)
        rwa [show P * (P⁻¹ * q * P) * P⁻¹ = q by group] at h3
      exact ⟨h2 a ha, h2 b hb⟩
  exact fun i => by
    obtain i | i := i
    · exact (main _ [] rfl i (List.mem_finRange i)).1
    · exact (main _ [] rfl i (List.mem_finRange i)).2

/-- **The relation of a surface group is submersive** at the representations that fix no element of
the Lie algebra. -/
theorem exists_derivation_momentMap (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N => c p.1 p.2) = ⊤)
    (hH : LieAlgebra.IsKilling ℂ (characterKernel ℂ H)) (φ : FramedRing H g →ₐ[ℂ] K)
    (hφ : ∀ j ∈ relationIdeal H g, φ j = 0)
    (hfix : ∀ z ∈ kernelMatrices hc K,
      (∀ i, (Matrix.of c).map (Points.map φ (universalPoint H g i)).hom * z =
        z * (Matrix.of c).map (Points.map φ (universalPoint H g i)).hom) → z = 0)
    {δ : WithConv (H →ₗ[ℂ] ℂ)} (hδ : δ ∈ characterKernel ℂ H) :
    ∃ D : FramedRing H g →ₗ[ℂ] K, (∀ a b, D (a * b) = φ a * D b + D a * φ b) ∧
      ∀ f, D (momentMap H g f) = algebraMap ℂ K (δ.ofConv f) := by
  obtain ⟨hL, -, _, -, -, hx⟩ := exists_isTangentPair hc hgen hH K
  have h1 (f : H) : φ (momentMap H g f) = algebraMap ℂ K (Coalgebra.counit f) := by
    have h2 := hφ _ (Ideal.subset_span (Set.mem_range_self f))
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h2
  obtain ⟨D, hD, hD'⟩ := kernelMatrices_le_derivationValues hc hL
    (fun x => (hx x (pointMatrix hc K x) rfl).2) (φ := φ)
    (by rw [← map_commutatorProduct]; exact Points.ext h1) hfix
    (Submodule.subset_span ⟨formMatrix hc δ, ⟨⟨δ, hδ⟩, rfl⟩, rfl⟩)
  refine ⟨D, hD, fun f => ?_⟩
  have hf : f ∈ Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N => c p.1 p.2) := hgen ▸ trivial
  have hδ' (a b : H) : δ.ofConv (a * b) =
      Coalgebra.counit a * δ.ofConv b + δ.ofConv a * Coalgebra.counit b := hδ.1 a b
  induction hf using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨p, rfl⟩ := ha
    exact congrFun (congrFun hD' p.1) p.2
  | algebraMap r =>
    have h2 := hD 1 1
    have h3 := hδ' 1 1
    simp only [mul_one, map_one, one_mul, Bialgebra.counit_one, left_eq_add] at h2 h3
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_one, h2, h3, smul_zero,
      smul_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, hD, ha, hb, h1, h1, hδ', map_add, map_mul, map_mul]

end StatementNotions.SurfaceRelations
