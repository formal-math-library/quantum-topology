import Canon.Lemmas.ModularData.RibbonRestrict
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Canon.Lemmas.TensorCat.TwistFiniteOrder

/-!
# The ribbon data of a fusion subcategory of a pre-modular category

Let `C` be a pre-modular category over an algebraically closed field `k` of characteristic
zero and `P` a set of classes of simple objects that contains the unit class and is closed under
duals and under the fusion rule, such that the dimension of every simple object with class in
`P` is a natural number.  The twists and the entries of the `S`-matrix are algebraic numbers, so
they can be read in the complex numbers through an embedding of the field of algebraic elements
of `k`.

* `TensorCat.IsRibbon.exists_isRibbonData`: the fusion rule of `P`, the dimensions, the twists
  and the block of the `S`-matrix on `P`, read in the complex numbers, are ribbon data in the
  sense of `ModularData.IsRibbonData`; the twists have absolute value one by Vafa's theorem.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C]

/-- **The ribbon data of a fusion subcategory of a pre-modular category.** Let `P` be a set of
classes of simple objects of a pre-modular category over an algebraically closed field `k` of
characteristic zero that contains the unit class and is closed under duals and under the fusion
rule, and let the dimension of every simple object with class in `P` be the natural number
`n x`.  Then there are an embedding `φ` of the algebraic elements of `k` in the complex numbers
and a family `t` of algebraic elements, the twists of the simple objects, such that the fusion
rule of `P`, the dimensions `n`, the complex numbers `φ (t x)` and a complex matrix `S` on `P`
are ribbon data. -/
theorem IsRibbon.exists_isRibbonData [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (hR : IsRibbon θ) {P : SimpleClass C → Prop} [DecidablePred P]
    (hP : ModularData.IsFusionClosed
      (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (SimpleClass.dual k) (SimpleClass.unit k C) P)
    (n : SimpleClass C → ℕ) (hn : ∀ x, P x → ribbonScalarDim k θ x.out = (n x : k)) :
    ∃ (φ : algebraicClosure ℚ k →+* ℂ) (t : SimpleClass C → algebraicClosure ℚ k)
      (S : Matrix {x // P x} {x // P x} ℂ),
      (∀ x, (t x : k) = twistScalar k θ x.out) ∧
      ModularData.IsRibbonData
        (fun x y z : {x // P x} => fusionCoeff k x.1.out y.1.out z.1.out)
        (fun x => ⟨SimpleClass.dual k x.1, hP.dual_mem _ x.2⟩)
        ⟨SimpleClass.unit k C, hP.one_mem⟩ (fun x => n x.1) (fun x => φ (t x.1)) S := by
  have hpre : IsPremodular k θ := ⟨inferInstance, hR⟩
  have hK : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  let φ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ι : algebraicClosure ℚ k →+* k := algebraMap (algebraicClosure ℚ k) k
  have hι : Function.Injective ι := Subtype.val_injective
  let t : SimpleClass C → algebraicClosure ℚ k := fun x =>
    ⟨twistScalar k θ x.out, mem_algebraicClosure_iff.mpr (hpre.isAlgebraic_twistScalar k x)⟩
  let s : SimpleClass C → SimpleClass C → algebraicClosure ℚ k := fun x y =>
    ⟨sMatrix k θ x y, mem_algebraicClosure_iff.mpr (hpre.isAlgebraic_sMatrix k x y)⟩
  have ht : ∀ x, ι (t x) = twistScalar k θ x.out := fun _ => rfl
  have hs : ∀ x y, ι (s x y) = sMatrix k θ x y := fun _ _ => rfl
  -- the fusion rule does not leave `P`
  have hN : ∀ x y z : SimpleClass C, P x → P y → ¬ P z →
      fusionCoeff k x.out y.out z.out = 0 := fun x y z hx hy hz => by
    by_contra h0
    exact hz (hP.mul_mem x y z hx hy h0)
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2
  have hd : ∀ x y : SimpleClass C, ribbonScalarDim k θ x.out * ribbonScalarDim k θ y.out =
      ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) *
        ribbonScalarDim k θ z.out := fun x y => by
    have h := sMatrix_mul_sMatrix k θ hR.1 (SimpleClass.unit k C) x y
    simp only [sMatrix_unit_left, ribbonScalarDim_unit_out k θ hR.1, one_mul] at h
    exact h
  refine ⟨φ.toRingHom, t, fun x y => φ (s x.1 y.1), fun _ => rfl, ?_⟩
  exact
    { hdual := fun x => Subtype.ext (SimpleClass.dual_involutive k x.1)
      hN1 := fun y => SimpleClass.fusionCoeff_dual_unit k y.1
      hfrob := fun x y z => SimpleClass.fusionCoeff_dual_frobenius k x.1 y.1 z.1
      hcomm := fun x y z => fusionCoeff_comm k x.1.out y.1.out z.1.out
      hassoc := fun x y z u => by
        have h := SimpleClass.fusionCoeff_assoc_of_split k hsplit x.1 y.1 z.1 u.1
        rw [ModularData.IsRibbonData.sum_subtype_eq_sum (P := P)
          (fun w => fusionCoeff k x.1.out y.1.out w.out * fusionCoeff k w.out z.1.out u.1.out)
          (fun w hw => by rw [hN _ _ _ x.2 y.2 hw, zero_mul]),
          ModularData.IsRibbonData.sum_subtype_eq_sum (P := P)
          (fun w => fusionCoeff k y.1.out z.1.out w.out * fusionCoeff k x.1.out w.out u.1.out)
          (fun w hw => by rw [hN _ _ _ y.2 z.2 hw, zero_mul])]
        exact h
      hn := fun x y => by
        have h := hd x.1 y.1
        rw [hn _ x.2, hn _ y.2] at h
        have h' : ((n x.1 * n y.1 : ℕ) : k) =
            ((∑ z : {x // P x}, fusionCoeff k x.1.out y.1.out z.1.out * n z.1 : ℕ) : k) := by
          rw [ModularData.IsRibbonData.sum_subtype_eq_sum (P := P)
            (fun z => fusionCoeff k x.1.out y.1.out z.out * n z)
            (fun z hz => by rw [hN _ _ _ x.2 y.2 hz, zero_mul])]
          push_cast
          rw [h]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : P z
          · rw [hn z hz]
          · rw [hN _ _ _ x.2 y.2 hz, Nat.cast_zero, zero_mul, zero_mul]
        exact_mod_cast h'
      hn1 := by
        have h := hn _ hP.one_mem
        rw [ribbonScalarDim_unit_out k θ hR.1] at h
        exact_mod_cast h.symm
      hndual := fun x => by
        have h := hR.ribbonScalarDim_dual_out k x.1
        rw [hn _ x.2, hn _ (hP.dual_mem _ x.2)] at h
        exact_mod_cast h
      hnpos := fun x => Nat.pos_of_ne_zero fun h0 => by
        have h := hn _ x.2
        rw [h0, Nat.cast_zero] at h
        exact ribbonScalarDim_ne_zero k θ x.1.out h
      hθ := fun x => by
        obtain ⟨m, hm, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp
          (hpre.isOfFinOrder_twistScalar k x.1)
        have h1 : t x.1 ^ m = 1 := hι (by rw [map_pow, ht, hx, map_one])
        have h2 : φ (t x.1) ^ m = 1 := by rw [← map_pow, h1, map_one]
        exact Complex.norm_eq_one_of_pow_eq_one h2 hm.ne'
      hθ1 := by
        have h1 : t (SimpleClass.unit k C) = 1 :=
          hι (by rw [ht, hR.1.twistScalar_unit_out k, map_one])
        change φ (t (SimpleClass.unit k C)) = 1
        rw [h1, map_one]
      hθdual := fun x => by
        have h1 : t (SimpleClass.dual k x.1) = t x.1 :=
          hι (by rw [ht, ht, hR.twistScalar_dual_out k x.1])
        change φ (t (SimpleClass.dual k x.1)) = φ (t x.1)
        rw [h1]
      hbal := fun x y => by
        have h := hR.1.twistScalar_mul_twistScalar_mul_sMatrix k x.1 y.1
        have h1 : t x.1 * t y.1 * s x.1 y.1 =
            ∑ z : SimpleClass C, (fusionCoeff k x.1.out y.1.out z.out : algebraicClosure ℚ k) *
              (t z * (if P z then (n z : algebraicClosure ℚ k) else 0)) := by
          apply hι
          rw [map_mul, map_mul, ht, ht, hs, h, map_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [map_mul, map_natCast, map_mul, ht]
          by_cases hz : P z
          · rw [if_pos hz, map_natCast, hn z hz]
          · rw [hN _ _ _ x.2 y.2 hz, Nat.cast_zero, zero_mul, zero_mul]
        have h2 := congrArg φ h1
        rw [map_mul, map_mul, map_sum] at h2
        change φ (t x.1) * φ (t y.1) * φ (s x.1 y.1) = ∑ z : {x // P x},
          (fusionCoeff k x.1.out y.1.out z.1.out : ℂ) * (φ (t z.1) * (n z.1 : ℂ))
        rw [h2, ModularData.IsRibbonData.sum_subtype_eq_sum (P := P)
          (fun z => (fusionCoeff k x.1.out y.1.out z.out : ℂ) * (φ (t z) * (n z : ℂ)))
          (fun z hz => by rw [hN _ _ _ x.2 y.2 hz, Nat.cast_zero, zero_mul])]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [map_mul, map_natCast, map_mul]
        by_cases hz : P z
        · rw [if_pos hz, map_natCast]
        · rw [hN _ _ _ x.2 y.2 hz, Nat.cast_zero, zero_mul, zero_mul]
      hS := fun x y z => by
        have h := sMatrix_mul_sMatrix k θ hR.1 x.1 y.1 z.1
        rw [hn _ x.2] at h
        have h1 : s x.1 y.1 * s x.1 z.1 = (n x.1 : algebraicClosure ℚ k) *
            ∑ w : SimpleClass C, (fusionCoeff k y.1.out z.1.out w.out : algebraicClosure ℚ k) *
              s x.1 w := by
          apply hι
          rw [map_mul, hs, hs, h, map_mul, map_natCast, map_sum]
          simp only [map_mul, map_natCast, hs]
        have h2 := congrArg φ h1
        rw [map_mul, map_mul, map_natCast, map_sum] at h2
        change φ (s x.1 y.1) * φ (s x.1 z.1) = (n x.1 : ℂ) * ∑ w : {x // P x},
          (fusionCoeff k y.1.out z.1.out w.1.out : ℂ) * φ (s x.1 w.1)
        rw [h2, ModularData.IsRibbonData.sum_subtype_eq_sum (P := P)
          (fun w => (fusionCoeff k y.1.out z.1.out w.out : ℂ) * φ (s x.1 w))
          (fun w hw => by rw [hN _ _ _ y.2 z.2 hw, Nat.cast_zero, zero_mul])]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul, map_natCast] }

end TensorCat
