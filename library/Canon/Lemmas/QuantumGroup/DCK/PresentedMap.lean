/-
The map of the presented algebra to the specialised form: lifts, strings, symmetries.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationChevalley
import Canon.Lemmas.QuantumGroup.DCK.StraightenPos

/-!
# The map `U_ζ^pres → U_ζ`

* `Uq.exists_lift_stringE`, `Uq.exists_lift_of_mem_dckStrings`: strings at `ζ` are reductions of
  generic strings with coefficients in the regular functions.
* `Uq.specHom_braidE`, `Uq.specHom_braidF`, `Uq.specHom_K_rootLatticeReflection`,
  `Uq.specHom_chevalleyHom`: the map commutes with the braid operators and with the Chevalley
  involution.
* `Uq.specHom_degreeProj_eq_zero`: an element of `U⁺` that dies in `U_ζ` dies degree by degree.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ} (hζ : IsGoodValue C ζ)
include hζ

/-- A string of reductions is the reduction of a string. -/
theorem exists_lift_qString (d : ℕ) (a : ℤ) {x z : dckLocalForm k C ζ}
    {x' z' : Uq k ζ (RootDatum.rootLattice C)} (hx : dckLocalMk k C ζ x = specHom hζ x')
    (hz : dckLocalMk k C ζ z = specHom hζ z') (m : ℕ) :
    ∃ Z : dckLocalForm k C ζ, (Z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        qString (((genericParameter k ^ d) ^ a : (RatFunc k)ˣ) : RatFunc k)
          (((genericParameter k ^ d) ^ (2 : ℤ) : (RatFunc k)ˣ) : RatFunc k)
          (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) z m ∧
      dckLocalMk k C ζ Z =
        specHom hζ (qString (((ζ ^ d) ^ a : kˣ) : k) (((ζ ^ d) ^ (2 : ℤ) : kˣ) : k) x' z' m) := by
  induction m with
  | zero => exact ⟨z, by rw [qString_zero], by rw [qString_zero, hz]⟩
  | succ m ih =>
    obtain ⟨Z, hZ, hZ'⟩ := ih
    obtain ⟨t, ht, ht'⟩ := exists_regularAt_zpow_d ζ d a
    obtain ⟨u, hu, hu'⟩ := exists_regularAt_zpow_d ζ d 2
    refine ⟨x * Z - localSMul (t * u ^ m) (Z * x), ?_, ?_⟩
    · rw [qString_succ, AddSubgroupClass.coe_sub, coe_localSMul, MulMemClass.coe_mul,
        MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, ht, hu, hZ]
    · rw [map_sub, dckLocalMk_localSMul, map_mul, map_mul, map_mul, map_pow, ht', hu', hx, hZ',
        qString_succ, map_sub, map_mul, map_smul, map_mul]

/-- A string at `ζ` is the reduction of a generic string. -/
theorem exists_lift_stringE (i j : I) (m : ℕ) :
    ∃ Z : dckLocalForm k C ζ, (Z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        stringE (RatFunc k) (genericParameter k) C i j m ∧
      dckLocalMk k C ζ Z = specHom hζ (stringE k ζ C i j m) :=
  exists_lift_qString hζ _ _ ((dckLocalMk_localE i).trans (specHom_E hζ i).symm)
    ((dckLocalMk_localE j).trans (specHom_E hζ j).symm) m

/-- The same for the strings of the `F_j`. -/
theorem exists_lift_stringF (i j : I) (m : ℕ) :
    ∃ Z : dckLocalForm k C ζ, (Z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        stringF (RatFunc k) (genericParameter k) C i j m ∧
      dckLocalMk k C ζ Z = specHom hζ (stringF k ζ C i j m) :=
  exists_lift_qString hζ _ _ ((dckLocalMk_localF i).trans (specHom_F hζ i).symm)
    ((dckLocalMk_localF j).trans (specHom_F hζ j).symm) m

/-- An element of the string algebra at `ζ` is the reduction of one over the regular functions. -/
theorem exists_lift_of_mem_dckStrings (i : I) {s : Uq k ζ (RootDatum.rootLattice C)}
    (hs : s ∈ dckStrings k ζ C i) :
    ∃ X : dckLocalForm k C ζ, (X : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
        dckStrings (regularAt k (ζ : k)) (genericParameter k) C i ∧
      dckLocalMk k C ζ X = specHom hζ s := by
  induction hs using Algebra.adjoin_induction with
  | mem s hs =>
    obtain ⟨j, hj, m, rfl⟩ := hs
    obtain ⟨Z, hZ, hZ'⟩ := exists_lift_stringE hζ i j m
    exact ⟨Z, hZ ▸ Algebra.subset_adjoin ⟨j, hj, m, rfl⟩, hZ'⟩
  | algebraMap r =>
    refine ⟨localSMul (algebraMap k (regularAt k (ζ : k)) r) 1, ?_, ?_⟩
    · rw [coe_localSMul, OneMemClass.coe_one]
      exact smul_mem_of_mem_scalarRange
        (c := ((algebraMap k (regularAt k (ζ : k)) r : regularAt k (ζ : k)) : RatFunc k)) _
        ⟨algebraMap k (regularAt k (ζ : k)) r, rfl⟩ (one_mem _)
    · rw [dckLocalMk_localSMul, map_one, AlgHom.commutes, AlgHom.commutes]
      simp [Algebra.algebraMap_eq_smul_one]
  | add y z _ _ hy hz =>
    obtain ⟨Y, hY, hY'⟩ := hy
    obtain ⟨Z, hZ, hZ'⟩ := hz
    exact ⟨Y + Z, by rw [AddMemClass.coe_add]; exact add_mem hY hZ,
      by rw [map_add, map_add, hY', hZ']⟩
  | mul y z _ _ hy hz =>
    obtain ⟨Y, hY, hY'⟩ := hy
    obtain ⟨Z, hZ, hZ'⟩ := hz
    exact ⟨Y * Z, by rw [MulMemClass.coe_mul]; exact mul_mem hY hZ,
      by rw [map_mul, map_mul, hY', hZ']⟩

/-- An element of `U⁺` of degree `ν` is the reduction of one of the form of degree `ν`. -/
theorem exists_lift_of_mem_monomialSpan {ν : I →₀ ℤ} {x : Uq k ζ (RootDatum.rootLattice C)}
    (hx : x ∈ monomialSpan k ζ C (E k ζ (RootDatum.rootLattice C)) ν) :
    ∃ X : dckLocalForm k C ζ,
      (X : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
        dckPos (regularAt k (ζ : k)) (genericParameter k) C ∧
      (X : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
        gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) ν ∧
      dckLocalMk k C ζ X = specHom hζ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    have e : (((l.map (localE C ζ)).prod : dckLocalForm k C ζ) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        (l.map (E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))).prod := by
      rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
      rfl
    refine ⟨(l.map (localE C ζ)).prod, ?_, ?_, ?_⟩
    · rw [e]
      exact list_prod_mem fun y hy => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
        exact Algebra.subset_adjoin ⟨j, rfl⟩
    · rw [e, ← hl]
      exact prod_E_mem_gradedPart _ _ l
    · rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun j _ =>
        (dckLocalMk_localE j).trans (specHom_E hζ j).symm)
  | zero => exact ⟨0, zero_mem _, zero_mem _, by rw [map_zero, map_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨Y, hY, hYg, hY'⟩ := hy
    obtain ⟨Z, hZ, hZg, hZ'⟩ := hz
    refine ⟨Y + Z, ?_, ?_, by rw [map_add, map_add, hY', hZ']⟩
    · rw [AddMemClass.coe_add]; exact add_mem hY hZ
    · rw [AddMemClass.coe_add]; exact add_mem hYg hZg
  | smul r y _ hy =>
    obtain ⟨Y, hY, hYg, hY'⟩ := hy
    refine ⟨localSMul (algebraMap k (regularAt k (ζ : k)) r) Y, ?_, ?_, ?_⟩
    · rw [coe_localSMul]
      exact smul_mem_of_mem_scalarRange
        (c := ((algebraMap k (regularAt k (ζ : k)) r : regularAt k (ζ : k)) : RatFunc k)) _
        ⟨algebraMap k (regularAt k (ζ : k)) r, rfl⟩ hY
    · rw [coe_localSMul]; exact Submodule.smul_mem _ _ hYg
    · rw [dckLocalMk_localSMul, AlgHom.commutes, map_smul, hY']
      rfl

omit hζ in
/-- Elements divisible by `v - ζ` die in `U_ζ`. -/
theorem dckLocalMk_eq_zero_of_eq_sub_smul {X : dckLocalForm k C ζ}
    {Y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hY : Y ∈ dckLocalForm k C ζ)
    (h : (X : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      (RatFunc.X - RatFunc.C (ζ : k)) • Y) : dckLocalMk k C ζ X = 0 := by
  let s : regularAt k (ζ : k) :=
    ((regularAtParameter ζ : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)) -
      algebraMap k (regularAt k (ζ : k)) (ζ : k)
  have hs : (s : RatFunc k) = RatFunc.X - RatFunc.C (ζ : k) := by
    rw [AddSubgroupClass.coe_sub, Subalgebra.coe_algebraMap, RatFunc.algebraMap_eq_C]
    rfl
  have hX : X = localSMul s ⟨Y, hY⟩ := Subtype.ext (by rw [coe_localSMul, hs, h])
  have he : evalAt k (ζ : k) s = 0 := by
    rw [map_sub, AlgHom.commutes]
    have := congrArg (fun u : kˣ => (u : k)) (eval_regularAtParameter ζ)
    rw [Units.coe_map] at this
    exact sub_eq_zero.mpr this
  rw [hX, dckLocalMk_localSMul, he, zero_smul]

variable [DecidableEq I]

omit hζ in
/-- The positive part of the form is graded. -/
theorem degreeProj_mem_dckPos {S : Type*} [CommRing S] {K : Type*} [Field K] [Algebra S K]
    {q : Kˣ} (ν : I →₀ ℤ) {x : Uq K q (RootDatum.rootLattice C)} (hx : x ∈ dckPos S q C) :
    degreeProj K q (RootDatum.rootLattice C) ν x ∈ dckPos S q C := by
  rw [← Subalgebra.mem_toSubmodule, dckPos, Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    obtain ⟨l', rfl⟩ : ∃ l' : List I, l'.map (E K q (RootDatum.rootLattice C)) = l := by
      clear hx
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons a l ih =>
        obtain ⟨j, rfl⟩ := hl a (List.mem_cons_self ..)
        obtain ⟨l', rfl⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        exact ⟨j :: l', rfl⟩
    rw [degreeProj_of_mem K q _ (prod_E_mem_gradedPart q _ l')]
    split_ifs
    · exact list_prod_mem fun y hy => Algebra.subset_adjoin (hl y hy)
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul r y _ hy =>
    rw [← IsScalarTower.algebraMap_smul K r y, map_smul]
    exact smul_mem_of_mem_scalarRange _ ⟨r, rfl⟩ hy

omit hζ in
/-- An element of `U⁺` is the sum of its components, each in the span of the monomials of its
degree. -/
theorem degreeProj_mem_monomialSpan {q : kˣ} (ν : I →₀ ℤ) {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ posPart k q (RootDatum.rootLattice C)) :
    degreeProj k q (RootDatum.rootLattice C) ν x ∈
      monomialSpan k q C (E k q (RootDatum.rootLattice C)) ν := by
  refine mem_monomialSpan_E_of_mem_posPart ?_ ?_
  · exact degreeProj_mem_dckPos (S := k) ν hx
  · exact coeff_degreeHom_mem k q _ x ν

omit hζ [DecidableEq I] in
/-- An element of the monomials of one degree lies in `U⁺`. -/
theorem monomialSpan_E_le_posPart {q : kˣ} (ν : I →₀ ℤ) :
    monomialSpan k q C (E k q (RootDatum.rootLattice C)) ν ≤
      Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, -, rfl⟩
  show _ ∈ posPart k q (RootDatum.rootLattice C)
  exact list_prod_mem fun y hy => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact Algebra.subset_adjoin ⟨j, rfl⟩

/-- **An element of `U⁺` that dies in `U_ζ` dies degree by degree.** -/
theorem specHom_degreeProj_eq_zero {x : Uq k ζ (RootDatum.rootLattice C)}
    (hx : x ∈ posPart k ζ (RootDatum.rootLattice C)) (h : specHom hζ x = 0) (ν : I →₀ ℤ) :
    specHom hζ (degreeProj k ζ (RootDatum.rootLattice C) ν x) = 0 := by
  classical
  have hS := isFormRing_regularAt hζ
  have hq := genericParameter_not_root (k := k)
  choose X hX hXg hX' using fun μ =>
    exists_lift_of_mem_monomialSpan hζ (degreeProj_mem_monomialSpan μ hx)
  set s := insert ν (degreeHom k ζ (RootDatum.rootLattice C) x).coeff.support with hs
  have hxs : x = ∑ μ ∈ s, degreeProj k ζ (RootDatum.rootLattice C) μ x := by
    conv_lhs => rw [← sum_coeff_degreeHom k ζ (RootDatum.rootLattice C) x]
    exact Finsupp.sum_of_support_subset _ (Finset.subset_insert _ _) _ fun _ _ => rfl
  obtain ⟨Y, hY, hXY⟩ := exists_eq_smul_of_dckLocalMk_eq_zero (x := ∑ μ ∈ s, X μ) (by
    rw [map_sum]
    simp only [hX']
    rw [← map_sum, ← hxs, h])
  rw [AddSubmonoidClass.coe_finsetSum] at hXY
  set c : RatFunc k := RatFunc.X - RatFunc.C (ζ : k) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hYpos : Y ∈ dckPos (regularAt k (ζ : k)) (genericParameter k) C := by
    refine mem_dckPos_of_mem_posPart hS (Subalgebra.mem_restrictScalars k |>.mp hY) ?_
    rw [show Y = c⁻¹ • (c • Y) from (inv_smul_smul₀ hc0 Y).symm, ← hXY]
    exact Subalgebra.smul_mem _ (sum_mem fun μ _ => mem_posPart_of_mem_dckPos (hX μ)) _
  have h2 : (X ν : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      c • degreeProj (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) ν Y := by
    rw [← map_smul, ← hXY, map_sum]
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [degreeProj_of_mem _ _ _ (hXg μ), if_neg hμ])
      (fun hν => absurd (Finset.mem_insert_self ν _) hν), degreeProj_of_mem _ _ _ (hXg ν),
      if_pos rfl]
  rw [← hX']
  exact dckLocalMk_eq_zero_of_eq_sub_smul (Subalgebra.mem_restrictScalars k |>.mpr
    (dckPos_le_dckForm (degreeProj_mem_dckPos ν hYpos))) h2

variable [Fintype I] (hC : C.IsFiniteType)
include hC

omit [Fintype I] [DecidableEq I] hC in
/-- The factorials in the values of the braid operators are invertible at `ζ`. -/
private theorem exists_inv_qFactorial {i j : I} (hj : j ≠ i) : ∃ u : regularAt k (ζ : k),
    (u : RatFunc k) = (qFactorial (genericParameter k ^ C.d i) (-C.cartan i j).toNat)⁻¹ ∧
      evalAt k (ζ : k) u = (qFactorial (ζ ^ C.d i) (-C.cartan i j).toNat)⁻¹ := by
  set p := (-C.cartan i j).toNat
  have hι : ((qFactorial (regularAtParameter ζ ^ C.d i) p : regularAt k (ζ : k)) : RatFunc k) =
      qFactorial (genericParameter k ^ C.d i) p := by
    rw [← map_regularAtParameter ζ, ← map_pow, ← map_qFactorial]
    rfl
  have hev : evalAt k (ζ : k) (qFactorial (regularAtParameter ζ ^ C.d i) p) =
      qFactorial (ζ ^ C.d i) p := by
    conv_rhs => rw [← eval_regularAtParameter ζ, ← map_pow, ← map_qFactorial]
    rfl
  obtain ⟨u, hu, hu'⟩ := exists_regularAt_inv _
    (hev.symm ▸ hζ.qFactorial_ne_zero i j (Ne.symm hj) p le_rfl)
  exact ⟨u, by rw [hu, hι], by rw [hu', hev]⟩

/-- **`specHom` commutes with the braid operators**: the value at `E_j`. -/
theorem specHom_braidE (i j : I) : specHom hζ (braidE k ζ C i j) =
    braidSpec hC hζ i (specHom hζ (E k ζ (RootDatum.rootLattice C) j)) := by
  rw [specHom_E, ← dckLocalMk_localE, braidSpec_mk]
  by_cases hj : j = i
  · subst hj
    rw [braidE, if_pos rfl, map_neg, map_mul, specHom_F, specHom_K, ← dckLocalMk_localF,
      ← dckLocalMk_localK, ← map_mul, ← map_neg]
    refine congrArg _ (Subtype.ext ?_)
    show _ = braid _ _ _ _ _ (E _ _ _ _)
    rw [braid_E, braidE, if_pos rfl]
    rfl
  · obtain ⟨u, hu, hu'⟩ := exists_inv_qFactorial hζ hj
    obtain ⟨Z, hZ, hZ'⟩ := exists_lift_stringE hζ i j (-C.cartan i j).toNat
    rw [braidE, if_neg hj, map_smul, ← hZ', ← hu', ← dckLocalMk_localSMul]
    refine congrArg _ (Subtype.ext ?_)
    show _ = braid _ _ _ _ _ (E _ _ _ _)
    rw [braid_E, braidE, if_neg hj, coe_localSMul, hu, hZ]

/-- The value at `F_j`. -/
theorem specHom_braidF (i j : I) : specHom hζ (braidF k ζ C i j) =
    braidSpec hC hζ i (specHom hζ (F k ζ (RootDatum.rootLattice C) j)) := by
  rw [specHom_F, ← dckLocalMk_localF, braidSpec_mk]
  by_cases hj : j = i
  · subst hj
    rw [braidF, if_pos rfl, map_neg, map_mul, specHom_E, specHom_K, ← dckLocalMk_localE,
      ← dckLocalMk_localK, ← map_mul, ← map_neg]
    refine congrArg _ (Subtype.ext ?_)
    show _ = braid _ _ _ _ _ (F _ _ _ _)
    rw [braid_F, braidF, if_pos rfl]
    rfl
  · obtain ⟨u, hu, hu'⟩ := exists_inv_qFactorial hζ hj
    obtain ⟨t, ht, ht'⟩ := exists_regularAt_zpow_d ζ (C.d i) 1
    rw [zpow_one] at ht ht'
    obtain ⟨Z, hZ, hZ'⟩ := exists_lift_stringF hζ i j (-C.cartan i j).toNat
    rw [braidF, if_neg hj, map_smul, ← hZ', ← hu', ← ht', ← map_neg, ← map_pow, ← map_mul,
      ← dckLocalMk_localSMul]
    refine congrArg _ (Subtype.ext ?_)
    show _ = braid _ _ _ _ _ (F _ _ _ _)
    rw [braid_F, braidF, if_neg hj, coe_localSMul, hZ, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow, NegMemClass.coe_neg, ht, hu]

/-- The value at `K_μ`. -/
theorem specHom_K_rootLatticeReflection (i : I) (μ : I →₀ ℤ) :
    specHom hζ (K k ζ (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) =
      braidSpec hC hζ i (specHom hζ (K k ζ (RootDatum.rootLattice C) μ)) := by
  rw [specHom_K, specHom_K, ← dckLocalMk_localK, ← dckLocalMk_localK, braidSpec_mk]
  refine congrArg _ (Subtype.ext ?_)
  show _ = braid _ _ _ _ _ (K _ _ _ _)
  rw [braid_K]
  rfl

omit hC in
omit [Fintype I] [DecidableEq I] in
/-- **`specHom` commutes with the Chevalley involution.** -/
theorem specHom_chevalleyHom (x : Uq k ζ (RootDatum.rootLattice C)) :
    specHom hζ (chevalleyHom k ζ (RootDatum.rootLattice C) x) =
      dckDescend _ (chevalleyHom_mem_dckLocalForm (k := k) (C := C) (ζ := ζ)) (specHom hζ x) := by
  have key : (specHom hζ).comp (chevalleyHom k ζ (RootDatum.rootLattice C)) =
      (dckDescend _ (chevalleyHom_mem_dckLocalForm (k := k) (C := C) (ζ := ζ))).comp
        (specHom hζ) := by
    refine hom_ext (fun j => ?_) (fun j => ?_) fun μ => ?_ <;>
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
    · rw [chevalleyHom_E, specHom_F, specHom_E, ← dckLocalMk_localF, ← dckLocalMk_localE,
        dckDescend_mk]
      exact congrArg _ (Subtype.ext (chevalleyHom_E j).symm)
    · rw [chevalleyHom_F, specHom_F, specHom_E, ← dckLocalMk_localF, ← dckLocalMk_localE,
        dckDescend_mk]
      exact congrArg _ (Subtype.ext (chevalleyHom_F j).symm)
    · rw [chevalleyHom_K, specHom_K, specHom_K, ← dckLocalMk_localK, ← dckLocalMk_localK,
        dckDescend_mk]
      exact congrArg _ (Subtype.ext (chevalleyHom_K μ).symm)
  exact DFunLike.congr_fun key x

end Uq

end QuantumGroup
