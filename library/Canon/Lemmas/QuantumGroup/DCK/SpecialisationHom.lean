/-
The relations at ζ in the specialised form and its root vectors.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationBasis
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.QuantumGroup.DeConciniKacLCenter

/-!
# The presented algebra and the specialised form

At a good value `ζ` of the parameter:

* `Uq.specHom`: the defining relations at `ζ` hold in `U_ζ`, so the presented algebra maps onto
  it (`Uq.specHom_surjective`);
* `Uq.specRootVector_eq`: the root vectors of `U_ζ` are the reductions of those of the generic
  quantum group, hence iterated images of generators under the braid automorphisms.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

open Triangular

/-- The inverse of a function regular at `ζ` that does not vanish there, with its value. -/
theorem exists_regularAt_inv {k : Type*} [Field k] {z : k} (s : regularAt k z)
    (hs : evalAt k z s ≠ 0) :
    ∃ t : regularAt k z, (t : RatFunc k) = (s : RatFunc k)⁻¹ ∧
      evalAt k z t = (evalAt k z s)⁻¹ := by
  refine ⟨⟨_, inv_mem_regularAt s.2 hs⟩, rfl, eq_inv_of_mul_eq_one_left ?_⟩
  have h0 : (s : RatFunc k) ≠ 0 := fun h => hs (by
    rw [show s = 0 from Subtype.ext h, map_zero])
  rw [← map_mul, ← map_one (evalAt k z)]
  exact congrArg _ (Subtype.ext (inv_mul_cancel₀ h0))

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- A power of the parameter, as a regular function, with its value. -/
theorem exists_regularAt_zpow (ζ : kˣ) (n : ℤ) :
    ∃ t : regularAt k (ζ : k), (t : RatFunc k) = ((genericParameter k ^ n : (RatFunc k)ˣ) : RatFunc k) ∧
      evalAt k (ζ : k) t = ((ζ ^ n : kˣ) : k) := by
  refine ⟨((regularAtParameter ζ ^ n : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)), ?_, ?_⟩
  · rw [← map_regularAtParameter ζ, ← map_zpow]
    rfl
  · conv_rhs => rw [← eval_regularAtParameter ζ, ← map_zpow]
    rfl

/-- A power of `v_i`, as a regular function, with its value. -/
theorem exists_regularAt_zpow_d (ζ : kˣ) (d : ℕ) (n : ℤ) :
    ∃ t : regularAt k (ζ : k),
      (t : RatFunc k) = (((genericParameter k ^ d) ^ n : (RatFunc k)ˣ) : RatFunc k) ∧
      evalAt k (ζ : k) t = (((ζ ^ d) ^ n : kˣ) : k) := by
  rw [← zpow_natCast (genericParameter k), ← zpow_natCast ζ, ← zpow_mul, ← zpow_mul]
  exact exists_regularAt_zpow ζ _

/-- The product of a regular function with an element of the local form. -/
def localSMul (s : regularAt k (ζ : k)) (x : dckLocalForm k C ζ) : dckLocalForm k C ζ :=
  ⟨(s : RatFunc k) • (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)), by
    have h := x.2
    rw [Subalgebra.mem_restrictScalars] at h ⊢
    exact smul_mem_of_mem_scalarRange _ ⟨s, rfl⟩ h⟩

/-- The product with a regular function, in `U`. -/
theorem coe_localSMul (s : regularAt k (ζ : k)) (x : dckLocalForm k C ζ) :
    (localSMul s x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      (s : RatFunc k) • (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) :=
  rfl

/-- The reduction of a product with a regular function. -/
theorem dckLocalMk_localSMul (s : regularAt k (ζ : k)) (x : dckLocalForm k C ζ) :
    dckLocalMk k C ζ (localSMul s x) = evalAt k (ζ : k) s • dckLocalMk k C ζ x :=
  dckLocalMk_smul s x _

/-- The generator `E_i` of the local form. -/
def localE (C : CartanDatum I) (ζ : kˣ) (i : I) : dckLocalForm k C ζ :=
  Subalgebra.inclusion formBase_le_dckLocalForm ⟨_, E_mem_deConciniKacFormBase k _ i⟩

/-- The generator `F_i` of the local form. -/
def localF (C : CartanDatum I) (ζ : kˣ) (i : I) : dckLocalForm k C ζ :=
  Subalgebra.inclusion formBase_le_dckLocalForm ⟨_, F_mem_deConciniKacFormBase k _ i⟩

/-- The generator `K_μ` of the local form. -/
def localK (C : CartanDatum I) (ζ : kˣ) (μ : I →₀ ℤ) : dckLocalForm k C ζ :=
  Subalgebra.inclusion formBase_le_dckLocalForm ⟨_, K_mem_deConciniKacFormBase k _ μ⟩

/-- The values of the local generators in `U`. -/
theorem coe_localE (i : I) :
    (localE C ζ i : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i := rfl

/-- The value of `localF` in `U`. -/
theorem coe_localF (i : I) :
    (localF C ζ i : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i := rfl

/-- The value of `localK` in `U`. -/
theorem coe_localK (μ : I →₀ ℤ) :
    (localK C ζ μ : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) μ := rfl

/-- The reductions of the local generators are the generators of `U_ζ`. -/
theorem dckLocalMk_localE (i : I) : dckLocalMk k C ζ (localE C ζ i) =
    deConciniKacSpecialization.E k C ζ i :=
  dckLocalMk_inclusion _

/-- The reduction of `localF` is the generator `F` of `U_ζ`. -/
theorem dckLocalMk_localF (i : I) : dckLocalMk k C ζ (localF C ζ i) =
    deConciniKacSpecialization.F k C ζ i :=
  dckLocalMk_inclusion _

/-- The reduction of `localK` is the generator `K` of `U_ζ`. -/
theorem dckLocalMk_localK (μ : I →₀ ℤ) : dckLocalMk k C ζ (localK C ζ μ) =
    deConciniKacSpecialization.K k C ζ μ :=
  dckLocalMk_inclusion _

/-- A Serre relation of the generic quantum group reduces to one at `ζ`. -/
theorem qSerre_dckLocalMk_eq_zero (d n : ℕ) {x z : dckLocalForm k C ζ}
    (h : qSerre (RatFunc k) (genericParameter k ^ d) n
      (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) z = 0) :
    qSerre k (ζ ^ d) n (dckLocalMk k C ζ x) (dckLocalMk k C ζ z) = 0 := by
  let v := regularAtParameter ζ ^ d
  let c : ℕ → regularAt k (ζ : k) := fun l => (-1) ^ l * qBinomial v n l
  have hι : ∀ l, (c l : RatFunc k) = (-1) ^ l * qBinomial (genericParameter k ^ d) n l := fun l => by
    rw [← map_regularAtParameter ζ, ← map_pow, ← map_qBinomial]
    rfl
  have hev : ∀ l, evalAt k (ζ : k) (c l) = (-1) ^ l * qBinomial (ζ ^ d) n l := fun l => by
    rw [map_mul, map_pow, map_neg, map_one]
    congr 1
    conv_rhs => rw [← eval_regularAtParameter ζ, ← map_pow, ← map_qBinomial]
    rfl
  have hz : ∑ l ∈ Finset.range (n + 1), localSMul (c l) (x ^ (n - l) * z * x ^ l) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← h, qSerre]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coe_localSMul, hι, MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_pow]
  have h2 := congrArg (dckLocalMk k C ζ) hz
  rw [map_sum, map_zero] at h2
  rw [qSerre, ← h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dckLocalMk_localSMul, hev, map_mul, map_mul, map_pow, map_pow]

/-- **The defining relations at `ζ` hold in the specialised form.** -/
theorem isRep_spec (hζ : IsGoodValue C ζ) :
    IsRep (serreDatum k ζ (RootDatum.rootLattice C))
      (deConciniKacSpecialization.E k C ζ)
      (deConciniKacSpecialization.F k C ζ)
      (deConciniKacSpecialization.K k C ζ) where
  g_zero := by
    rw [← dckLocalMk_localK, ← map_one (dckLocalMk k C ζ)]
    exact congrArg _ (Subtype.ext K_zero)
  g_add μ ν := by
    rw [← dckLocalMk_localK, ← dckLocalMk_localK, ← dckLocalMk_localK, ← map_mul]
    exact congrArg _ (Subtype.ext (K_mul_K μ ν).symm)
  g_e μ i := by
    obtain ⟨t, ht, hev⟩ := exists_regularAt_zpow ζ ((RootDatum.rootLattice C).pairing i μ)
    show _ = ((ζ ^ (RootDatum.rootLattice C).pairing i μ : kˣ) : k) • _
    rw [← dckLocalMk_localK, ← dckLocalMk_localE, ← map_mul, ← map_mul, ← hev,
      ← dckLocalMk_localSMul]
    exact congrArg _ (Subtype.ext (by
      rw [MulMemClass.coe_mul, coe_localSMul, MulMemClass.coe_mul, ht, coe_localK, coe_localE,
        K_mul_E]))
  g_f μ i := by
    obtain ⟨t, ht, hev⟩ := exists_regularAt_zpow ζ (-(RootDatum.rootLattice C).pairing i μ)
    show _ = ((ζ ^ (RootDatum.rootLattice C).pairing i (-μ) : kˣ) : k) • _
    rw [map_neg, ← dckLocalMk_localK, ← dckLocalMk_localF, ← map_mul, ← map_mul, ← hev,
      ← dckLocalMk_localSMul]
    exact congrArg _ (Subtype.ext (by
      rw [MulMemClass.coe_mul, coe_localSMul, MulMemClass.coe_mul, ht, coe_localK, coe_localF,
        K_mul_F]))
  e_f i := by
    obtain ⟨a, ha, ha'⟩ := exists_regularAt_zpow_d ζ (C.d i) 1
    obtain ⟨b, hb, hb'⟩ := exists_regularAt_zpow_d ζ (C.d i) (-1)
    rw [zpow_one] at ha ha'
    rw [zpow_neg_one] at hb hb'
    have hne : evalAt k (ζ : k) (a - b) ≠ 0 := by
      rw [map_sub, ha', hb']
      exact hζ.sub_inv_ne_zero i
    obtain ⟨t, ht, ht'⟩ := exists_regularAt_inv _ hne
    rw [map_sub, ha', hb'] at ht'
    rw [AddSubgroupClass.coe_sub, ha, hb] at ht
    show _ = _ + ((((ζ ^ C.d i : kˣ) : k) - ((ζ ^ C.d i)⁻¹ : kˣ))⁻¹) • _
    rw [← dckLocalMk_localE, ← dckLocalMk_localF, ← dckLocalMk_localK, ← dckLocalMk_localK,
      ← map_mul, ← map_mul, ← map_sub, ← ht', ← dckLocalMk_localSMul, ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    rw [MulMemClass.coe_mul, AddMemClass.coe_add, MulMemClass.coe_mul, coe_localSMul,
      AddSubgroupClass.coe_sub, ht, coe_localE, coe_localF, coe_localK, coe_localK,
      ← sub_eq_iff_eq_add']
    exact E_mul_F_sub i
  e_f_ne i j hij := by
    rw [← dckLocalMk_localE, ← dckLocalMk_localF, ← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (E_mul_F_comm hij))
  serre_e i j hij := by
    rw [serreDatum_serre hij, ← dckLocalMk_localE, ← dckLocalMk_localE]
    exact qSerre_dckLocalMk_eq_zero _ _ (by rw [coe_localE, coe_localE]; exact qSerre_E hij)
  serre_f i j hij := by
    rw [serreDatum_serre hij, ← dckLocalMk_localF, ← dckLocalMk_localF]
    exact qSerre_dckLocalMk_eq_zero _ _ (by rw [coe_localF, coe_localF]; exact qSerre_F hij)

/-- **The map of the presented algebra to the specialised form.** -/
def specHom (hζ : IsGoodValue C ζ) : Uq k ζ (RootDatum.rootLattice C) →ₐ[k]
    deConciniKacSpecialization k C ζ :=
  liftOfIsRep (isRep_spec hζ)

variable (hζ : IsGoodValue C ζ)
include hζ

/-- `specHom` on `E_i`. -/
theorem specHom_E (i : I) : specHom hζ (E k ζ (RootDatum.rootLattice C) i) =
    deConciniKacSpecialization.E k C ζ i :=
  liftOfIsRep_E _ i

/-- `specHom` on `F_i`. -/
theorem specHom_F (i : I) : specHom hζ (F k ζ (RootDatum.rootLattice C) i) =
    deConciniKacSpecialization.F k C ζ i :=
  liftOfIsRep_F _ i

/-- `specHom` on `K_μ`. -/
theorem specHom_K (μ : I →₀ ℤ) : specHom hζ (K k ζ (RootDatum.rootLattice C) μ) =
    deConciniKacSpecialization.K k C ζ μ :=
  liftOfIsRep_K _ μ

/-- **`specHom` is surjective.** -/
theorem specHom_surjective : Function.Surjective (specHom hζ) := by
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := dckLocalMk_surjective z
  suffices H : ∀ h : x ∈ dckLocalForm k C ζ, dckLocalMk k C ζ ⟨x, h⟩ ∈ (specHom hζ).range from H hx
  have hx' := Subalgebra.mem_restrictScalars k |>.mp hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    intro h
    rcases hy with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨_, (specHom_F hζ i).trans (dckLocalMk_localF i).symm⟩
    · exact ⟨_, (specHom_K hζ μ).trans (dckLocalMk_localK μ).symm⟩
    · exact ⟨_, (specHom_E hζ i).trans (dckLocalMk_localE i).symm⟩
  | algebraMap r =>
    intro h
    refine ⟨algebraMap k _ (evalAt k (ζ : k) r), ?_⟩
    show specHom hζ (algebraMap k _ _) = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← map_one (dckLocalMk k C ζ),
      ← dckLocalMk_localSMul]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_localSMul, OneMemClass.coe_one, ← Algebra.algebraMap_eq_smul_one]
    rfl
  | add y z hy hz ihy ihz =>
    intro h
    have e := map_add (dckLocalMk k C ζ) ⟨y, Subalgebra.mem_restrictScalars k |>.mpr hy⟩
      ⟨z, Subalgebra.mem_restrictScalars k |>.mpr hz⟩
    exact e ▸ add_mem (ihy _) (ihz _)
  | mul y z hy hz ihy ihz =>
    intro h
    have e := map_mul (dckLocalMk k C ζ) ⟨y, Subalgebra.mem_restrictScalars k |>.mpr hy⟩
      ⟨z, Subalgebra.mem_restrictScalars k |>.mpr hz⟩
    exact e ▸ mul_mem (ihy _) (ihz _)

section RootVectors

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)

omit hζ in
/-- The generators of the presented algebra as values of the four families of symbols. -/
def genValue (q : kˣ) (C : CartanDatum I) : I ⊕ I ⊕ I ⊕ I → Uq k q (RootDatum.rootLattice C) :=
  Sum.elim (E k q (RootDatum.rootLattice C))
    (Sum.elim (F k q (RootDatum.rootLattice C))
      (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))

omit [Fintype I] [DecidableEq I] in
/-- A term of the value of a braid operator, reduced at `ζ`. -/
theorem dckLocalMk_divided_term (i j : I) (hij : i ≠ j) (a m n : ℕ)
    (hm : m ≤ (-C.cartan i j).toNat) (hn : n ≤ (-C.cartan i j).toNat) (e : ℤ)
    (x y : dckLocalForm k C ζ) :
    ∃ z : dckLocalForm k C ζ,
      (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        ((-1 : RatFunc k) ^ a * (((genericParameter k ^ C.d i) ^ e : (RatFunc k)ˣ) : RatFunc k)) •
          (dividedPowerB (genericParameter k ^ C.d i)
              (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) m * y *
            dividedPowerB (genericParameter k ^ C.d i)
              (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) n) ∧
      dckLocalMk k C ζ z = ((-1 : k) ^ a * (((ζ ^ C.d i) ^ e : kˣ) : k)) •
        (dividedPowerB (ζ ^ C.d i) (dckLocalMk k C ζ x) m * dckLocalMk k C ζ y *
          dividedPowerB (ζ ^ C.d i) (dckLocalMk k C ζ x) n) := by
  obtain ⟨t, ht, ht'⟩ := exists_regularAt_zpow_d ζ (C.d i) e
  have hfac : ∀ p ≤ (-C.cartan i j).toNat, ∃ u : regularAt k (ζ : k),
      (u : RatFunc k) = (qFactorial (genericParameter k ^ C.d i) p)⁻¹ ∧
      evalAt k (ζ : k) u = (qFactorial (ζ ^ C.d i) p)⁻¹ := fun p hp => by
    have hι : ((qFactorial (regularAtParameter ζ ^ C.d i) p : regularAt k (ζ : k)) : RatFunc k) =
        qFactorial (genericParameter k ^ C.d i) p := by
      rw [← map_regularAtParameter ζ, ← map_pow, ← map_qFactorial]
      rfl
    have hev : evalAt k (ζ : k) (qFactorial (regularAtParameter ζ ^ C.d i) p) =
        qFactorial (ζ ^ C.d i) p := by
      conv_rhs => rw [← eval_regularAtParameter ζ, ← map_pow, ← map_qFactorial]
      rfl
    obtain ⟨u, hu, hu'⟩ := exists_regularAt_inv _
      (hev.symm ▸ hζ.qFactorial_ne_zero i j hij p hp)
    exact ⟨u, by rw [hu, hι], by rw [hu', hev]⟩
  obtain ⟨u, hu, hu'⟩ := hfac m hm
  obtain ⟨u₂, hu₂, hu₂'⟩ := hfac n hn
  refine ⟨localSMul ((-1) ^ a * t * (u * u₂)) (x ^ m * y * x ^ n), ?_, ?_⟩
  · simp only [coe_localSMul, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      NegMemClass.coe_neg, OneMemClass.coe_one, ht, hu, hu₂, dividedPower_eq_inv_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  · rw [dckLocalMk_localSMul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_neg,
      map_one, ht', hu', hu₂', map_mul, map_pow, dividedPower_eq_inv_smul,
      dividedPower_eq_inv_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_smul]
    congr 1
    ring

/-- The braid automorphism of `U_ζ` has the values of `braidSubst` at `ζ` on the generators. -/
theorem braidSpec_genValue (i : I) (s : I ⊕ I ⊕ I ⊕ I) :
    braidSpec hC hζ i (specHom hζ (genValue ζ C s)) =
      specHom hζ (FreeAlgebra.lift k (genValue ζ C) (braidSubst k ζ C i (FreeAlgebra.ι k s))) := by
  have hgen := fun x => braidSpec_mk hC hζ i x
  rcases s with j | j | j | j
  · simp only [genValue, Sum.elim_inl, braidSubst, FreeAlgebra.lift_ι_apply]
    rw [specHom_E, ← dckLocalMk_localE, hgen]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, map_neg, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr, specHom_F, specHom_K]
      rw [← dckLocalMk_localF, ← dckLocalMk_localK, ← map_mul, ← map_neg]
      refine congrArg _ (Subtype.ext ?_)
      show braid _ _ _ _ _ (E _ _ _ _) = _
      rw [braid_E, braidE, if_pos rfl]
      rfl
    · simp only [if_neg hji, map_sum, map_smul, map_mul, map_dividedPower_of_commRing,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, specHom_E]
      choose z hz hz' using fun s : Fin ((-C.cartan i j).toNat + 1) =>
        dckLocalMk_divided_term hζ i j (Ne.symm hji) s ((-C.cartan i j).toNat - s) s (by omega)
          (by omega) (-(s : ℤ)) (localE C ζ i) (localE C ζ j)
      simp only [dckLocalMk_localE] at hz'
      rw [Finset.sum_range, ← Finset.sum_congr rfl fun s _ => hz' s, ← map_sum]
      refine congrArg _ (Subtype.ext ?_)
      show braid _ _ _ _ _ (E _ _ _ _) = _
      rw [braid_E, braidE_eq_sum genericParameter_not_root hji, AddSubmonoidClass.coe_finsetSum,
        Finset.sum_range]
      exact Finset.sum_congr rfl fun s _ => (hz s).symm
  · simp only [genValue, Sum.elim_inl, Sum.elim_inr, braidSubst, FreeAlgebra.lift_ι_apply]
    rw [specHom_F, ← dckLocalMk_localF, hgen]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, map_neg, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr, specHom_E, specHom_K]
      rw [← dckLocalMk_localE, ← dckLocalMk_localK, ← map_mul, ← map_neg]
      refine congrArg _ (Subtype.ext ?_)
      show braid _ _ _ _ _ (F _ _ _ _) = _
      rw [braid_F, braidF, if_pos rfl]
      rfl
    · simp only [if_neg hji, map_sum, map_smul, map_mul, map_dividedPower_of_commRing,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, specHom_F]
      choose z hz hz' using fun s : Fin ((-C.cartan i j).toNat + 1) =>
        dckLocalMk_divided_term hζ i j (Ne.symm hji) s s ((-C.cartan i j).toNat - s) (by omega)
          (by omega) (s : ℤ) (localF C ζ i) (localF C ζ j)
      simp only [dckLocalMk_localF] at hz'
      rw [Finset.sum_range, ← Finset.sum_congr rfl fun s _ => hz' s, ← map_sum]
      refine congrArg _ (Subtype.ext ?_)
      show braid _ _ _ _ _ (F _ _ _ _) = _
      rw [braid_F, braidF_eq_sum genericParameter_not_root hji, AddSubmonoidClass.coe_finsetSum,
        Finset.sum_range]
      exact Finset.sum_congr rfl fun s _ => (hz s).symm
  all_goals
    have hexp : ∀ a : ℤ, ((-a).toNat : ℤ) - (a.toNat : ℤ) = -a := fun a => by omega
    simp only [genValue, Sum.elim_inl, Sum.elim_inr, braidSubst, FreeAlgebra.lift_ι_apply,
      map_mul, map_pow]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← K_nsmul, ← K_nsmul, K_mul_K, K_mul_K,
      specHom_K, specHom_K, ← dckLocalMk_localK, ← dckLocalMk_localK, hgen]
    refine congrArg _ (Subtype.ext ?_)
    show braid _ _ _ _ _ (K _ _ _ _) = K _ _ _ _
    rw [braid_K, C.rootLatticeReflection_single, smul_single, smul_single, add_assoc, ← single_add,
      sub_eq_add_neg, ← single_neg]
    congr 3
    rw [nsmul_eq_mul, nsmul_eq_mul]
  · linear_combination -(hexp (C.cartan i j))
  · linear_combination hexp (C.cartan i j)

/-- Iterated substitutions at `ζ` are iterated braid automorphisms of `U_ζ`. -/
theorem specHom_lift_foldr (u : List I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    specHom hζ (FreeAlgebra.lift k (genValue ζ C)
      (u.foldr (fun i y => braidSubst k ζ C i y) x)) =
      u.foldr (fun i y => braidSpec hC hζ i y)
        (specHom hζ (FreeAlgebra.lift k (genValue ζ C) x)) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    have key : ((specHom hζ).comp (FreeAlgebra.lift k (genValue ζ C))).comp (braidSubst k ζ C i) =
        (braidSpec hC hζ i).toAlgHom.comp
          ((specHom hζ).comp (FreeAlgebra.lift k (genValue ζ C))) := by
      refine FreeAlgebra.hom_ext (funext fun s => ?_)
      rw [Function.comp_apply, Function.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
        AlgHom.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
      exact (braidSpec_genValue hζ hC i s).symm
    exact DFunLike.congr_fun key _

/-- **The root vectors of `U_ζ` are iterated images of the generators.** -/
theorem specRootVector_eq_foldr (w : List I) (r : Fin w.length) :
    deConciniKacSpecialization.posRootVector k C ζ w r =
        (w.take r).foldr (fun i y => braidSpec hC hζ i y)
          (deConciniKacSpecialization.E k C ζ (w.get r)) ∧
      deConciniKacSpecialization.negRootVector k C ζ w r =
        (w.take r).foldr (fun i y => braidSpec hC hζ i y)
          (deConciniKacSpecialization.F k C ζ (w.get r)) := by
  have eE : deConciniKacSpecialization.E k C ζ =
      fun i => specHom hζ (E k ζ (RootDatum.rootLattice C) i) :=
    funext fun i => (specHom_E hζ i).symm
  have eF : deConciniKacSpecialization.F k C ζ =
      fun i => specHom hζ (F k ζ (RootDatum.rootLattice C) i) :=
    funext fun i => (specHom_F hζ i).symm
  constructor
  · rw [deConciniKacSpecialization.posRootVector, eE, eF]
    simp only [← specHom_K hζ]
    rw [← map_rootVectorE, rootVectorE]
    refine (specHom_lift_foldr hζ hC _ _).trans ?_
    rw [FreeAlgebra.lift_ι_apply]
    rfl
  · rw [deConciniKacSpecialization.negRootVector, eE, eF]
    simp only [← specHom_K hζ]
    rw [← map_rootVectorF, rootVectorF]
    refine (specHom_lift_foldr hζ hC _ _).trans ?_
    rw [FreeAlgebra.lift_ι_apply]
    rfl

/-- Iterated images of a reduction are reductions of iterated images. -/
theorem foldr_braidSpec_dckLocalMk (u : List I) (x : dckLocalForm k C ζ) :
    ∃ y : dckLocalForm k C ζ,
      (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        u.foldr (fun i z => braidHomFamily hC genericParameter_not_root i z)
          (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∧
      u.foldr (fun i z => braidSpec hC hζ i z) (dckLocalMk k C ζ x) = dckLocalMk k C ζ y := by
  induction u with
  | nil => exact ⟨x, rfl, rfl⟩
  | cons i u ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    refine ⟨⟨_, braid_mem_dckLocalForm hC hζ i y y.2⟩, ?_, ?_⟩
    · rw [List.foldr_cons, ← hy]
      rfl
    · rw [List.foldr_cons, hy']
      exact braidSpec_mk hC hζ i y

include hC in
/-- **The root vectors of `U_ζ` are the reductions of the generic root vectors.** -/
theorem specRootVector_eq (w : List I) (r : Fin w.length) :
    (∃ x : dckLocalForm k C ζ,
      (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        posRootVector (RatFunc k) (genericParameter k) C w r ∧
      dckLocalMk k C ζ x = deConciniKacSpecialization.posRootVector k C ζ w r) ∧
    ∃ x : dckLocalForm k C ζ,
      (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        negRootVector (RatFunc k) (genericParameter k) C w r ∧
      dckLocalMk k C ζ x = deConciniKacSpecialization.negRootVector k C ζ w r := by
  obtain ⟨hp, hn⟩ := specRootVector_eq_foldr hζ hC w r
  obtain ⟨hgp, hgn⟩ := rootVector_eq_foldr_braid hC (genericParameter_not_root (k := k)) w r
  obtain ⟨y, hy, hy'⟩ := foldr_braidSpec_dckLocalMk hζ hC (w.take r) (localE C ζ (w.get r))
  obtain ⟨z, hz, hz'⟩ := foldr_braidSpec_dckLocalMk hζ hC (w.take r) (localF C ζ (w.get r))
  refine ⟨⟨y, hy.trans hgp.symm, ?_⟩, z, hz.trans hgn.symm, ?_⟩
  · rw [hp, ← hy', dckLocalMk_localE]
  · rw [hn, ← hz', dckLocalMk_localF]

end RootVectors

end Uq

end QuantumGroup
