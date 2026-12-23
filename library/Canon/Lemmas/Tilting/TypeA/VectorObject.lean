/-
The vector object of the category of quantum sl_N at a level.
-/
import Canon.Lemmas.QuantumGroup.LevelArithmetic
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Lemmas.RootSystem.TypeALevelWeights
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Lemmas.Tilting.Modular.RootOfUnity
import Canon.Lemmas.Tilting.TypeA.DeterminantLine
import Canon.Lemmas.Tilting.TypeA.VectorClass

/-!
# The vector object of quantum `sl_N` at a level

For `N ≥ 2`, `K ≥ 1`, `s = exp(πi/(N+K))` and `x = exp(-πi/(N(N+K)))` the category of quantum
`sl_N` at `q = s`, with the braiding and the twist of the R-matrix, has a simple object that
satisfies the relations of the framed HOMFLY-PT skein at `x`, `s`, `v = s ^ (-N)` and whose
quantum antisymmetriser of the `N`-th power splits off the unit object.

* `Tilting.quantumGroupCategory.exists_vectorObject`: this object.
-/

universe u v

open CategoryTheory MonoidalCategory QuantumGroup

noncomputable section

namespace QuantumGroup.TypeAVector

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Bialgebra k A]
  {P : ObjectProperty (Hopf.FDRep k A)} [P.IsMonoidal] {J : TensorIdeal k P.FullSubcategory}
  [BraidedCategory (CategoryTheory.Quotient J.homRel)] {Y : CategoryTheory.Quotient J.homRel}
  {n : ℕ} {e : Module.Basis (Fin (n + 1)) k Y.as.obj.V} {b : Y.as ⊗ Y.as ⟶ Y.as ⊗ Y.as}
  {x q : kˣ}

/-- The Hecke relation of the braiding of the defining representation in the quotient. -/
theorem inv_smul_braiding_sub_smul_inv (hb : b.hom.1 = vectorBraiding e x q)
    (hβ : J.proj.map b = (β_ Y Y).hom) :
    (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((q : k) - (↑q⁻¹ : k)) • 𝟙 (Y ⊗ Y) := by
  let r : k := (x : k) * ((↑q⁻¹ : k) - (q : k))
  let b' : Y.as ⊗ Y.as ⟶ Y.as ⊗ Y.as := ((↑x⁻¹ : k) ^ 2) • (b + r • 𝟙 _)
  have h1 : b ≫ b' = 𝟙 _ := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    have h := vectorBraiding_hecke e (x : k) q.ne_zero
    rw [← Units.val_inv_eq_inv_val, ← hb] at h
    change ((↑x⁻¹ : k) ^ 2) • (b.hom.1 + r • LinearMap.id) ∘ₗ b.hom.1 = LinearMap.id
    rw [← Module.End.mul_eq_comp, ← Module.End.one_eq_id]
    have hx : (↑x⁻¹ : k) * (x : k) = 1 := Units.inv_mul x
    have hq : (↑q⁻¹ : k) * (q : k) = 1 := Units.inv_mul q
    have h' : b.hom.1 * b.hom.1 + r • b.hom.1 = ((x : k) ^ 2) • 1 := by
      simp only [sub_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h
      rw [← sub_eq_zero]
      refine Eq.trans ?_ h
      match_scalars <;> simp [r]
      all_goals field_simp
      all_goals ring
    rw [add_mul, smul_mul_assoc, one_mul, h', smul_smul, ← mul_pow, hx, one_pow,
      one_smul]
  have hinv : (β_ Y Y).inv = J.proj.map b' := by
    rw [← cancel_epi (β_ Y Y).hom, Iso.hom_inv_id, ← hβ]
    exact ((J.proj.map_id _).symm.trans (congrArg J.proj.map h1.symm)).trans (J.proj.map_comp _ _)
  rw [hinv, ← hβ, J.proj.map_smul, J.proj.map_add, J.proj.map_smul, J.proj.map_id]
  have hx : (↑x⁻¹ : k) * (x : k) = 1 := Units.inv_mul x
  match_scalars
  · simp
    field_simp
    ring
  · simp only [r, Units.val_inv_eq_inv_val]
    field_simp
    ring

end QuantumGroup.TypeAVector

namespace Tilting

/-- **The vector object.**  At `s = exp(πi/(N+K))` and `x = exp(-πi/(N(N+K)))` the category of
quantum `sl_N` has a simple object with the Hecke relation, the twist and the dimension of the
generator of the skein category of `SU(N)`, whose quantum antisymmetriser of the `N`-th power
splits off the unit object. -/
theorem quantumGroupCategory.exists_vectorObject (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K)
    (x s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + K)))
    (hx : (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + K))))
    (C : CartanDatum (Fin (N - 1))) (hC : C.cartan = CartanMatrix.A (N - 1))
    (hd : ∀ i, C.d i = 1)
    [BraidedCategory (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index))]
    [RightRigidCategory (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index))]
    {θ : 𝟭 (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)) ≅
      𝟭 (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index))}
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C x⁻¹ θ) :
    ∃ X : Tilting.quantumGroupCategory C (x⁻¹ ^ C.index), IsSimpleObject ℂ X ∧
      ((↑x⁻¹ : ℂ) • (β_ X X).hom - (x : ℂ) • (β_ X X).inv =
        ((s : ℂ) - (↑s⁻¹ : ℂ)) • 𝟙 (X ⊗ X)) ∧
      θ.hom.app X = ((x : ℂ) * (↑((s ^ N)⁻¹)⁻¹ : ℂ)) • 𝟙 X ∧
      TensorCat.ribbonDim θ X = QuantumGroup.qInt s N • 𝟙 (𝟙_ _) ∧
      ∃ (ν : 𝟙_ _ ⟶ BraidRep.tensorPow X N) (ν' : BraidRep.tensorPow X N ⟶ 𝟙_ _),
        ν' ≫ ν = Homfly.antisymmetriser x s X N ∧ ν ≫ ν' = 𝟙 _ ∧
          ∀ i : Fin (N - 1), ν ≫ (BraidRep.rep X N (Braid.BraidGroup.σ i)).hom =
            (-((x : ℂ) * (↑s⁻¹ : ℂ))) • ν := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain rfl : C = CartanDatum.typeA n := CartanDatum.eq_typeA_of_cartan_eq C hC hd
  have hn : 1 ≤ n := by omega
  have hidx := CartanDatum.index_typeA n
  have hexp : (((x⁻¹ : ℂˣ)) : ℂ) =
      Complex.exp (Real.pi * Complex.I / ((CartanDatum.typeA n).lacingNumber *
        (n + 1 + K : ℕ) * (CartanDatum.typeA n).index)) := by
    rw [CartanDatum.typeA_lacingNumber hn, hidx, Units.val_inv_eq_inv_val, hx, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hq : x⁻¹ ^ (CartanDatum.typeA n).index = s := by
    refine Units.ext ?_
    rw [hidx, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hx, hs, ← Complex.exp_neg,
      ← Complex.exp_nat_mul]
    congr 1
    have h0 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast at h0 ⊢
    field_simp
  have hκ : (CartanDatum.typeA n).dualCoxeterNumber ≤ n + 1 + K := by
    rw [CartanDatum.typeA_dualCoxeterNumber]
    omega
  have hsimple := CartanDatum.isSimple_typeA hn
  have hord : orderOf ((x⁻¹ ^ (CartanDatum.typeA n).index) ^ 2) = n + 1 + K := by
    rw [(orderOf_of_eq_exp _ hsimple hκ hexp).2, CartanDatum.typeA_lacingNumber hn, one_mul]
  obtain ⟨T, e, b, -, -, hwt, hX, hb, hβ, hθX, hdim⟩ :=
    quantumGroupCategory.exists_vectorClass n x⁻¹ hn
      (by rw [hord]; exact typeAWeight_single_mem_alcove hn (by omega)) hθ
  rw [hq] at hord
  have hlt : n + 1 < orderOf (s ^ 2) := by omega
  have h1 : 1 + (s : ℂ) ^ 2 ≠ 0 := fun h0 => by
    have h4 : (s ^ 2) ^ 2 = 1 := Units.ext (by
      push_cast
      rw [show (s : ℂ) ^ 2 = -1 by linear_combination h0]
      norm_num)
    have := orderOf_le_of_pow_eq_one (show 0 < 2 by norm_num) h4
    omega
  have hb' : b.hom.1 = TypeAVector.vectorBraiding e (x : ℂ) (s : ℂ) := by
    rw [hb, inv_inv, congrArg Units.val hq]
  have hsum : ∑ a : Fin (n + 1), CartanDatum.typeAWeight n (Pi.single a 1) = 0 := by
    rw [← map_sum, Finset.univ_sum_single]
    funext i
    simp
  let _ : BraidedCategory (CategoryTheory.Quotient (quantumGroupCategory.negligible
      (CartanDatum.typeA n) (x⁻¹ ^ (CartanDatum.typeA n).index)).homRel) :=
    inferInstanceAs (BraidedCategory (quantumGroupCategory (CartanDatum.typeA n)
      (x⁻¹ ^ (CartanDatum.typeA n).index)))
  refine ⟨_, hX, TypeAVector.inv_smul_braiding_sub_smul_inv (e := e) hb' hβ.symm, ?_, ?_, ?_⟩
  · rw [hθX]
    congr 1
    rw [inv_inv, ← Units.val_mul]
    congr 1
    rw [← hq, hidx, ← zpow_natCast _ (n + 1), ← zpow_mul, inv_zpow, inv_zpow, ← zpow_neg,
      ← zpow_neg, ← zpow_one_add]
    congr 1
    push_cast
    ring
  · refine hdim.trans ?_
    rw [hq]
    norm_num
  · exact TypeAVector.exists_determinant (e := e) hb' hβ.symm h1 hlt hwt hsum

end Tilting

end
