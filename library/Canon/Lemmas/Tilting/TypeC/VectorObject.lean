/-
The vector object of the category of the quantum group of type C.
-/
import Canon.Lemmas.Tilting.TypeC.VectorPairing
import Canon.Tilting.QuantumGroupHighestWeight
import Canon.Tilting.QuantumGroupRibbon

/-!
# The vector object of the category of the quantum group of type `C_n`

* `QuantumGroup.TypeCVector.coordinate_last`: the vector representation has the first fundamental
  weight as its highest weight.
* `Tilting.quantumGroupCategory.exists_crossingData_of_braiding_eq`: a module on which the braiding
  of the R-matrix is that of a braiding datum satisfies the relations of the datum.
* `Tilting.quantumGroupCategory.exists_crossingData_typeC`: for the braiding of the R-matrix the
  class of the vector module satisfies the Kauffman relations with `r = -q ^ (2 n + 1)`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.TypeCVector

open ClassicalSeries Matrix FurtherTheory.ClassicalRMatrix

variable {n : ℕ}

/-- The last basis vector has the first fundamental weight. -/
theorem coordinate_last (hn : 1 ≤ n) {top : Fin (C.dim n)} (htop : (top : ℕ) + 1 = C.dim n) :
    coordinate C n top = Pi.single (⟨0, hn⟩ : Fin n) 1 := by
  have hN : C.dim n = 2 * n := rfl
  funext i
  have hd : ((C.cartanDatum n).d i : ℤ) ≠ 0 := by exact_mod_cast ((C.cartanDatum n).d_pos i).ne'
  refine mul_left_cancel₀ hd ?_
  have hw : ∀ l : Fin n, C.vectorWeight n top l = if (l : ℕ) = 0 then 1 else 0 := fun l => by
    have := l.isLt
    simp only [ClassicalSeries.vectorWeight, Fin.val_rev]
    split_ifs <;> omega
  have hil : (i : ℕ) < n := i.isLt
  have e : (Pi.single (⟨0, hn⟩ : Fin n) 1 : Fin n → ℤ) ⟨i, hil⟩ = if (i : ℕ) = 0 then 1 else 0 := by
    rw [Pi.single_apply]
    simp [Fin.ext_iff]
  refine Eq.trans ?_ (congrArg (((C.cartanDatum n).d i : ℤ) * ·) e.symm)
  rw [d_mul_coordinate hn, rootWeightPairing, show C.scale = 1 from rfl, Nat.cast_one, one_mul]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
  · have h1 : (C.cartanDatum n).d i = 1 := if_neg hi.ne
    rw [simpleRoot_dotProduct_of_lt hi, hw, hw, h1]
    simp
  · have h1 : (C.cartanDatum n).d i = 2 := if_pos hi
    rw [simpleRoot_dotProduct_last (Or.inr rfl) hi, hw, h1]
    simp

end QuantumGroup.TypeCVector

namespace Tilting

open QuantumGroup QuantumGroup.TypeCVector ClassicalSeries FurtherTheory.ClassicalRMatrix

/-- **The relations of a braiding datum.** If the braiding of the R-matrix on an indecomposable
tilting module is that of a braiding datum, and the cup of the datum has weight zero, then the class
of the module is its own dual and satisfies the relations of the datum. -/
theorem quantumGroupCategory.exists_crossingData_of_braiding_eq {I : Type} [Fintype I]
    [DecidableEq I] {C : CartanDatum I} {s : ℂˣ}
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) {x : I → ℤ}
    {M : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))}
    (hM : IsIndecomposableTilting C (s ^ C.index) x M) {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (f : Module.Basis ι ℂ M.V) (d : BMW.Datum ℂ ℂ ι)
    (hf : ∀ w, C.IsLongestWord w → RestrictedUq.braiding C s M.ρ M.ρ w =
      Matrix.toLin (f.tensorProduct f) (f.tensorProduct f)
        (Matrix.of fun p r => d.X p.1 p.2 r.1 r.2))
    (hd : (∑ i, ∑ j, d.C i j • f i ⊗ₜ[ℂ] f j) ∈
      RestrictedUq.weightSpace (Hopf.tensorRep M.ρ M.ρ) 0) :
    ∃ V : quantumGroupCategory C (s ^ C.index),
      quantumGroupCategory.HasHighestWeight C (s ^ C.index) x V ∧
      ∃ _ : ExactPairing V V, KazhdanWenzl.SelfDual.CrossingData V d.q (-d.q⁻¹) d.a⁻¹
        (1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)) := by
  obtain ⟨w, hw, hwθ⟩ := hθ
  let T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory :=
    ⟨M, fun P _ hle => hle M hM.1⟩
  let b : T ⊗ T ⟶ T ⊗ T := ObjectProperty.homMk
    (RestrictedUq.braidingIso C s (quantumGroupCategory.isTypeOne_of_tilting C _ T.property)
      (quantumGroupCategory.isTypeOne_of_tilting C _ T.property) hw).hom
  let _ : BraidedCategory (CategoryTheory.Quotient
      (quantumGroupCategory.negligible C (s ^ C.index)).homRel) :=
    inferInstanceAs (BraidedCategory (quantumGroupCategory C (s ^ C.index)))
  exact ⟨(quantumGroupCategory.functor C (s ^ C.index)).obj T,
    ⟨(quantumGroupCategory.functor C (s ^ C.index)).obj T, hM, ⟨Iso.refl _⟩⟩,
    exists_crossingData (J := quantumGroupCategory.negligible C (s ^ C.index)) (T := T) f d b
      (hf w hw) (hwθ T T).1.symm hd⟩

/-- **The vector object.** -/
theorem quantumGroupCategory.exists_crossingData_typeC {n : ℕ} (s : ℂˣ) (hn : 1 ≤ n)
    (hC : (C.cartanDatum n).IsSimple)
    (hz : ((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) ^ 2 - 1 ≠ 0)
    (hx : Pi.single (⟨0, hn⟩ : Fin n) 1 ∈
      (C.cartanDatum n).alcove (orderOf ((s ^ (C.cartanDatum n).index) ^ 2)))
    [BraidedCategory (quantumGroupCategory (C.cartanDatum n) (s ^ (C.cartanDatum n).index))]
    {θ : 𝟭 (quantumGroupCategory (C.cartanDatum n) (s ^ (C.cartanDatum n).index)) ≅
      𝟭 (quantumGroupCategory (C.cartanDatum n) (s ^ (C.cartanDatum n).index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (C.cartanDatum n) s θ) :
    ∃ V : quantumGroupCategory (C.cartanDatum n) (s ^ (C.cartanDatum n).index),
      quantumGroupCategory.HasHighestWeight (C.cartanDatum n) (s ^ (C.cartanDatum n).index)
        (Pi.single (⟨0, hn⟩ : Fin n) 1) V ∧
      ∃ _ : ExactPairing V V, KazhdanWenzl.SelfDual.CrossingData V
        ((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) (-((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ)⁻¹)
        (-((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) ^ (2 * n + 1))⁻¹
        (1 + (-((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) ^ (2 * n + 1) -
          (-((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) ^ (2 * n + 1))⁻¹) /
            (((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) -
              ((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ)⁻¹)) := by
  have hN : C.dim n = 2 * n := rfl
  have hlt : 2 * n - 1 < C.dim n := by omega
  have htop : ((⟨2 * n - 1, hlt⟩ : Fin (C.dim n)) : ℕ) + 1 = C.dim n := by
    simp only
    omega
  have hlast := coordinate_last hn htop
  obtain ⟨M, hM, e, -, hF, he⟩ := exists_vectorModule_typeC s hn hC htop (hlast ▸ hx)
  rw [hlast] at hM
  let f : Module.Basis (Fin (C.dim n)) ℂ M.V := e.isUnitSMul
    (w := C.gauge n (s ^ (C.cartanDatum n).index)) fun a => (gauge_ne_zero C n _ a).isUnit
  have hf : ∀ a, f a = C.gauge n (s ^ (C.cartanDatum n).index) a • e a := fun a =>
    Module.Basis.isUnitSMul_apply ..
  let d : BMW.Datum ℂ ℂ (Fin (C.dim n)) :=
    BMW.sympDatum ℂ ((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) (Units.ne_zero _) hz n
  have hd' : BMW.IsVector (-1) (2 * n) ((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) d :=
    BMW.sympDatum_isVector ℂ _ (Units.ne_zero _) hz n
  have hd : BMW.IsVector C.formParity (C.dim n)
      (((s ^ (C.cartanDatum n).index) ^ C.scale : ℂˣ) : ℂ) d := by
    rw [show C.scale = 1 from rfl, pow_one, show C.formParity = -1 from if_pos rfl]
    exact hd'
  have hmax : ∀ y, RestrictedUq.weightSpace M.ρ y ≠ ⊥ → y - coordinate C n ⟨2 * n - 1, hlt⟩ ∈
      AddSubmonoid.closure (Set.range (C.cartanDatum n).simpleRoot) →
        y = coordinate C n ⟨2 * n - 1, hlt⟩ := fun y hy hyx => by
    rw [hlast] at hyx ⊢
    exact (hC.1.eq_of_sub_mem_closure (hM.2.2.2 y hy) hyx).symm
  have : Nonempty (Fin (C.dim n)) := ⟨⟨_, hlt⟩⟩
  have hC0 : (∑ i, ∑ j, d.C i j • f i ⊗ₜ[ℂ] f j) ∈
      RestrictedUq.weightSpace (Hopf.tensorRep M.ρ M.ρ) 0 := by
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [hd.C_eq]
    split_ifs with hij
    · have hfw : ∀ a, f a ∈ RestrictedUq.weightSpace M.ρ (coordinate C n a) := fun a => by
        rw [hf]
        exact Submodule.smul_mem _ _ (he a)
      have h := RestrictedUq.tmul_mem_weightSpace (hfw i) (hfw j)
      rw [hij, coordinate_rev hn, neg_add_cancel] at h
      exact Submodule.smul_mem _ _ (hij ▸ h)
    · rw [zero_smul]
      exact Submodule.zero_mem _
  have h := quantumGroupCategory.exists_crossingData_of_braiding_eq hθ hM f d
    (fun w hw => braiding_eq hn hC.1 hd htop hM.1.1 hmax hF he hw hf) hC0
  have ha : d.a = -((s ^ (C.cartanDatum n).index : ℂˣ) : ℂ) ^ (2 * n + 1) := by
    rw [hd'.a_eq, ← zpow_natCast]
    simp
  rw [ha, hd'.q_eq] at h
  exact h

end Tilting
