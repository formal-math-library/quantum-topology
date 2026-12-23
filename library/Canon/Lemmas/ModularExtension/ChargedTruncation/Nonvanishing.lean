/-
The projectors of a charged truncation meet.
-/
import Canon.Lemmas.ModularExtension.ChargedTruncation.TruncationBasic
import Canon.Lemmas.SphericalCover.Simples
import Canon.Lemmas.SquaredNorm.DoubleCentralizer

/-!
# The projectors of a charged truncation meet

In a normalised frame the traces of the projectors to `D` on the products `aᘁ ⊗ c`, summed over
the simple `c` of `X` with their dimensions as weights, give the dimension of `a` times the
global dimension of `D`, which is not zero; so some `p₁₂ p₂₃ p₁₂` is not zero.

* `HigherFusion.Truncation.IsCharged.exists_p₁₂_p₂₃_p₁₂_ne_zero`: that statement.
-/

universe v u

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat SquaredNorm

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projector to `D` is `1` or `0` on a split object. -/
theorem inD_or_app_eq_zero {a : Z} (ha : IsSplit ℂ a) : T.inD a ∨ T.d.app a = 0 := by
  obtain ⟨c, hc⟩ := ha.exists_smul (T.d.app a)
  have h := T.d_comp_d a
  erw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h
  rcases eq_or_ne c 0 with rfl | hc0
  · exact Or.inr (hc.trans (zero_smul ℂ _))
  · refine Or.inl (hc.trans ?_)
    rw [mul_left_eq_self₀.1 (ha.smul_id_injective h) |>.resolve_right hc0, one_smul]

variable [IsFusion ℂ Z] [MonoidalLinear ℂ Z] [RightRigidCategory Z]

/-- In a charged truncation some `p₁₂ p₂₃ p₁₂` on three objects of `X` is not zero. -/
theorem IsCharged.exists_p₁₂_p₂₃_p₁₂_ne_zero {T : Truncation Z} {f : Z} (hT : T.IsCharged f) :
    ∃ a b c, T.inX a ∧ T.inX b ∧ T.inX c ∧
      T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ T.p₁₂ a b c ≠ 0 := by
  classical
  have : Finite (SimpleClass Z) := SimpleClass.finite_of_isFiniteAbelian ℂ Z
  let _ : Fintype (SimpleClass Z) := Fintype.ofFinite _
  obtain ⟨q, d, hN⟩ := SphericalCover.exists_isNormalizedFrame_out ℂ (C := Z)
  let _ := q
  let X : SimpleClass Z → Z := fun j => j.out
  let Y : SimpleClass Z → Z := fun j => (j.outᘁ : Z)
  have hD : ∀ V : Z, Nonempty (Decomp X V) := SphericalCover.nonempty_decomp_out ℂ
  obtain ⟨a₀, ha₀, haX⟩ := hT.exists_simple
  let i := SimpleClass.mk a₀
  have hi : T.inX (X i) := T.inX_of_iso (SimpleClass.nonempty_out_mk_iso a₀).some.symm haX
  let KD := Finset.univ.filter fun j => T.inD (X j)
  let KX := Finset.univ.filter fun j => T.inX (X j)
  let W : ∀ l, Decomp X (Y i ⊗ X l) := fun l => (hD _).some
  let V : ∀ j, Decomp X (X i ⊗ X j) := fun j => (hD _).some
  have := IsFusion.simple_unit ℂ Z
  have hone : (SimpleClass.mk (𝟙_ Z) : SimpleClass Z) ∈ KD := Finset.mem_filter.2
    ⟨Finset.mem_univ _, T.inD_of_iso (SimpleClass.nonempty_out_mk_iso (𝟙_ Z)).some.symm T.d_unit⟩
  -- for `j` in `D` only members of `X` occur in `X i ⊗ X j`
  have hV : ∀ j ∈ KD, ∀ l ∉ KX, tau (k := ℂ) Y (Y j ⊗ Y i) (V j) l = 0 := fun j hj l hl =>
    Finset.sum_eq_zero fun a _ => (hl (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      T.inX_of_retract ((V j).ι l a) ((V j).π l a) (by rw [(V j).ι_π, if_pos rfl])
        (T.inX_tensor_right (Finset.mem_filter.1 hj).2 hi)⟩)).elim
  have hsum : ∑ l ∈ KX, d l * ∑ j ∈ KD, tau (k := ℂ) Y (Y l ⊗ X i) (W l) j * d j =
      d i * ∑ j ∈ KD, d j ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := hN.mul_eq_sum_tau i j (V j)
    rw [← Finset.sum_subset (Finset.subset_univ KX)
      fun l _ hl => mul_eq_zero_of_left (hV j hj l hl) (d l)] at h
    calc _ = (∑ l ∈ KX, tau (k := ℂ) Y (Y j ⊗ Y i) (V j) l * d l) * d j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by
            rw [hN.tau_dual_tensor_eq i j l (V j) (W l)]; ring
      _ = _ := by rw [← h]; ring
  obtain ⟨l, hl, hne⟩ : ∃ l ∈ KX, ∑ j ∈ KD, tau (k := ℂ) Y (Y l ⊗ X i) (W l) j * d j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact mul_ne_zero (hN.ne_zero i) (hN.sum_sq_ne_zero hD KD ⟨_, hone⟩)
      (hsum.symm.trans (Finset.sum_eq_zero fun l hl => by rw [h l hl, mul_zero]))
  refine ⟨X i, Y i, X l, hi, hT.inX_dual _ hi, (Finset.mem_filter.1 hl).2, fun h0 => hne ?_⟩
  apply hN.splitUnit.smul_id_injective
  rw [zero_smul, Finset.sum_smul]
  -- the right trace of the projector on `Y i ⊗ X l`
  have htr : Pivotal.rightTrace (Y i ⊗ X l) (Y l ⊗ X i) (T.d.app (Y i ⊗ X l)) =
      ∑ j ∈ KD, (tau (k := ℂ) Y (Y l ⊗ X i) (W l) j * d j) • 𝟙 (𝟙_ Z) := by
    have hd : T.d.app (Y i ⊗ X l) = ∑ j ∈ KD, ∑ a, (W l).π j a ≫ (W l).ι j a := by
      conv_lhs => rw [← Category.comp_id (T.d.app (Y i ⊗ X l))]
      erw [← (W l).total]
      simp only [Preadditive.comp_sum]
      have hterm : ∀ j a, T.d.app (Y i ⊗ X l) ≫ (W l).π j a ≫ (W l).ι j a =
          (W l).π j a ≫ T.d.app (X j) ≫ (W l).ι j a := fun j a =>
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (W l).ι j a) (app_comp T.d ((W l).π j a)).symm)).trans
            (Category.assoc _ _ _)
      erw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => hterm j a]
      refine (Finset.sum_subset (Finset.subset_univ KD) fun j _ hj =>
        Finset.sum_eq_zero fun a _ => ?_).symm.trans (Finset.sum_congr rfl fun j hj => ?_)
      · rcases T.inD_or_app_eq_zero (hN.frame.split j) with h | h
        · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩) hj
        · erw [h, zero_comp, comp_zero]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h : T.d.app (X j) = 𝟙 (X j) := (Finset.mem_filter.1 hj).2
        erw [h, Category.id_comp]
    rw [hd, Pivotal.rightTrace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pivotal.rightTrace_sum, tau, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by
      rw [rightTrace_π_ι Y (Y l ⊗ X i) (W l) hN.frame, hN.rightTrace_id, smul_smul]
  rw [← htr, hN.rightTrace_eq_leftTrace_dual_tensor i l, Pivotal.leftTrace_tensor (Y i) (X i)]
  -- the partial trace factors through `p₁₂ p₂₃ p₁₂`
  have hη : η_ (X i) (Y i) ≫ T.d.app (X i ⊗ Y i) = η_ (X i) (Y i) :=
    (app_comp T.d _).trans (by rw [T.d_unit]; exact Category.id_comp _)
  have hε : T.d.app (X i ⊗ Y i) ≫ ε_ (Y i) (X i) = ε_ (Y i) (X i) :=
    (app_comp T.d _).symm.trans (by rw [T.d_unit]; exact Category.comp_id _)
  have hX := (Finset.mem_filter.1 hl).2
  have : Pivotal.leftPartialTrace (Y i) (X i) (T.d.app (Y i ⊗ X l)) = (λ_ (X l)).inv ≫
      η_ (X i) (Y i) ▷ X l ≫ (T.p₁₂ (X i) (Y i) (X l) ≫ T.p₂₃ (X i) (Y i) (X l) ≫
        T.p₁₂ (X i) (Y i) (X l)) ≫ ε_ (Y i) (X i) ▷ X l ≫ (λ_ (X l)).hom := by
    have hY : T.inX (Y i) := hT.inX_dual _ hi
    rw [T.p₁₂_eq hi hY hX, T.p₂₃_eq hi hY hX]
    simp only [Category.assoc, ← comp_whiskerRight_assoc, hε]
    rw [hη]
    rfl
  rw [this, h0]
  simp [Pivotal.leftTrace]

end Truncation

end HigherFusion
