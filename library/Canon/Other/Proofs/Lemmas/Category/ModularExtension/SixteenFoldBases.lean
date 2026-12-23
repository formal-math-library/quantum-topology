import Canon.Other.Proofs.Lemmas.Category.FusionBases.Trace
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizerCases
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.IsingSymbols
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.PointedSymbols
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SuperVectorEmbedding

/-!
# Bases of a modular category split by the centralizer of a fermion

A modular category with positive dimensions in which only the unit and a fermion centralize the
fermion has, according to the eighth power of its central charge `θ`, bases of its fusion spaces
with the pointed or with the Ising symbols and braiding scalars of `θ`.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)] {f : C} [Simple f]

namespace IsFermion

variable (hpos : HasPositiveDimensions C) (hf : IsFermion f)
  (hcent : ∀ X : C, Simple X → Centralizes X f → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f))
  (hS : IsUnit (sMatrix ℂ C))

include hpos hf hcent hS

/-- The central charge is the twist of an odd simple object, whose eighth power is `-1` or `1`
according as there are one or two of them. -/
theorem charge_cases :
    (multiplicativeCentralCharge C ^ 8 = -1 ∧
      ∃ σ : C, ∃ _ : Simple σ, ¬ Nonempty (σ ≅ 𝟙_ C) ∧ ¬ Nonempty (σ ≅ f) ∧ qdim ℂ σ ^ 2 = 2 ∧
        twistScalar ℂ σ = multiplicativeCentralCharge C ∧
        ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ σ)) ∨
    (multiplicativeCentralCharge C ^ 8 = 1 ∧
      ∃ a : C, ∃ _ : Simple a, ¬ Nonempty (a ≅ 𝟙_ C) ∧ ¬ Nonempty (a ≅ f) ∧ qdim ℂ a = 1 ∧
        twistScalar ℂ a = multiplicativeCentralCharge C ∧
        ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ a) ∨
          Nonempty (Y ≅ a ⊗ f)) := by
  rcases hf.exists_odd hpos hcent hS with
    ⟨-, σ, _, h1, h2, hd, hall⟩ | ⟨-, a, _, h1, h2, hd, hall⟩
  · have hξ := hf.multiplicativeCentralCharge_eq hpos hcent hS (θ := twistScalar ℂ σ)
      fun X _ hX1 hX2 =>
        twistScalar_congr (((hall X inferInstance).resolve_left hX1).resolve_left hX2).some
    exact Or.inl ⟨hξ ▸ hf.twistScalar_odd_pow_eight hpos hcent σ h1 h2 hd hall,
      σ, inferInstance, h1, h2, hd, hξ.symm, hall⟩
  · have := hf.isInvertibleObject.simple_tensor_right a
    have hξ := hf.multiplicativeCentralCharge_eq hpos hcent hS (θ := twistScalar ℂ a)
      fun X _ hX1 hX2 => by
        rcases ((hall X inferInstance).resolve_left hX1).resolve_left hX2 with hi | hi
        · exact twistScalar_congr hi.some
        · exact (twistScalar_congr hi.some).trans
            (hf.twistScalar_tensor_fermion hpos hcent a h1 h2 hd)
    exact Or.inr ⟨hξ ▸ hf.twistScalar_pow_eight_eq_one hpos hcent a h1 h2 hd,
      a, inferInstance, h1, h2, hd, hξ.symm, hall⟩

/-- With central charge `θ` of fourth power `±1` the category has bases with the pointed symbols
and scalars of `θ`, the fermion at the label `(true, false)`. -/
theorem exists_pointedBases {e : Bool} {θ : ℂˣ} (hθ : θ ^ 4 = if e then -1 else 1)
    (hξ : multiplicativeCentralCharge C = θ) :
    ∃ B : FusionBases ℂ C (PointedCocycle.fusion e) (false, false),
      Nonempty (B.obj (true, false) ≅ f) ∧
      (∀ x y z w p q, B.symbol x y z w p q =
        (PointedCocycle.symbols (PointedCocycle.isAbelianCocycle_standard hθ)).F x y z w p q) ∧
      B.HasBraiding (PointedCocycle.braiding (PointedCocycle.standardBraiding θ)) := by
  have hθ8 : (θ : ℂ) ^ 8 = 1 := by
    rw [show (θ : ℂ) ^ 8 = ((θ ^ 4 : ℂˣ) : ℂ) ^ 2 by push_cast; ring, hθ]
    cases e <;> simp
  rcases hf.charge_cases hpos hcent hS with ⟨h8, -⟩ | ⟨-, a, _, h1, h2, hd, hta, hall⟩
  · rw [hξ, hθ8] at h8
    norm_num at h8
  rw [hξ] at hta
  have := simple_unit ℂ (C := C)
  have := hf.isInvertibleObject.simple_tensor_right a
  obtain ⟨c⟩ := hf.nonempty_tensor_tensor_iso a
  obtain ⟨d⟩ := hf.tensor_self
  let A : Bool → C := fun j => if j then a else 𝟙_ C
  let F : Bool → C := fun i => if i then f else 𝟙_ C
  let s : Bool × Bool → C := fun x => A x.2 ⊗ F x.1
  have : ∀ x, Simple (s x) := fun x => by
    rcases x with ⟨_ | _, _ | _⟩
    · exact Simple.of_iso (λ_ (𝟙_ C))
    · exact Simple.of_iso (ρ_ a)
    · exact Simple.of_iso (λ_ f)
    · assumption
  have haf1 : ¬ Nonempty (a ⊗ f ≅ 𝟙_ C) := fun ⟨i⟩ => h2
    ⟨c.symm ≪≫ (i ⊗ᵢ Iso.refl f) ≪≫ λ_ f⟩
  have haf2 : ¬ Nonempty (a ⊗ f ≅ f) := fun ⟨i⟩ => h1 ⟨c.symm ≪≫ (i ⊗ᵢ Iso.refl f) ≪≫ d⟩
  have hfa : ¬ Nonempty (a ⊗ f ≅ a) := fun ⟨i⟩ => hf.not_nonempty_iso_unit hpos
    ((hpos.isInvertibleObject_of_qdim_eq_one a hd).nonempty_iso_of_tensor_iso
      (i ≪≫ (ρ_ _).symm))
  have hf1 := hf.not_nonempty_iso_unit hpos
  have h₀ : s (false, false) ≅ 𝟙_ C := λ_ _
  have h₁ : s (true, false) ≅ f := λ_ _
  have h₂ : s (false, true) ≅ a := ρ_ _
  have hinj : ∀ x y, Nonempty (s x ≅ s y) → x = y := fun x y ⟨i⟩ => by
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩
    · rfl
    · exact absurd ⟨h₂.symm ≪≫ i.symm ≪≫ h₀⟩ h1
    · exact absurd ⟨h₁.symm ≪≫ i.symm ≪≫ h₀⟩ hf1
    · exact absurd ⟨i.symm ≪≫ h₀⟩ haf1
    · exact absurd ⟨h₂.symm ≪≫ i ≪≫ h₀⟩ h1
    · rfl
    · exact absurd ⟨h₂.symm ≪≫ i ≪≫ h₁⟩ h2
    · exact absurd ⟨i.symm ≪≫ h₂⟩ hfa
    · exact absurd ⟨h₁.symm ≪≫ i ≪≫ h₀⟩ hf1
    · exact absurd ⟨h₂.symm ≪≫ i.symm ≪≫ h₁⟩ h2
    · rfl
    · exact absurd ⟨i.symm ≪≫ h₁⟩ haf2
    · exact absurd ⟨i ≪≫ h₀⟩ haf1
    · exact absurd ⟨i ≪≫ h₂⟩ hfa
    · exact absurd ⟨i ≪≫ h₁⟩ haf2
    · rfl
  have hspl : IsSplittingFamily ℂ s := isSplittingFamily_of_simples s hinj fun X hX => by
    rcases hall X hX with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact ⟨_, ⟨i ≪≫ h₀.symm⟩⟩
    · exact ⟨_, ⟨i ≪≫ h₁.symm⟩⟩
    · exact ⟨_, ⟨i ≪≫ h₂.symm⟩⟩
    · exact ⟨(true, true), ⟨i⟩⟩
  have haa : Nonempty (a ⊗ a ≅ F e) := by
    have := (hpos.isInvertibleObject_of_qdim_eq_one a hd).simple_tensor a
    have ht := twistScalar_tensor_self a hd
    rw [hta, show (θ : ℂ) ^ 4 = ((θ ^ 4 : ℂˣ) : ℂ) by push_cast; ring, hθ] at ht
    rcases hf.nonempty_tensor_self_iso_or hpos hcent a h1 h2 hd with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ <;> cases e
    · exact ⟨i⟩
    · rw [twistScalar_congr i, twistScalar_tensorUnit] at ht
      norm_num at ht
    · rw [twistScalar_congr i, hf.twistScalar_eq hpos] at ht
      norm_num at ht
    · exact ⟨i⟩
  have hAA : ∀ j l, Nonempty (A j ⊗ A l ≅ A (xor j l) ⊗ F (e && (j && l))) := fun j l => by
    cases j <;> cases l <;>
      simp only [A, F, Bool.and_false, Bool.xor_false, Bool.false_xor,
        bne_self_eq_false, Bool.and_true, Bool.false_eq_true, if_false, if_true]
    · exact ⟨Iso.refl _⟩
    · exact ⟨λ_ a ≪≫ (ρ_ a).symm⟩
    · exact ⟨Iso.refl _⟩
    · exact haa.map fun i => i ≪≫ (λ_ _).symm
  have hFF : ∀ i k, Nonempty (F i ⊗ F k ≅ F (xor i k)) := fun i k => by
    cases i <;> cases k
    · exact ⟨λ_ _⟩
    · exact ⟨λ_ f⟩
    · exact ⟨ρ_ f⟩
    · exact ⟨d⟩
  have hm : ∀ x y, Nonempty (s x ⊗ s y ≅ s (PointedCocycle.op e x y)) := by
    rintro ⟨i, j⟩ ⟨k, l⟩
    obtain ⟨u⟩ := hAA j l
    obtain ⟨v⟩ := hFF i k
    obtain ⟨w⟩ := hFF (e && (j && l)) (xor i k)
    exact ⟨{ hom := tensorμ (A j) (F i) (A l) (F k)
             inv := tensorδ (A j) (F i) (A l) (F k)
             hom_inv_id := by simp [s]
             inv_hom_id := by simp [s] } ≪≫ (u ⊗ᵢ v) ≪≫ α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ w) ≪≫
      (Iso.refl _ ⊗ᵢ eqToIso (congrArg F (by cases e <;> cases j <;> cases l <;> cases i <;>
        cases k <;> rfl)))⟩
  obtain ⟨B, hB⟩ := FusionBases.exists_of_iso hspl (op := PointedCocycle.op e) h₀
    (PointedCocycle.op_unit_left e) (PointedCocycle.op_unit_right e) hm
  obtain ⟨R, hR⟩ := B.exists_hasBraiding
  have hdim : ∀ x, qdim ℂ (B.obj x) = 1 := fun x => by
    rw [hB]
    rcases x with ⟨_ | _, _ | _⟩
    · rw [qdim_congr h₀, qdim_tensorUnit]
    · rw [qdim_congr h₂, hd]
    · rw [qdim_congr h₁, hf.qdim_eq_one hpos]
    · rw [show s (true, true) = a ⊗ f from rfl, qdim_tensor, hd, hf.qdim_eq_one hpos, one_mul]
  have htw : ∀ x, twistScalar ℂ (s x) = PointedCocycle.standardBraiding θ x x := fun x => by
    rcases x with ⟨_ | _, _ | _⟩
    · rw [twistScalar_congr h₀, twistScalar_tensorUnit,
        (PointedCocycle.isAbelianCocycle_standard hθ).c_left, Units.val_one]
    · rw [twistScalar_congr h₂, hta, PointedCocycle.standardBraiding_odd _ rfl]
    · rw [twistScalar_congr h₁, hf.twistScalar_eq hpos, PointedCocycle.standardBraiding_fermion]
      simp
    · rw [PointedCocycle.standardBraiding_odd _ rfl, ← hta,
        ← hf.twistScalar_tensor_fermion hpos hcent a h1 h2 hd]
      exact twistScalar_congr (Iso.refl (a ⊗ f))
  have hdiag : ∀ x, R x x (PointedCocycle.op e x x) = PointedCocycle.standardBraiding θ x x :=
    fun x => Units.ext <| by
      have := B.hasScalarEnd x
      have h := hR.twistScalar_mul_qdim x
      rw [Finset.sum_singleton, hdim, hdim, mul_one, mul_one] at h
      rw [← h, ← htw x]
      exact twistScalar_congr (k := ℂ) (eqToIso (congrFun hB x))
  obtain ⟨B', hB', hsym, hbr⟩ :=
    PointedCocycle.exists_bases hR (PointedCocycle.isAbelianCocycle_standard hθ) hdiag
  exact ⟨B', ⟨eqToIso ((congrFun hB' _).trans (congrFun hB _)) ≪≫ h₁⟩, hsym, hbr⟩

open Test.Ising in
/-- With central charge `θ` of eighth power `-1` the category has bases with the Ising symbols
and scalars of `θ`, the fermion at the label of the generator. -/
theorem exists_isingBases {θ : ℂ} (hθ : θ ^ 8 = -1) (hξ : multiplicativeCentralCharge C = θ)
    {D : TambaraYamagamiDatum ℂ (Multiplicative (ZMod 2))}
    (hD : D.tau = θ ^ 2 / (1 + θ ^ 4)) {j r : ℂˣ} (hj : (j : ℂ) = θ ^ 4)
    (hr : (r : ℂ) ^ 2 = (1 + θ ^ 4) * D.tau)
    (hr' : (r⁻¹ : ℂˣ) + (r : ℂ) ^ 3 = θ * ((Real.sqrt 2 : ℝ) : ℂ)) :
    ∃ B : FusionBases ℂ C (TambaraYamagamiDatum.fusion (A := Multiplicative (ZMod 2))) (some 1),
      Nonempty (B.obj (some psi) ≅ f) ∧
      (∀ x y z w p q, B.symbol x y z w p q = D.symbols x y z w p q) ∧
      B.HasBraiding (braidingScalar D j r) := by
  rcases hf.charge_cases hpos hcent hS with ⟨-, σ, _, h1, h2, hd, hts, hall⟩ | ⟨h8, -⟩
  swap
  · rw [hξ, hθ] at h8
    norm_num at h8
  rw [hξ] at hts
  have := simple_unit ℂ (C := C)
  have hf1 := hf.not_nonempty_iso_unit hpos
  obtain ⟨eσf⟩ := nonempty_tensor_fermion_iso hf σ h1 h2 hall
  obtain ⟨d⟩ := hf.tensor_self
  obtain ⟨eσσ⟩ := hf.nonempty_tensor_self_iso hpos hcent σ h1 h2 hd hall
  let g : Multiplicative (ZMod 2) → C := fun x => if x = 1 then 𝟙_ C else f
  let s : Option (Multiplicative (ZMod 2)) → C := fun x => x.elim σ g
  have hs₁ : s (some 1) = 𝟙_ C := by simp [s, g]
  have hs₂ : s (some psi) = f := by simp [s, g]
  have h₀ : s (some 1) ≅ 𝟙_ C := eqToIso hs₁
  have h₁ : s (some psi) ≅ f := eqToIso hs₂
  have : ∀ x, Simple (s x) := fun x => by
    rcases x with _ | x
    · assumption
    rcases eq_one_or_psi x with rfl | rfl
    · exact Simple.of_iso h₀
    · exact Simple.of_iso h₁
  have hinj : ∀ x y, Nonempty (s x ≅ s y) → x = y := fun x y ⟨i⟩ => by
    rcases x with _ | x <;> rcases y with _ | y <;> (try rcases eq_one_or_psi x with rfl | rfl) <;>
      (try rcases eq_one_or_psi y with rfl | rfl)
    · rfl
    · exact absurd ⟨i ≪≫ h₀⟩ h1
    · exact absurd ⟨i ≪≫ h₁⟩ h2
    · exact absurd ⟨i.symm ≪≫ h₀⟩ h1
    · exact absurd ⟨i.symm ≪≫ h₁⟩ h2
    · rfl
    · exact absurd ⟨h₁.symm ≪≫ i.symm ≪≫ h₀⟩ hf1
    · exact absurd ⟨h₁.symm ≪≫ i ≪≫ h₀⟩ hf1
    · rfl
  have hspl : IsSplittingFamily ℂ s := isSplittingFamily_of_simples s hinj fun X hX => by
    rcases hall X hX with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact ⟨_, ⟨i ≪≫ h₀.symm⟩⟩
    · exact ⟨_, ⟨i ≪≫ h₁.symm⟩⟩
    · exact ⟨none, ⟨i⟩⟩
  have hgg : ∀ x y, Nonempty (g x ⊗ g y ≅ g (x * y)) := fun x y => by
    rcases eq_one_or_psi x with rfl | rfl <;> rcases eq_one_or_psi y with rfl | rfl <;>
      simp only [g, one_mul, mul_one, psi_mul_psi, psi_ne_one, if_true, if_false]
    · exact ⟨λ_ _⟩
    · exact ⟨λ_ _⟩
    · exact ⟨ρ_ _⟩
    · exact ⟨d⟩
  have hσg : ∀ x, Nonempty (σ ⊗ g x ≅ σ) ∧ Nonempty (g x ⊗ σ ≅ σ) := fun x => by
    rcases eq_one_or_psi x with rfl | rfl <;> simp only [g, psi_ne_one, if_true, if_false]
    · exact ⟨⟨ρ_ σ⟩, ⟨λ_ σ⟩⟩
    · exact ⟨⟨eσf⟩, ⟨β_ f σ ≪≫ eσf⟩⟩
  have hone : ∀ z y, finrank ℂ (s z ⟶ s y) = if z = y then 1 else 0 := fun z y => by
    split_ifs with h
    · subst h; exact hspl.finrank_end_eq_one z
    · have : Subsingleton (s z ⟶ s y) :=
        ⟨fun a b => (hspl.eq_zero _ _ h a).trans (hspl.eq_zero _ _ h b).symm⟩
      exact Module.finrank_zero_of_subsingleton
  have hfin : ∀ x y z, finrank ℂ (s z ⟶ s x ⊗ s y) =
      if z ∈ TambaraYamagamiDatum.fusion x y then 1 else 0 := fun x y z => by
    rcases x with _ | x <;> rcases y with _ | y
    · show finrank ℂ (s z ⟶ σ ⊗ σ) = _
      rw [HomFinrank.finrank_hom_congr (SimpleClass.rep_mk (s z)).some.symm eσσ]
      rw [← multiplicity_eq_finrank_hom, multiplicity_biprod, multiplicity_eq_finrank_hom,
        multiplicity_eq_finrank_hom,
        HomFinrank.finrank_hom_congr (SimpleClass.rep_mk (s z)).some h₀.symm,
        HomFinrank.finrank_hom_congr (SimpleClass.rep_mk (s z)).some h₁.symm, hone, hone]
      rcases z with _ | z <;> (try rcases eq_one_or_psi z with rfl | rfl) <;>
        simp [TambaraYamagamiDatum.fusion, psi_ne_one.symm]
    · show finrank ℂ (s z ⟶ σ ⊗ g y) = _
      rw [HomFinrank.finrank_hom_congr (Iso.refl (s z)) (hσg y).1.some, show σ = s none from rfl,
        hone]
      simp [TambaraYamagamiDatum.fusion]
    · show finrank ℂ (s z ⟶ g x ⊗ σ) = _
      rw [HomFinrank.finrank_hom_congr (Iso.refl (s z)) (hσg x).2.some, show σ = s none from rfl,
        hone]
      simp [TambaraYamagamiDatum.fusion]
    · show finrank ℂ (s z ⟶ g x ⊗ g y) = _
      rw [HomFinrank.finrank_hom_congr (Iso.refl (s z)) (hgg x y).some,
        show g (x * y) = s (some (x * y)) from rfl, hone]
      simp [TambaraYamagamiDatum.fusion]
  obtain ⟨B, hB⟩ := FusionBases.exists_of_finrank hspl h₀
    TambaraYamagamiDatum.unit_fusion TambaraYamagamiDatum.fusion_unit
    (fun x y z hz => (hfin x y z).trans (if_pos hz))
    fun x y z hz => (hfin x y z).trans (if_neg hz)
  obtain ⟨R, hR⟩ := B.exists_hasBraiding
  have hq : qdim ℂ σ = ((Real.sqrt 2 : ℝ) : ℂ) := by
    obtain ⟨x, hx0, hx⟩ := hpos.exists_qdim_eq σ
    rw [hx] at hd ⊢
    rw [show x = Real.sqrt 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) hx0.le).2
      (by exact_mod_cast hd.symm) |>.symm]
  have htr : (R none none (some 1) : ℂ) + R none none (some psi) =
      θ * ((Real.sqrt 2 : ℝ) : ℂ) := by
    have := B.hasScalarEnd none
    have h := hR.twistScalar_mul_qdim none
    rw [show TambaraYamagamiDatum.fusion (none : Option (Multiplicative (ZMod 2))) none =
      {some 1, some psi} by decide, Finset.sum_pair (by decide)] at h
    rw [qdim_congr (eqToIso (congrFun hB (some 1)) ≪≫ h₀), qdim_tensorUnit,
      qdim_congr (eqToIso (congrFun hB (some psi)) ≪≫ h₁), hf.qdim_eq_one hpos, mul_one,
      mul_one] at h
    rw [← h, twistScalar_congr (eqToIso (congrFun hB none)),
      qdim_congr (eqToIso (congrFun hB none))]
    exact congrArg₂ (· * ·) hts hq
  obtain ⟨B', hB', hsym, hbr⟩ := (IsingSymbols.exists_bases hR htr hD).2 j r hj hr hr'
  exact ⟨B', ⟨eqToIso ((congrFun hB' _).trans (congrFun hB _)) ≪≫ h₁⟩, hsym, hbr⟩

end IsFermion

end Canon
