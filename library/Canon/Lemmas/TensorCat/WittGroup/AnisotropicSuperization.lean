/-
The superization of a completely anisotropic category without fermions.
-/
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicCentralizing
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicFermion
import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim
import Canon.Lemmas.TensorCat.WittGroup.CondensationStep
import Canon.Lemmas.TensorCat.WittGroup.FermionCondensation
import Canon.Lemmas.TensorCat.WittGroup.Superization
import Canon.Lemmas.TensorCat.WittGroup.SuperReverse
import Canon.Lemmas.TensorCat.WittGroup.SuperVecEmbedding
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim

/-!
# Superizations of completely anisotropic categories

* `TensorCat.IsDeligneProduct.isCompletelyAnisotropic_of_no_fermion`: if `C` is completely
  anisotropic and has no fermion, so is `C ⊠ sVec`.
* `TensorCat.IsCompletelyAnisotropic.exists_superBraided_selfReverse`: a completely anisotropic
  non-degenerate category equivalent to its reverse gives a slightly degenerate one with these
  properties and twice or half its dimension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj CategoryTheory.Semisimple

universe v u u₁

noncomputable section

namespace TensorCat

section Product

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u₁} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P] {T : C × (SuperVec k).1 ⥤ P} [T.Monoidal]

/-- The superization of a completely anisotropic category without fermions is completely
anisotropic. -/
theorem IsDeligneProduct.isCompletelyAnisotropic_of_no_fermion (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T) (hA : IsCompletelyAnisotropic k C)
    (hno : ∀ f : C, Nonempty (f ⊗ f ≅ 𝟙_ C) → (β_ f f).hom ≠ (-1 : k) • 𝟙 (f ⊗ f)) :
    IsCompletelyAnisotropic k P := by
  classical
  intro A _ hAc
  have hSV : IsFusion k (SuperVec k).1 := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have := IsMultitensor.monoidalLinear (k := k) (C := P)
  have : IsCommMonObj A := hAc.1
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  have hPM : IsFusion k (ProjMod A) := ProjMod.isFusion k hAc
  have : Fact (IsProdBraided T) := ⟨hb⟩
  let i : C ⥤ P := fstFunctor T
  have hia : i.Additive := hT.additive_fstFunctor
  have hil : i.Linear k := hT.linear_fstFunctor
  let G : C ⥤ DrinfeldCenter (ProjMod A) := i ⋙ ProjMod.central A
  let F : C ⥤ ProjMod A := G ⋙ DrinfeldCenter.forget (ProjMod A)
  have hFf : F.Full := full_central_of_anisotropic k G fun E _ hE =>
    ⟨(hA E hE).choose⟩
  have : F.Faithful := faithful_of_monoidal k F (by
    have := IsFusion.simple_unit k (ProjMod A)
    exact id_nonzero _)
  have hle : FPdim A ≤ 2 := by
    have h1 := FPdimCat_le_of_fullyFaithful k F
    have h2 := ProjMod.FPdimCat_mul_FPdim k (C := P) (A := A)
    have h3 : FPdimCat k (SuperVec k).1 = 2 := by
      exact (VecG.FPdimCat_eq k _).trans (by simp)
    rw [hT.FPdimCat_eq_mul, h3] at h2
    have hpos := zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion k C)
    have hA1 : 0 ≤ FPdim A := by
      have := ProjMod.one_le_FPdim k hAc.2.2
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hA1]
  rcases lt_or_eq_of_le hle with h2 | h2
  · exact exists_isMonHom_iso_unit_of_FPdim_lt_two k hAc.2.2 h2
  exfalso
  have hfin : Finite (SimpleClass P) := SimpleClass.finite_of_isFiniteAbelian k P
  let _ : Fintype (SimpleClass P) := Fintype.ofFinite _
  have := IsLocallyFinite.hasKernels k P
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : P => IsLocallyFinite.finite_hom (k := k) X Y
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have h1P : Simple (𝟙_ P) := IsFusion.simple_unit k P
  have h1C : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso k (C := P)
  let a₀ : SimpleClass P := SimpleClass.unit k P
  have hsum := FrobeniusPerron.FPdim_eq_sum_finrank_mul k A
  rw [h2] at hsum
  have hm₀ : Module.finrank k (a₀.out ⟶ A) = 1 := by
    rw [(Linear.homCongr k u (Iso.refl A)).finrank_eq]
    exact hAc.2.2
  have hge : ∀ a : SimpleClass P, 1 ≤ FPdim a.out := fun a =>
    FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _)
  have hnn : ∀ a : SimpleClass P, 0 ≤ (Module.finrank k (a.out ⟶ A) : ℝ) * FPdim a.out :=
    fun a => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hge a))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), hm₀, FrobeniusPerron.FPdim_unit_out,
    Nat.cast_one, _root_.one_mul] at hsum
  have hrest : ∑ a ∈ Finset.univ.erase a₀,
      (Module.finrank k (a.out ⟶ A) : ℝ) * FPdim a.out = 1 := by linarith
  obtain ⟨a, ha, hane⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hrest.trans_ne (_root_.one_ne_zero))
  have ha0 : a ≠ a₀ := (Finset.mem_erase.1 ha).1
  have hrk : 1 ≤ Module.finrank k (a.out ⟶ A) := by
    rcases Nat.eq_zero_or_pos (Module.finrank k (a.out ⟶ A)) with h | h
    · simp [h] at hane
    · exact h
  have hrkR : (1 : ℝ) ≤ (Module.finrank k (a.out ⟶ A) : ℝ) := by exact_mod_cast hrk
  have hale : (Module.finrank k (a.out ⟶ A) : ℝ) * FPdim a.out ≤ 1 := by
    rw [← hrest]
    exact Finset.single_le_sum (fun b _ => hnn b) ha
  have hda : FPdim a.out = 1 := by nlinarith [hge a]
  have hma : Module.finrank k (a.out ⟶ A) = 1 := by
    rw [hda, _root_.mul_one] at hale
    exact le_antisymm (by exact_mod_cast hale) hrk
  have hother : ∀ b, b ≠ a₀ → b ≠ a → Module.finrank k (b.out ⟶ A) = 0 := by
    intro b hb0 hba
    by_contra hb1
    have h1b : (1 : ℝ) ≤ (Module.finrank k (b.out ⟶ A) : ℝ) * FPdim b.out :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb1) (hge b)
    have hp : ∑ c ∈ ({a, b} : Finset (SimpleClass P)),
        (Module.finrank k (c.out ⟶ A) : ℝ) * FPdim c.out ≤ 1 := by
      rw [← hrest]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => hnn c
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ha
      · rw [Finset.mem_singleton.1 hc]
        exact Finset.mem_erase.2 ⟨hb0, Finset.mem_univ _⟩
    rw [Finset.sum_pair (Ne.symm hba), hma, hda] at hp
    push_cast at hp
    linarith
  obtain ⟨x, hx, hxs⟩ : ∃ x : a.out ⟶ A, x ≠ 0 ∧ ∀ y : a.out ⟶ A, ∃ c : k, c • x = y := by
    obtain ⟨x, hx, hxs⟩ := finrank_eq_one_iff'.1 hma
    exact ⟨x, hx, hxs⟩
  obtain ⟨e, he⟩ := hAc.exists_counit
  have hxe : x ≫ e = 0 := by
    by_contra h
    have := isIso_of_hom_simple h
    exact ha0 (SimpleClass.eq_of_nonempty_out_iso ⟨asIso (x ≫ e) ≪≫ u.symm⟩)
  have hsplit : ∀ {Z W : P} (p : Z ⟶ W) (q : W ⟶ A),
      x ⊗ₘ (p ≫ q) = (a.out ◁ p) ≫ (x ⊗ₘ q) := fun p q => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hq : (x ⊗ₘ x) ≫ μ[A] ≫ e ≠ 0 := by
    intro h0
    refine hx (hAc.eq_zero_of_comp_mul_comp he ?_)
    obtain ⟨E⟩ := _root_.TensorCat.nonempty_decomposition_out k A
    rw [← tensorHom_id, ← E.total, tensor_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    suffices (x ⊗ₘ E.ι j) ≫ μ[A] ≫ e = 0 by
      rw [hsplit, Category.assoc, this, comp_zero]
    by_cases hj0 : E.idx j = a₀
    · obtain ⟨w⟩ : Nonempty ((E.idx j).out ≅ 𝟙_ P) := ⟨eqToIso (congrArg _ hj0) ≪≫ u⟩
      obtain ⟨c, hc⟩ := hAc.exists_smul_one_eq (w.inv ≫ E.ι j)
      rw [show E.ι j = w.hom ≫ (c • η[A]) by rw [hc, Iso.hom_inv_id_assoc],
        hsplit,
        tensorHom_def x (c • η[A]), MonoidalLinear.whiskerLeft_smul]
      simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]
      rw [← Category.assoc (A ◁ η[A]), MonObj.mul_one, rightUnitor_naturality_assoc, hxe]
      simp
    · by_cases hja : E.idx j = a
      · obtain ⟨c, hc⟩ := hxs (eqToHom (congrArg SimpleClass.out hja.symm) ≫ E.ι j)
        rw [show E.ι j = eqToHom (congrArg SimpleClass.out hja) ≫ (c • x) by
            rw [hc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp],
          hsplit, MonoidalCategory.tensorHom_def x (c • x), MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul,
          ← MonoidalCategory.tensorHom_def, Category.assoc, Linear.smul_comp, h0,
          smul_zero, comp_zero]
      · have : Subsingleton ((E.idx j).out ⟶ A) :=
          Module.finrank_zero_iff.1 (hother _ hj0 hja)
        rw [Subsingleton.elim (E.ι j) 0, MonoidalPreadditive.tensor_zero, zero_comp]
  have hinv : IsInvertible a.out := (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).2 hda
  have hss : Simple (a.out ⊗ a.out) := (hinv.tensor hinv).simple k
  have := isIso_of_hom_simple hq
  let eS : a.out ⊗ a.out ≅ 𝟙_ P := asIso ((x ⊗ₘ x) ≫ μ[A] ≫ e)
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k _ hss (β_ a.out a.out).hom
  have hc1 : c = 1 := by
    have h : c • ((x ⊗ₘ x) ≫ μ[A] ≫ e) = (1 : k) • ((x ⊗ₘ x) ≫ μ[A] ≫ e) := by
      conv_rhs => rw [one_smul, ← IsCommMonObj.mul_comm (X := A), Category.assoc,
        BraidedCategory.braiding_naturality_assoc, hc, Linear.smul_comp, Category.id_comp]
    exact smul_left_injective k hq h
  subst hc1
  obtain ⟨X, Y, hX, hY, ⟨l⟩⟩ := (hT.simple_iff_exists_iso_obj a.out).1 inferInstance
  rcases SuperVec.iso_unit_or_fermionLine_of_simple Y with ⟨⟨iy⟩⟩ | ⟨⟨iy⟩⟩
  · let l' : a.out ≅ i.obj X := l ≪≫ T.mapIso (Iso.prod (Iso.refl X) iy)
    have h0 : 0 < Module.finrank k (i.obj X ⟶ A) := by
      rw [← (Linear.homCongr k l' (Iso.refl A)).finrank_eq, hma]
      exact Nat.one_pos
    rw [← ProjMod.finrank_free_hom_unit k (A := A) (i.obj X)] at h0
    have : Module.Finite k ((ProjMod.free A).obj (i.obj X) ⟶ 𝟙_ (ProjMod A)) :=
      IsLocallyFinite.finite_hom _ _
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h0
    let g' : F.obj X ⟶ F.obj (𝟙_ C) := g ≫ Functor.LaxMonoidal.ε F
    have hg' : F.preimage g' ≠ 0 := fun h => hg (by
      have h' := congrArg F.map h
      rw [F.map_preimage, Functor.map_zero] at h'
      exact (cancel_mono (Functor.LaxMonoidal.ε F)).1 (h'.trans zero_comp.symm))
    have := isIso_of_hom_simple hg'
    exact ha0 (SimpleClass.eq_of_nonempty_out_iso
      ⟨l' ≪≫ i.mapIso (asIso (F.preimage g')) ≪≫ (Functor.Monoidal.εIso i).symm ≪≫ u.symm⟩)
  · let ψ : (SuperVec k).1 := SuperVec.fermionLine k
    let l' : a.out ≅ T.obj (X, ψ) := l ≪≫ T.mapIso (Iso.prod (Iso.refl X) iy)
    have hprod : FPdim X * FPdim ψ = 1 := by
      rw [← hT.FPdim_map_prod X ψ, ← FrobeniusPerron.FPdim_eq_of_iso l', hda]
    have hψs : Simple ψ := Simple.of_iso iy.symm
    have hdX : FPdim X = 1 := by
      nlinarith [FrobeniusPerron.one_le_FPdim k X (Simple.not_isZero _),
        FrobeniusPerron.one_le_FPdim k ψ (Simple.not_isZero _)]
    have hXi : IsInvertible X := (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).2 hdX
    have hXX : Simple (X ⊗ X) := (hXi.tensor hXi).simple k
    have eXX : Nonempty (X ⊗ X ≅ 𝟙_ C) := by
      by_cases hex : ∀ g : X ⊗ X ⟶ 𝟙_ C, g = 0
      · exfalso
        let j : T.obj (X ⊗ X, ψ ⊗ ψ) ≅ T.obj (𝟙_ C, 𝟙_ (SuperVec k).1) :=
          (Functor.Monoidal.μIso T (X, ψ) (X, ψ)).symm ≪≫ (l'.symm ⊗ᵢ l'.symm) ≪≫ eS ≪≫
            Functor.Monoidal.εIso T
        have hj := hT.eq_zero_of_forall_left_eq_zero hex j.hom
        apply id_nonzero (𝟙_ P)
        have hz : 𝟙 (T.obj (𝟙_ C, 𝟙_ (SuperVec k).1)) = 0 := by
          rw [← j.inv_hom_id, hj, comp_zero]
        rw [← (Functor.Monoidal.εIso T).hom_inv_id]
        refine ((congrArg (_ ≫ ·) ((Category.id_comp _).symm.trans
          ((congrArg (· ≫ _) hz).trans zero_comp))).trans comp_zero)
      · push Not at hex
        obtain ⟨g, hg⟩ := hex
        have := isIso_of_hom_simple hg
        exact ⟨asIso g⟩
    obtain ⟨d, hd⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k _ hXX (β_ X X).hom
    have hψβ : (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ) := by
      rw [neg_one_smul]
      exact VecG.braiding_single_sVec k
    have h1 := hb.braiding_self_obj_eq_smul hT hd hψβ
    have h2' := braiding_self_eq_smul_of_iso l' hc
    have : Simple (T.obj (X, ψ) ⊗ T.obj (X, ψ)) := Simple.of_iso ((l'.symm ⊗ᵢ l'.symm))
    have hd1 := smul_id_injective_of_simple (k := k) (T.obj (X, ψ) ⊗ T.obj (X, ψ))
      (h1.symm.trans h2')
    have : d = -1 := by linear_combination -hd1
    exact hno X eXX (this ▸ hd)

end Product

section SelfReverse

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {D : Type (v + 1)}
  [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  [IsFusion k D]

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.isFusion

/-- **The slightly degenerate category of a completely anisotropic category equivalent to its
reverse.** -/
theorem IsCompletelyAnisotropic.exists_superBraided_selfReverse (hC : HasTrivialMugerCenter D)
    (hA : IsCompletelyAnisotropic k D) (hrev : IsBraidedEquivalent k D (RevBraided D)) :
    ∃ D₀ : SuperBraidedFusionCat.{v, v} k, IsSlightlyDegenerate k D₀.Obj ∧
      IsCompletelyAnisotropic k D₀.Obj ∧
      IsBraidedEquivalent k D₀.Obj (RevBraided D₀.Obj) ∧
      (FPdimCat k D₀.Obj = 2 * FPdimCat k D ∨ FPdimCat k D = 2 * FPdimCat k D₀.Obj) := by
  by_cases hferm : ∃ f : D, Nonempty (f ⊗ f ≅ 𝟙_ D) ∧ (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f)
  · obtain ⟨f, hf, hfβ⟩ := hferm
    obtain ⟨f', G, _, hf', hfβ', _, _, _, hG⟩ := hA.exists_fixed_fermion hrev hf hfβ
    obtain ⟨D₀, h1, h2, h3, h4⟩ :=
      hA.exists_superBraided_centralizer hC hf' hfβ' G hG
    exact ⟨D₀, h1, h2, h3, Or.inr h4⟩
  push Not at hferm
  have hSV : IsFusion k (SuperVec k).1 := VecG.isFusion
  obtain ⟨P, _, _, _, _, _, hP, e, _, hea, hel, hef, hei, he, T, _, hT, hb, -⟩ :=
    exists_superization k D hC
  refine ⟨⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e,
    inferInstance, hP, hea, hel, hef, hei, he⟩,
    (isBraidedEquivalent_mugerCenter_of_essImage k e he).symm,
    hT.isCompletelyAnisotropic_of_no_fermion hb hA hferm, ?_, Or.inl ?_⟩
  · have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
    have := IsMultitensor.monoidalLinear (k := k) (C := D)
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
    obtain ⟨F, _, hF, _⟩ := hrev
    have := hF.additive
    have := hF.linear
    let J : (SuperVec k).1 ⥤ RevBraided (SuperVec k).1 := RevBraided.superEmb (𝟭 (SuperVec k).1)
    let _ : J.Braided := RevBraided.superEmbBraided _
    have : J.Additive := inferInstanceAs (𝟭 (SuperVec k).1).Additive
    have : J.Linear k := inferInstanceAs ((𝟭 (SuperVec k).1).Linear k)
    have : J.IsEquivalence := inferInstanceAs (𝟭 (SuperVec k).1).IsEquivalence
    let T' : RevBraided D × RevBraided (SuperVec k).1 ⥤ RevBraided P := T
    let _ : T'.Monoidal := (inferInstance : T.Monoidal)
    have hT' : IsDeligneProduct k T' := hT
    exact hT.isBraidedEquivalent hb (hT'.prod_comp k F J)
      (prod_braided_comp_braiding F J T' hb.reverse)
  · rw [hT.FPdimCat_eq_mul, show FPdimCat k (SuperVec k).1 = 2 from
      (VecG.FPdimCat_eq k _).trans (by simp), mul_comm]

end SelfReverse

end TensorCat
