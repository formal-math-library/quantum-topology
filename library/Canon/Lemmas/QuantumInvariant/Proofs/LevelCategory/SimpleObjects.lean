/-
Coloured closed braids in the category of a simple Lie algebra at a level.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.Transfer
import Canon.Lemmas.Links3.Proofs.QuantumGroup.SimpleLevel
import Canon.Lemmas.QuantumGroup.KMatrix.OppositionInvolution
import Canon.Lemmas.QuantumInvariant.Proofs.LevelCategory.TiltingFamily

/-!
# Coloured closed braids in the category of a simple Lie algebra at a level

The simple objects of the category of a simple Lie algebra at a level with weights in a lattice
correspond to the weights of the level in the lattice.  The invariant of a closed braid coloured by
simple objects is the value, at the root of the level, of the state sum over rational functions.

## Main results

* `Published3.IsLevelCategory.exists_equiv_simpleClass`
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumInvariant WRT.Lie TensorCat
open ReshetikhinTuraev (Component braidClosureValue.colouredTrace)
open Canon (NegligibleQuotient)

universe v u

namespace Published3

namespace LevelCategory

/-- A fully faithful linear functor reflects splitting families, if the members outside its image
have no nonzero morphism to the image. -/
theorem isSplittingFamily_of_functor {B D : Type*} [Category B] [Preadditive B] [Linear ℂ B]
    [Category D] [Preadditive D] [Linear ℂ D] (F : B ⥤ D) [F.Additive] [F.Linear ℂ] [F.Full]
    [F.Faithful] {ι ι' : Type*} {J : ι → D} (hJ : Canon.IsSplittingFamily ℂ J) {σ : ι' → ι}
    (hσ : Function.Injective σ) {s : ι' → B} (e : ∀ i, F.obj (s i) ≅ J (σ i))
    (h0 : ∀ i ∉ Set.range σ, ∀ (X : B) (v : J i ⟶ F.obj X), v = 0) :
    Canon.IsSplittingFamily ℂ s where
  eq_zero i j hij f := F.map_injective (by
    have := hJ.eq_zero _ _ (hσ.ne hij) ((e i).inv ≫ F.map f ≫ (e j).hom)
    rw [F.map_zero, ← cancel_epi (e i).inv, ← cancel_mono (e j).hom, Category.assoc, this]
    simp)
  exists_smul i f := by
    obtain ⟨c, hc⟩ := hJ.exists_smul _ ((e i).inv ≫ F.map f ≫ (e i).hom)
    refine ⟨c, F.map_injective ?_⟩
    rw [F.map_smul, F.map_id, ← cancel_epi (e i).inv, ← cancel_mono (e i).hom, Category.assoc, hc]
    simp
  id_ne_zero i h := hJ.id_ne_zero (σ i) (by
    rw [← (e i).inv_hom_id, ← Category.id_comp (e i).hom, ← F.map_id, h, F.map_zero,
      Limits.zero_comp, Limits.comp_zero])
  id_mem_span X := by
    have hle : Submodule.span ℂ {f | ∃ i, ∃ u : F.obj X ⟶ J i, ∃ v : J i ⟶ F.obj X, u ≫ v = f} ≤
        (Submodule.span ℂ {f | ∃ i, ∃ u : X ⟶ s i, ∃ v : s i ⟶ X, u ≫ v = f}).map
          (F.mapLinearMap ℂ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, u, v, rfl⟩
      by_cases hi : i ∈ Set.range σ
      · obtain ⟨i, rfl⟩ := hi
        obtain ⟨u', hu⟩ := F.map_surjective (u ≫ (e i).inv)
        obtain ⟨v', hv⟩ := F.map_surjective ((e i).hom ≫ v)
        exact ⟨u' ≫ v', Submodule.subset_span ⟨i, u', v', rfl⟩,
          (F.map_comp u' v').trans (by rw [hu, hv]; simp)⟩
      · rw [h0 i hi X v, Limits.comp_zero]
        exact zero_mem _
    obtain ⟨g, hg, hgX⟩ := hle (hJ.id_mem_span (F.obj X))
    rwa [← F.map_injective (show F.map g = F.map (𝟙 X) by rw [F.map_id]; exact hgX)]

variable {I : Type} [Fintype I] {C : CartanDatum I} {k : ℕ} {Λ : AddSubgroup (I → ℤ)}

/-- The weight zero has level zero. -/
theorem zero_mem_alcoveWeights (hC : C.IsSimple) (k : ℕ) :
    (0 : I → ℕ) ∈ C.toOther.alcoveWeights k := by
  have hD := C.isNormalisedSimple_toOther hC
  rw [hD.mem_alcoveWeights_iff, show (fun i => ((0 : I → ℕ) i : ℤ)) = (0 : I → ℤ) from
    funext fun _ => Nat.cast_zero]
  exact hD.1.zero_mem_fundamentalAlcove (Dvd.intro _ rfl)
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

omit [Fintype I] in
/-- The Weyl group keeps a lattice that contains the roots. -/
theorem weightWord_mem_iff (hΛ : ∀ i, C.simpleRoot i ∈ Λ) (w : List I) (x : I → ℤ) :
    C.weightWord w x ∈ Λ ↔ x ∈ Λ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [C.weightWord_cons, ← ih, CartanDatum.simpleReflection]
    exact ⟨fun h => by simpa using Λ.add_mem h (zsmul_mem (hΛ i) (C.weightWord w x i)),
      fun h => Λ.sub_mem h (zsmul_mem (hΛ i) _)⟩

/-- The weights of a level in a lattice that contains the roots, through the highest weights of the
dual modules. -/
theorem exists_equiv_levelWeights (hC : C.IsSimple) (hΛ : ∀ i, C.simpleRoot i ∈ Λ) :
    ∃ e : {a // a ∈ C.toOther.alcoveWeights k ∧ (fun i => (a i : ℤ)) ∈ Λ} ≃
        {μ : I → ℤ // μ ∈ C.levelWeights k ∧ μ ∈ Λ},
      (∀ a, (e a : I → ℤ) = 0 ↔ a.1 = 0) ∧
      ∀ (w₀ : List I), C.IsLongestWord w₀ → ∀ a, -C.weightWord w₀ (fun i => (a.1 i : ℤ)) = e a := by
  obtain ⟨τ, hτ, -⟩ := CartanDatum.existsUnique_isOppositionInvolution (C := C) hC.1
  obtain ⟨w, hw⟩ := hC.1.exists_isLongestWord
  have hneg : ∀ (w₀ : List I), C.IsLongestWord w₀ → ∀ x : I → ℤ,
      -C.weightWord w₀ x = x ∘ τ := fun w₀ hw₀ x => by rw [hτ.weightWord_eq hw₀, neg_neg]
  have hlev : ∀ a : I → ℕ, (fun i => (a (τ i) : ℤ)) ∈ C.levelWeights k ↔
      a ∈ C.toOther.alcoveWeights k := fun a => by
    rw [← Export.neg_weightWord_mem_levelWeights_iff hC hw k, hneg w hw]
    rfl
  have hmem : ∀ x : I → ℤ, x ∘ τ ∈ Λ ↔ x ∈ Λ := fun x => by
    rw [← hneg w hw, neg_mem_iff, weightWord_mem_iff hΛ]
  have hnat : ∀ μ ∈ C.levelWeights k, ∀ i, ((μ i).toNat : ℤ) = μ i := fun μ hμ i =>
    Int.toNat_of_nonneg (hμ.2.2.1 _)
  refine ⟨{ toFun := fun a => ⟨fun i => a.1 (τ i), (hlev a.1).2 a.2.1, (hmem _).2 a.2.2⟩
            invFun := fun μ => ⟨fun i => (μ.1 (τ i)).toNat, (hlev _).1 ?_, ?_⟩
            left_inv := fun a => ?_
            right_inv := fun μ => ?_ }, fun a => ?_, fun w₀ hw₀ a => hneg w₀ hw₀ _⟩
  · simp only [hτ.involutive _, hnat _ μ.2.1]
    exact μ.2.1
  · simp only [hnat _ μ.2.1]
    exact (hmem _).2 μ.2.2
  · exact Subtype.ext (funext fun i => by simp [hτ.involutive i])
  · exact Subtype.ext (funext fun i => by simp [hτ.involutive i, hnat _ μ.2.1])
  · refine ⟨fun h => funext fun i => ?_, fun h => funext fun i => by simp [h]⟩
    have := congrFun h (τ i)
    simpa [hτ.involutive i] using this

end LevelCategory

namespace IsLevelCategory

open LevelCategory

attribute [local instance] Canon.DualClosed.rightRigidCategory
attribute [local instance 2000] Canon.RibbonCategory.pivotalCategory

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {Λ : AddSubgroup (I → ℤ)} {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [RightRigidCategory 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞}

/-- **Simple objects and weights.**  The simple objects of the category at a level correspond to the
weights of the level in the lattice, the unit object to the weight zero.  Their dimensions are the
quantum dimensions, and the invariant of a closed braid coloured by simple objects is the state sum
of the corresponding weights, evaluated at the root of the level. -/
theorem exists_equiv_simpleClass (h : IsLevelCategory C k Λ θ) :
    ∃ e : SimpleClass 𝒞 ≃ {μ : I → ℤ // μ ∈ C.levelWeights k ∧ μ ∈ Λ},
      (∀ a, (e a : I → ℤ) = 0 ↔ Nonempty (a.out ≅ 𝟙_ 𝒞)) ∧
      ∀ {N : ℕ} {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
            Matrix (Fin N) (Fin N) (RatFunc ℂ)} {col : Fin N → I → ℤ} {w₀ : List I}
        (_ : IsLevelValue.IsModule C k ρ col w₀),
        (∀ a : SimpleClass 𝒞, ribbonScalarDim ℂ θ a.out =
          RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
            (IsStrongKirbyLevel.quantumDim C ratParam ρ col (e a))) ∧
        ∀ [Limits.HasBiproduct fun a : SimpleClass 𝒞 => a.out]
          {n : ℕ} (w : List (Fin (n - 1) × Bool)) (G : Component w → SimpleClass 𝒞),
          endScalar ℂ (braidClosureValue.colouredTrace θ (fun a : SimpleClass 𝒞 => a.out) w G) =
            RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
              (IsLinkValue.braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w fun c μ =>
                if (e (G c) : I → ℤ) = μ then 1 else 0) := by
  classical
  obtain ⟨hC, hΛ, b, Θ, F, hFb, hFa, hΘ, hfull, hfaith, hlin, ht, he⟩ := h
  have hs : (C.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)) := C.levelRMatrixRoot_val k
  obtain ⟨hM, hdual, hbr, hrc, hβ, hθ⟩ :=
    Canon.LusztigSpecialisation.exists_ribbonCategory_forall_word (C.isFiniteType_toOther hC.1)
      (s := C.toOther.levelRoot (C.toOther.shiftedLevel k)) (ζ := parameter C k) rfl
  obtain ⟨Ψ, hΨb, hΨe, hΨa, hΨl, hΨt, hΨo⟩ :=
    Links.SimpleLevel.exists_functor (ζ := parameter C k)
      (CartanDatum.levelRoot_toOther_pow_weightDenominator hC k hs)
      (CartanDatum.levelRoot_toOther_eq_zpow hC k hs) hC.2.2 hβ hθ hΘ
  have htw : PreservesTwist (F ⋙ Ψ) θ (otherTwist _) := fun X =>
    (congrArg Ψ.map (ht X)).trans (hΨt _)
  have hlin' : (F ⋙ Ψ).Linear ℂ := inferInstance
  let A := {a : I → ℕ // a ∈ C.toOther.alcoveWeights k ∧ (fun i => (a i : ℤ)) ∈ Λ}
  let σ : A → {a // a ∈ C.toOther.alcoveWeights k} := fun a => ⟨a.1, a.2.1⟩
  -- the class of a Weyl module comes from `𝒞` when its weight lies in the lattice
  have hpre : ∀ a : A, ∃ X : 𝒞, Nonempty ((F ⋙ Ψ).obj X ≅ weylClass hC (σ a)) := fun a => by
    let i := Ψ.objObjPreimageIso (weylClass hC (σ a))
    have hY : hasWeightsIn C k Λ (Ψ.objPreimage (weylClass hC (σ a))) :=
      (hΨo Λ _).2 ⟨weylTilting hC (σ a), fun μ hμ => (mem_iff_of_weightSpace_ne_bot
        (D := C.toOther) hΛ (isHighestWeightTilting_weylTilting hC (σ a)) hμ).2 a.2.2, ⟨i⟩⟩
    rw [← he] at hY
    obtain ⟨X, ⟨j⟩⟩ := hY
    exact ⟨X, ⟨Ψ.mapIso j ≪≫ i⟩⟩
  choose V eV using hpre
  have hzero : ∀ i ∉ Set.range σ, ∀ (X : 𝒞) (v : weylClass hC i ⟶ (F ⋙ Ψ).obj X), v = 0 := by
    intro i hi X v
    by_contra hv
    have hX : hasWeightsIn C k Λ (F.obj X) := he ▸ F.obj_mem_essImage X
    obtain ⟨Y, hY, ⟨j⟩⟩ := (hΨo Λ _).1 hX
    obtain ⟨f, hf⟩ := (NegligibleQuotient.functor _).map_surjective (v ≫ j.hom)
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hv ((cancel_mono j.hom).1 (hf.symm.trans (by rw [Functor.map_zero, Limits.zero_comp])))
    exact hi ⟨⟨i.1, i.2, mem_of_hom_ne_zero (D := C.toOther) hΛ
      (isHighestWeightTilting_weylTilting hC i) hY hf0⟩, rfl⟩
  have hV : Canon.IsSplittingFamily ℂ V := isSplittingFamily_of_functor (F ⋙ Ψ)
    (isSplittingFamily_weylClass hC hβ hθ)
    (fun a b h => Subtype.ext (congrArg (fun i => i.1) h)) (fun a => (eV a).some) hzero
  -- these objects represent the simple objects
  have hsimple := hV.simple
  let φ : A → SimpleClass 𝒞 := fun a => SimpleClass.mk (V a)
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · by_contra hne
      obtain ⟨i⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hab
      exact hV.id_ne_zero a (by rw [← i.hom_inv_id, hV.eq_zero a b hne i.hom, Limits.zero_comp])
    · obtain ⟨a, ⟨i⟩⟩ := hV.exists_iso_of_simple c.out
      obtain ⟨j⟩ := SimpleClass.nonempty_out_mk_iso (V a)
      exact ⟨a, SimpleClass.eq_of_nonempty_out_iso ⟨j ≪≫ i.symm⟩⟩
  have hout : ∀ c : SimpleClass 𝒞, Nonempty (c.out ≅ V ((Equiv.ofBijective φ hφ).symm c)) :=
    fun c => by
      have h := SimpleClass.nonempty_out_mk_iso (V ((Equiv.ofBijective φ hφ).symm c))
      rwa [show SimpleClass.mk (V ((Equiv.ofBijective φ hφ).symm c)) = c from
        (Equiv.ofBijective φ hφ).apply_symm_apply c] at h
  obtain ⟨ε, hε0, hε⟩ := exists_equiv_levelWeights (k := k) hC hΛ
  refine ⟨(Equiv.ofBijective φ hφ).symm.trans ε, fun c => (hε0 _).trans ?_, ?_⟩
  · -- the unit object belongs to the weight zero
    have hunit : ∀ a : A, a.1 = 0 → Nonempty (V a ≅ 𝟙_ 𝒞) := fun a ha => by
      obtain ⟨i⟩ := nonempty_weylClass_iso_unit hC (σ a) ha
      exact ⟨(F ⋙ Ψ).preimageIso ((eV a).some ≪≫ i ≪≫ Functor.Monoidal.εIso (F ⋙ Ψ))⟩
    obtain ⟨i⟩ := hout c
    refine ⟨fun h => ⟨i ≪≫ (hunit _ h).some⟩, fun ⟨j⟩ => ?_⟩
    let a₀ : A := ⟨0, zero_mem_alcoveWeights hC k, Λ.zero_mem⟩
    by_contra hne
    let e := i.symm ≪≫ j ≪≫ (hunit a₀ rfl).some.symm
    exact hV.id_ne_zero _ (by
      rw [← e.hom_inv_id, hV.eq_zero _ a₀ (fun h => hne (congrArg Subtype.val h)) e.hom,
        Limits.zero_comp])
  · intro N ρ col w₀ hmod
    refine ⟨fun a => ?_, fun {hbp n} w G => ?_⟩
    · rw [← ribbonScalarDim_map ℂ (F ⋙ Ψ) htw, ribbonScalarDim_eq_of_iso ℂ _
        ((F ⋙ Ψ).mapIso (hout a).some ≪≫ (eV _).some),
        ribbonScalarDim_weylClass hC hβ hθ hmod, hε w₀ hmod.2.1]
      rfl
    have := hasFiniteBiproducts_quotient hC hβ hθ
    have : Finite A := Finite.of_injective σ
      fun a b h => Subtype.ext (congrArg (fun i => i.1) h)
    have : Finite (SimpleClass 𝒞) := Finite.of_surjective φ hφ.2
    let _ : Fintype (SimpleClass 𝒞) := Fintype.ofFinite _
    have := ReshetikhinTuraev.preservesBiproduct_of_additive (F ⋙ Ψ)
      fun a : SimpleClass 𝒞 => a.out
    rw [← ReshetikhinTuraev.endScalar_colouredTrace_map ℂ (F ⋙ Ψ) htw
        (fun a : SimpleClass 𝒞 => a.out) w G,
      ReshetikhinTuraev.colouredTrace_congr_of_iso _ _ (weylClass hC) w G
        (fun c => σ ((Equiv.ofBijective φ hφ).symm (G c)))
        fun c => (F ⋙ Ψ).mapIso (hout (G c)).some ≪≫ (eV _).some,
      endScalar_colouredTrace_weylClass hC hβ hθ hmod w]
    congr 2
    funext c μ
    exact if_congr (Eq.congr_left (hε w₀ hmod.2.1 _)) rfl rfl

end IsLevelCategory

end Published3
