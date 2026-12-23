/-
The weight modules of the semi-restricted quantum group of `sl(2)` form a relative spherical
category.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepModules
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfAmbidexterity
import Canon.Lemmas.QuantumGroup.UnrolledPairing

/-!
# The relative spherical structure of the weight modules

## Main results

* `QuantumGroup.SemiRestricted.WeightRep.exists_representatives`: exactly `r` simple modules in a
  generic degree.
* `QuantumGroup.SemiRestricted.WeightRep.modifiedDim_mul_eq`: ambidexterity.
* `QuantumGroup.SemiRestricted.WeightRep.exists_isRelativeSpherical`: the relative spherical
  category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory RelativeModular

namespace QuantumGroup

namespace SemiRestricted

namespace WeightRep

open UnrolledSl2 (rootQ)

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- A module isomorphic to `V_α` is carried to it on the generators. -/
theorem exists_intertwines_of_iso {α : ℂ} {V : WeightRep r} (e : V ≅ typical r α) :
    ∃ Φ : (Fin r → ℂ) ≃ₗ[ℂ] V.obj.V, Intertwines α V.obj Φ := by
  let Φ : (Fin r → ℂ) ≃ₗ[ℂ] V.obj.V := LinearEquiv.ofLinearMap e.inv.hom.1 e.hom.hom.1
    (congrArg (fun t : V ⟶ V => t.hom.1) e.hom_inv_id)
    (congrArg (fun t : typical r α ⟶ typical r α => t.hom.1) e.inv_hom_id)
  refine ⟨Φ, fun x => ?_⟩
  have key : ∀ a : QuantumSlTwo (rootQ r),
      V.obj.ρ a (Φ x) = Φ ((typical r α).obj.ρ a x) := fun a =>
    (LinearMap.congr_fun (e.inv.hom.2 a) x).symm
  obtain ⟨h1, h2, h3, h4⟩ := intertwines_typical r α x
  exact ⟨(key _).trans (congrArg Φ h1), (key _).trans (congrArg Φ h2),
    (key _).trans (congrArg Φ h3), (key _).trans (congrArg Φ h4)⟩

/-- The dual of a module isomorphic to `V_α`, `α ∉ ℤ`, is isomorphic to `V_(-α)`. -/
theorem nonempty_rightDual_iso {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {V : WeightRep r}
    (e : V ≅ typical r α) : Nonempty ((Vᘁ : WeightRep r) ≅ typical r (-α)) := by
  obtain ⟨Φ, hΦ⟩ := exists_intertwines_of_iso e
  obtain ⟨Ψ, hΨ⟩ := (hopfGenerators r).nonempty_dual_typical hα Φ hΦ
  exact nonempty_iso_typical_of_intertwines (NeZero.pos r)
    (fun n hn => hα (-n) (by push_cast; linear_combination -hn)) (V := (Vᘁ : WeightRep r))
    (Φ := Ψ) hΨ

/-- Ambidexterity of the modified dimension on the weight modules. -/
theorem modifiedDim_mul_eq {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n) (hβ : ∀ n : ℤ, β ≠ n)
    {V W : WeightRep r} (eV : V ≅ typical r α) (eW : W ≅ typical r β) (f : V ⊗ W ⟶ V ⊗ W)
    {a b : ℂ} (ha : TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f = a • 𝟙 V)
    (hb : TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f = b • 𝟙 W) :
    CGP.modifiedDim r α * a = CGP.modifiedDim r β * b := by
  let ψ : 𝟭 (Hopf.FDRep ℂ (QuantumSlTwo (rootQ r))) ≅ doubleDualFunctor _ :=
    NatIso.ofComponents (Hopf.FDRep.pivotalIso (isPivotalElem_Kinv_pow (r := r)))
      fun f => Hopf.FDRep.pivotalIso_hom_naturality _ f
  have h1 : ∀ Z : WeightRep r,
      ((PivotalCategoryB.pivotalNatIso (C := WeightRep r)).hom.app Z).hom = ψ.hom.app Z.obj :=
    fun _ => rfl
  have h2 : ((PivotalCategoryB.pivotalNatIso (C := WeightRep r)).inv.app V).hom =
      ψ.inv.app V.obj := rfl
  have hP : (TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f).hom =
      TensorCat.partialTracePlus ψ f.hom := by
    rw [TensorCat.partialTracePlus, TensorCat.partialTracePlus, ← h1]
    rfl
  have hM : (TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f).hom =
      TensorCat.partialTraceMinus ψ f.hom := by
    rw [TensorCat.partialTraceMinus, TensorCat.partialTraceMinus, ← h2]
    rfl
  obtain ⟨Φ, hΦ⟩ := exists_intertwines_of_iso eV
  obtain ⟨Ψ, hΨ⟩ := exists_intertwines_of_iso eW
  exact (hopfGenerators r).modifiedDim_mul_eq hα hβ Φ Ψ hΦ hΨ ψ rfl rfl f.hom
    (hP.symm.trans (congrArg (fun t : V ⟶ V => t.hom) ha))
    (hM.symm.trans (congrArg (fun t : W ⟶ W => t.hom) hb))

/-- The endomorphisms of the unit object are the scalars. -/
theorem isSimple_unit : ModifiedTrace.IsSimple ℂ (𝟙_ (WeightRep r)) := by
  refine ⟨fun a b hab => ?_, fun T => ?_⟩
  · have h := LinearMap.congr_fun
      (congrArg (fun t : 𝟙_ (WeightRep r) ⟶ 𝟙_ (WeightRep r) => t.hom.1) hab) (1 : ℂ)
    change a * 1 = b * 1 at h
    simpa using h
  · exact ⟨T.hom.1 (1 : ℂ), ObjectProperty.hom_ext _ (Hopf.FDRep.unit_end_val T.hom).symm⟩

/-- The unit object has degree `0`. -/
theorem hasDegree_unit : hasDegree r 0 (𝟙_ (WeightRep r)) := by
  refine hasDegree_of_eq (x := 0) rfl ?_
  rw [mul_zero, Complex.exp_zero, one_smul]
  have hK : (𝟙_ (WeightRep r)).obj.ρ (QuantumSlTwo.K (rootQ r)) = 1 := by
    refine LinearMap.ext fun (x : ℂ) => ?_
    change Hopf.trivialRep ℂ (QuantumSlTwo (rootQ r)) (QuantumSlTwo.K (rootQ r)) x = x
    simp
  rw [hK, one_pow]

/-- The classes of modules of a degree form a grading. -/
theorem isGrading : IsGrading (hasDegree r) where
  tensor_mem {g g' V W} hV hW := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective g'
    exact hasDegree_of_eq (x := x + y) rfl
      ((hopfGenerators r).tensorRep_K_pow (hV x rfl) (hW y rfl))
  rightDual_mem {g V} hV := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
    exact hasDegree_of_eq (x := -x) rfl ((hopfGenerators r).dualRep_K_pow (hV x rfl))
  eq_zero_of_ne {g g' V W} hV hW hne f := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective g'
    exact ObjectProperty.hom_ext _
      (HopfGenerators.hom_eq_zero_of_degree_ne (hV x rfl) (hW y rfl) hne f.hom)

/-- A generic simple module is some `V_α`, `α ∉ ℤ`. -/
theorem exists_iso_typical_of_isGenericSimple {V : WeightRep r}
    (hV : IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) V) :
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ Nonempty (V ≅ typical r α) := by
  obtain ⟨hs, g, hg, hdeg⟩ := hV
  obtain ⟨α, hα, -, he⟩ := exists_iso_typical_of_isSimple (NeZero.pos r) hg hdeg hs
  exact ⟨α, hα, he⟩

/-- Parameters of isomorphic modules have the same modified dimension. -/
theorem modifiedDim_eq_of_iso {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n) (hβ : ∀ n : ℤ, β ≠ n)
    (e : typical r α ≅ typical r β) : CGP.modifiedDim r α = CGP.modifiedDim r β :=
  HopfGenerators.modifiedDim_eq_of_iso (NeZero.pos r) hα hβ (intertwines_typical r α)
    (intertwines_typical r β) (objIsoOfIso e)

/-- In a generic degree exactly `r` classes of modules `V_γ` contain every simple module. -/
theorem exists_representatives {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ α : Fin r → ℂ, (∀ i, ((α i + r - 1 : ℂ) : ℂ ⧸ _) = g) ∧
      ∀ V : WeightRep r, hasDegree r g V →
        (Simple V ↔ ModifiedTrace.IsSimple ℂ V) ∧
          (ModifiedTrace.IsSimple ℂ V → ∃! i, Nonempty (V ≅ typical r (α i))) := by
  have hr : 0 < r := NeZero.pos r
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
  have hclass : ∀ i : Fin r, (((x - r + 1 + 2 * (i : ℕ)) + r - 1 : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = x := fun i => by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-(i : ℕ), by rw [zsmul_eq_mul]; push_cast; ring⟩
  refine ⟨fun i => x - r + 1 + 2 * (i : ℕ), hclass,
    fun V hdeg => ⟨simple_iff_isSimple hg hdeg, fun hs => ?_⟩⟩
  obtain ⟨γ, hγ, hγg, ⟨e⟩⟩ := exists_iso_typical_of_isSimple hr hg hdeg hs
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hγg
  obtain ⟨n, hn⟩ := hγg
  rw [zsmul_eq_mul] at hn
  obtain ⟨i, ⟨m, hm⟩, huniq⟩ := existsUnique_shift hr (x - r + 1) (-n)
  push_cast at hm
  refine ⟨i, ?_, fun i' hi' => ?_⟩
  · obtain ⟨e'⟩ := (nonempty_typical_iso_iff (r := r) hr hγ).mpr
      ⟨m, show γ = (x - r + 1 + 2 * (i : ℕ)) + 2 * r * m by linear_combination hm + hn⟩
    exact ⟨e ≪≫ e'.symm⟩
  · obtain ⟨e'⟩ := hi'
    obtain ⟨m', hm'⟩ := (nonempty_typical_iso_iff (r := r) hr hγ).mp ⟨e'.symm ≪≫ e⟩
    exact huniq i' ⟨m', by push_cast; linear_combination hm' - hn⟩

/-- **The relative spherical category.**  With `d (V_α) = (-1) ^ (r - 1) r {α} / {r α}` the weight
modules of the semi-restricted quantum group are `ℤ / 2ℤ`-relative `ℂ / 2ℤ`-spherical. -/
theorem exists_isRelativeSpherical :
    ∃ d : WeightRep r → ℂ,
      IsAmbidextrousSpherical ℂ (hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) d ∧
      ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
        d (typical r α) = (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α) := by
  classical
  have hr : 0 < r := NeZero.pos r
  let d : WeightRep r → ℂ := fun V =>
    if h : ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ Nonempty (V ≅ typical r α) then
      CGP.modifiedDim r h.choose else 0
  have hd : ∀ {V : WeightRep r} {α : ℂ}, (∀ n : ℤ, α ≠ n) → (V ≅ typical r α) →
      d V = CGP.modifiedDim r α := by
    intro V α hα e
    have h : ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ Nonempty (V ≅ typical r α) := ⟨α, hα, ⟨e⟩⟩
    simp only [d, dif_pos h]
    exact modifiedDim_eq_of_iso h.choose_spec.1 hα (h.choose_spec.2.some.symm ≪≫ e)
  refine ⟨d, ?_, fun α hα => ?_⟩
  · refine .of_ambidextrous isSimple_unit
      UnrolledSl2.WeightModuleB.isSmallSymmetric_range_intCast isGrading hasDegree_unit
      (fun g hg V hV => ?_) (fun g hg V W hV hW hsV hsW hVW f => ?_) (fun g hg => ?_)
      (fun V hV => ?_) (fun V hV => ?_) fun V W hV hW f a b ha hb => ?_
    · obtain ⟨n, γ, c, hc, hb, hγ⟩ := exists_typical_decomposition' hr hg hV
      exact ⟨n, fun i => typical r (γ i), c, hc, hb,
        fun i => ⟨(hγ i).2 ▸ hasDegree_typical (γ i), isSimple_typical hr (hγ i).1⟩⟩
    · obtain ⟨α, hα, -, ⟨e⟩⟩ := exists_iso_typical_of_isSimple hr hg hV hsV
      obtain ⟨β, hβ, -, ⟨e'⟩⟩ := exists_iso_typical_of_isSimple hr hg hW hsW
      by_contra hf
      obtain ⟨Φ, hΦ⟩ := exists_intertwines_of_iso e
      obtain ⟨Ψ, hΨ⟩ := exists_intertwines_of_iso e'
      obtain ⟨m, hm⟩ := HopfGenerators.exists_eq_add_of_hom_ne_zero hΦ hΨ hr hβ f.hom
        fun h0 => hf (ObjectProperty.hom_ext _ h0)
      obtain ⟨e''⟩ := (nonempty_typical_iso_iff (r := r) hr hβ).mpr ⟨m, hm⟩
      exact hVW.false (e ≪≫ e'' ≪≫ e'.symm)
    · obtain ⟨α, -, hrep⟩ := exists_representatives (r := r) hg
      exact ⟨r, fun i => typical r (α i), fun V hV hs => ((hrep V hV).2 hs).exists⟩
    · obtain ⟨α, hα, ⟨e⟩⟩ := exists_iso_typical_of_isGenericSimple hV
      rw [hd hα e]
      exact CGP.ModifiedDim.ne_zero hr.ne' (Or.inl hα)
    · obtain ⟨α, hα, ⟨e⟩⟩ := exists_iso_typical_of_isGenericSimple hV
      obtain ⟨e'⟩ := nonempty_rightDual_iso hα e
      rw [hd hα e, hd (fun n hn => hα (-n) (by push_cast; linear_combination -hn)) e']
      exact modifiedDim_neg hr.ne' hα
    · obtain ⟨α, hα, ⟨e⟩⟩ := exists_iso_typical_of_isGenericSimple hV
      obtain ⟨β, hβ, ⟨e'⟩⟩ := exists_iso_typical_of_isGenericSimple hW
      rw [hd hα e, hd hβ e']
      exact modifiedDim_mul_eq hα hβ e e' f ha hb
  · rw [hd hα (Iso.refl _)]
    exact CGP.ModifiedDim.eq_of_not_int hr.ne' hα

end WeightRep

end SemiRestricted

end QuantumGroup
