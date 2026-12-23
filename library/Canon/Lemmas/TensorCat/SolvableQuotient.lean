import Canon.Lemmas.Bimod.Component
import Canon.Lemmas.Bimod.MapBimod
import Canon.Lemmas.Bimod.PrimitiveIdempotent
import Canon.Lemmas.Bimod.SolvableAlgebra
import Canon.Lemmas.TensorCat.LaxImage

/-!
# Components of quotients of solvable fusion categories

Proposition 4.5 (iii) of Etingof–Nikshych–Ostrik, *Weakly group-theoretical and solvable fusion
categories*: a component of a quotient of a solvable fusion category is solvable.

Let `𝒜` be a fusion category with a solvable algebra `B` (a special Frobenius algebra whose
bimodules form a cyclically nilpotent fusion category), `F : 𝒜 ⥤ Q` a surjective tensor functor
to a multifusion category and `U` a simple direct summand of the unit object of `Q`. The algebra
`F B` of `Q` is separable; a primitive idempotent element `e` of `F B` below the idempotent of
`U` gives a corner algebra `e (F B) e` which lies in the diagonal component of `U` and is a
connected separable algebra there. The composite of `M ↦ F M`, of the corner functor and of
the passage to the component is an additive functor from the `B`-bimodules to the bimodules
over the corner algebra in the component; it preserves the unit object, the tensor product of
two values is a retract of the value at the tensor product, and every object is a retract of
a value. By `TensorCat.IsCyclicallyNilpotent.fullSubcategory_retractImage` the target is
cyclically nilpotent, so the corner algebra is a solvable algebra of the component.
-/

universe w v u v₂ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

section General

variable (k : Type w) [Field k] [IsAlgClosed k]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [IsFusion k E]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

/-- A fusion category that receives, from a cyclically nilpotent fusion category, an additive
functor which preserves the unit object, such that the tensor product of two values is a
retract of the value at the tensor product and every object is a retract of a value, is
cyclically nilpotent. -/
theorem IsCyclicallyNilpotent.of_retract_functor (h : IsCyclicallyNilpotent k C) (Φ : C ⥤ E)
    [Φ.Additive] (h1 : Nonempty (Φ.obj (𝟙_ C) ≅ 𝟙_ E))
    (h2 : ∀ X Y : C, Nonempty (Retract (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y))))
    (h3 : ∀ Z : E, ∃ X : C, Nonempty (Retract Z (Φ.obj X))) : IsCyclicallyNilpotent k E := by
  have hnil := h.fullSubcategory_retractImage k inferInstance Φ h1 h2 ⊤
    (fun Y => ⟨fun _ => by obtain ⟨X, hX⟩ := h3 Y; exact ⟨X, trivial, hX⟩, fun _ => trivial⟩)
  exact hnil.of_isTensorEquivalent k
    (isTensorEquivalent_fullSubcategory_of_forall ⊤ (fun _ => trivial)).symm

end General

section Solvable

variable (k : Type w) [Field k]

/-- A fusion category with a solvable algebra is solvable, in any universes: the bimodules over
the algebra are the dual category with respect to the right modules, and both have small
models. -/
theorem isSolvable_of_hasSolvableAlgebra_self (E : Type u) [Category.{v} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [IsFusion k E] (h : HasSolvableAlgebra k E) :
    IsSolvable k E := by
  obtain ⟨hadd, hlin, hco, hL, hR, B, hfrob, hfus, hcyc⟩ := h
  obtain ⟨M, _, _, _, _, _, hM, hss, hfin⟩ :=
    BimodCatB.exists_isExactModuleCategory k B hfrob.isSeparableAlgebra
  obtain ⟨M₀, _, _, _, _, _, hM₀⟩ :=
    exists_small_isExactModuleCategory k (IsTensorEquivalent.refl k E) M hss hfin
  obtain ⟨D₀, _, _, _, _, hD₀, hD₀e⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, u} k (BimodCatB B)
  exact ⟨inferInstance, D₀, inferInstance, inferInstance, inferInstance, inferInstance, hD₀,
    IsCyclicallyNilpotent.of_isTensorEquivalent k hcyc hD₀e.symm,
    ⟨inferInstance, inferInstance⟩, inferInstance,
    M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (hD₀e.trans hM).trans hM₀⟩

end Solvable

section Component

variable (k : Type w) [Field k] [IsAlgClosed k]
  {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Preadditive 𝒜] [Linear k 𝒜] [MonoidalCategory 𝒜]
  [IsFusion k 𝒜]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [IsMultifusion k Q] {U : Q} (R : Retract U (𝟙_ Q))

omit [IsAlgClosed k] [IsMultifusion k Q] in
/-- The unit of the image of a non-zero algebra of a fusion category under a tensor functor
to a multifusion category is not killed by the idempotent of a non-zero direct summand of the
unit object. -/
theorem retract_comp_map_one_ne_zero (F : 𝒜 ⥤ Q) [F.Monoidal] (hF : IsTensorFunctor k F)
    (B : Mon 𝒜) (hB : η[B.X] ≠ 0) (hU : ¬ IsZero U) :
    (R.r ≫ R.i) ≫ η[(F.mapMon.obj B).X] ≠ 0 := by
  obtain ⟨-, -, -, hlim, -⟩ := hF
  have := IsLocallyFinite.hasKernels k 𝒜
  have := IsFusion.simple_unit k 𝒜
  have : Mono η[B.X] := mono_of_nonzero_from_simple hB
  have : Mono (Functor.LaxMonoidal.ε F ≫ F.map η[B.X]) := mono_comp _ _
  intro h0
  have h1 : R.i ≫ Functor.LaxMonoidal.ε F ≫ F.map η[B.X] = 0 := by
    have h2 : R.i ≫ (R.r ≫ R.i) ≫ η[(F.mapMon.obj B).X] = 0 := by rw [h0, comp_zero]
    rwa [Category.assoc, R.retract_assoc] at h2
  have h3 : R.i = 0 := by
    rw [← cancel_mono (Functor.LaxMonoidal.ε F ≫ F.map η[B.X]), h1, zero_comp]
  exact hU ((IsZero.iff_id_eq_zero U).2 (by rw [← R.retract, h3, zero_comp]))

/-- **Components of quotients.** Let `𝒜` be a fusion category with a solvable algebra, `F` a
tensor functor from `𝒜` to a multifusion category `Q` such that every object of `Q` is a
retract of a value of `F`, and `U` a simple direct summand of the unit object of `Q`. Then the
diagonal component of `U` has a solvable algebra. -/
theorem HasSolvableAlgebra.component (h : HasSolvableAlgebra k 𝒜) (F : 𝒜 ⥤ Q) [F.Monoidal]
    (hF : IsTensorFunctor k F) (hsurj : ∀ Z : Q, ∃ X : 𝒜, Nonempty (Retract Z (F.obj X)))
    (hU : Simple U) :
    HasSolvableAlgebra k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := by
  obtain ⟨hadd, hlin, hco, hL, hR, B, hfrob, hfus, hcyc⟩ := h
  obtain ⟨ε, b, -, -, hbc, hbd⟩ := hfrob
  have hfusE : IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    isFusion_component k R hU
  have haddQ : MonoidalPreadditive Q := IsMultitensor.monoidalPreadditiveB (k := k) (C := Q)
  have hlinQ : MonoidalLinear k Q := IsMultitensor.monoidalLinear (k := k) (C := Q)
  have hcoQ := IsMultitensor.hasCoequalizers k Q
  have hLQ := IsMultitensor.preservesColimits_tensorLeft k (C := Q)
  have hRQ := IsMultitensor.preservesColimits_tensorRight k (C := Q)
  have haddE := IsMultitensor.monoidalPreadditiveB (k := k)
    (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
  have hlinE := IsMultitensor.monoidalLinear (k := k)
    (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
  have hcoE := IsMultitensor.hasCoequalizers k
    (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory
  have hLE := IsMultitensor.preservesColimits_tensorLeft k
    (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
  have hRE := IsMultitensor.preservesColimits_tensorRight k
    (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
  have hicQ : IsIdempotentComplete Q := by
    let _ := IsLocallyFinite.toAbelian k Q
    infer_instance
  have hregQ : ∀ {X Y : Q} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := fun f =>
    SemisimpleAbelian.exists_regular_of_isSemisimple k f
  have hFadd : F.Additive := hF.1
  -- the unit of `B` is not zero
  have hB0 : η[B.X] ≠ 0 := by
    intro h0
    have hid : 𝟙 B.X = 0 := by
      rw [← cancel_epi (λ_ B.X).hom, ← MonObj.one_mul, h0]
      simp
    have hsimple : Simple (𝟙_ (BimodCatB B)) := IsFusion.simple_unit k (BimodCatB B)
    exact id_nonzero (𝟙_ (BimodCatB B)) (Bimod.hom_ext _ _ hid)
  -- the image algebra and its copairing
  obtain ⟨b', hb'c, hb'd⟩ := BimodCatB.exists_copairing_map F B b hbc hbd
  have hsepA' : IsSeparableAlgebra (F.mapMon.obj B).X :=
    isSeparableAlgebra_of_copairing b' hb'c hb'd
  -- a primitive idempotent below the idempotent of `U`
  obtain ⟨e, he, he0, hpe, hprim⟩ := exists_primitive_idempotent (F.mapMon.obj B) k
    (fun X Y => IsLocallyFinite.finite_hom X Y) hsepA' hregQ (R.r ≫ R.i)
    (by rw [Category.assoc, R.retract_assoc])
    (retract_comp_map_one_ne_zero k R F hF B hB0 (Simple.not_isZero U))
  obtain ⟨K, rfl⟩ := Corner.exists_of_idem (F.mapMon.obj B) e he
  obtain ⟨c, hcc, hcfull⟩ := exists_central_full (F.mapMon.obj B) hsepA' hregQ K.e
  -- the corner algebra, in the component
  have hmem := K.mon_mem_componentSubcategory (R.r ≫ R.i) hpe
  obtain ⟨b'', hb''c, hb''d⟩ := K.exists_copairing c hcc hcfull
  have hsep := isSeparableAlgebra_componentMon R K.mon hmem b'' hb''c hb''d
  have hconn := finrank_unit_hom_componentMon R K.mon hmem k
    (fun y => K.exists_eq_smul_one k hprim y) (K.one_ne_zero he0)
  have hfrob' := isSpecialFrobenius_of_isSeparableAlgebra k (componentMon R K.mon hmem) hsep hconn
  have hfus' := BimodCatB.isFusion k (componentMon R K.mon hmem) hfrob'
    (BimodCatB.bijective_algebraMap_end_unit k (componentMon R K.mon hmem) hconn)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    componentMon R K.mon hmem, hfrob', hfus', ?_⟩
  -- the functor from the bimodules over `B`
  refine IsCyclicallyNilpotent.of_retract_functor k hcyc
    (BimodCatB.map F B ⋙ K.functor ⋙ componentBimodFunctor R K.mon hmem) ?_ ?_ ?_
  · obtain ⟨i1⟩ := BimodCatB.nonempty_map_unit_iso F B
    obtain ⟨i2⟩ := K.nonempty_functor_unit_iso
    obtain ⟨i3⟩ := nonempty_componentBimodFunctor_unit_iso R K.mon hmem
    exact ⟨(componentBimodFunctor R K.mon hmem).mapIso (K.functor.mapIso i1 ≪≫ i2) ≪≫ i3⟩
  · intro X Y
    obtain ⟨r1⟩ := BimodCatB.nonempty_retract_map_tensor F B b hbc hbd X Y
    obtain ⟨r2⟩ := K.nonempty_retract_functor_tensor c hcc hcfull
      ((BimodCatB.map F B).obj X) ((BimodCatB.map F B).obj Y)
    obtain ⟨r3⟩ := nonempty_retract_componentBimodFunctor_tensor R K.mon hmem b'' hb''c hb''d
      (K.functor.obj ((BimodCatB.map F B).obj X)) (K.functor.obj ((BimodCatB.map F B).obj Y))
    exact ⟨r3.trans ((r2.trans (r1.map K.functor)).map (componentBimodFunctor R K.mon hmem))⟩
  · intro Z
    obtain ⟨M₂, ⟨i3⟩⟩ := exists_componentBimodFunctor_iso R K.mon hmem Z
    obtain ⟨M₁, ⟨i2⟩⟩ := K.exists_functor_iso M₂
    obtain ⟨M, ⟨r1⟩⟩ := BimodCatB.exists_retract_map F B hsepA' hsurj M₁
    exact ⟨M, ⟨(Retract.ofIso i3).trans (((Retract.ofIso i2).trans
      (r1.map K.functor)).map (componentBimodFunctor R K.mon hmem))⟩⟩

end Component

section Quotient

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [IsMultifusion k Q] {U : Q} (R : Retract U (𝟙_ Q))

/-- **Proposition 4.5 (iii), from a solvable algebra.** Let `Q` be a multifusion category that
is a quotient of a fusion category `C`, and suppose that a fusion category `𝒜` tensor
equivalent to `C` has a solvable algebra. Then the diagonal component of every simple direct
summand of the unit object of `Q` is a solvable fusion category. -/
theorem isSolvable_component_of_isQuotient {𝒜 : Type u₃} [Category.{v₂} 𝒜] [Preadditive 𝒜]
    [Linear k 𝒜] [MonoidalCategory 𝒜] [IsFusion k 𝒜] (e : IsTensorEquivalent k 𝒜 C)
    (h : HasSolvableAlgebra k 𝒜) (hQ : IsQuotient k C Q) (hU : Simple U) :
    IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ∧
      IsSolvable k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := by
  have hfusE : IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    isFusion_component k R hU
  obtain ⟨F, _, _, hF, hs⟩ := hQ
  obtain ⟨G, _, hG, hGe⟩ := e
  have := hF.1
  have : MonoidalPreadditive Q := IsMultitensor.monoidalPreadditiveB k
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have hsurjF : ∀ Z : Q, ∃ X : C, Nonempty (Retract Z (F.obj X)) := by
    intro Z
    have h1 := (thickClosure_obj_eq_top_iff_isSurjective k F).2 hs
    rw [thickClosure_obj_eq] at h1
    have h2 : (fun Y : Q => ∃ X : C, Nonempty (Retract Y (F.obj X))) Z := by rw [h1]; trivial
    exact h2
  have hsurj : ∀ Z : Q, ∃ X : 𝒜, Nonempty (Retract Z ((G ⋙ F).obj X)) := by
    intro Z
    obtain ⟨X, ⟨r⟩⟩ := hsurjF Z
    exact ⟨G.objPreimage X, ⟨r.trans (Retract.ofIso (F.mapIso (G.objObjPreimageIso X).symm))⟩⟩
  exact ⟨hfusE, isSolvable_of_hasSolvableAlgebra_self k _
    (HasSolvableAlgebra.component k R h (G ⋙ F) (hG.comp hF) hsurj hU)⟩

end Quotient

end TensorCat
