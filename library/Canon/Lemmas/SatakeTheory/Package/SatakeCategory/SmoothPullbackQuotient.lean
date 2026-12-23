import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.SmoothPullbackDelta

/-!
# Quotients of inverse images along smooth morphisms

Let `f : X → Y` be smooth and quasi-compact and let every map from a quasi-coherent module `M` on
`Y` to one that vanishes off a closed set `C` be zero.  Then so is every map from the inverse image
of `M` to a module vanishing off the preimage of `C`: the sections that such a map kills form a
submodule of `M` with quotient vanishing off `C`.

## Main results

* `ClassicalLanglands.eq_zero_of_isZeroOn_compl_preimage`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

namespace SatakePackage

/-- An element killed by a power is killed by the higher ones. -/
theorem RingHom.pow_smul_eq_zero_of_le {A D M : Type*} [Semiring A] [Semiring D]
    [AddCommMonoid M] [Module D M] (φ : A →+* D) {a : A} {l n : ℕ} (h : l ≤ n) {x : M}
    (hx : φ (a ^ l) • x = 0) : φ (a ^ n) • x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, map_mul, mul_smul, hx, smul_zero]

end SatakePackage

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom] [Smooth f.left] {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : transferPullback f M ⟶ N)

omit [CharZero k] [Smooth Y.hom] [Smooth f.left] in
/-- A map out of the inverse image commutes with restriction of the sections `1 ⊗ m`. -/
theorem restrict_app_transferUnitOn {W W' : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) (hW : W' ≤ W) (m : DSections M V) :
    restrictDSection N hW (g.val.app (op W) (transferUnitOn f M h m)) =
      g.val.app (op W') (transferUnitOn f M (hW.trans h) m) :=
  (PresheafOfModules.naturality_apply g.val (homOfLE hW).op _).symm.trans
    (congrArg (g.val.app (op W')) (restrict_transferUnitOn f M h hW m))

/-- **Operators keep sections whose images `1 ⊗ m` are killed.** -/
theorem app_transferUnitOn_operatorSMul_eq_zero {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) {m : DSections M V}
    (hm : g.val.app (op W) (transferUnitOn f M h m) = 0) (P : differentialOperatorsOn Y V) :
    g.val.app (op W) (transferUnitOn f M h (operatorSMul M P m)) = 0 := by
  refine dSections_ext_nhds fun x hx => ?_
  obtain ⟨U, hxU, hUV, hU, n, ⟨c⟩⟩ := exists_coordinateSystem_le (show f.left x ∈ V from h hx)
  obtain ⟨W', hW', hW'U, d, e, hxW', hW'W, he⟩ := exists_extendedCoordinates f hU c hx hxU
  refine ⟨W', hW'W, hxW', ?_⟩
  let K : AddSubgroup (dSections M U) :=
    AddMonoidHom.ker (((g.val.app (op W')).hom.toAddMonoidHom).comp (transferUnitOn f M hW'U))
  have hmem : restrictDSection M hUV m ∈ K := by
    show g.val.app (op W') (transferUnitOn f M hW'U (restrictDSection M hUV m)) = 0
    rw [transferUnitOn_restrict, ← restrict_app_transferUnitOn f g h hW'W m, hm, map_zero]
  have hK := (differentialFrameOn Y hU c).smul_mem_of_forall (N := K) (fun a y hy => ?_)
    (fun i y hy => ?_) (restrictOperators Y hUV P) hmem
  · rw [map_zero, restrict_app_transferUnitOn, ← transferUnitOn_restrict f M hW'U hUV,
      restrictDSection_operatorSMul]
    exact hK
  · show g.val.app (op W') (transferUnitOn f M hW'U (operatorSMul M _ y)) = 0
    rw [coe_differentialFrameOn_coeff]
    refine (congrArg (g.val.app (op W')) (transferUnitOn_functionSMul f M hW'U a y)).trans ?_
    refine ((g.val.app (op W')).hom.map_smul _ _).trans ?_
    exact (congrArg _ hy).trans (smul_zero (M := (differentialOperatorSheaf X).obj.obj (op W')) _)
  · show g.val.app (op W') (transferUnitOn f M hW'U (operatorSMul M _ y)) = 0
    rw [← (op_smul_transferUnitOn f hU c hW' hW'U e he y).1 i]
    refine ((g.val.app (op W')).hom.map_smul _ _).trans ?_
    exact (congrArg _ hy).trans (smul_zero (M := (differentialOperatorSheaf X).obj.obj (op W')) _)

variable [Smooth X.hom] [QuasiCompact f.left]

omit [CharZero k] [Smooth Y.hom] [Smooth f.left] [Smooth X.hom] in
/-- If the target vanishes over a basic open, a high multiple of a section is killed. -/
theorem exists_app_transferUnitOn_pow_smul_eq_zero (hN : isQuasicoherentDModule X N)
    {V : Y.left.Opens} (hV : IsAffineOpen V) (a : Γ(Y.left, V))
    (hN0 : IsZeroOn N (f.left ⁻¹ᵁ Y.left.basicOpen a)) (m : DSections M V) :
    ∃ l : ℕ, g.val.app (op (f.left ⁻¹ᵁ V))
      (transferUnitOn f M le_rfl (functionSMul M (a ^ l) m)) = 0 := by
  classical
  have hc : IsCompact ((f.left ⁻¹ᵁ V : X.left.Opens) : Set X.left) :=
    f.left.isCompact_preimage hV.isCompact
  obtain ⟨s, hs, hcov⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.1
    ⟨hc, (f.left ⁻¹ᵁ V).isOpen⟩
  have hle : ∀ W ∈ s, (W.1 : X.left.Opens) ≤ f.left ⁻¹ᵁ V := fun W hW y hy => by
    have : y ∈ ((f.left ⁻¹ᵁ V : X.left.Opens) : Set X.left) := hcov ▸ Set.mem_biUnion hW hy
    exact this
  have key : ∀ W : s, ∃ l : ℕ, mulOn X W.1.1 (pullbackSections f (hle _ W.2) a ^ l) •
      (g.val.app (op W.1.1) (transferUnitOn f M (hle _ W.2) m) : sectionsModule X N W.1.1) = 0 := by
    intro W
    refine exists_pow_smul_eq_zero hN W.1.2 _ _ ?_
    refine @Subsingleton.elim _ (hN0 _ fun y hy => ?_) _ _
    rw [show X.left.basicOpen (pullbackSections f (hle _ W.2) a) =
      W.1.1 ⊓ f.left ⁻¹ᵁ Y.left.basicOpen a from Scheme.basicOpen_appLE _ _ _ _ _] at hy
    exact hy.2
  choose l hl using key
  have := hs.to_subtype
  obtain ⟨L, hL⟩ := Finite.exists_le l
  refine ⟨L, dSections_ext_nhds fun y hy => ?_⟩
  obtain ⟨W, hW, hyW⟩ : ∃ W ∈ s, y ∈ W.1 := by
    have hy' : y ∈ ((f.left ⁻¹ᵁ V : X.left.Opens) : Set X.left) := hy
    rw [hcov] at hy'
    simpa using hy'
  refine ⟨W.1, hle W hW, hyW, ?_⟩
  rw [map_zero, restrict_app_transferUnitOn]
  refine (congrArg (g.val.app (op W.1)) (transferUnitOn_functionSMul f M _ _ m)).trans ?_
  refine ((g.val.app (op W.1)).hom.map_smul _ _).trans ?_
  rw [map_pow]
  exact (mulOn X W.1).pow_smul_eq_zero_of_le (hL ⟨W, hW⟩) (hl ⟨W, hW⟩)

include f g in
omit [CharZero k] [Smooth Y.hom] [Smooth f.left] [Smooth X.hom] in
/-- Off the closed set every section lies in the extension of the killed sections. -/
theorem mem_spanExtendSubmodule_of_isZeroOn (hM : isQuasicoherentDModule Y M)
    (hN : isQuasicoherentDModule X N) {O : Y.left.Opens} (hN0 : IsZeroOn N (f.left ⁻¹ᵁ O))
    {V : Y.left.Opens} (hV : IsAffineOpen V) (K : Set (sectionsModule Y M V))
    (hK : ∀ m, g.val.app (op (f.left ⁻¹ᵁ V)) (transferUnitOn f M le_rfl m) = 0 → m ∈ K)
    {A : Y.left.Opens} (hA : A ≤ O) (z : sectionsModule Y M A) :
    z ∈ (spanExtendSubmodule K).obj (op A) := by
  intro a ha
  obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hV a (restrictModule Y M ha z)
  obtain ⟨l, hl⟩ := exists_app_transferUnitOn_pow_smul_eq_zero f g hN hV a
    (fun W hW => hN0 W fun x hx => hA (ha (hW hx))) t
  have hmem : restrictModule Y M (Y.left.basicOpen_le a) (mulOn Y V (a ^ l) • t) ∈
      restrictSpan K (Y.left.basicOpen_le a) :=
    Submodule.subset_span (Set.mem_image_of_mem _ (hK _ hl))
  rw [restrictModule_pow_smul, ht, mulOn_smul_smul] at hmem
  have hu : IsUnit (restrictSections Y (Y.left.basicOpen_le a) a) :=
    RingedSpace.isUnit_res_basicOpen Y.left.toRingedSpace a
  exact (Submodule.smul_mem_iff_of_isUnit _
    (((hu.pow l).mul (hu.pow j)).map (mulOn Y (Y.left.basicOpen a)))).1 hmem

include f g in
omit [Smooth f.left] [Smooth X.hom] in
/-- The quotient by the extension of the killed sections vanishes off the closed set. -/
theorem isZeroOn_cokernel_spanExtendι (hM : isQuasicoherentDModule Y M)
    (hN : isQuasicoherentDModule X N) {O : Y.left.Opens} (hN0 : IsZeroOn N (f.left ⁻¹ᵁ O))
    {V : Y.left.Opens} (hV : IsAffineOpen V) (K : Set (sectionsModule Y M V))
    (hVc : ∀ A : Y.left.Opens, IsAffineOpen A →
      IsCompact ((A ⊓ V : Y.left.Opens) : Set Y.left))
    (hK : ∀ m, g.val.app (op (f.left ⁻¹ᵁ V)) (transferUnitOn f M le_rfl m) = 0 → m ∈ K) :
    IsZeroOn (cokernel (spanExtendι hV hM K)) O := fun U hU => by
  have hK' := isQuasicoherentDModule_spanExtend hV hM K hVc
  have hQ := isQuasicoherentDModule_cokernel (spanExtendι hV hM K) hK' hM
  refine subsingleton_of_forall_eq (0 : DSections (cokernel (spanExtendι hV hM K)) U) fun q => ?_
  refine dSections_ext_nhds fun y hy => ?_
  obtain ⟨A, hA, hyA, hAU⟩ := exists_isAffineOpen_mem_and_subset hy
  refine ⟨A, hAU, hyA, ?_⟩
  rw [map_zero]
  obtain ⟨z, hz⟩ := app_surjective_of_epi hA (cokernel.π (spanExtendι hV hM K)) hM hQ
    (restrictDSection (cokernel (spanExtendι hV hM K)) hAU q)
  refine hz.symm.trans ((app_cokernel_π_eq_zero_iff hA _ hK' hM z).2 ⟨⟨z, ?_⟩, ?_⟩)
  · exact mem_spanExtendSubmodule_of_isZeroOn f g hM hN hN0 hV K hK (fun x hx => hU (hAU hx)) z
  · rfl

variable [QuasiSeparatedSpace Y.left]

omit [Smooth X.hom] in
/-- **Inverse images of modules without quotients supported on a closed set** have none supported
on its preimage. -/
theorem eq_zero_of_isZeroOn_compl_preimage (hM : isQuasicoherentDModule Y M) {C : Set Y.left}
    (hC : IsClosed C)
    (hfree : ∀ Q, isQuasicoherentDModule Y Q → IsZeroOn Q ⟨Cᶜ, hC.isOpen_compl⟩ →
      ∀ φ : M ⟶ Q, φ = 0)
    (hN : isQuasicoherentDModule X N)
    (hN0 : IsZeroOn N (f.left ⁻¹ᵁ ⟨Cᶜ, hC.isOpen_compl⟩)) : g = 0 := by
  have key : ∀ (V : Y.left.Opens) (_ : IsAffineOpen V) (m : DSections M V),
      g.val.app (op (f.left ⁻¹ᵁ V)) (transferUnitOn f M le_rfl m) = 0 := by
    intro V hV
    let K : Submodule (differentialOperatorsOn Y V) (sectionsModule Y M V) :=
      { AddMonoidHom.ker (((g.val.app (op (f.left ⁻¹ᵁ V))).hom.toAddMonoidHom).comp
          (transferUnitOn f M le_rfl)) with
        smul_mem' := fun P m hm => app_transferUnitOn_operatorSMul_eq_zero f g le_rfl hm P }
    have hVc : ∀ A : Y.left.Opens, IsAffineOpen A →
        IsCompact ((A ⊓ V : Y.left.Opens) : Set Y.left) := fun A hA =>
      QuasiSeparatedSpace.inter_isCompact _ _ A.isOpen hA.isCompact V.isOpen hV.isCompact
    let ι := spanExtendι hV hM (K : Set (sectionsModule Y M V))
    have hK := isQuasicoherentDModule_spanExtend hV hM (K : Set (sectionsModule Y M V)) hVc
    have hQ := isQuasicoherentDModule_cokernel ι hK hM
    have hQ0 := isZeroOn_cokernel_spanExtendι f g hM hN hN0 hV (K : Set _) hVc fun _ h => h
    intro m
    obtain ⟨⟨m', hm'⟩, rfl⟩ := (app_cokernel_π_eq_zero_iff hV ι hK hM m).1
      (congr(($(hfree _ hQ hQ0 (cokernel.π ι))).val.app (op V) m))
    have := (mem_spanExtendSubmodule_self_iff hV hM _).1 hm'
    rw [Submodule.span_eq] at this
    exact this
  refine SheafOfModules.hom_ext (PresheafOfModules.Hom.ext (funext fun W => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s => dSections_ext_nhds fun x hx => ?_)
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show f.left x ∈ (⊤ : Y.left.Opens) from trivial)
  obtain ⟨A, hA, hxA, hAW⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ W.unop ⊓ f.left ⁻¹ᵁ V from ⟨hx, hxV⟩)
  have hA₁ : A ≤ W.unop := fun y hy => (hAW hy).1
  have hA₂ : A ≤ f.left ⁻¹ᵁ V := fun y hy => (hAW hy).2
  refine ⟨A, hA₁, hxA, ?_⟩
  suffices H : ∀ t : DSections (transferPullback f M) A, g.val.app (op A) t = 0 from
    ((PresheafOfModules.naturality_apply g.val (homOfLE hA₁).op s).symm.trans (H _)).trans
      (map_zero _).symm
  intro t
  have ht : t ∈ AddSubgroup.closure _ :=
    (closure_range_transferUnitOn f hM hV hA hA₂).ge (AddSubgroup.mem_top t)
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨⟨b, m⟩, rfl⟩ := ht
    refine ((g.val.app (op A)).hom.map_smul _ _).trans ?_
    have h0 := restrict_app_transferUnitOn f g (le_refl (f.left ⁻¹ᵁ V)) hA₂ m
    rw [key V hV m, map_zero] at h0
    exact (congrArg _ h0.symm).trans
      (smul_zero (M := (differentialOperatorSheaf X).obj.obj (op A)) _)
  | zero => exact map_zero _
  | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
  | neg p _ hp => rw [map_neg, hp, neg_zero]

end SatakePackage.ClassicalLanglands

end
