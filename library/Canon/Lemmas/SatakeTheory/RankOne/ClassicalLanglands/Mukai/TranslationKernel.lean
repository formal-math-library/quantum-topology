import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Mukai.ProperSubvariety
import Canon.Lemmas.ClassicalLanglands.Mukai.SeesawProduct
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Vanishing.AbelianVariety

/-!
# The translations fixing the line bundle of an affine open

For a line bundle `L` on an abelian variety over an algebraically closed field the rational points
`a` with `t_a^*L ≅ L` form a subgroup and are the rational points of a closed subset, the locus
where `m^*L ⊗ p^*L^∨` and its dual both have sections on the slice. If `L` is the ideal of the
complement of an affine open the group is finite: on an irreducible closed subset of it the seesaw
theorem makes `g^*L ⊗ (-g)^*L` trivial, so that subset is a point (Mumford, Abelian varieties,
§6, Application 1; Milne, Abelian varieties, §6).

## Main results

* `AlgebraicGeometry.translationStabilizer`.
* `AlgebraicGeometry.mem_translationStabilizer_of_mem_closure`.
* `AlgebraicGeometry.IsAbelianVariety.exists_isInvertible_finite_translationStabilizer`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj TopologicalSpace
  Opposite ModuleCat
open scoped ChangeOfRings TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {A : CommRingCat.{u}}

/-- The closed locus over which a flat proper family of line bundles has a section. -/
theorem exists_isClosed_forall_section_ne_zero (f : X ⟶ Spec A) [IsNoetherianRing A] [IsProper f]
    [Flat f] {M : X.Modules} (hM : M.IsInvertible) :
    ∃ C : Set (Spec A), IsClosed C ∧ ∀ (K : Type u) [Field K] (φ : A ⟶ .of K)
      {X' : Scheme.{u}} (f' : X' ⟶ Spec (.of K)) (g : X' ⟶ X),
        IsPullback g f' f (Spec.map φ) →
          (Spec.map φ (IsLocalRing.closedPoint K) ∈ C ↔
            ∃ s : Γ((Modules.pullback g).obj M, ⊤), s ≠ 0) := by
  obtain ⟨K₀, K₁, d, hK₀, hK₁, e₀, he₀, hbc⟩ :=
    exists_sectionsModel f hM.coherent (hM.isFlatOverSpec f)
  have := hK₀.1; have := hK₀.2; have := hK₁.1; have := hK₁.2
  refine ⟨{q | ¬ Function.Injective (d.hom.baseChange q.asIdeal.ResidueField)},
    (d.hom.isOpen_setOf_injective_baseChange_residueField).isClosed_compl,
    fun K _ φ X' f' g H ↦ ?_⟩
  obtain ⟨e', -, -⟩ := hbc φ f' g H
  let := φ.hom.toAlgebra
  let q : PrimeSpectrum A := Spec.map φ (IsLocalRing.closedPoint K)
  have hq : q.asIdeal = RingHom.ker (algebraMap A K) := by
    change Ideal.comap φ.hom (IsLocalRing.maximalIdeal K) = _
    rw [IsLocalRing.maximalIdeal_eq_bot]
    rfl
  let φq : q.asIdeal.ResidueField →ₐ[A] K :=
    Ideal.ResidueField.liftₐ q.asIdeal (Algebra.ofId A K) hq.le fun x hx ↦
      isUnit_iff_ne_zero.2 fun h0 ↦ hx (hq.ge h0)
  let := φq.toRingHom.toAlgebra
  have : IsScalarTower A q.asIdeal.ResidueField K := .of_algebraMap_eq' φq.comp_algebraMap.symm
  have hiff : Function.Injective (d.hom.baseChange q.asIdeal.ResidueField) ↔
      Function.Injective (d.hom.baseChange K) := by
    let c (P : Type u) [AddCommGroup P] [Module A P] :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange A q.asIdeal.ResidueField K K P
    refine ⟨fun h ↦ ?_, fun h x y hxy ↦ ?_⟩
    · refine (Function.Injective.of_comp_iff' _ (c K₀).bijective).1 ?_
      convert (c K₁).injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := K)
        (d.hom.baseChange q.asIdeal.ResidueField) h) using 1
      ext z
      induction z with
      | zero => simp
      | tmul a b =>
        induction b with
        | zero => simp
        | tmul r m => simp [c]
        | add _ _ h h' => simp_all [TensorProduct.tmul_add]
      | add _ _ h h' => simp_all
    · refine Module.Flat.rTensor_preserves_injective_linearMap (M := K₀) φq.toLinearMap
        φq.toRingHom.injective (h ?_)
      have hcomm : ∀ z, d.hom.baseChange K (φq.toLinearMap.rTensor K₀ z) =
          φq.toLinearMap.rTensor K₁ (d.hom.baseChange q.asIdeal.ResidueField z) := fun z ↦ by
        induction z with
        | zero => simp
        | tmul a b => simp
        | add _ _ h h' => simp [h, h']
      rw [hcomm, hcomm, hxy]
  rw [Set.mem_ofPred_eq, hiff, ← not_forall_not]
  refine not_congr ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · refine hs ?_
    obtain ⟨w, rfl⟩ := e'.surjective s
    have : w = 0 := Subtype.ext (h (w.2.trans (map_zero _).symm))
    rw [this, map_zero]
  · refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun w hw ↦ ?_)
    have := e'.map_eq_zero_iff.1 (not_not.1 (h (e' ⟨w, hw⟩)))
    exact congrArg Subtype.val this

open ClassicalLanglands.CurveBridge in
/-- The dual of a trivial line bundle is trivial. -/
theorem IsInvertible.nonempty_dual_iso_unit {N : X.Modules} (hN : N.IsInvertible)
    (e : N ≅ SheafOfModules.unit X.ringCatSheaf) :
    Nonempty (Scheme.Modules.dual N ≅ SheafOfModules.unit X.ringCatSheaf) := by
  have := isIso_dualEval (M := N) hN.exists_frame
  exact ⟨(tensorUnitIso (Scheme.Modules.dual N)).symm ≪≫
    tensorMapIso e.symm (Iso.refl _) ≪≫
    asIso (dualEval N)⟩

open ClassicalLanglands.CurveBridge in
/-- A line bundle on a proper integral scheme over a field is trivial exactly when it and its dual
have non-zero sections. -/
theorem IsInvertible.exists_section_ne_zero_and_iff {k : Type u} [Field k]
    [AlgebraicGeometry.IsIntegral X]
    (c : X ⟶ Spec (.of k)) [UniversallyClosed c] {N : X.Modules} (hN : N.IsInvertible) :
    ((∃ s : Γ(N, ⊤), s ≠ 0) ∧ ∃ t : Γ(Scheme.Modules.dual N, ⊤), t ≠ 0) ↔
      Nonempty (N ≅ SheafOfModules.unit X.ringCatSheaf) := by
  have := isIso_dualEval (M := N) hN.exists_frame
  refine ⟨fun ⟨⟨s, hs⟩, t, ht⟩ ↦ nonempty_iso_unit_of_tensorObj_iso_unit c hN hN.dual
    (asIso (dualEval N)) hs ht, fun ⟨e⟩ ↦ ?_⟩
  have key : ∀ {L : X.Modules} (θ : L ≅ SheafOfModules.unit X.ringCatSheaf),
      ∃ s : Γ(L, ⊤), s ≠ 0 := fun {L} θ ↦
    ⟨θ.inv.app ⊤ (1 : Γ(X, ⊤)), fun h ↦ by
      have : IsIso (θ.inv.app ⊤) := Hom.isIso_iff_isIso_app.1 (Iso.isIso_inv θ) ⊤
      exact one_ne_zero (α := Γ(X, ⊤))
        ((ConcreteCategory.bijective_of_isIso (θ.inv.app ⊤)).1 (h.trans (map_zero _).symm))⟩
  obtain ⟨e'⟩ := hN.nonempty_dual_iso_unit e
  exact ⟨key e, key e'⟩

/-- Pullbacks of a line bundle along a morphism through a scheme with one point are trivial. -/
theorem IsInvertible.nonempty_pullback_iso_unit {P : Scheme.{u}} [Subsingleton P] (a : X ⟶ P)
    (b : P ⟶ Y) {L : Y.Modules} (hL : L.IsInvertible) :
    Nonempty ((Scheme.Modules.pullback (a ≫ b)).obj L ≅ SheafOfModules.unit X.ringCatSheaf) := by
  obtain ⟨θ⟩ := (hL.pullback b).nonempty_iso_unit_of_subsingleton
  exact ⟨((pullbackComp a b).app L).symm ≪≫ (Scheme.Modules.pullback a).mapIso θ ≪≫
    pullbackUnitIso a⟩

end Scheme.Modules

open _root_.AlgebraicGeometry.Scheme Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- Translations compose to the translation by the product. -/
theorem translation_comp (a b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) :
    (𝟙 A * (toUnit A ≫ a)) ≫ (𝟙 A * (toUnit A ≫ b)) = 𝟙 A * (toUnit A ≫ (a * b)) := by
  rw [MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc, _root_.mul_assoc, MonObj.comp_mul]

/-- The rational points whose translations fix a module up to isomorphism. -/
def translationStabilizer (L : A.left.Modules) :
    Subgroup (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) where
  carrier := {a | Nonempty ((Scheme.Modules.pullback (𝟙 A * (toUnit A ≫ a)).left).obj L ≅ L)}
  mul_mem' := by
    rintro a b ⟨θ⟩ ⟨θ'⟩
    refine ⟨(Scheme.Modules.pullbackCongr ?_).app L ≪≫
      ((Scheme.Modules.pullbackComp _ _).app L).symm
      ≪≫ (Scheme.Modules.pullback _).mapIso θ' ≪≫ θ⟩
    rw [← translation_comp, Over.comp_left]
  one_mem' := ⟨(Scheme.Modules.pullbackCongr (by simp [MonObj.comp_one])).app L ≪≫
    (Scheme.Modules.pullbackId A.left).app L⟩
  inv_mem' := by
    rintro a ⟨θ⟩
    refine ⟨(Scheme.Modules.pullback _).mapIso θ.symm ≪≫ (Scheme.Modules.pullbackComp _ _).app L ≪≫
      (Scheme.Modules.pullbackCongr ?_).app L ≪≫ (Scheme.Modules.pullbackId A.left).app L⟩
    rw [← Over.comp_left, translation_comp]
    simp [MonObj.comp_one]

theorem mem_translationStabilizer {L : A.left.Modules}
    {a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A} : a ∈ translationStabilizer L ↔
      Nonempty ((Scheme.Modules.pullback (𝟙 A * (toUnit A ≫ a)).left).obj L ≅ L) :=
  Iff.rfl

/-- A rational point is determined by its point. -/
theorem rationalPoint_injective [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType X.hom] : Function.Injective
      fun a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X ↦ a.left (IsLocalRing.closedPoint k) := by
  intro a b h
  exact Over.OverMorphism.ext (Subtype.ext_iff.1 ((pointEquivClosedPoint X.hom).injective
    (a₁ := ⟨a.left, Over.w a⟩) (a₂ := ⟨b.left, Over.w b⟩) (Subtype.ext h)))

variable [IsAlgClosed k] [IsAbelianVariety A] {L : A.left.Modules}

omit [IsAlgClosed k] in
open ClassicalLanglands.CurveBridge in
/-- **The stabiliser is closed**: a rational point in the closure of the stabiliser of a line
bundle lies in it. -/
theorem mem_translationStabilizer_of_mem_closure (hL : L.IsInvertible)
    {a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A}
    (ha : a.left (IsLocalRing.closedPoint k) ∈ closure ((fun b :
      𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A ↦ b.left (IsLocalRing.closedPoint k)) ''
        translationStabilizer L)) :
    a ∈ translationStabilizer L := by
  have := IsAbelianVariety.isIntegral A
  let M : (A ⊗ A).left.Modules := Modules.tensorObj ((Scheme.Modules.pullback (μ[A]).left).obj L)
    (Scheme.Modules.dual ((Scheme.Modules.pullback (fst A A).left).obj L))
  have hM : M.IsInvertible := (hL.pullback _).tensorObj (hL.pullback _).dual
  -- an affine open around the point
  obtain ⟨_, ⟨W, hW, rfl⟩, haW, -⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (a.left (IsLocalRing.closedPoint k))) isOpen_univ
  let w := hW.fromSpec
  let f := pullback.snd (snd A A).left w
  let p := pullback.fst (snd A A).left w
  have HA : IsPullback (fst A A).left (snd A A).left A.hom A.hom :=
    IsPullback.of_hasPullback A.hom A.hom
  have HW : IsPullback (p ≫ (fst A A).left) f A.hom (w ≫ A.hom) :=
    (IsPullback.of_hasPullback _ w).paste_horiz HA
  have : Flat f := MorphismProperty.of_isPullback HW inferInstance
  have : IsProper f := MorphismProperty.of_isPullback HW inferInstance
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsNoetherianRing Γ(A.left, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_isClosed_forall_section_ne_zero f (hM.pullback p)
  obtain ⟨C₂, hC₂, hC₂'⟩ := exists_isClosed_forall_section_ne_zero f (hM.dual.pullback p)
  -- membership at the rational points of the open
  have key : ∀ (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) (z : Spec Γ(A.left, W)),
      w z = b.left (IsLocalRing.closedPoint k) → (z ∈ C₁ ∩ C₂ ↔ b ∈ translationStabilizer L) := by
    intro b z hz
    have hr : Set.range b.left ⊆ Set.range w := by
      rintro _ ⟨y, rfl⟩
      exact ⟨z, hz.trans (congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) _ _))⟩
    let φ : Γ(A.left, W) ⟶ .of k := Spec.preimage (IsOpenImmersion.lift w b.left hr)
    have hφw : Spec.map φ ≫ w = b.left := by simp [φ]
    have hb : Spec.map φ ≫ w ≫ A.hom = 𝟙 _ := by
      rw [← Category.assoc, hφw]; exact Over.w b
    have hzφ : Spec.map φ (IsLocalRing.closedPoint k) = z := by
      apply w.isOpenEmbedding.injective
      rw [hz, ← Scheme.Hom.comp_apply, hφw]
      rfl
    let j : A ⟶ A ⊗ A := lift (𝟙 A) (toUnit A ≫ b)
    let g : A.left ⟶ Limits.pullback (snd A A).left w :=
      pullback.lift j.left (A.hom ≫ Spec.map φ) (by
        rw [← Over.comp_left, lift_snd, Category.assoc, hφw, Over.comp_left]; rfl)
    have hg : g ≫ p = j.left := pullback.lift_fst _ _ _
    have H : IsPullback g A.hom f (Spec.map φ) := by
      refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) HW
      rw [← Category.assoc, hg, ← Over.comp_left, lift_fst, hb]
      exact IsPullback.id_horiz A.hom
    obtain ⟨i⟩ : Nonempty ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback p).obj M) ≅
        (Scheme.Modules.pullback j.left).obj M) :=
      ⟨(pullbackComp g p).app M ≪≫ (pullbackCongr hg).app M⟩
    obtain ⟨i'⟩ : Nonempty ((Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pullback p).obj (Scheme.Modules.dual M)) ≅
          Scheme.Modules.dual ((Scheme.Modules.pullback j.left).obj M)) := by
      have := hM.isVectorBundle.isIso_dualPullback j.left
      exact ⟨(pullbackComp g p).app _ ≪≫ (pullbackCongr hg).app _ ≪≫
        asIso (dualPullback j.left M)⟩
    have hne : ∀ {P Q : A.left.Modules}, (P ≅ Q) →
        ((∃ s : Γ(P, ⊤), s ≠ 0) ↔ ∃ s : Γ(Q, ⊤), s ≠ 0) := fun {P Q} θ ↦ by
      have : IsIso (θ.hom.app ⊤) := Hom.isIso_iff_isIso_app.1 (Iso.isIso_hom θ) ⊤
      have h := ConcreteCategory.bijective_of_isIso (θ.hom.app ⊤)
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨_, (map_ne_zero_iff _ h.1).2 hs⟩, fun ⟨t, ht⟩ ↦ by
        obtain ⟨s, rfl⟩ := h.2 t
        exact ⟨s, (map_ne_zero_iff _ h.1).1 ht⟩⟩
    rw [Set.mem_inter_iff, ← hzφ, hC₁' k φ A.hom g H, hC₂' k φ A.hom g H, hne i, hne i',
      (hM.pullback _).exists_section_ne_zero_and_iff A.hom,
      nonempty_pullback_tensorObj_dual_iso_unit_iff j.left (hL.pullback _) (hL.pullback _)]
    let e₁ := (pullbackComp j.left (μ[A]).left).app L ≪≫ (pullbackCongr
      (show j.left ≫ (μ[A]).left = (𝟙 A * (toUnit A ≫ b)).left from rfl)).app L
    let e₂ := (pullbackComp j.left (fst A A).left).app L ≪≫ (pullbackCongr
      (show j.left ≫ (fst A A).left = 𝟙 A.left by rw [← Over.comp_left, lift_fst]; rfl)).app L ≪≫
        (Scheme.Modules.pullbackId A.left).app L
    exact ⟨fun ⟨θ⟩ ↦ ⟨e₁.symm ≪≫ θ ≪≫ e₂⟩, fun ⟨θ⟩ ↦ ⟨e₁ ≪≫ θ ≪≫ e₂.symm⟩⟩
  obtain ⟨z, hz⟩ : a.left (IsLocalRing.closedPoint k) ∈ Set.range w := by
    rw [hW.range_fromSpec]; exact haW
  refine (key a z hz).1 (closure_minimal ?_ (hC₁.inter hC₂)
    ((w.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage w.continuous _).subset
      (Set.mem_preimage.2 (hz.symm ▸ ha))))
  rintro y ⟨b, hb, hby⟩
  exact (key b y hby.symm).2 hb

open ClassicalLanglands.CurveBridge in
/-- **Finiteness**: translations fixing the ideal of the complement of an affine open form a
finite group. -/
theorem finite_translationStabilizer {U : A.left.Opens} (hU : IsAffineOpen U)
    (he : (η[A]).left (IsLocalRing.closedPoint k) ∈ U)
    (hL : (IdealSheafData.vanishingIdeal
      (⟨(U : Set A.left)ᶜ, U.isOpen.isClosed_compl⟩ : Closeds A.left)).toModule.IsInvertible) :
    Finite (translationStabilizer (IdealSheafData.vanishingIdeal
      (⟨(U : Set A.left)ᶜ, U.isOpen.isClosed_compl⟩ : Closeds A.left)).toModule) := by
  have := IsAbelianVariety.isIntegral A
  let J := IdealSheafData.vanishingIdeal
    (⟨(U : Set A.left)ᶜ, U.isOpen.isClosed_compl⟩ : Closeds A.left)
  let L := J.toModule
  let pt := fun b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A ↦
    b.left (IsLocalRing.closedPoint k)
  let S : Closeds A.left := ⟨closure (pt '' translationStabilizer L), isClosed_closure⟩
  suffices (S : Set A.left).Finite from
    ((this.subset subset_closure).of_finite_image rationalPoint_injective.injOn).to_subtype
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : AlgebraicGeometry.IsNoetherian A.left := {}
  obtain ⟨Bs, hBs, hS⟩ := NoetherianSpace.exists_finset_irreducible S
  suffices h : ∀ B ∈ Bs, (B : Set A.left).Subsingleton by
    rw [hS, Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion]
    exact Bs.finite_toSet.biUnion fun B hB ↦ (h B hB).finite
  intro B hB
  have hBS : (B : Set A.left) ⊆ S := SetLike.coe_subset_coe.2 (hS ▸ Finset.le_sup (f := id) hB)
  let I := IdealSheafData.vanishingIdeal B
  have : AlgebraicGeometry.IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal B
  have hrange : Set.range I.subschemeι = B := by
    rw [I.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
  have : IrreducibleSpace I.subscheme := by
    have : IrreducibleSpace (B : Set A.left) := Subtype.irreducibleSpace (hBs ⟨B, hB⟩)
    let e := I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange)
    refine (irreducibleSpace_def _).2 ?_
    rw [Set.top_eq_univ, ← e.symm.surjective.range_eq, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ e.symm.continuous.continuousOn
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let X' : Over (Spec (CommRingCat.of k)) := Over.mk (I.subschemeι ≫ A.hom)
  have : AlgebraicGeometry.IsIntegral X'.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  have : IsProper X'.hom := inferInstanceAs (IsProper (I.subschemeι ≫ A.hom))
  have : CompactSpace X'.left := QuasiCompact.compactSpace_of_compactSpace X'.hom
  have : JacobsonSpace X'.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) X'.hom
  let ι' : X' ⟶ A := Over.homMk I.subschemeι
  obtain ⟨x₀, -, hx₀⟩ := IsClosed.exists_closed_singleton isClosed_univ
    (Set.univ_nonempty (α := X'.left))
  let point : ∀ x : X'.left, IsClosed ({x} : Set X'.left) →
      (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X') := fun x hx ↦
    Over.homMk (pointOfClosedPoint X'.hom x hx) (pointOfClosedPoint_comp _ _ _)
  have hpoint : ∀ x hx, (point x hx).left (IsLocalRing.closedPoint k) = x := fun x hx ↦
    pointOfClosedPoint_apply X'.hom x hx _
  let a₀ := point x₀ hx₀ ≫ ι'
  let g : X' ⟶ A := ι' * (toUnit X' ≫ a₀⁻¹)
  have hmem : ∀ β : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X',
      β ≫ ι' ∈ translationStabilizer L := fun β ↦
    mem_translationStabilizer_of_mem_closure hL (hBS (hrange.subset ⟨_, rfl⟩))
  have hg : ∀ β : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X',
      β ≫ g = β ≫ ι' * a₀⁻¹ := fun β ↦ by
    rw [MonObj.comp_mul, ← Category.assoc, toUnit_unique (β ≫ toUnit X') (𝟙 _), Category.id_comp]
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  -- the seesaw theorem on `A × X'`
  let P : A ⊗ X' ⟶ A := A ◁ g ≫ μ
  let N : (A ⊗ X').left.Modules := Modules.tensorObj ((Scheme.Modules.pullback P.left).obj L)
    (Scheme.Modules.dual (Modules.tensorObj ((Scheme.Modules.pullback (fst A X').left).obj L)
      ((Scheme.Modules.pullback (snd A X').left).obj
        ((Scheme.Modules.pullback g.left).obj L))))
  have hP : ∀ {T : Over (Spec (CommRingCat.of k))} (u : T ⟶ A) (v : T ⟶ X'),
      lift u v ≫ P = u * (v ≫ g) := fun u v ↦ by
    simp [P, Hom.mul_def, lift_whiskerLeft_assoc]
  have hT : (Modules.tensorObj ((Scheme.Modules.pullback (fst A X').left).obj L)
      ((Scheme.Modules.pullback (snd A X').left).obj
        ((Scheme.Modules.pullback g.left).obj L))).IsInvertible :=
    (hL.pullback _).tensorObj ((hL.pullback _).pullback _)
  -- restrictions of the three pullbacks along a graph
  have hgraph : ∀ {T : Over (Spec (CommRingCat.of k))} (u : T ⟶ A) (v : T ⟶ X'),
      Nonempty ((Scheme.Modules.pullback (lift u v).left).obj N ≅
          SheafOfModules.unit T.left.ringCatSheaf) ↔
        Nonempty ((Scheme.Modules.pullback (u * (v ≫ g)).left).obj L ≅
          Modules.tensorObj ((Scheme.Modules.pullback u.left).obj L)
            ((Scheme.Modules.pullback (v ≫ g).left).obj L)) := fun {T} u v ↦ by
    rw [nonempty_pullback_tensorObj_dual_iso_unit_iff _ (hL.pullback _) hT]
    obtain ⟨e⟩ := nonempty_pullback_tensorObj_iso (lift u v).left (hL.pullback (fst A X').left)
      ((hL.pullback g.left).pullback (snd A X').left)
    let e₁ := (pullbackComp (lift u v).left P.left).app L ≪≫
      (pullbackCongr (show (lift u v).left ≫ P.left = (u * (v ≫ g)).left by
        rw [← Over.comp_left, hP])).app L
    let e₂ := e ≪≫ tensorMapIso
      ((pullbackComp (lift u v).left (fst A X').left).app L ≪≫
        (pullbackCongr (show (lift u v).left ≫ (fst A X').left = u.left by
          rw [← Over.comp_left, lift_fst])).app L)
      ((pullbackComp (lift u v).left (snd A X').left).app _ ≪≫
        (pullbackCongr (show (lift u v).left ≫ (snd A X').left = v.left by
          rw [← Over.comp_left, lift_snd])).app _ ≪≫ (pullbackComp v.left g.left).app L)
    exact ⟨fun ⟨θ⟩ ↦ ⟨e₁.symm ≪≫ θ ≪≫ e₂⟩, fun ⟨θ⟩ ↦ ⟨e₁ ≪≫ θ ≪≫ e₂.symm⟩⟩
  have hconst : ∀ {T : Over (Spec (CommRingCat.of k))}
      (c : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A),
      Nonempty ((Scheme.Modules.pullback (toUnit T ≫ c).left).obj L ≅
        SheafOfModules.unit T.left.ringCatSheaf) := fun {T} c ↦
    hL.nonempty_pullback_iso_unit (toUnit T).left c.left
  obtain ⟨θN⟩ : Nonempty (N ≅ SheafOfModules.unit (A ⊗ X').left.ringCatSheaf) := by
    have H : IsPullback (fst A X').left (snd A X').left A.hom X'.hom :=
      IsPullback.of_hasPullback A.hom X'.hom
    have hN : N.IsInvertible := (hL.pullback _).tensorObj hT.dual
    obtain ⟨τ⟩ := (hgraph (toUnit X' ≫ η) (𝟙 X')).2 (by
      obtain ⟨θ⟩ := hconst (T := X') η[A]
      exact ⟨(pullbackCongr (by rw [Category.id_comp, ← Hom.one_def, _root_.one_mul])).app L ≪≫
        (tensorUnitIso _).symm ≪≫ tensorMapIso θ.symm
          ((pullbackCongr (by rw [Category.id_comp])).app L)⟩)
    refine nonempty_iso_unit_of_forall_slice H _ ?_ hN τ fun b hb j hj₁ hj₂ ↦ ?_
    · rw [← Over.comp_left, lift_snd]; rfl
    let β : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X' := Over.homMk b hb
    obtain rfl : j = (lift (𝟙 A) (toUnit A ≫ β)).left := H.hom_ext
      (by rw [hj₁, ← Over.comp_left, lift_fst]; rfl)
      (by rw [hj₂, ← Over.comp_left, lift_snd]; rfl)
    refine (hgraph _ _).2 ?_
    rw [Category.assoc]
    obtain ⟨θ⟩ := mem_translationStabilizer.1 (show β ≫ g ∈ translationStabilizer L by
      rw [hg]
      exact mul_mem (hmem β) (inv_mem (hmem (point x₀ hx₀))))
    obtain ⟨θ'⟩ := hconst (T := A) (β ≫ g)
    exact ⟨θ ≪≫ (tensorUnitIso L).symm ≪≫ tensorSwap _ _ ≪≫ tensorMapIso
      ((Scheme.Modules.pullbackId A.left).app L).symm θ'.symm⟩
  -- along the antidiagonal
  obtain ⟨θ⟩ := (hgraph g⁻¹ (𝟙 X')).1
    ⟨(Scheme.Modules.pullback _).mapIso θN ≪≫ pullbackUnitIso _⟩
  obtain ⟨θ'⟩ := hconst (T := X') η[A]
  let e : Modules.tensorObj ((Scheme.Modules.pullback g.left).obj L)
      ((Scheme.Modules.pullback (g⁻¹).left).obj L) ≅ structureModule X'.left :=
    tensorSwap _ _ ≪≫ tensorMapIso (Iso.refl _) ((pullbackCongr (by rw [Category.id_comp])).app L)
      ≪≫ θ.symm ≪≫ (pullbackCongr (by rw [Category.id_comp, inv_mul_cancel, ← Hom.one_def])).app L
      ≪≫ θ'
  have h1 : point x₀ hx₀ ≫ g = 1 := by rw [hg, mul_inv_cancel]
  have hgx₀ : g.left x₀ = (η[A]).left (IsLocalRing.closedPoint k) := by
    rw [← hpoint x₀ hx₀, ← Scheme.Hom.comp_apply, ← Over.comp_left, h1]
    simp [Hom.one_def]
  have hg'x₀ : (g⁻¹).left x₀ = (η[A]).left (IsLocalRing.closedPoint k) := by
    rw [← hpoint x₀ hx₀, ← Scheme.Hom.comp_apply, ← Over.comp_left, GrpObj.comp_inv, h1, inv_one]
    simp [Hom.one_def]
  have hJ : (J.support : Set A.left) = (U : Set A.left)ᶜ :=
    IdealSheafData.coe_support_vanishingIdeal _
  have hall := IdealSheafData.apply_eq_of_tensorObj_iso_unit X'.hom hU hJ g.left (g⁻¹).left e
    (hgx₀ ▸ he) (hg'x₀ ▸ he)
  have hclosed : ∀ x : X'.left, IsClosed ({x} : Set X'.left) → x = x₀ := fun x hx ↦ by
    have h2 : point x hx ≫ g = point x₀ hx₀ ≫ g := rationalPoint_injective (by
      simp only [Over.comp_left, Scheme.Hom.comp_apply, hpoint]
      exact hall x)
    rw [hg, hg, mul_left_inj] at h2
    have h3 := congr(($h2).left (IsLocalRing.closedPoint k))
    simp only [Over.comp_left, Scheme.Hom.comp_apply, hpoint] at h3
    exact I.subschemeι.isClosedEmbedding.injective h3
  have huniv : (Set.univ : Set X'.left) = {x₀} := by
    rw [← closure_closedPoints (X := X'.left), ← hx₀.closure_eq]
    congr 1
    exact Set.eq_singleton_iff_unique_mem.2 ⟨hx₀, hclosed⟩
  rw [← hrange, ← Set.image_univ, show (Set.univ : Set I.subscheme) = {x₀} from huniv,
    Set.image_singleton]
  exact Set.subsingleton_singleton

/-- **An abelian variety has a line bundle fixed by only finitely many translations.** -/
theorem IsAbelianVariety.exists_isInvertible_finite_translationStabilizer
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A] :
    ∃ L : A.left.Modules, L.IsInvertible ∧ Finite (translationStabilizer L) := by
  have := IsAbelianVariety.isIntegral A
  have := IsAbelianVariety.smooth A
  obtain ⟨_, ⟨U, hU, rfl⟩, he, -⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((η[A]).left (IsLocalRing.closedPoint k))) isOpen_univ
  have : Nonempty U := ⟨⟨_, he⟩⟩
  have hL := hU.isInvertible_toModule_vanishingIdeal_compl A.hom
  exact ⟨_, hL, finite_translationStabilizer hU he hL⟩

end SatakeTheory.RankOne.AlgebraicGeometry
