import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.LanglandsSatake.Weight.ClosedPieceSequence
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Subsets
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportComparison

/-!
# Extension by zero commutes with the pushforward along a closed immersion

For a closed immersion `g : X ⟶ Y` and a locally closed `Z'` in `Y`, extending by zero from `Z'` the
image of a module is the image of its extension by zero from the preimage of `Z'`, compatibly with
restriction to closed subsets and with their open pieces.

## Main results

* `SatakeTheory.LevelTransfer.exists_pieceComparison`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement TopologicalSpace

noncomputable section

namespace SatakeTheory.LevelTransfer

/-- Identifications of the second and third terms of two families of short exact sequences identify
the first ones. -/
theorem exists_firstIso {C D : Type*} [Category C] [Category D] [Abelian D]
    {A₁ A₂ A₃ B₁ B₂ B₃ : C ⥤ D} {a : A₁ ⟶ A₂} {a' : A₂ ⟶ A₃} {b : B₁ ⟶ B₂} {b' : B₂ ⟶ B₃}
    (ha : ∀ M, ∃ h, (ShortComplex.mk (a.app M) (a'.app M) h).ShortExact)
    (hb : ∀ M, ∃ h, (ShortComplex.mk (b.app M) (b'.app M) h).ShortExact) (θ₂ : A₂ ≅ B₂)
    (θ₃ : A₃ ≅ B₃) (h : θ₂.hom ≫ b' = a' ≫ θ₃.hom) :
    ∃ θ₁ : A₁ ≅ B₁, θ₁.hom ≫ b = a ≫ θ₂.hom := by
  choose ha₀ ha using ha
  choose hb₀ hb using hb
  have hma : ∀ M, Mono (a.app M) := fun M => (ha M).mono_f
  have hmb : ∀ M, Mono (b.app M) := fun M => (hb M).mono_f
  have hM : ∀ M, θ₂.hom.app M ≫ b'.app M = a'.app M ≫ θ₃.hom.app M := fun M =>
    NatTrans.congr_app h M
  have h₁ : ∀ M, (a.app M ≫ θ₂.hom.app M) ≫ b'.app M = 0 := fun M => by
    rw [Category.assoc, hM, reassoc_of% ha₀ M, zero_comp]
  have h₂ : ∀ M, (b.app M ≫ θ₂.inv.app M) ≫ a'.app M = 0 := fun M => by
    rw [← cancel_mono (θ₃.hom.app M), Category.assoc, Category.assoc, ← hM,
      Iso.inv_hom_id_app_assoc, hb₀, zero_comp]
  let f := fun M => (hb M).exact.lift (a.app M ≫ θ₂.hom.app M) (h₁ M)
  let g := fun M => (ha M).exact.lift (b.app M ≫ θ₂.inv.app M) (h₂ M)
  have hf : ∀ M, f M ≫ b.app M = a.app M ≫ θ₂.hom.app M := fun M => (hb M).exact.lift_f _ _
  have hg : ∀ M, g M ≫ a.app M = b.app M ≫ θ₂.inv.app M := fun M => (ha M).exact.lift_f _ _
  refine ⟨NatIso.ofComponents (fun M => ⟨f M, g M, ?_, ?_⟩) fun {M N} φ => ?_, ?_⟩
  · rw [← cancel_mono (a.app M), Category.assoc, hg, reassoc_of% hf M]
    simp
  · rw [← cancel_mono (b.app M), Category.assoc, hf, reassoc_of% hg M]
    simp
  · rw [← cancel_mono (b.app N), Category.assoc, hf, Category.assoc, b.naturality, reassoc_of% hf M]
    simp
  · ext M
    exact hf M

/-- The image of a module under a closed embedding with a bimodule has no stalk where the module has
none. -/
theorem isZero_stalkAb_embeddingImage {X Y : TopCat.{u}} {f : X ⟶ Y}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj)
    (hf : Topology.IsInducing f) (M : SheafOfModules.{u} R') {x : X}
    (h : IsZero ((SheafOfModules.stalkAb R' x).obj M)) :
    IsZero ((SheafOfModules.stalkAb R (f x)).obj (T.embeddingImage.obj M)) := by
  have h0 : IsZero ((T.stalkTensor x).obj
      ((DerivedTensor.moduleStalk R'.obj ((𝟙 X : X ⟶ X) x)).obj M.val)) := by
    refine (IsZero.iff_id_eq_zero _).2 (AddCommGrpCat.hom_ext (T.stalkTensor_ext fun t n => ?_))
    have : Subsingleton ((SheafOfModules.stalkAb R' x).obj M) :=
      AddCommGrpCat.subsingleton_of_isZero h
    have hn : n = 0 := Subsingleton.elim (α := (SheafOfModules.stalkAb R' x).obj M) n 0
    rw [hn, map_zero]
    rfl
  have h1 := h0.of_iso ((T.sheafTensorStalkIso x).app M.val)
  have := AddCommGrpCat.subsingleton_of_isZero h1
  exact @AddCommGrpCat.isZero_of_subsingleton _
    (@Function.Injective.subsingleton _ _ _ (bijective_pushforwardStalk _ hf x).1 this)

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- The image of a module along a closed immersion has no stalk at a point over which the module
has none. -/
theorem isZero_stalkAb_pushforwardDModule (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {y : Y.left} (h : ∀ x, g.left x = y →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M)) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj
      ((pushforwardDModule g).obj M)) := by
  by_cases hy : y ∈ Set.range g.left
  · obtain ⟨x, rfl⟩ := hy
    exact isZero_stalkAb_embeddingImage (transferBimoduleLeft g)
      g.left.isClosedEmbedding.isInducing M (h x rfl)
  · exact ClassicalLanglands.isZero_stalkAb_pushforward _ g.left.isClosedEmbedding.isClosed_range hy

/-- The image of a map is invertible on the stalks over which the map is. -/
theorem isIso_stalkAb_pushforwardDModule_map
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N) {y : Y.left}
    (h : ∀ x, g.left x = y →
      IsIso ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).map f)) :
    IsIso ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).map
      ((pushforwardDModule g).map f)) :=
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g
  isIso_map_of_isZero (pushforwardDModule g ⋙ SheafOfModules.stalkAb _ y) f
    (isZero_stalkAb_pushforwardDModule g _ fun x hx => (isZero_stalk_kernel_cokernel f (h x hx)).1)
    (isZero_stalkAb_pushforwardDModule g _ fun x hx => (isZero_stalk_kernel_cokernel f (h x hx)).2)

variable {Z W : Set X.left} {Z' W' : Set Y.left}

/-- On a closed subset the comparison with its preimage is invertible. -/
theorem isIso_supportComparison (hW : IsClosed W) (hW' : IsClosed W')
    (h : ∀ x, x ∈ W ↔ g.left x ∈ W') :
    IsIso (CupTransfer.supportComparison g hW hW' fun x => (h x).1) := by
  suffices ∀ M, IsIso ((CupTransfer.supportComparison g hW hW' fun x => (h x).1).app M) from
    NatIso.isIso_of_isIso_app _
  intro M
  have := CupTransfer.isIso_restrict_pushforward_extendByZero g hW hW' M fun x => (h x).1
  have := isIso_extendByZero_map hW'.isLocallyClosed
    ((pushforwardDModule g).map (restrictToClosed M hW)) fun y hy =>
      isIso_stalkAb_pushforwardDModule_map g _ fun x hx => by
        have hxW : x ∈ W := (h x).2 (hx ▸ hy)
        have : IsIso ((SheafOfModules.stalkAb _ x).map (restrictToClosed M hW) ≫
            (stalkExtendByZeroIso hW.isLocallyClosed M hxW).hom) := by
          rw [restrictToClosed_stalk hW hxW]
          infer_instance
        exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hW.isLocallyClosed M hxW).hom
  dsimp only [CupTransfer.supportComparison, CupTransfer.comparison, CupTransfer.restrictionTo]
  infer_instance

/-- **Extension by zero from a piece of a closed subset commutes with the pushforward**, as does
that from the closed subset, compatibly with restriction and with the map between the two. -/
theorem exists_pieceComparison (hZ : IsLocallyClosed Z) (hZ' : IsLocallyClosed Z')
    (hW : IsClosed W) (hW' : IsClosed W') (hopen : IsClosed (W \ Z)) (hopen' : IsClosed (W' \ Z'))
    (hsub : Z' ⊆ W') (hZZ' : ∀ x, x ∈ Z ↔ g.left x ∈ Z') (hWW' : ∀ x, x ∈ W ↔ g.left x ∈ W') :
    ∃ (θ : pushforwardDModule g ⋙ extendByZero (R := differentialOperatorSheaf Y) hZ' ≅
        extendByZero (R := differentialOperatorSheaf X) hZ ⋙ pushforwardDModule g)
      (θ' : pushforwardDModule g ⋙
          extendByZero (R := differentialOperatorSheaf Y) hW'.isLocallyClosed ≅
        extendByZero (R := differentialOperatorSheaf X) hW.isLocallyClosed ⋙ pushforwardDModule g),
      (∀ M, (pushforwardDModule g).map (restrictToClosed M hW) =
        restrictToClosed ((pushforwardDModule g).obj M) hW' ≫ θ'.hom.app M) ∧
      ∀ M, θ.hom.app M ≫ (pushforwardDModule g).map ((extendByZeroOpen hZ hW hopen).app M) =
        (extendByZeroOpen hZ' hW' hopen').app ((pushforwardDModule g).obj M) ≫ θ'.hom.app M := by
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g
  have hsubX : Z ⊆ W := fun x hx => (hWW' x).2 (hsub ((hZZ' x).1 hx))
  have hBB' : ∀ x, x ∈ W \ Z ↔ g.left x ∈ W' \ Z' := fun x =>
    and_congr (hWW' x) (not_congr (hZZ' x))
  have := isIso_supportComparison g hW hW' hWW'
  have := isIso_supportComparison g hopen hopen' hBB'
  let η := extendByZeroTrans (R := differentialOperatorSheaf X) hW.isLocallyClosed
    hopen.isLocallyClosed (LanglandsSatake.coborder_subset_of_isClosed X hW hopen)
    (closure_mono Set.sdiff_subset)
  let η' := extendByZeroTrans (R := differentialOperatorSheaf Y) hW'.isLocallyClosed
    hopen'.isLocallyClosed (LanglandsSatake.coborder_subset_of_isClosed Y hW' hopen')
    (closure_mono Set.sdiff_subset)
  have hS := fun M : SheafOfModules.{u} (differentialOperatorSheaf X) =>
    shortExact_of_isCanonical (f := (extendByZeroOpen hZ hW hopen).app M) (g := η.app M)
      (isCanonical_extendByZeroOpen hZ hW hopen) (isCanonical_extendByZeroTrans _ _)
      Set.disjoint_sdiff_right (Set.union_sdiff_cancel hsubX)
  have hS' := fun M : SheafOfModules.{u} (differentialOperatorSheaf Y) =>
    shortExact_of_isCanonical (f := (extendByZeroOpen hZ' hW' hopen').app M) (g := η'.app M)
      (isCanonical_extendByZeroOpen hZ' hW' hopen') (isCanonical_extendByZeroTrans _ _)
      Set.disjoint_sdiff_right (Set.union_sdiff_cancel hsub)
  obtain ⟨θ, hθ⟩ := exists_firstIso
    (a := (pushforwardDModule g).whiskerLeft (extendByZeroOpen hZ' hW' hopen'))
    (a' := (pushforwardDModule g).whiskerLeft η')
    (b := Functor.whiskerRight (extendByZeroOpen hZ hW hopen) (pushforwardDModule g))
    (b' := Functor.whiskerRight η (pushforwardDModule g))
    (fun M => ⟨_, hS' _⟩) (fun M => ⟨_, (hS M).map_of_exact (pushforwardDModule g)⟩)
    (asIso (CupTransfer.supportComparison g hW hW' fun x => (hWW' x).1))
    (asIso (CupTransfer.supportComparison g hopen hopen' fun x => (hBB' x).1))
    (NatTrans.ext (funext (CupTransfer.supportComparison_comp g hW hopen hW' hopen'
      (fun x => (hWW' x).1) (fun x => (hBB' x).1) Set.sdiff_subset Set.sdiff_subset η η'
      (fun M => isCanonical_extendByZeroTrans _ _) fun M => isCanonical_extendByZeroTrans _ _)))
  exact ⟨θ, _, CupTransfer.map_restrictToClosed_eq g hW hW' fun x => (hWW' x).1,
    fun M => NatTrans.congr_app hθ M⟩

end SatakeTheory.LevelTransfer

end
