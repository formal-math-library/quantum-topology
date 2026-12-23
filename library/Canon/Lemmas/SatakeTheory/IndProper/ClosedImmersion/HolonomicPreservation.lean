import Canon.ClassicalLanglands.DModule.ComponentShift
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.Devissage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RightComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.SupportedModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImagePreservation
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.CategoryTheory.ObjectPropertyHEq
import Canon.Lemmas.CategoryTheory.ObjectPropertyRestrict
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.TransferData

/-!
# Inverse images along closed immersions preserve holonomic cohomology

A holonomic module supported on a closed smooth subscheme is the direct image of a holonomic one.
Hence `g^!` and `Lg^*` keep bounded complexes with holonomic cohomology along a closed immersion
`g`, given that `g^!` is the derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)`.

## Main results

* `SatakeTheory.ClosedImmersion.essImage_embeddingImage_of_isHolonomicDModule`
* `SatakeTheory.ClosedImmersion.holonomicComplexes_derivedInverseImage_of_rightComparison`
-/

noncomputable section

universe w w' w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SheafOfModules Pretriangulated

namespace SatakeTheory.ClosedImmersion

section

open RelativeBimodule

variable {Z W : Scheme.{u}} (g : Z ⟶ W)
  {S R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (θ : W.ringCatSheaf ⟶ ((Opens.map g.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology W) (Opens.grothendieckTopology Z)).obj S)
  {T : RelativeBimodule (𝟙 Z.toTopCat) S.obj R.obj} (c : Z.ringCatSheaf ⟶ R)
  (L : SheafOfModules.{u} R) {W' : W.Opens} (hW : IsCompact (g ⁻¹ᵁ W' : Set Z))
  (hπ : Function.Surjective (g.app W')) {ι : Type u}
  {e : ι → T.carrier.obj (op (g ⁻¹ᵁ W'))} (he : T.IsFreeBelow e) (a₀ : ι)
  (hfun : ∀ b : Γ(W, W'), leftScalar g θ b • e a₀ =
    T.act (selfNhds (g ⁻¹ᵁ W')).2 (MulOpposite.op (rightScalar c (g.app W' b))) (e a₀))

include hfun in
/-- Powers of a function move to the right on restrictions of the distinguished member of the
frame. -/
lemma leftScalar_pow_smul_scatter_single {W'' : W.Opens} (h : W'' ≤ W') (b : Γ(W, W')) (n : ℕ)
    (m : L.val.obj (op (g ⁻¹ᵁ W''))) :
    leftScalar g θ (W.presheaf.map (homOfLE h).op b) ^ n •
        T.scatter e L.val (homOfLE (g.preimage_mono h)) (Finsupp.single a₀ m) =
      T.scatter e L.val (homOfLE (g.preimage_mono h)) (Finsupp.single a₀
        (rightScalar c (Z.presheaf.map (homOfLE (g.preimage_mono h)).op (g.app W' b ^ n)) • m))
          := by
  have he₀ : leftScalar g θ b ^ n • e a₀ =
      T.act (selfNhds (g ⁻¹ᵁ W')).2 (MulOpposite.op (rightScalar c (g.app W' b ^ n))) (e a₀) := by
    rw [← map_pow, hfun, map_pow]
  rw [scatter_single, scatter_single, smul_tmul, ← map_leftScalar g θ h b, ← map_pow, ← res_smul,
    he₀, res_act, ← map_rightScalar c (g.preimage_mono h) (g.app W' b ^ n),
    ← T.act_map_right (homOfLE (g.preimage_mono h)) (selfNhds _).2]
  exact T.act_tmul (selfNhds _) _ _ m

include hW hπ he hfun in
/-- **A module is localizing where its direct image is.** -/
theorem isLocalizingOn_of_pushforward_sheafTensor
    (hM : Scheme.Modules.IsLocalizingOn
      ((SheafOfModules.pushforward.{u} θ).obj (T.sheafTensorOnSheaves.obj L)) W') :
    Scheme.Modules.IsLocalizingOn ((toModules c).obj L) (g ⁻¹ᵁ W') := by
  classical
  refine ⟨fun f (m : L.val.obj (op (Z.basicOpen f))) => ?_,
    fun f (m : L.val.obj (op (g ⁻¹ᵁ W'))) hm => ?_⟩
  all_goals
    obtain ⟨b, rfl⟩ := hπ f
    let i : g ⁻¹ᵁ W.basicOpen b ⟶ g ⁻¹ᵁ W' := homOfLE (g.preimage_mono (W.basicOpen_le b))
  · let m' : L.val.obj (op (g ⁻¹ᵁ W.basicOpen b)) :=
      L.val.map (eqToHom (Scheme.preimage_basicOpen g b)).op m
    obtain ⟨n, t, ht⟩ := hM.exists_lift b
      (T.tensorSection L _ (T.scatter e L.val i (Finsupp.single a₀ m')))
    obtain ⟨x, rfl⟩ := (he.bijective_tensorSection L hW (𝟙 _)).2 t
    obtain ⟨d, rfl⟩ := (he.bijective_scatter L.val (𝟙 _)).2 x
    refine ⟨n, d a₀, ?_⟩
    have h1 : T.restrict i (T.scatter e L.val (𝟙 _) d) = T.scatter e L.val i
        (Finsupp.single a₀ (rightScalar c (Z.presheaf.map i.op (g.app W' b ^ n)) • m')) := by
      rw [← leftScalar_pow_smul_scatter_single g θ c L a₀ hfun (W.basicOpen_le b) b n m']
      refine he.injective_tensorSection L i ?_
      refine ((T.map_tensorSection L i _).symm.trans ht).trans ?_
      rw [map_smul]
      exact congrArg (fun r : S.obj.obj (op (g ⁻¹ᵁ W.basicOpen b)) =>
          r • T.tensorSection L _ (T.scatter e L.val i (Finsupp.single a₀ m')))
        (map_pow (leftScalar g θ) _ n)
    rw [restrict_scatter] at h1
    have h2 := DFunLike.congr_fun ((he.bijective_scatter L.val _).1 h1) a₀
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Finsupp.single_eq_same] at h2
    let j : Z.basicOpen (g.app W' b) ⟶ g ⁻¹ᵁ W.basicOpen b :=
      eqToHom (Scheme.preimage_basicOpen g b).symm
    have h3 := congrArg (L.val.map j.op) h2
    have hm : L.val.map j.op m' = m :=
      (ConcreteCategory.congr_hom (L.val.presheaf.map_comp
        (eqToHom (Scheme.preimage_basicOpen g b)).op j.op) m).symm.trans
        (ConcreteCategory.congr_hom (L.val.presheaf.map_id _) m)
    refine ((ConcreteCategory.congr_hom (L.val.presheaf.map_comp i.op j.op) (d a₀)).trans
      h3).trans ?_
    refine ((L.val.map_smul j.op _ m').trans (congrArg (_ • ·) hm)).trans ?_
    refine congrArg (fun r => r • m) ((map_rightScalar c j.le _).trans
      (congrArg (rightScalar c) ?_))
    exact (ConcreteCategory.congr_hom (Z.presheaf.map_comp i.op j.op) (g.app W' b ^ n)).symm.trans
      (map_pow _ _ n)
  · have h1 : T.restrict i (T.scatter e L.val (𝟙 _) (Finsupp.single a₀ m)) = 0 := by
      have hres : L.val.map i.op m = 0 := by
        have h := congrArg (L.val.map (eqToHom (Scheme.preimage_basicOpen g b)).op) hm
        exact (ConcreteCategory.congr_hom (L.val.presheaf.map_comp
          (homOfLE (Z.basicOpen_le (g.app W' b))).op
          (eqToHom (Scheme.preimage_basicOpen g b)).op) m).trans (h.trans (map_zero _))
      rw [restrict_scatter, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        show restrictHom L.val i m = 0 from hres, Finsupp.single_zero, map_zero]
    obtain ⟨n, hn⟩ := hM.exists_torsion b
      (T.tensorSection L _ (T.scatter e L.val (𝟙 _) (Finsupp.single a₀ m)))
      ((T.map_tensorSection L i _).trans ((congrArg _ h1).trans (map_zero _)))
    refine ⟨n, ?_⟩
    have he₀ : leftScalar g θ (b ^ n) • e a₀ = T.act (selfNhds (g ⁻¹ᵁ W')).2
        (MulOpposite.op (rightScalar c (g.app W' b ^ n))) (e a₀) := by
      rw [hfun, map_pow]
    have h2 : T.scatter e L.val (𝟙 _) (Finsupp.single a₀ (rightScalar c (g.app W' b ^ n) • m)) =
        leftScalar g θ (b ^ n) • T.scatter e L.val (𝟙 _) (Finsupp.single a₀ m) := by
      rw [scatter_single, scatter_single, res_id, smul_tmul, he₀]
      exact (T.act_tmul (selfNhds _) _ (e a₀) m).symm
    have h3 : T.tensorSection L _ (T.scatter e L.val (𝟙 _)
        (Finsupp.single a₀ (rightScalar c (g.app W' b ^ n) • m))) = 0 := by
      rw [h2, map_smul]
      exact hn
    have h4 := (he.bijective_scatter L.val (𝟙 _)).1
      ((he.injective_tensorSection L (𝟙 _) (h3.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact Finsupp.single_eq_zero.1 h4

end

section

open RelativeBimodule

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth X.hom] (j : Z ⟶ X) [IsImmersion j.left]
  (L : SheafOfModules.{u} (differentialOperatorSheaf Z))

/-- **A D-module whose direct image along a closed immersion is quasi-coherent is
quasi-coherent.** -/
theorem isQuasicoherentDModule_of_pushforwardModules (hclosed : ⊤ ≤ j.left.coborderRange)
    (hM : isQuasicoherentDModule X
      ((pushforwardModules j).obj ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L))) :
    isQuasicoherentDModule Z L := by
  have key : ∀ z : Z.left, ∃ V : Z.left.Opens, z ∈ V ∧ IsAffineOpen V ∧
      Scheme.Modules.IsLocalizingOn ((forgetAction Z).obj L) V := fun z => by
    obtain ⟨U, hU, hzU, hUle, hbot | ⟨hV, hπ, r, d, c, hker⟩⟩ :=
      exists_adapted_affineOpen j hclosed (x := j.left z) trivial
    · exact absurd (show z ∈ j.left ⁻¹ᵁ U from hzU) (hbot ▸ id)
    obtain ⟨-, ι, e, a₀, he, -, hfun, -⟩ :=
      exists_isFreeBelow_transferBimoduleLeft j hU (hUle.trans hclosed) c hker
    have : ((SheafOfModules.pushforward.{u}
      (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward j)).obj
        ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L)).IsQuasicoherent := hM
    refine ⟨_, hzU, hV, isLocalizingOn_of_pushforward_sheafTensor j.left
      (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward j)
      (structureToDifferentialOperatorSheaf Z) L hV.isCompact ?_ he a₀ ?_
      (@Scheme.Modules.isLocalizingOn_of_isAffineOpen _ _ _ hU this)⟩
    · exact fun x => (hπ x).imp fun a ha => (preimageSections_apply j U a).symm.trans ha
    · exact fun b => (hfun b).trans (congrArg (fun y => rightAction j (transferBimoduleLeft j)
        (mulOn Z (j.left ⁻¹ᵁ U) y) (e a₀)) (preimageSections_apply j U b))
  choose V hzV hV hloc using key
  exact Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ V hV
    (eq_top_iff.2 fun z _ => Opens.mem_iSup.2 ⟨z, hzV z⟩) hloc

end

section

variable {k : Type u} [Field k] [CharZero k] {Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth Y.hom] (g : Z ⟶ Y) [IsClosedImmersion g.left]

omit [CharZero k] [Smooth Z.hom] [Smooth Y.hom] in
/-- A closed immersion has no boundary. -/
theorem top_le_coborderRange_of_isClosedImmersion : ⊤ ≤ g.left.coborderRange := fun y _ =>
  (coborder_eq_univ_iff.2 g.left.isClosedEmbedding.isClosed_range).ge (Set.mem_univ y)

/-- **A holonomic module which is a direct image is the direct image of a holonomic module.** -/
theorem exists_isHolonomic_iso_embeddingImage
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)
    (he : (transferBimoduleLeft g).embeddingImage.essImage M) :
    ∃ N : SheafOfModules.{u} (differentialOperatorSheaf Z), IsHolonomicDModule N ∧
      Nonempty ((transferBimoduleLeft g).embeddingImage.obj N ≅ M) := by
  obtain ⟨N, ⟨e⟩⟩ := he
  have hclosed := top_le_coborderRange_of_isClosedImmersion g
  have h : IsHolonomicDModule
      ((pushforwardModules g).obj ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N)) :=
    (IsHolonomicDModule (X := Y)).prop_of_iso e.symm hM
  have hqc : isQuasicoherentDModule Y
      ((pushforwardModules g).obj ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N)) :=
    (isHolonomicDModule_iff.1 h).1.1
  refine ⟨N, (isHolonomicDModule_iff_of_isGeneratedAlong g hclosed hqc
    (isQuasicoherentDModule_of_pushforwardModules g N hclosed hqc)
    (fun U hU => subsingleton_pushforward_of_preimage_eq_bot g (operatorsToPushforward g) _ hU)
    fun U hU hV r d c hker => isGeneratedAlong_pushforwardModules g N hU hV
      (le_top.trans hclosed) c hker).1 h, ⟨e⟩⟩

end

section

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (g : X ⟶ Y) [IsClosedImmersion g.left]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

/-- **The derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)` keeps bounded complexes with holonomic
cohomology**, given that `D_{Y←X}` is flat from the right, in the situation of Kashiwara's unit,
with tensor products killed by equations of `X`, and that holonomic modules supported on `X` are
direct images. -/
theorem holonomicComplexes_kInjectiveDerived_embeddingRestriction
    (hflat : (transferBimoduleLeft g).IsStalkFlat)
    (hdata : IsKashiwaraNear (transferBimoduleLeft g))
    (hT : ∀ N, IsAnnihilated ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N))
    (hess : ∀ M, IsHolonomicDModule M → (∀ y, y ∉ Set.range g.left.base →
        IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj M)) →
      (transferBimoduleLeft g).embeddingImage.essImage M)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicComplexes Y N) :
    holonomicComplexes X ((DerivedCategory.kInjectiveDerived
      (transferBimoduleLeft g).embeddingRestriction).obj N) := by
  have hf : Topology.IsClosedEmbedding g.left.base := g.left.isClosedEmbedding
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  have : CompactSpace Y.left := compactSpace_of_quasiCompact (X := Y)
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsNoetherian Y.left := ⟨⟩
  have : Y.left.IsSeparated := ⟨by
    rw [terminal.hom_ext (terminal.from Y.left) (Y.hom ≫ terminal.from _)]; infer_instance⟩
  let D : Y.left.Opens := ⟨(Set.range g.left.base)ᶜ, hf.isClosed_range.isOpen_compl⟩
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf Y)))
  let P : ObjectProperty (SheafOfModules.{u}
      (J := Opens.grothendieckTopology X.left.toTopCat) (differentialOperatorSheaf X)) :=
    IsHolonomicDModule (X := X)
  have : P.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_isHolonomicDModule
  have : P.ContainsZero := containsZero_isHolonomicDModule
  have : P.IsClosedUnderKernels := isClosedUnderKernels_isHolonomicDModule
  have : P.IsClosedUnderCokernels := isClosedUnderCokernels_isHolonomicDModule
  have : P.IsClosedUnderExtensions := isClosedUnderExtensions_isHolonomicDModule
  have h := boundedHomologyIn_kInjectiveDerived_embeddingRestriction
    (X := X.left.toTopCat) (R := differentialOperatorSheaf Y) (R' := differentialOperatorSheaf X)
    (f := g.left.base)
    (transferBimoduleLeft g) hf hT hflat hdata (D := D) rfl
    (IsHolonomicDModule (X := Y)) P
    (fun J adj _ _ _ _ hΔ hN => boundedHomologyIn_of_distTriang_unit D adj
      (NoetherianSpace.isCompact _) hΔ hN)
    (fun M hM hsupp => exists_isHolonomic_iso_embeddingImage g hM (hess M hM hsupp)) hN
  exact ObjectProperty.prop_obj_of_heq h rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end

section

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- A quasi-coherent D-module with vanishing stalks off a closed smooth subscheme is a direct
image from it. -/
theorem essImage_embeddingImage_of_isQuasicoherentDModule
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule Y M)
    (hsupp : ∀ y, y ∉ Set.range g.left.base →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj M)) :
    (transferBimoduleLeft g).embeddingImage.essImage M := by
  refine RelativeBimodule.essImage_embeddingImage_of_presented
    (R := differentialOperatorSheaf Y) (R' := differentialOperatorSheaf X) (f := g.left.base)
    (transferBimoduleLeft g) g.left.isClosedEmbedding
    (isAnnihilated_sheafTensor_transferBimoduleLeft g) hsupp fun x => ?_
  obtain ⟨U, -, hx, d, h, e, D, hP⟩ := exists_isEquationPresentation g x
  exact ⟨_, hx, e, U, le_rfl, d, fun l => mulOn Y U (h l), D, ratGerms g U, hP.isPresentedBy,
    fun i l => (Commute.all (h i) (h l)).map (mulOn Y U), hP.commute, hP.dual, hP.torsion,
    hP.spans, hP.free, exists_iterate_stalkSMul_mulOn_eq_zero
      hM h _ fun l z hz => hsupp z fun ⟨w, hw⟩ =>
        hP.notMem_basicOpen l w (hw ▸ Y.left.basicOpen_le (h l) hz) (hw ▸ hz)⟩

end

section

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (g : X ⟶ Y) [IsClosedImmersion g.left]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

omit [QuasiCompact X.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint] in
/-- **A holonomic module supported on a closed smooth subscheme is a direct image from it.** -/
theorem essImage_embeddingImage_of_isHolonomicDModule
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)
    (hsupp : ∀ y, y ∉ Set.range g.left.base →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj M)) :
    (transferBimoduleLeft g).embeddingImage.essImage M :=
  essImage_embeddingImage_of_isQuasicoherentDModule g (isHolonomicDModule_iff.1 hM).1.1 hsupp

variable (hR : Nonempty ((holonomicComplexes Y).ι ⋙
      DerivedCategory.kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction ≅
    (holonomicComplexes Y).ι ⋙ shriekPullback g))

include hR

/-- `g^!` keeps bounded complexes with holonomic cohomology, given its description as the right
adjoint of the direct image. -/
theorem holonomicComplexes_shriekPullback_of_rightComparison
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicComplexes Y N) : holonomicComplexes X ((shriekPullback g).obj N) := by
  have : (holonomicComplexes X).IsClosedUnderIsomorphisms :=
    inferInstanceAs (DerivedCategory.boundedHomologyIn
      (IsHolonomicDModule (X := X))).IsClosedUnderIsomorphisms
  exact ObjectProperty.prop_obj_of_nonempty_iso hR hN
    (holonomicComplexes_kInjectiveDerived_embeddingRestriction g
      (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
      (isKashiwaraNear_transferBimoduleLeft g) (isAnnihilated_sheafTensor_transferBimoduleLeft g)
      (fun _ h hs => essImage_embeddingImage_of_isHolonomicDModule g h hs) hN)
    rfl HEq.rfl HEq.rfl HEq.rfl

/-- **`Lg^*` keeps bounded complexes with holonomic cohomology**, for a closed immersion. -/
theorem holonomicComplexes_derivedInverseImage_of_rightComparison
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicComplexes Y N) : holonomicComplexes X ((derivedInverseImage g).obj N) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact (X := X)
  have : CompactSpace X.left.toTopCat := compactSpace_of_quasiCompact (X := X)
  let (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus g p) (differentialOperatorSheaf X)))
  let hdisj := pairwise_disjoint_dimensionPairLocus g
  let hcov := iSup_dimensionPairLocus g
  let d : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) - p.2
  have h := holonomicComplexes_componentShift hdisj hcov (-d)
    (holonomicComplexes_shriekPullback_of_rightComparison g hR hN)
  refine (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).prop_of_iso
    (((componentShiftAddIso hdisj hcov d (-d) ≪≫
      componentShiftCongr hdisj hcov (fun p _ => add_neg_cancel (d p)) ≪≫
      componentShiftZeroIso hdisj hcov).app ((derivedInverseImage g).obj N))) h

end

end SatakeTheory.ClosedImmersion

end
