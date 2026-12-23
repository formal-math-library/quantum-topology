import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImage
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.LanglandsSatake.Exact.Amplitude
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.FreePointCostalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.GenericFreeStalk

/-!
# Cohomology vanishing near the generic point from costalks

On an irreducible smooth variety of dimension `n` a holonomic complex with costalks in degrees at
least `c` at a dense set of rational points has no cohomology in degrees below `c - n` on some
non-empty open, and so its restriction there is in degrees at least `c - n`.

## Main results

* `LanglandsSatake.exists_open_subsingleton_stalk_homology`
* `LanglandsSatake.isGE_pull_of_subsingleton_stalk`
-/

noncomputable section

universe w w' v' u' u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry TopologicalSpace

open ClassicalLanglands ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakePackage.DerivedCategory

variable {C : Type u'} [Category.{v'} C] [Abelian C] [HasDerivedCategory.{w'} C]

/-- The truncations of an object at `q` with their cohomology. -/
theorem exists_triangle_le_gt (X : DerivedCategory C) (q : ℤ) :
    ∃ T ∈ distTriang (DerivedCategory C), T.obj₂ = X ∧ T.obj₁.IsLE q ∧ T.obj₃.IsGE (q + 1) ∧
      (∀ i, i ≤ q → Nonempty ((homologyFunctor C i).obj T.obj₁ ≅ (homologyFunctor C i).obj X)) ∧
      ∀ i, q + 1 ≤ i →
        Nonempty ((homologyFunctor C i).obj T.obj₃ ≅ (homologyFunctor C i).obj X) := by
  let T := (TStructure.t.triangleLTGE (q + 1)).obj X
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished (q + 1) X
  have h₁ : T.obj₁.IsLE (q + 1 - 1) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT (q + 1)).obj X) (q + 1 - 1))
  have h₃ : T.obj₃.IsGE (q + 1) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (q + 1)).obj X) (q + 1))
  refine ⟨T, hT, rfl, by rwa [show q + 1 - 1 = q by omega] at h₁, h₃, fun i hi => ?_,
    fun i hi => ?_⟩
  · have : Mono ((homologyFunctor C i).map T.mor₁) :=
      (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by omega)).2
        ((isZero_of_isGE T.obj₃ (q + 1) (i - 1) (by omega)).eq_of_src _ _)
    have : Epi ((homologyFunctor C i).map T.mor₁) :=
      (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
        ((isZero_of_isGE T.obj₃ (q + 1) i (by omega)).eq_of_tgt _ _)
    exact ⟨@asIso _ _ _ _ _ (isIso_of_mono_of_epi ((homologyFunctor C i).map T.mor₁))⟩
  · have : Mono ((homologyFunctor C i).map T.mor₂) :=
      (HomologySequence.mono_homologyMap_mor₂_iff T hT i).2
        ((isZero_of_isLE T.obj₁ (q + 1 - 1) i (by omega)).eq_of_src _ _)
    have : Epi ((homologyFunctor C i).map T.mor₂) :=
      (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).2
        ((isZero_of_isLE T.obj₁ (q + 1 - 1) (i + 1) (by omega)).eq_of_tgt _ _)
    exact ⟨(@asIso _ _ _ _ _ (isIso_of_mono_of_epi ((homologyFunctor C i).map T.mor₂))).symm⟩

/-- An object with zero cohomology is zero. -/
theorem isZero_of_forall_homology (X : DerivedCategory C)
    (h : ∀ i, IsZero ((homologyFunctor C i).obj X)) : IsZero X :=
  haveI : X.IsLE (-1) := (isLE_iff X (-1)).2 fun i _ => h i
  haveI : X.IsGE 0 := (isGE_iff X 0).2 fun i _ => h i
  TStructure.t.isZero X (-1) 0 (by omega)

end SatakePackage.DerivedCategory

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- A module with zero stalk at a rational point has zero inverse image there. -/
theorem isZero_derivedInverseImage_point_of_subsingleton
    (h : ∀ z, Subsingleton (StalkModule X M (p.left z))) :
    IsZero ((derivedInverseImage p).obj ((singleFunctor _ 0).obj M)) := by
  refine DerivedCategory.isZero_of_forall_homology _ fun i => ?_
  by_cases hi0 : i = 0
  · subst hi0
    refine IsZero.of_iso (SheafOfModules.isZero_of_stalkAb _ fun z => ?_)
      (((transferBimodule p).derivedTensorSingleHomologyIso (constantsHom X)).app M)
    refine IsZero.of_iso ?_ (((transferBimodule p).sheafTensorStalkIso z).app
      ((SheafOfModules.forget _).obj M))
    have := h z
    exact ((transferBimodule p).stalkTensor z).map_isZero
      (@ModuleCat.isZero_of_subsingleton _ _
        ((DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj (p.left z)).obj
          ((SheafOfModules.forget _).obj M)) this)
  · refine isZero_homology_derivedInverseImage_point_of_free p M (fun z => ?_) hi0
    let := (Module.compHom _ (stalkCoeff X (p.left z)) :
      Module (X.left.presheaf.stalk (p.left z)) (StalkModule X M (p.left z)))
    have := h z
    exact Module.Free.of_subsingleton _ _

end

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- At a rational point of a variety of dimension `n` the dimensions are `0` and `n`. -/
theorem top_le_dimensionPairLocus_point {S : SmoothVariety k} {n : ℕ}
    (hn : ⊤ ≤ dimensionLocus S.obj n) (x : point ⟶ S) :
    ⊤ ≤ dimensionPairLocus x.hom (0, n) := by
  have : SmoothOfRelativeDimension 0 (point (k := k)).obj.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  exact fun z _ => ⟨(dimensionLocus_eq_top_of_smoothOfRelativeDimension 0).ge trivial,
    hn (trivial : x.hom.left z ∈ (⊤ : S.obj.left.Opens))⟩

omit [IsAlgClosed k] in
/-- **Vanishing of cohomology near the generic point from costalks on a dense set.** -/
theorem exists_open_subsingleton_stalk_homology (P : HolonomicPreservation.{w} k)
    {S : SmoothVariety k} [IrreducibleSpace S.obj.left] {n : ℕ}
    (hn : ⊤ ≤ dimensionLocus S.obj n) (N : Hol.{w} S) (c : ℤ)
    (hc : ∀ V : S.obj.left.Opens, (V : Set S.obj.left).Nonempty →
      ∃ x : point ⟶ S, pointImage x ∈ V ∧ ((P.holPull x).obj N).obj.IsGE c) :
    ∃ V : S.obj.left.Opens, (V : Set S.obj.left).Nonempty ∧ ∀ q, q < c - n → ∀ z ∈ V,
      Subsingleton (StalkModule S.obj ((homologyFunctor _ q).obj N.obj) z) := by
  classical
  obtain ⟨N, hN⟩ := N
  obtain ⟨⟨⟨lo, hlo⟩, ⟨b, hb⟩⟩, hH⟩ := hN
  choose V hVne hVfree hVdich using fun q => exists_open_forall_free_stalk (hH q)
  obtain ⟨W, hWne, hW⟩ : ∃ W : S.obj.left.Opens, (W : Set S.obj.left).Nonempty ∧
      ∀ q ∈ Finset.Icc lo b, W ≤ V q := by
    induction Finset.Icc lo b using Finset.induction_on with
    | empty => exact ⟨⊤, ⟨Classical.arbitrary S.obj.left, trivial⟩, fun q hq => by simp at hq⟩
    | insert a s _ ih =>
      obtain ⟨W, hWne, hW⟩ := ih
      refine ⟨W ⊓ V a, nonempty_preirreducible_inter W.isOpen (V a).isOpen hWne (hVne a),
        fun q hq => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact inf_le_right
      · exact inf_le_left.trans (hW q hq)
  have hout : ∀ q, q ∉ Finset.Icc lo b →
      ∀ z, Subsingleton (StalkModule S.obj ((homologyFunctor _ q).obj N) z) := fun q hq z => by
    have h0 : IsZero ((homologyFunctor _ q).obj N) := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
      exact hq.elim (fun h => isZero_of_isGE N lo q h) fun h => isZero_of_isLE N b q h
    exact AddCommGrpCat.subsingleton_of_isZero ((SheafOfModules.stalkAb _ z).map_isZero h0)
  have hfree : ∀ q, ∀ z ∈ W, letI := (Module.compHom _ (stalkCoeff S.obj z) :
      Module (S.obj.left.presheaf.stalk z) (StalkModule S.obj ((homologyFunctor _ q).obj N) z))
      Module.Free (S.obj.left.presheaf.stalk z)
        (StalkModule S.obj ((homologyFunctor _ q).obj N) z) := fun q z hz => by
    let := (Module.compHom _ (stalkCoeff S.obj z) :
      Module (S.obj.left.presheaf.stalk z) (StalkModule S.obj ((homologyFunctor _ q).obj N) z))
    by_cases hq : q ∈ Finset.Icc lo b
    · exact (hVfree q z (hW q hq hz)).1
    · have := hout q hq z
      exact Module.Free.of_subsingleton _ _
  refine ⟨W, hWne, fun q hqc z hz => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q < lo + m := ⟨(q + 1 - lo).toNat, by omega⟩
  induction m generalizing q z with
  | zero => exact hout q (by rw [Finset.mem_Icc]; omega) z
  | succ m ih =>
    by_cases hqI : q ∈ Finset.Icc lo b
    swap
    · exact hout q hqI z
    rcases hVdich q with hz' | hnt
    · exact hz' z (hW q hqI hz)
    exfalso
    obtain ⟨x, hxW, hx⟩ := hc W hWne
    have hxz : ∀ z' : (point (k := k)).obj.left, toSchemeHom x z' ∈ W := fun z' =>
      Subsingleton.elim default z' ▸ hxW
    let F := derivedInverseImage x.hom
    let S₀ : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf S.obj)) := fun M =>
      IsZero (F.obj ((singleFunctor _ 0).obj M))
    let S₁ : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf S.obj)) := fun M =>
      (F.obj ((singleFunctor _ 0).obj M)).IsGE 0
    have : S₀.IsClosedUnderIsomorphisms :=
      ⟨fun e h => IsZero.of_iso h (F.mapIso ((singleFunctor _ 0).mapIso e)).symm⟩
    have : S₁.IsClosedUnderIsomorphisms :=
      ⟨fun e h => @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
        (F.mapIso ((singleFunctor _ 0).mapIso e)) 0 h⟩
    have h₁ : ∀ i, S₁ ((homologyFunctor _ i).obj N) := fun i => (isGE_iff _ _).2 fun j hj =>
      isZero_homology_derivedInverseImage_point_of_free x.hom _
        (fun z' => hfree i _ (hxz z')) hj.ne
    have h₀ : ∀ i, i < q → S₀ ((homologyFunctor _ i).obj N) := fun i hi =>
      isZero_derivedInverseImage_point_of_subsingleton x.hom _ fun z' =>
        ih i (by omega) _ (hxz z') (by omega)
    have hzero : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf S.obj), IsZero M → S₁ M :=
      fun M hM => (isGE_iff _ _).2 fun j _ => (homologyFunctor _ j).map_isZero
        (F.map_isZero ((singleFunctor _ 0).map_isZero hM))
    -- the bound at `x`
    have hFN : (F.obj N).IsGE (q + 1) := by
      have e := (shriekPullbackShiftIso x.hom (top_le_dimensionPairLocus_point hn x)).app N
      have h' : ((F.obj N)⟦((0 : ℕ) : ℤ) - n⟧).IsGE c :=
        @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ e c hx
      have h'' := TStructure.t.isGE_shift (((F.obj N)⟦((0 : ℕ) : ℤ) - n⟧)) c (n : ℤ) (c - n)
        (by omega)
      have : TStructure.t.IsGE (F.obj N) (c - n) :=
        @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          ((shiftFunctorCompIsoId _ (((0 : ℕ) : ℤ) - n) (n : ℤ) (by omega)).app (F.obj N))
          (c - n) h''
      exact TStructure.t.isGE_of_ge (F.obj N) (q + 1) (c - n) (by omega)
    obtain ⟨T, hT, rfl, hT₁, hT₃, hiso₁, hiso₃⟩ := DerivedCategory.exists_triangle_le_gt N q
    have hT₁lo : T.obj₁.IsGE lo := (isGE_iff _ lo).2 fun i hi => by
      rcases le_or_gt i q with h | h
      · exact (isZero_of_isGE T.obj₂ lo i hi).of_iso (hiso₁ i h).some
      · exact isZero_of_isLE T.obj₁ q i h
    have hT₃b : T.obj₃.IsLE (max b q) := (isLE_iff _ _).2 fun i hi =>
      (isZero_of_isLE T.obj₂ b i (by omega)).of_iso (hiso₃ i (by omega)).some
    have hF₃ : (F.obj T.obj₃).IsGE (q + 1 + 0) := isGE_obj_of_single F S₁ (fun _ h => h) hT₃ hT₃b
      fun i => by
        rcases lt_or_ge i (q + 1) with h | h
        · exact hzero _ (isZero_of_isGE T.obj₃ (q + 1) i h)
        · exact S₁.prop_of_iso (hiso₃ i h).some.symm (h₁ i)
    rw [add_zero] at hF₃
    have hF₁ : (F.obj T.obj₁).IsGE (q + 1) := by
      refine isGE_obj₂ (inv_rot_of_distTriang _ (F.map_distinguished T hT)) _ ?_ hFN
      have := TStructure.t.isGE_shift (F.obj T.obj₃) (q + 1) (-1) (q + 2) (by omega)
      exact TStructure.t.isGE_of_ge ((F.obj T.obj₃)⟦(-1 : ℤ)⟧) (q + 1) (q + 2) (by omega)
    obtain ⟨T', hT', hT'₂, hlow, hlow', hiso', ⟨e'⟩⟩ :=
      exists_triangle_top_homology T.obj₁ lo q (by rw [Finset.mem_Icc] at hqI; omega)
    have hF' : IsZero (F.obj T'.obj₁) := by
      have : ∀ a, (F.obj T'.obj₁).IsGE (lo + a) := fun a =>
        isGE_obj_of_single F S₀ (fun M hM => (isGE_iff _ a).2 fun j _ =>
          (homologyFunctor _ j).map_isZero hM) hlow hlow' fun i => by
            rcases lt_or_ge i q with h | h
            · exact S₀.prop_of_iso ((hiso' i h).some ≪≫ (hiso₁ i h.le).some).symm (h₀ i h)
            · exact F.map_isZero ((singleFunctor _ 0).map_isZero
                (isZero_of_isLE T'.obj₁ (q - 1) i (by omega)))
      exact DerivedCategory.isZero_of_forall_homology _ fun j =>
        isZero_of_isGE _ (lo + (j + 1 - lo)) j (by omega) (hX := this (j + 1 - lo))
    have hF₃' : (F.obj T'.obj₃).IsGE (q + 1) := by
      have : IsIso (F.mapTriangle.obj T').mor₂ :=
        (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished T' hT')).1 hF'
      exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
        (F.mapIso (eqToIso hT'₂.symm) ≪≫ @asIso _ _ _ _ (F.mapTriangle.obj T').mor₂ this)
        (q + 1) hF₁
    let H := (homologyFunctor _ q).obj T.obj₂
    have hF0 : (F.obj ((singleFunctor _ 0).obj H)).IsGE 1 := by
      have e'' : F.obj T'.obj₃ ≅ (F.obj ((singleFunctor _ 0).obj H))⟦-q⟧ :=
        F.mapIso (e' ≪≫ (singleFunctor _ q).mapIso (hiso₁ q le_rfl).some) ≪≫ objSingleIso F q H
      have h' := @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ e''
        (q + 1) hF₃'
      have := TStructure.t.isGE_shift ((F.obj ((singleFunctor _ 0).obj H))⟦-q⟧) (q + 1) q 1
        (by omega)
      exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
        ((shiftFunctorCompIsoId _ (-q) q (by omega)).app (F.obj ((singleFunctor _ 0).obj H))) 1
        this
    let z₀ : (point (k := k)).obj.left := default
    have := hnt _ (hW q hqI (hxz z₀))
    exact not_isZero_homology_zero_derivedInverseImage_point_of_free x.hom H z₀
      (hfree q _ (hxz z₀)) (isZero_of_isGE _ 1 0 (by omega) (hX := hF0))

omit [IsAlgClosed k] in
/-- The restriction to an open is in degrees at least `a` when the stalks there of the cohomology
in lower degrees are zero. -/
theorem isGE_pull_of_subsingleton_stalk (P : HolonomicPreservation.{w} k) {S' S : SmoothVariety k}
    (j : S' ⟶ S) [IsOpenImmersion (toSchemeHom j)] (N : Hol.{w} S) {a : ℤ}
    (h : ∀ q, q < a → ∀ z, Subsingleton
      (StalkModule S.obj ((homologyFunctor _ q).obj N.obj) (toSchemeHom j z))) :
    ((P.holPull j).obj N).obj.IsGE a := by
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  refine (isGE_iff _ _).2 fun q hq => ?_
  refine IsZero.of_iso ?_ ((homologyFunctor _ q).mapIso ((shriekPullbackOpenIso j.hom).app N.obj) ≪≫
    ((restrictDModules j.hom).mapDerivedHomologyIso q).app N.obj)
  refine IsZero.of_iso (SheafOfModules.isZero_of_stalkAb _ fun z => ?_)
    ((sheafTensorTransferIso j.hom).app ((homologyFunctor _ q).obj N.obj)).symm
  refine IsZero.of_iso ?_ (((transferBimodule j.hom).sheafTensorStalkIso z).app
    ((SheafOfModules.forget _).obj ((homologyFunctor _ q).obj N.obj)))
  exact ((transferBimodule j.hom).stalkTensor z).map_isZero
    (@ModuleCat.isZero_of_subsingleton _ _
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf S.obj).obj (j.hom.left z)).obj
        ((SheafOfModules.forget _).obj ((homologyFunctor _ q).obj N.obj))) (h q hq z))

end SatakePackage.LanglandsSatake

end
