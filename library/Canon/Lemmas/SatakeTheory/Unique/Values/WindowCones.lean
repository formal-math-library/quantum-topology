import Canon.Lemmas.SatakeTheory.Existence.Values.LowestCohomology
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Cones of the lowest cohomology

Let `K` be a complex without cohomology below the degree `d`.  Its cohomology in this degree, placed
there, receives the maps to `K` from complexes without cohomology above `d`, and the cone of its
inclusion has cohomology above `d` only.  This is still seen through a functor that is bijective on
the maps between certain complexes.

## Main results

* `SatakeTheory.exists_lowestCohomology_functor`: objects of degree `d` and the map that receives
  theirs, seen through a functor.
* `SatakeTheory.isGE_of_distTriang`: the cone of the inclusion, seen through a functor.
* `SatakeTheory.exists_universal_of_isLeftAdjoint`: a universal map on one side of a correspondence
  of maps, given by a right adjoint on the other.
-/

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory

universe w v u

noncomputable section

namespace SatakeTheory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Truncation maps cohomology injectively. -/
theorem mono_homologyFunctor_map_truncLEι (K : DerivedCategory A) (d n : ℤ) :
    Mono ((homologyFunctor A n).map ((TStructure.t.truncLEι d).app K)) := by
  obtain hn | hn := le_or_gt n d
  · have := TStructure.t.triangleLTGE_distinguished (d + 1) K
    have hz : IsZero ((homologyFunctor A (n - 1)).obj ((TStructure.t.truncGE (d + 1)).obj K)) :=
      (isGE_iff _ (d + 1)).1 (inferInstanceAs (TStructure.t.IsGE _ (d + 1))) _ (by lia)
    exact (HomologySequence.mono_homologyMap_mor₁_iff _ this (n - 1) n (by lia)).2
      (hz.eq_of_src _ _)
  · have hz : IsZero ((homologyFunctor A n).obj ((TStructure.t.truncLE d).obj K)) :=
      (isLE_iff _ d).1 (inferInstanceAs (TStructure.t.IsLE _ d)) n hn
    exact ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩

/-- **The lowest cohomology is a truncation**: placed in its degree it receives the maps of the
object from complexes without higher cohomology. -/
theorem exists_lowestCohomology_lifts (K : DerivedCategory A) (d : ℤ) [K.IsGE d] :
    ∃ τ : (singleFunctor A d).obj ((homologyFunctor A d).obj K) ⟶ K,
      (∀ Y : DerivedCategory A, Y.IsLE d → Function.Surjective fun g : Y ⟶ _ => g ≫ τ) ∧
      ∀ Y : DerivedCategory A, Y.IsLE (d + 1) → Function.Injective fun g : Y ⟶ _ => g ≫ τ := by
  let t : TStructure (DerivedCategory A) := TStructure.t
  let K₀ : DerivedCategory A := (t.truncLE d).obj K
  let ι : K₀ ⟶ K := (t.truncLEι d).app K
  have : K₀.IsGE d := inferInstanceAs (t.IsGE ((t.truncLE d).obj K) d)
  have : K₀.IsLE d := inferInstanceAs (t.IsLE ((t.truncLE d).obj K) d)
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K₀ d
  have hz : IsZero ((homologyFunctor A d).obj ((t.truncGE (d + 1)).obj K)) :=
    (isGE_iff _ (d + 1)).1 (inferInstanceAs (t.IsGE _ (d + 1))) _ (by lia)
  have : Epi ((homologyFunctor A d).map ι) := (HomologySequence.epi_homologyMap_mor₁_iff _
    (t.triangleLTGE_distinguished (d + 1) K) d).2 (hz.eq_of_tgt _ _)
  have : Mono ((homologyFunctor A d).map ι) := mono_homologyFunctor_map_truncLEι K d d
  have : IsIso ((homologyFunctor A d).map ι) := isIso_of_mono_of_epi _
  let i : (singleFunctor A d).obj ((homologyFunctor A d).obj K) ≅ K₀ :=
    (singleFunctor A d).mapIso ((asIso ((homologyFunctor A d).map ι)).symm ≪≫
      (homologyFunctor A d).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso A d).app H) ≪≫ e.symm
  refine ⟨i.hom ≫ ι, fun Y hY f => ⟨t.liftTruncLE f d ≫ i.inv, ?_⟩, fun Y hY g g' hg => ?_⟩
  · have : t.IsLE Y d := hY
    simp [ι]
  · refine (cancel_mono i.hom).1 (sub_eq_zero.1 ?_)
    have h : (g ≫ i.hom - g' ≫ i.hom) ≫ ι = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc, Category.assoc]
      exact hg
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _
      (inv_rot_of_distTriang _ (t.triangleLEGT_distinguished d K)) _ h
    have : t.IsGE (((t.truncGT d).obj K)⟦(-1 : ℤ)⟧) (d + 2) :=
      t.isGE_shift _ (d + 1) (-1) (d + 2) (by lia)
    have hx' : x = 0 := t.zero_of_isLE_of_isGE x (d + 1) (d + 2) (by lia) hY this
    exact hx.trans ((congrArg (· ≫ _) hx').trans zero_comp)

/-- **The lowest cohomology, seen through a functor** that is bijective on the maps from certain
objects placed in its degree: a functor that carries these objects and a map that receives
theirs. -/
theorem exists_lowestCohomology_functor {Q : Type*} [Category* Q] (W : DerivedCategory A ⥤ Q)
    [PreservesFiniteCoproducts W] (K : DerivedCategory A) (d : ℤ) [K.IsGE d] {Z : ObjectProperty A}
    (hW : ∀ M, Z M → Function.Bijective (W.map : ((singleFunctor A d).obj M ⟶ K) → _)) {b : Q}
    (e : b ≅ W.obj K) :
    ∃ (S : A ⥤ Q) (κ : S.obj ((homologyFunctor A d).obj K) ⟶ b),
      Nonempty (singleFunctor A d ⋙ W ≅ S) ∧ PreservesFiniteCoproducts S ∧
      (∀ M, Z M → Function.Bijective fun u : M ⟶ _ => S.map u ≫ κ) ∧
      ∃ (K₀ : DerivedCategory A) (τ : K₀ ⟶ K) (i : S.obj _ ≅ W.obj K₀),
        κ ≫ e.hom = i.hom ≫ W.map τ ∧
        (∀ Y : DerivedCategory A, Y.IsLE d → Function.Surjective fun g : Y ⟶ K₀ => g ≫ τ) ∧
        ∀ Y : DerivedCategory A, Y.IsLE (d + 1) → Function.Injective fun g : Y ⟶ K₀ => g ≫ τ := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_lowestCohomology_lifts K d
  refine ⟨singleFunctor A d ⋙ W, W.map τ ≫ e.inv, ⟨Iso.refl _⟩, inferInstance, fun M hM => ?_,
    _, τ, Iso.refl _, by simp, hτ, hτ'⟩
  have hb : Function.Bijective fun g : (singleFunctor A d).obj M ⟶ _ => g ≫ τ :=
    ⟨hτ' _ (TStructure.t.isLE_of_le _ d _ (lt_add_one d).le), hτ _ inferInstance⟩
  have h := (e.symm.homToEquiv (Z := W.obj ((singleFunctor A d).obj M))).bijective.comp
    ((hW M hM).comp (hb.comp
      ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor A d)).map_bijective M _)))
  refine (iff_of_eq (congrArg _ (funext fun u => ?_))).1 h
  simp

section Cones

variable {Q : Type*} [Category* Q] [Preadditive Q] [HasZeroObject Q] [HasShift Q ℤ]
  [∀ n : ℤ, (shiftFunctor Q n).Additive] [Pretriangulated Q] (V : DerivedCategory A ⥤ Q)
  [V.PreservesZeroMorphisms]

/-- **Cones of the lowest cohomology, seen through a functor** that is bijective on maps out of
certain complexes: they come from complexes with cohomology above the degree only. -/
theorem isGE_of_distTriang {Z : ObjectProperty (DerivedCategory A)}
    (hV : ∀ {K L : DerivedCategory A}, Z K → Function.Bijective (V.map : (K ⟶ L) → _))
    (hZ : ∀ {K : DerivedCategory A}, Z K → Z (K⟦(-1 : ℤ)⟧))
    (hs : ∀ {K : DerivedCategory A}, Z K →
      Nonempty (V.obj (K⟦(-1 : ℤ)⟧) ≅ (V.obj K)⟦(-1 : ℤ)⟧))
    {K K₀ L : DerivedCategory A} {d : ℤ} (hL : Z ((TStructure.t.truncLE d).obj L)) {τ : K₀ ⟶ K}
    (hτ : ∀ Y : DerivedCategory A, Y.IsLE d → Function.Surjective fun g : Y ⟶ K₀ => g ≫ τ)
    (hτ' : ∀ Y : DerivedCategory A, Y.IsLE (d + 1) → Function.Injective fun g : Y ⟶ K₀ => g ≫ τ)
    {T : Triangle Q} (hT : T ∈ distTriang Q) (e₁ : T.obj₁ ≅ V.obj K₀) (e₂ : T.obj₂ ≅ V.obj K)
    (e₃ : T.obj₃ ≅ V.obj L) (he : T.mor₁ ≫ e₂.hom = e₁.hom ≫ V.map τ) : L.IsGE (d + 1) := by
  let g := e₂.inv ≫ T.mor₂ ≫ e₃.hom
  let δ := e₃.inv ≫ T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧'
  replace hT : Triangle.mk (V.map τ) g δ ∈ distTriang Q := by
    refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁.symm e₂.symm e₃.symm ?_ ?_ ?_)
    · change V.map τ ≫ e₂.inv = e₁.inv ≫ T.mor₁
      rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
    · change (e₂.inv ≫ T.mor₂ ≫ e₃.hom) ≫ e₃.inv = e₂.inv ≫ T.mor₂
      simp
    · change (e₃.inv ≫ T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧' ) ≫ e₁.inv⟦(1 : ℤ)⟧' = e₃.inv ≫ T.mor₃
      simp [← Functor.map_comp]
  let Y := (TStructure.t.truncLE d).obj L
  have hY : TStructure.t.IsLE Y d := inferInstance
  have hY' : (Y⟦(-1 : ℤ)⟧).IsLE (d + 1) := TStructure.t.isLE_shift Y d (-1) (d + 1) (by lia)
  have key (f : V.obj Y ⟶ V.obj L) : f = 0 := by
    have hδ : f ≫ δ = 0 := by
      obtain ⟨s⟩ := hs hL
      let r := shiftFunctorCompIsoId Q (1 : ℤ) (-1) (by norm_num)
      obtain ⟨m, hm⟩ := (hV (hZ hL)).2 (s.hom ≫ (f ≫ δ)⟦(-1 : ℤ)⟧' ≫ r.hom.app (V.obj K₀))
      have h₀ : (f ≫ δ)⟦(-1 : ℤ)⟧' ≫ r.hom.app (V.obj K₀) ≫ V.map τ = 0 := by
        have h : (f ≫ δ) ≫ (V.map τ)⟦(1 : ℤ)⟧' = 0 := (Category.assoc _ _ _).trans
          ((congrArg (f ≫ ·) (comp_distTriang_mor_zero₃₁ _ hT)).trans comp_zero)
        have h' := congrArg (fun x => x⟦(-1 : ℤ)⟧' ≫ r.hom.app (V.obj K)) h
        simp only [Functor.map_comp, Functor.map_zero, zero_comp, Category.assoc] at h' ⊢
        rw [← h']
        exact congrArg (fun x => f⟦(-1 : ℤ)⟧' ≫ δ⟦(-1 : ℤ)⟧' ≫ x) (r.hom.naturality (V.map τ)).symm
      have h₁ : m ≫ τ = 0 := (hV (hZ hL)).1 (by
        rw [V.map_comp, hm, V.map_zero, Category.assoc, Category.assoc, h₀, comp_zero])
      have h₂ : (f ≫ δ)⟦(-1 : ℤ)⟧' = 0 := by
        rw [hτ' _ hY' (h₁.trans zero_comp.symm), V.map_zero] at hm
        exact (cancel_mono (r.hom.app _)).1 (((cancel_epi s.hom).1 (hm.symm.trans
          comp_zero.symm)).trans zero_comp.symm)
      exact (shiftFunctor Q (-1 : ℤ)).map_injective (h₂.trans (Functor.map_zero _ _ _).symm)
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₃ _ hT f hδ
    obtain ⟨x, rfl⟩ := (hV hL).2 x
    obtain ⟨y, rfl⟩ := hτ Y hY x
    rw [hx, V.map_comp]
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero)
  have h : (TStructure.t.truncLEι d).app L = 0 := (hV hL).1 ((key _).trans (key _).symm)
  refine (TStructure.t.isGE_iff_isZero_truncLE_obj d (d + 1) rfl L).2 ((IsZero.iff_id_eq_zero _).2
    (TStructure.t.to_truncLE_obj_ext ?_))
  rw [h, comp_zero, comp_zero]

end Cones

section Universal

variable {C D Q 𝒜 : Type*} [Category* C] [Category* D] [Category* Q] [Category* 𝒜] {U : D ⥤ Q}
  {S : C ⥤ Q} {T : 𝒜 ⥤ D} {Y : 𝒜 ⥤ C} {B : D} {H : C}

/-- **Maps to an object are maps to its counterpart**, for objects that have counterparts. -/
theorem exists_homEquiv_of_counterparts (θ : T ⋙ U ≅ Y ⋙ S) {κ : S.obj H ⟶ U.obj B}
    (hU : ∀ X, Function.Bijective (U.map : (T.obj X ⟶ B) → _))
    (hκ : ∀ X, Function.Bijective fun u : Y.obj X ⟶ H => S.map u ≫ κ) :
    ∃ (i : ∀ X, U.obj (T.obj X) ≅ S.obj (Y.obj X)) (ε : ∀ X, (T.obj X ⟶ B) ≃ (Y.obj X ⟶ H)),
      (∀ X φ, U.map φ = (i X).hom ≫ S.map (ε X φ) ≫ κ) ∧
      ∀ {X X'} (f : X' ⟶ X) φ, ε X' (T.map f ≫ φ) = Y.map f ≫ ε X φ := by
  let i (X : 𝒜) : U.obj (T.obj X) ≅ S.obj (Y.obj X) := θ.app X
  have hb (X : 𝒜) : Function.Bijective fun u : Y.obj X ⟶ H => (i X).hom ≫ S.map u ≫ κ :=
    (i X).symm.homFromEquiv.bijective.comp (hκ X)
  let ε (X : 𝒜) := (Equiv.ofBijective _ (hU X)).trans (Equiv.ofBijective _ (hb X)).symm
  have hε (X) (φ : T.obj X ⟶ B) : U.map φ = (i X).hom ≫ S.map (ε X φ) ≫ κ :=
    ((Equiv.ofBijective _ (hb X)).apply_symm_apply _).symm
  refine ⟨i, ε, hε, fun {X X'} f φ => (hb X').1 ?_⟩
  have h : U.map (T.map f) ≫ (i X).hom = (i X').hom ≫ S.map (Y.map f) := θ.hom.naturality f
  dsimp only
  rw [← hε, U.map_comp, hε, ← Category.assoc, h, Category.assoc, S.map_comp, Category.assoc]

/-- A map from a coproduct has a counterpart when its components have. -/
theorem exists_iso_of_cofans {U : D ⥤ Q} {S : C ⥤ Q} [PreservesFiniteCoproducts U]
    [PreservesFiniteCoproducts S] {J : Type*} {p q : J → Prop} (hpq : ∀ j, p j ↔ q j)
    [Finite (Subtype q)] {X : J → D} {M : J → C} (θ : ∀ j : Subtype q, U.obj (X j) ≅ S.obj (M j))
    {X' : D} {c : ∀ j : Subtype p, X j ⟶ X'} (hc : IsColimit (Cofan.mk X' c))
    {v : ∀ j : Subtype q, M j ⟶ H} (hv : IsColimit (Cofan.mk H v)) {κ : S.obj H ⟶ U.obj B}
    {ψ : X' ⟶ B} (h : ∀ j : Subtype p, U.map (c j ≫ ψ) =
      (θ ⟨j, (hpq j).1 j.2⟩).hom ≫ S.map (v ⟨j, (hpq j).1 j.2⟩) ≫ κ) :
    ∃ i : U.obj X' ≅ S.obj H, U.map ψ = i.hom ≫ κ := by
  obtain rfl : p = q := funext fun j => propext (hpq j)
  have hc' := isColimitCofanMkObjOfIsColimit U _ c hc
  have hv' := isColimitCofanMkObjOfIsColimit S _ v hv
  let w : Discrete.functor (fun j : Subtype p => U.obj (X j)) ≅
    Discrete.functor fun j : Subtype p => S.obj (M j) := Discrete.natIso fun j => θ j.as
  refine ⟨hc'.coconePointsIsoOfNatIso hv' w, Cofan.IsColimit.hom_ext hc' _ _ fun j => ?_⟩
  have hj : U.map (c j) ≫ (hc'.coconePointsIsoOfNatIso hv' w).hom = (θ j).hom ≫ S.map (v j) :=
    hc'.comp_coconePointsIsoOfNatIso_hom hv' w ⟨j⟩
  change U.map (c j) ≫ U.map ψ = U.map (c j) ≫ _ ≫ κ
  rw [← U.map_comp, h, ← Category.assoc, ← Category.assoc, hj]

/-- Universal maps correspond to each other under a bijection of maps. -/
theorem bijective_comp_iff (ε : ∀ X, (T.obj X ⟶ B) ≃ (Y.obj X ⟶ H))
    (hε : ∀ {X X'} (f : X' ⟶ X) φ, ε X' (T.map f ≫ φ) = Y.map f ≫ ε X φ) {X : 𝒜}
    (φ : T.obj X ⟶ B) (X' : 𝒜) : (Function.Bijective fun f : X' ⟶ X => Y.map f ≫ ε X φ) ↔
      Function.Bijective fun f : X' ⟶ X => T.map f ≫ φ := by
  rw [← (ε X').comp_bijective]
  exact iff_of_eq (congrArg _ (funext fun f => (hε f φ).symm))

/-- There is a universal map when the functor on one side has a right adjoint. -/
theorem exists_universal_of_isLeftAdjoint (ε : ∀ X, (T.obj X ⟶ B) ≃ (Y.obj X ⟶ H))
    (hε : ∀ {X X'} (f : X' ⟶ X) φ, ε X' (T.map f ≫ φ) = Y.map f ≫ ε X φ) [Y.IsLeftAdjoint] :
    ∃ (X : 𝒜) (φ : T.obj X ⟶ B), ∀ X', Function.Bijective fun f : X' ⟶ X => T.map f ≫ φ := by
  let a := Adjunction.ofIsLeftAdjoint Y
  refine ⟨_, (ε _).symm (a.counit.app H), fun X' => (bijective_comp_iff ε hε _ X').1 ?_⟩
  rw [Equiv.apply_symm_apply]
  simpa [← Adjunction.homEquiv_counit] using (a.homEquiv X' H).symm.bijective

end Universal

end SatakeTheory
