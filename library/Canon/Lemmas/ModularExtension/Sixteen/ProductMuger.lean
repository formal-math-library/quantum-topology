import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.DrinfeldCenter.EmbeddingClass
import Canon.Lemmas.ModularExtension.Sixteen.CentralizerCriterion
import Canon.Lemmas.ModularExtension.Sixteen.ProductMinimal
import Canon.Lemmas.ModularExtension.Sixteen.ProductOdd
import Canon.Lemmas.TensorCat.LocalModule.FreeCentralize
import Canon.Lemmas.TensorCat.LocalModule.FreeMonodromy
import Canon.Lemmas.TensorCat.SVec

/-!
# Local modules over the diagonal algebra of two minimal extensions of `sVec`

Let `ι : sVec ⥤ M` and `ι' : sVec ⥤ K` be minimal extensions of super vector spaces, with
`ψ = ι f` and `ψ' = ι' f` the images of the fermion, `T : M × K ⥤ P` a Deligne product that is
braided for the product braiding, and `A` the condensable algebra on `𝟙 ⊕ X`, `X = T (ψ, ψ')`.
The free module functor `j₀ : c ↦ T (ι c, 𝟙) ⊗ A` embeds `sVec` in the local `A`-modules.

* `TensorCat.Sixteen.nonempty_iso_freeFunctor_obj_of_simple`: a simple local module that
  centralizes `j₀ f` is isomorphic to `j₀ 𝟙` or to `j₀ f`.  Its underlying object has a simple
  retract `T (a, b)`; locality with respect to `X` and the centralizing of `T (ψ, 𝟙)` force `a`
  and `b` to centralize the fermions, so `a` is `𝟙` or `ψ` and `b` is `𝟙` or `ψ'`; acting by
  `X` if `b` is `ψ'`, one gets a non-zero morphism from `T (𝟙, 𝟙)` or `T (ψ, 𝟙)`, and a non-zero
  module map between simple modules is an isomorphism.
* `TensorCat.Sixteen.hasTrivialMugerCenter_localMod`,
  `TensorCat.Sixteen.centralizer_map_mugerCenter_freeFunctor`: the local `A`-modules have
  trivial Müger centre, and the centralizer of the image of `sVec` is the essential image of
  `j₀`.
* `TensorCat.Sixteen.isMinimalExtension_freeFunctor_diagonal`: the local `A`-modules with `j₀`
  are a minimal extension of `sVec`.
-/

universe u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits MonObj

namespace Sixteen

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] {T : M × K ⥤ P} [T.Monoidal]

omit [Preadditive M] [Linear ℂ M] [BraidedCategory M] [Preadditive K] [Linear ℂ K]
  [BraidedCategory K] [Preadditive P] [Linear ℂ P] [BraidedCategory P] [MonoidalPreadditive P]
  [MonoidalLinear ℂ P] in
/-- The tensor square of `T (ι f, 𝟙)` is the unit object. -/
theorem nonempty_map_fermion_unit_tensor_iso_unit (ι : SVec.1 ⥤ M) [ι.Monoidal]
    (T : M × K ⥤ P) [T.Monoidal] :
    Nonempty (T.obj (ι.obj SVec.fermion, 𝟙_ K) ⊗ T.obj (ι.obj SVec.fermion, 𝟙_ K) ≅ 𝟙_ P) := by
  obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  exact ⟨Functor.Monoidal.μIso T (ι.obj SVec.fermion, 𝟙_ K) (ι.obj SVec.fermion, 𝟙_ K) ≪≫
    T.mapIso ((Functor.Monoidal.μIso ι _ _ ≪≫ ι.mapIso t ≪≫
      (Functor.Monoidal.εIso ι).symm).prod (λ_ (𝟙_ K))) ≪≫ (Functor.Monoidal.εIso T).symm⟩

variable {A : P} [MonObj A]

/-- Let `N` be a local module over the diagonal algebra whose underlying object centralizes
`T (ψ, 𝟙)`.  If a non-zero morphism goes from `T (a, b)` to `N`, for simple objects `a` and
`b`, then `a` and `b` centralize the images `ψ` and `ψ'` of the fermion. -/
theorem centralize_fermion_of_hom_ne_zero (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (r : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⟶ A)
    (φ : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⊗
      T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (hφ : (r ⊗ₘ r) ≫ μ[A] = φ.hom ≫ η[A]) (N : LocalMod A)
    (hN : Centralize (T.obj (ι.obj SVec.fermion, 𝟙_ K)) N.X) {a : M} {b : K} (ha : Simple a)
    (hb : Simple b) {g : T.obj (a, b) ⟶ N.X} (hg : g ≠ 0) :
    Centralize a (ι.obj SVec.fermion) ∧ Centralize b (ι'.obj SVec.fermion) := by
  have := hι.isFusion
  have := hι'.isFusion
  obtain ⟨ex⟩ := nonempty_map_fermion_tensor_iso_unit ι
  obtain ⟨ey⟩ := nonempty_map_fermion_tensor_iso_unit ι'
  obtain ⟨eE⟩ := nonempty_map_fermion_unit_tensor_iso_unit (K := K) ι T
  obtain ⟨c₁, -, hc₁⟩ := exists_doubleBraiding_eq_smul_of_tensor_self_iso_unit ex a
  obtain ⟨c₂, -, hc₂⟩ := exists_doubleBraiding_eq_smul_of_tensor_self_iso_unit ey b
  -- locality with respect to `X`
  have h12 : c₁ * c₂ = 1 :=
    N.eq_one_of_doubleBraiding_eq_smul r φ hφ hg (hT.doubleBraiding_eq_smul hT' hc₁ hc₂)
  -- the double braiding with `T (ψ, 𝟙)`
  have h1 : c₁ = 1 := by
    by_contra hne
    have hS : (β_ (T.obj (ι.obj SVec.fermion, 𝟙_ K)) (T.obj (a, b))).hom ≫
        (β_ (T.obj (a, b)) (T.obj (ι.obj SVec.fermion, 𝟙_ K))).hom =
          (c₁ * 1) • 𝟙 (T.obj (ι.obj SVec.fermion, 𝟙_ K) ⊗ T.obj (a, b)) :=
      hT.doubleBraiding_eq_smul hT' (doubleBraiding_symm_of_smul hc₁)
        (by rw [one_smul]; exact centralize_unit_left b)
    have hN1 : (β_ (T.obj (ι.obj SVec.fermion, 𝟙_ K)) N.X).hom ≫
        (β_ N.X (T.obj (ι.obj SVec.fermion, 𝟙_ K))).hom =
          (1 : ℂ) • 𝟙 (T.obj (ι.obj SVec.fermion, 𝟙_ K) ⊗ N.X) := by
      rw [one_smul]
      exact hN
    exact hg (eq_zero_of_doubleBraiding_ne eE (by rwa [_root_.mul_one]) hS hN1 g)
  have h2 : c₂ = 1 := by rwa [h1, _root_.one_mul] at h12
  constructor
  · rw [h1, one_smul] at hc₁
    exact hc₁
  · rw [h2, one_smul] at hc₂
    exact hc₂

omit [Linear ℂ P] [MonoidalLinear ℂ P] in
/-- Let `N` be a module over the diagonal algebra.  If a non-zero morphism goes from `T (a, b)`
to `N`, for simple objects `a` and `b` that centralize the images of the fermion, then a
non-zero morphism goes from `T (ι 𝟙, 𝟙)` or from `T (ι f, 𝟙)` to `N`. -/
theorem exists_hom_ne_zero_of_centralize_fermion (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι')
    (r : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⟶ A)
    (φ : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⊗
      T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (hφ : (r ⊗ₘ r) ≫ μ[A] = φ.hom ≫ η[A]) (N : LocalMod A) {a : M} {b : K} (ha : Simple a)
    (hb : Simple b) (hca : Centralize a (ι.obj SVec.fermion))
    (hcb : Centralize b (ι'.obj SVec.fermion)) {g : T.obj (a, b) ⟶ N.X} (hg : g ≠ 0) :
    (∃ g' : T.obj (ι.obj (𝟙_ SVec.1), 𝟙_ K) ⟶ N.X, g' ≠ 0) ∨
      ∃ g' : T.obj (ι.obj SVec.fermion, 𝟙_ K) ⟶ N.X, g' ≠ 0 := by
  have := hι.isFusion
  have := hι'.isFusion
  obtain ⟨ex⟩ := nonempty_map_fermion_tensor_iso_unit ι
  obtain ⟨ey⟩ := nonempty_map_fermion_tensor_iso_unit ι'
  have hne : ∀ {W : P} (i : W ≅ T.obj (a, b)), i.hom ≫ g ≠ 0 := fun i h0 =>
    hg ((cancel_epi i.hom).1 (h0.trans comp_zero.symm))
  have hne' : ∀ {W : P} (i : W ≅ T.obj (a, b) ⊗
      T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)), i.hom ≫ N.twist r g ≠ 0 := fun i h0 =>
    N.twist_ne_zero r φ hφ hg ((cancel_epi i.hom).1 (h0.trans comp_zero.symm))
  rcases hι.nonempty_iso_of_centralize_fermion ha hca with ⟨⟨ia⟩⟩ | ⟨⟨ia⟩⟩ <;>
    rcases hι'.nonempty_iso_of_centralize_fermion hb hcb with ⟨⟨ib⟩⟩ | ⟨⟨ib⟩⟩
  · exact Or.inl ⟨_, hne (T.mapIso (((Functor.Monoidal.εIso ι).symm ≪≫ ia.symm).prod ib.symm))⟩
  · exact Or.inr ⟨_, hne' (T.mapIso (((λ_ (ι.obj SVec.fermion)).symm ≪≫
      whiskerRightIso ia.symm (ι.obj SVec.fermion)).prod
        (ey.symm ≪≫ whiskerRightIso ib.symm (ι'.obj SVec.fermion))) ≪≫
      (Functor.Monoidal.μIso T (a, b) (ι.obj SVec.fermion, ι'.obj SVec.fermion)).symm)⟩
  · exact Or.inr ⟨_, hne (T.mapIso (ia.symm.prod ib.symm))⟩
  · exact Or.inl ⟨_, hne' (T.mapIso (((Functor.Monoidal.εIso ι).symm ≪≫ ex.symm ≪≫
      whiskerRightIso ia.symm (ι.obj SVec.fermion)).prod
        (ey.symm ≪≫ whiskerRightIso ib.symm (ι'.obj SVec.fermion))) ≪≫
      (Functor.Monoidal.μIso T (a, b) (ι.obj SVec.fermion, ι'.obj SVec.fermion)).symm)⟩

variable [IsCommMonObj A] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **Simple local modules that centralize the fermion.**  Let `ι : sVec ⥤ M` and
`ι' : sVec ⥤ K` be minimal extensions of super vector spaces, `T : M × K ⥤ P` a Deligne
product that is braided for the product braiding, and `A` a condensable algebra on a direct sum
of the unit object and `X = T (ι f, ι' f)`, with unit the inclusion of the unit object and
multiplication on `X ⊗ X` an isomorphism `X ⊗ X ≅ 𝟙` followed by the unit, that the objects
`T (ι c, 𝟙)` centralize.  Then a simple local `A`-module that centralizes the free module
`T (ι f, 𝟙) ⊗ A` is isomorphic to the free module `T (ι 𝟙, 𝟙) ⊗ A` or to `T (ι f, 𝟙) ⊗ A`. -/
theorem nonempty_iso_freeFunctor_obj_of_simple (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (h : ∀ c : SVec.1, Centralize (T.obj (ι.obj c, 𝟙_ K)) A) (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)))
    (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl)
    (φ : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⊗
      T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (hφ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) (N : LocalMod A)
    (hN : Simple N)
    (hc : Centralize ((LocalMod.freeFunctor
      (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h).obj SVec.fermion) N) :
    Nonempty (N ≅ (LocalMod.freeFunctor
        (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h).obj (𝟙_ SVec.1)) ∨
      Nonempty (N ≅ (LocalMod.freeFunctor
        (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h).obj SVec.fermion) := by
  have := hι.isFusion
  have := hι'.isFusion
  have hP : IsFusion ℂ P := hT.isFusion
  have hL : IsFusion ℂ (LocalMod A) := LocalMod.isFusion_of_binaryBicone ℂ A hA b e hb φ hφ
  have := IsLocallyFinite.hasKernels ℂ (LocalMod A)
  have := hι.additive
  have := hι.linear
  have := hι.full
  have := hι.faithful
  have hadd := hT.additive_prod'_const_comp ι (𝟙_ K)
  have hlin := hT.linear_prod'_const_comp ι (𝟙_ K)
  have hs : Simple (𝟙_ K) := IsFusion.simple_unit ℂ K
  obtain ⟨hfull, hfaith⟩ := hT.freeFunctor_full_and_faithful ι
    (fun g => IsLocallyFinite.exists_eq_smul_id_of_simple ℂ _ hs g) (id_nonzero _)
    hι'.hom_unit_fermion_eq_zero h b hb e hη
  -- a non-zero morphism from `T (ι c, 𝟙)` to `N`, with `c` simple, makes `N` free on it
  have schur : ∀ (c : SVec.1) [Simple c] (g' : T.obj (ι.obj c, 𝟙_ K) ⟶ N.X), g' ≠ 0 →
      Nonempty (N ≅ (LocalMod.freeFunctor
        (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h).obj c) := by
    intro c _ g' hg'
    have : Simple (LocalMod.free A (T.obj (ι.obj c, 𝟙_ K)) (h c)) :=
      simple_map_of_full ℂ (LocalMod.freeFunctor
        (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h) c
    obtain ⟨i⟩ := LocalMod.nonempty_free_iso (h c) N hg'
    exact ⟨i.symm⟩
  -- a simple retract of the underlying object
  have hNX : 𝟙 N.X ≠ 0 := fun h0 => id_nonzero N (LocalMod.hom_ext h0)
  obtain ⟨a, b', g, p, ha, hb', hgp⟩ := hT.exists_simple_retract hNX
  have hg : g ≠ 0 := fun h0 => by
    have := hT.simple_obj ha hb'
    apply id_nonzero (T.obj (a, b'))
    rw [← hgp, h0, zero_comp]
  have hE : Centralize (T.obj (ι.obj SVec.fermion, 𝟙_ K)) N.X :=
    (LocalMod.centralize_free_iff (h SVec.fermion) N).1 hc
  obtain ⟨hca, hcb⟩ := centralize_fermion_of_hom_ne_zero hι hι' hT hT' (b.inr ≫ e.inv) φ hφ N hE
    ha hb' hg
  rcases exists_hom_ne_zero_of_centralize_fermion hι hι' (b.inr ≫ e.inv) φ hφ N ha hb' hca hcb
    hg with ⟨g', hg'⟩ | ⟨g', hg'⟩
  · exact Or.inl (schur _ g' hg')
  · exact Or.inr (schur _ g' hg')

/-- **The local modules over the diagonal algebra have trivial Müger centre.**  In the setting
of `TensorCat.Sixteen.nonempty_iso_freeFunctor_obj_of_simple`: a transparent simple local
module centralizes the free module `T (ι f, 𝟙) ⊗ A`, so is the unit module or that free module,
and the latter is not transparent. -/
theorem hasTrivialMugerCenter_localMod (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (h : ∀ c : SVec.1, Centralize (T.obj (ι.obj c, 𝟙_ K)) A) (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)))
    (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl)
    (φ : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⊗
      T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (hφ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) :
    HasTrivialMugerCenter (LocalMod A) := by
  have := hι.isFusion
  have := hι'.isFusion
  have hP : IsFusion ℂ P := hT.isFusion
  have hL : IsFusion ℂ (LocalMod A) := LocalMod.isFusion_of_binaryBicone ℂ A hA b e hb φ hφ
  let _ := Functor.constUnitMonoidalB SVec.1 (D := K)
  let _ := prodConstCompBraided ι T hT'
  obtain ⟨L, hL'⟩ := exists_localMod_not_centralize hι hι' hT hT' A h b hb e hη
  exact SVec.hasTrivialMugerCenter_of_not_centralize _
    (fun N hN hc =>
      nonempty_iso_freeFunctor_obj_of_simple hι hι' hT hT' h hA b hb e hη φ hφ N hN hc) L hL'

/-- **The centralizer of `sVec` in the local modules over the diagonal algebra.**  In the
setting of `TensorCat.Sixteen.nonempty_iso_freeFunctor_obj_of_simple`, the local `A`-modules
that centralize the free modules `T (ι c, 𝟙) ⊗ A`, for `c` a super vector space, are the
modules isomorphic to these free modules. -/
theorem centralizer_map_mugerCenter_freeFunctor (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (h : ∀ c : SVec.1, Centralize (T.obj (ι.obj c, 𝟙_ K)) A) (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)))
    (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl)
    (φ : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⊗
      T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (hφ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) :
    centralizer ((mugerCenter SVec.1).map (LocalMod.freeFunctor
        (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h)) =
      (LocalMod.freeFunctor
        (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h).essImage := by
  have := hι.isFusion
  have := hι'.isFusion
  have := hι.additive
  have hP : IsFusion ℂ P := hT.isFusion
  have hL : IsFusion ℂ (LocalMod A) := LocalMod.isFusion_of_binaryBicone ℂ A hA b e hb φ hφ
  have hadd := hT.additive_prod'_const_comp ι (𝟙_ K)
  let _ := Functor.constUnitMonoidalB SVec.1 (D := K)
  let _ := prodConstCompBraided ι T hT'
  exact SVec.centralizer_map_mugerCenter_eq_essImage _ fun N hN hc =>
    nonempty_iso_freeFunctor_obj_of_simple hι hι' hT hT' h hA b hb e hη φ hφ N hN hc

/-- **The diagonal condensation of two minimal extensions of `sVec` is a minimal extension.**
Let `ι : sVec ⥤ M` and `ι' : sVec ⥤ K` be minimal extensions of super vector spaces,
`T : M × K ⥤ P` a Deligne product that is braided for the product braiding, and `A` a
condensable algebra on a direct sum of the unit object and `X = T (ι f, ι' f)`, with unit the
inclusion of the unit object and multiplication on `X ⊗ X` an isomorphism `X ⊗ X ≅ 𝟙` followed
by the unit, that the objects `T (ι c, 𝟙)` centralize.  Then the free module functor
`c ↦ T (ι c, 𝟙) ⊗ A` to the local `A`-modules is a minimal extension of `sVec`. -/
theorem isMinimalExtension_freeFunctor_diagonal (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T) (A : P)
    [MonObj A] [IsCommMonObj A] (h : ∀ c : SVec.1, Centralize (T.obj (ι.obj c, 𝟙_ K)) A)
    (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)))
    (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl)
    (φ : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⊗
      T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (hφ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) :
    letI := Functor.constUnitMonoidalB SVec.1 (D := K)
    letI := prodConstCompBraided ι T hT'
    IsMinimalExtension (LocalMod.freeFunctor
      (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h) :=
  isMinimalExtension_freeFunctor hι hι' hT hT' A h hA b hb e hη φ hφ
    (hasTrivialMugerCenter_localMod hι hι' hT hT' h hA b hb e hη φ hφ)
    (centralizer_map_mugerCenter_freeFunctor hι hι' hT hT' h hA b hb e hη φ hφ)

end Sixteen

end TensorCat
