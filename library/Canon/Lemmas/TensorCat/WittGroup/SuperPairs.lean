/-
Tensor products over super vector spaces as pairs of embeddings with centralizing images.
-/
import Canon.Lemmas.DeligneProduct.BraidedExtension
import Canon.Lemmas.ModularExtension.Sixteen.CentralizerCriterion
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.VecG.SimpleFamily
import Canon.Lemmas.TensorCat.WittGroup.LocalFactor
import Canon.Lemmas.TensorCat.WittGroup.Products
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation

/-!
# Tensor products over super vector spaces and pairs of embeddings

Let `e : sVec ⥤ D` and `e' : sVec ⥤ D'` embed super vector spaces in the Müger centres of two
braided fusion categories over an algebraically closed field of characteristic zero, and write
`ψ` for the odd line.

* `TensorCat.IsSuperTensorProduct.isFusion`, `TensorCat.IsSuperTensorProduct.two_mul_FPdimCat`:
  a tensor product over `sVec` is a fusion category, with half the product of the dimensions.
* `TensorCat.IsSuperTensorProduct.exists_pair`: it has fully faithful braided embeddings of the
  factors with centralizing images that agree on the odd lines and generate it.
* `TensorCat.IsSuperTensorProduct.exists_lift_of_pair`: if the image of `e` is the Müger centre of
  `D`, fully faithful braided functors on the factors with centralizing images that agree on the
  odd lines extend to a fully faithful braided functor on the tensor product.
* `TensorCat.exists_isSuperTensorProduct_of_fusion`: tensor products over `sVec` exist.
* `TensorCat.isSuperTensorProduct_of_pair`: a category with such a pair is a tensor product as
  soon as it has the expected dimension.
* `TensorCat.IsSuperTensorProduct.of_isBraidedEquivalent`: invariance under braided equivalence.
* `TensorCat.mugerCenter_map_of_generation`, `TensorCat.centralize_map_of_generation`,
  `TensorCat.essImage_comp_eq_mugerCenter_of_generation`: consequences of generation, in
  particular that the Müger centre of the product is `sVec`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology MonObj
open Functor.LaxMonoidal

universe w v u u₁ u₂ u₃ u₄

namespace TensorCat

section Fusion

variable (k : Type w) [Field k] {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalCategory Q] [IsFusion k Q]

include k in
/-- A simple object with a non-zero morphism to an object is a retract of it. -/
theorem nonempty_retract_of_hom_ne_zero {S W : Q} [Simple S] (f : S ⟶ W) (hf : f ≠ 0) :
    Nonempty (Retract S W) := by
  have := IsLocallyFinite.hasKernels k Q
  obtain ⟨n, T, bc, hT, ⟨hbc⟩, ⟨j⟩⟩ := exists_bicone_simple k W
  obtain ⟨l, hl⟩ : ∃ l, f ≫ j.hom ≫ bc.π l ≠ 0 := by
    by_contra h
    push Not at h
    refine hf ?_
    have h1 : f = ∑ l, (f ≫ j.hom ≫ bc.π l) ≫ bc.ι l ≫ j.inv := by
      calc f = f ≫ j.hom ≫ (∑ l, bc.π l ≫ bc.ι l) ≫ j.inv := by
            rw [IsBilimit.total hbc, Category.id_comp, j.hom_inv_id, Category.comp_id]
        _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [h1]
    simp only [h, zero_comp, Finset.sum_const_zero]
  have := hT l
  have : IsIso (f ≫ j.hom ≫ bc.π l) := isIso_of_hom_simple hl
  exact ⟨⟨f, j.hom ≫ bc.π l ≫ inv (f ≫ j.hom ≫ bc.π l), by
    simpa only [Category.assoc] using IsIso.hom_inv_id (f ≫ j.hom ≫ bc.π l)⟩⟩

include k in
/-- A simple object with a non-zero morphism from an object is a retract of it. -/
theorem nonempty_retract_of_hom_to_simple_ne_zero [IsAlgClosed k] {S W : Q} [Simple S] (f : W ⟶ S)
    (hf : f ≠ 0) : Nonempty (Retract S W) := by
  have := fun X Y : Q => IsLocallyFinite.finite_hom (k := k) X Y
  have hpos : 0 < Module.finrank k (S ⟶ W) := by
    rw [finrank_hom_simple_comm]
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩
  obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  exact nonempty_retract_of_hom_ne_zero k g hg

attribute [local instance] Functor.Monoidal.mapExactPairing

variable [IsAlgClosed k] [BraidedCategory Q]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {D' : Type u₂} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D'] [IsFusion k D']

include k in
omit [BraidedCategory D'] in
/-- Let `F` be a fully faithful braided functor and `G` a monoidal functor with centralizing
images.  A simple object `x` such that `F x ⊗ G y` maps non-trivially to an object centralizing
the image of `F` is transparent. -/
theorem mugerCenter_of_hom_tensor_ne_zero (F : D ⥤ Q) [F.Braided] [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] (G : D' ⥤ Q) [G.Monoidal]
    (h : ∀ z z', Centralize (F.obj z) (G.obj z')) {x : D} [Simple x] {y : D'} {N : Q}
    (hN : ∀ z, Centralize N (F.obj z)) (f : F.obj x ⊗ G.obj y ⟶ N) (hf : f ≠ 0) :
    mugerCenter D x := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Q)
  let _ : RigidCategory D' := IsMultitensor.rigidCategory k D'
  have := simple_map_of_fullyFaithful k F x
  let g : F.obj x ⟶ N ⊗ G.obj (yᘁ : D') :=
    tensorRightHomEquiv (F.obj x) (G.obj y) (G.obj (yᘁ : D')) N f
  have hg : g ≠ 0 := fun h0 => hf (by
    rw [← (tensorRightHomEquiv (F.obj x) (G.obj y) (G.obj (yᘁ : D')) N).symm_apply_apply f]
    change (tensorRightHomEquiv _ _ _ N).symm g = 0
    rw [h0]
    change (0 : F.obj x ⟶ N ⊗ G.obj (yᘁ : D')) ▷ _ ≫ _ = 0
    rw [MonoidalPreadditive.zero_whiskerRight, zero_comp])
  obtain ⟨r⟩ := nonempty_retract_of_hom_ne_zero k g hg
  rw [mugerCenter_iff]
  exact fun z => Centralize.of_map F ((Centralize.tensor_left (hN z) (h z _).symm).of_retract r)

omit [BraidedCategory Q] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsFusion k D]
  [Linear k D'] [MonoidalCategory D'] [BraidedCategory D'] [IsFusion k D'] in
/-- Simple objects of `Q` receive non-zero morphisms from products of values of `F` and `F'` on
simple objects; then an object that centralizes the images of `Φ ∘ F` and of `Φ ∘ F'` centralizes
the image of the monoidal functor `Φ`. -/
theorem centralize_map_of_generation {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalCategory M] [BraidedCategory M] [IsFusion k M] (F : D ⥤ Q) (F' : D' ⥤ Q)
    (hgen : ∀ N : Q, Simple N → ∃ (a : D) (b : D') (f : F.obj a ⊗ F'.obj b ⟶ N),
      Simple a ∧ Simple b ∧ f ≠ 0)
    (Φ : Q ⥤ M) [Φ.Monoidal] [Φ.Additive] (W : M) (h : ∀ a, Centralize W (Φ.obj (F.obj a)))
    (h' : ∀ b, Centralize W (Φ.obj (F'.obj b))) (N : Q) : Centralize W (Φ.obj N) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  obtain ⟨n, S, bc, hS, ⟨hbc⟩, ⟨j⟩⟩ := exists_bicone_simple k N
  refine Centralize.symm ((Centralize.of_isBilimit (isBilimitOfPreserves Φ hbc) fun l =>
    ?_).of_iso_left (Φ.mapIso j.symm))
  have := hS l
  obtain ⟨a, b, f, -, -, hf⟩ := hgen (S l) (hS l)
  obtain ⟨r⟩ := nonempty_retract_of_hom_to_simple_ne_zero k f hf
  exact (Centralize.tensor_left (h a).symm (h' b).symm).of_retract
    ((r.map Φ).trans (Retract.ofIso (Functor.Monoidal.μIso Φ _ _).symm))

include k in
omit [Linear k D] [IsFusion k D] [Linear k D'] [MonoidalCategory D'] [BraidedCategory D']
  [IsFusion k D'] in
/-- With generation, the values of `F` on transparent objects are transparent. -/
theorem mugerCenter_map_of_generation (F : D ⥤ Q) [F.Braided] (F' : D' ⥤ Q)
    (h : ∀ a b, Centralize (F.obj a) (F'.obj b))
    (hgen : ∀ N : Q, Simple N → ∃ (a : D) (b : D') (f : F.obj a ⊗ F'.obj b ⟶ N),
      Simple a ∧ Simple b ∧ f ≠ 0)
    {x : D} (hx : mugerCenter D x) : mugerCenter Q (F.obj x) := by
  rw [mugerCenter_iff]
  exact centralize_map_of_generation k F F' hgen (𝟭 Q) (F.obj x)
    (fun a => Centralize.map F ((mugerCenter_iff D).1 hx a)) (h x)

end Fusion

section Odd

variable (k : Type v) [Field k] [IsAlgClosed k]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  (e : (SuperVec k).1 ⥤ D) [e.Monoidal] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]

omit [IsAlgClosed k] [Linear k D] [BraidedCategory D] [IsFusion k D] [e.Linear k] [e.Faithful] in
/-- There is no non-zero morphism from the image of the odd line to the unit object. -/
theorem SuperVec.hom_map_fermionLine_unit_eq_zero
    (g : e.obj (SuperVec.fermionLine k) ⟶ 𝟙_ D) : g = 0 := by
  obtain ⟨g₀, hg₀⟩ := e.map_surjective (g ≫ ε e)
  have h0 : g₀ = 0 := VecG.single_hom_eq_zero (by decide) g₀
  rw [h0, e.map_zero] at hg₀
  rw [← cancel_mono (ε e), zero_comp, ← hg₀]

/-- When the image of `sVec` is the Müger centre, the simple transparent objects are the unit
object and the image of the odd line. -/
theorem iso_unit_or_iso_map_fermionLine (he : e.essImage = mugerCenter D) {x : D} [Simple x]
    (hx : mugerCenter D x) :
    Nonempty (x ≅ 𝟙_ D) ∨ Nonempty (x ≅ e.obj (SuperVec.fermionLine k)) := by
  have := SuperVec.isFusion k
  obtain ⟨V, ⟨i⟩⟩ := (he ▸ hx : e.essImage x)
  have hend : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x := fun f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k x inferInstance f
  have hV : Simple V := by
    refine simple_of_finrank_end_eq_one k V ?_
    have E := (LinearEquiv.ofBijective (e.mapLinearMap k (X := V) (Y := V))
      ⟨e.map_injective, e.map_surjective⟩).trans (Linear.homCongr k i i)
    rw [E.finrank_eq]
    refine (finrank_eq_one_iff_of_nonzero' (𝟙 x) (id_nonzero x)).2 fun f => ?_
    obtain ⟨c, hc⟩ := hend f
    exact ⟨c, hc.symm⟩
  obtain ⟨g, ⟨s⟩, -⟩ := VecG.existsUnique_iso_single_of_simple _ V hV
  have hg : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
    decide
  rcases hg g with rfl | rfl
  · exact Or.inl ⟨i.symm ≪≫ e.mapIso s ≪≫ (Functor.Monoidal.εIso e).symm⟩
  · exact Or.inr ⟨i.symm ≪≫ e.mapIso s⟩

end Odd

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {D' : Type u₂} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D'] [IsFusion k D']
  (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (e' : (SuperVec k).1 ⥤ D') [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

section Center

variable {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [BraidedCategory Q] [IsFusion k Q]
  (F : D ⥤ Q) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
  (F' : D' ⥤ Q) [F'.Braided] [F'.Additive] [F'.Linear k] [F'.Full] [F'.Faithful]

omit [CharZero k] in
/-- The Müger centre of a category generated by two centralizing copies of `D` and `D'` that
agree on the odd lines is the common image of super vector spaces, when that is the Müger centre
of each factor. -/
theorem essImage_comp_eq_mugerCenter_of_generation (he : e.essImage = mugerCenter D)
    (he' : e'.essImage = mugerCenter D') (h : ∀ a b, Centralize (F.obj a) (F'.obj b))
    (hi : F.obj (e.obj (SuperVec.fermionLine k)) ≅ F'.obj (e'.obj (SuperVec.fermionLine k)))
    (hgen : ∀ N : Q, Simple N → ∃ (a : D) (b : D') (f : F.obj a ⊗ F'.obj b ⟶ N),
      Simple a ∧ Simple b ∧ f ≠ 0) :
    (e ⋙ F).essImage = mugerCenter Q := by
  have := SuperVec.isFusion k
  have := IsLocallyFinite.hasKernels k Q
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Q)
  have := IsLocallyFinite.hasFiniteBiproducts k (SuperVec k).1
  refine le_antisymm ?_ fun X hX => ?_
  · rintro X ⟨V, ⟨i⟩⟩
    exact centralizer_of_iso i (mugerCenter_map_of_generation k F F' h hgen
      (he ▸ e.obj_mem_essImage V))
  · let ψ := SuperVec.fermionLine k
    have hall : ∀ S : Q, Simple S → mugerCenter Q S → (e ⋙ F).essImage S := by
      intro S hS hSc
      obtain ⟨a, b, f, ha, hb, hf⟩ := hgen S hS
      have ha' : mugerCenter D a := mugerCenter_of_hom_tensor_ne_zero k F F' h
        (fun z => (mugerCenter_iff Q).1 hSc _) f hf
      have hb' : mugerCenter D' b := mugerCenter_of_hom_tensor_ne_zero k F' F
        (fun z z' => (h z' z).symm) (fun z => (mugerCenter_iff Q).1 hSc _)
        ((β_ (F'.obj b) (F.obj a)).hom ≫ f)
        fun h0 => hf ((cancel_epi (β_ (F'.obj b) (F.obj a)).hom).1 (h0.trans comp_zero.symm))
      obtain ⟨t'⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k (e' ⋙ F')
      have key : ∀ W : Q, Simple W → (e ⋙ F).essImage W → (F.obj a ⊗ F'.obj b ≅ W) →
          (e ⋙ F).essImage S := fun W hW hWi s => by
        have : IsIso (s.inv ≫ f) := isIso_of_hom_simple
          fun h0 => hf ((cancel_epi s.inv).1 (h0.trans comp_zero.symm))
        exact (e ⋙ F).essImage.prop_of_iso (asIso (s.inv ≫ f)) hWi
      have hψ : Simple (F.obj (e.obj ψ)) := by
        obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k (e ⋙ F)
        exact simple_of_tensor_self_iso_unit k t
      have h1 : Simple (𝟙_ Q) := IsFusion.simple_unit k Q
      have h1i : (e ⋙ F).essImage (𝟙_ Q) :=
        ⟨𝟙_ (SuperVec k).1, ⟨(Functor.Monoidal.εIso (e ⋙ F)).symm⟩⟩
      have hψi : (e ⋙ F).essImage (F.obj (e.obj ψ)) := (e ⋙ F).obj_mem_essImage ψ
      rcases iso_unit_or_iso_map_fermionLine k e he ha' with ⟨⟨ea⟩⟩ | ⟨⟨ea⟩⟩ <;>
        rcases iso_unit_or_iso_map_fermionLine k e' he' hb' with ⟨⟨eb⟩⟩ | ⟨⟨eb⟩⟩
      · exact key _ h1 h1i (((F.mapIso ea ≪≫ (Functor.Monoidal.εIso F).symm) ⊗ᵢ
          (F'.mapIso eb ≪≫ (Functor.Monoidal.εIso F').symm)) ≪≫ λ_ _)
      · exact key _ hψ hψi (((F.mapIso ea ≪≫ (Functor.Monoidal.εIso F).symm) ⊗ᵢ
          (F'.mapIso eb ≪≫ hi.symm)) ≪≫ λ_ _)
      · exact key _ hψ hψi ((F.mapIso ea ⊗ᵢ
          (F'.mapIso eb ≪≫ (Functor.Monoidal.εIso F').symm)) ≪≫ ρ_ _)
      · exact key _ h1 h1i (((F.mapIso ea ≪≫ hi) ⊗ᵢ F'.mapIso eb) ≪≫ t')
    obtain ⟨n, S, bc, hS, ⟨hbc⟩, ⟨j⟩⟩ := exists_bicone_simple k X
    refine (e ⋙ F).essImage.prop_of_iso j.symm (essImage_of_isBilimit (e ⋙ F) hbc fun l =>
      hall _ (hS l) ?_)
    exact centralizer_of_retract ⟨bc.ι l ≫ j.inv, j.hom ≫ bc.π l, by simp⟩ hX

end Center

section Presentation

variable {R : Type u₃} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalCategory R]
  [BraidedCategory R] [MonoidalPreadditive R] [MonoidalLinear k R] [HasCoequalizers R]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {T : D × D' ⥤ R} [T.Monoidal] {E : R} [MonObj E] [IsCommMonObj E]
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion k M]
  (G : D ⥤ M) [G.Braided] [G.Additive] [G.Linear k] [G.Full] [G.Faithful]
  (G' : D' ⥤ M) [G'.Braided] [G'.Additive] [G'.Linear k] [G'.Full] [G'.Faithful]

open LocalMod in
omit [CharZero k] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful] [G'.Faithful] in
/-- **Extension of a pair to the local modules.**  Let `T : D × D' ⥤ R` be a braided Deligne
product and `E = 𝟙 ⊕ T (e ψ, e' ψ)`, where the image of `e` is the Müger centre of `D`.  Fully
faithful braided functors `G`, `G'` on the factors with centralizing images and
`G (e ψ) ≅ G' (e' ψ)` extend to a fully faithful braided functor on the local modules. -/
theorem exists_fullyFaithful_localMod_of_pair (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hE : IsCondensable k E) (hc : ∀ W : R, Centralize W E)
    (b : BinaryBicone (𝟙_ R)
      (T.obj (e.obj (SuperVec.fermionLine k), e'.obj (SuperVec.fermionLine k))))
    (i : E ≅ b.pt) (hbil : b.IsBilimit) (hη : η[E] ≫ i.hom = b.inl)
    (φ : T.obj (e.obj (SuperVec.fermionLine k), e'.obj (SuperVec.fermionLine k)) ⊗
      T.obj (e.obj (SuperVec.fermionLine k), e'.obj (SuperVec.fermionLine k)) ≅ 𝟙_ R)
    (hμ : ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E])
    (he : e.essImage = mugerCenter D) (h : ∀ X Y, Centralize (G.obj X) (G'.obj Y))
    (hi : G.obj (e.obj (SuperVec.fermionLine k)) ≅ G'.obj (e'.obj (SuperVec.fermionLine k))) :
    ∃ (Ψ : LocalMod E ⥤ M) (_ : Ψ.Braided), Ψ.Additive ∧ Ψ.Linear k ∧ Ψ.Full ∧ Ψ.Faithful ∧
      (∀ a, Nonempty (Ψ.obj ((freeFunctor (fstFunctor T) fun _ => hc _).obj a) ≅ G.obj a)) ∧
      ∀ a, Nonempty (Ψ.obj ((freeFunctor (sndFunctor T) fun _ => hc _).obj a) ≅ G'.obj a) := by
  have hR : IsFusion k R := hT.isFusion
  have hL : IsFusion k (LocalMod E) := isFusion_of_binaryBicone k E hE b i hbil φ hμ
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D')
  have := IsMultitensor.monoidalLinear (k := k) (C := D')
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  have := IsLocallyFinite.hasFiniteBiproducts k M
  have := IsLocallyFinite.hasKernels k (LocalMod E)
  have := IsLocallyFinite.hasKernels k M
  have := IsLocallyFinite.hasKernels k D'
  obtain ⟨Φ, _, _, _, hΦ⟩ := hT.exists_braided_extension hb G G' h
  let ψ := SuperVec.fermionLine k
  let X := T.obj (e.obj ψ, e'.obj ψ)
  obtain ⟨t'⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k (e' ⋙ G')
  let w : Φ.obj X ≅ 𝟙_ M := (hΦ _ _).some ≪≫ whiskerRightIso hi _ ≪≫ t'
  -- the scalar that makes the evaluation of the algebra multiplicative
  let l₁ : Φ.obj X ⊗ Φ.obj X ≅ 𝟙_ M := (w ⊗ᵢ w) ≪≫ λ_ (𝟙_ M)
  let l₂ : Φ.obj X ⊗ Φ.obj X ≅ 𝟙_ M := Functor.Monoidal.μIso Φ X X ≪≫ Φ.mapIso φ ≪≫
    (Functor.Monoidal.εIso Φ).symm
  obtain ⟨s, hs⟩ : ∃ s : k, (s * s) • l₁.hom = l₂.hom := by
    obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := M)).2 (l₁.inv ≫ l₂.hom)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
    refine ⟨s, ?_⟩
    rw [← pow_two, hs, ← cancel_epi l₁.inv, Linear.comp_smul, Iso.inv_hom_id, ← hc,
      Algebra.algebraMap_eq_smul_one]
    rfl
  let ev : Φ.obj E ⟶ 𝟙_ M := Φ.map (i.hom ≫ b.fst) ≫ Functor.OplaxMonoidal.η Φ +
    s • (Φ.map (i.hom ≫ b.snd) ≫ w.hom)
  have hev₀ : Φ.map η[E] ≫ ev = Functor.OplaxMonoidal.η Φ := by
    simp only [ev, Preadditive.comp_add, Linear.comp_smul, ← Category.assoc, ← Φ.map_comp, hη,
      b.inl_fst, b.inl_snd, Φ.map_id, Φ.map_zero, Category.id_comp, zero_comp, smul_zero,
      add_zero]
  have hev₁ : Φ.map (b.inr ≫ i.inv) ≫ ev = s • w.hom := by
    simp only [ev, Preadditive.comp_add, Linear.comp_smul, ← Category.assoc, ← Φ.map_comp]
    simp
  have he₁ : ε Φ ≫ Φ.map η[E] ≫ ev = 𝟙 (𝟙_ M) := by
    rw [hev₀, Functor.Monoidal.ε_η]
  have he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ ev =
      (ev ⊗ₘ ev) ≫ (λ_ (𝟙_ M)).hom := by
    have hid : 𝟙 (Φ.obj E) = Φ.map (i.hom ≫ b.fst) ≫ Φ.map η[E] +
        Φ.map (i.hom ≫ b.snd) ≫ Φ.map (b.inr ≫ i.inv) := by
      have hη' : η[E] = b.inl ≫ i.inv := by
        rw [← hη, Category.assoc, i.hom_inv_id, Category.comp_id]
      have ht : (i.hom ≫ b.fst) ≫ η[E] + (i.hom ≫ b.snd) ≫ b.inr ≫ i.inv = 𝟙 E := by
        rw [hη', Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc b.fst,
          ← Category.assoc b.snd, ← Preadditive.add_comp, IsBilimit.binary_total hbil,
          Category.id_comp, i.hom_inv_id]
      rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_add, ht, Φ.map_id]
    -- both sides agree on the four summands
    have ext4 : ∀ {g g' : Φ.obj E ⊗ Φ.obj E ⟶ 𝟙_ M},
        (Φ.map η[E] ⊗ₘ Φ.map η[E]) ≫ g = (Φ.map η[E] ⊗ₘ Φ.map η[E]) ≫ g' →
        (Φ.map η[E] ⊗ₘ Φ.map (b.inr ≫ i.inv)) ≫ g =
          (Φ.map η[E] ⊗ₘ Φ.map (b.inr ≫ i.inv)) ≫ g' →
        (Φ.map (b.inr ≫ i.inv) ⊗ₘ Φ.map η[E]) ≫ g =
          (Φ.map (b.inr ≫ i.inv) ⊗ₘ Φ.map η[E]) ≫ g' →
        (Φ.map (b.inr ≫ i.inv) ⊗ₘ Φ.map (b.inr ≫ i.inv)) ≫ g =
          (Φ.map (b.inr ≫ i.inv) ⊗ₘ Φ.map (b.inr ≫ i.inv)) ≫ g' → g = g' := by
      intro g g' h00 h01 h10 h11
      rw [← Category.id_comp g, ← Category.id_comp g', ← id_tensorHom_id, hid]
      simp only [MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
        Preadditive.add_comp, ← tensorHom_comp_tensorHom, Category.assoc, h00, h01, h10, h11]
    refine ext4 ?_ ?_ ?_ ?_
    · rw [μ_natural_assoc, ← Φ.map_comp_assoc, MonObj.one_mul_hom, Φ.map_comp, Category.assoc,
        hev₀, tensorHom_comp_tensorHom_assoc, hev₀, MonoidalCategory.tensorHom_def,
        Category.assoc, leftUnitor_naturality, Functor.LaxMonoidal.left_unitality]
      simp
    · rw [μ_natural_assoc, ← Φ.map_comp_assoc, MonObj.one_mul_hom, Φ.map_comp, Category.assoc,
        hev₁, tensorHom_comp_tensorHom_assoc, hev₀, hev₁, MonoidalCategory.tensorHom_def,
        Category.assoc, leftUnitor_naturality, Functor.LaxMonoidal.left_unitality]
      simp
    · rw [μ_natural_assoc, ← Φ.map_comp_assoc, MonObj.mul_one_hom, Φ.map_comp, Category.assoc,
        hev₁, tensorHom_comp_tensorHom_assoc, hev₀, hev₁, MonoidalCategory.tensorHom_def',
        Category.assoc, unitors_equal, rightUnitor_naturality, Functor.LaxMonoidal.right_unitality]
      simp
    · rw [μ_natural_assoc, ← Φ.map_comp_assoc, hμ, Φ.map_comp, Category.assoc, hev₀,
        tensorHom_comp_tensorHom_assoc, hev₁]
      simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
        Category.assoc]
      exact hs.symm.trans (by simp only [l₁, X, ψ, Iso.trans_hom, tensorIso_hom,
        MonoidalCategory.tensorHom_def, Category.assoc])
  obtain ⟨Ψ, _, hΨa, hΨl, hΨf, ⟨α⟩, -⟩ :=
    LocalMod.exists_braided_factorization k hE hc Φ ev he₁ he₂
  have hG : ∀ a, Nonempty (Ψ.obj ((freeFunctor (fstFunctor T) fun _ => hc _).obj a) ≅
      G.obj a) := fun a => ⟨α.app (T.obj (a, 𝟙_ D')) ≪≫ (hΦ a (𝟙_ D')).some ≪≫
        whiskerLeftIso _ (Functor.Monoidal.εIso G').symm ≪≫ ρ_ _⟩
  have hG' : ∀ a, Nonempty (Ψ.obj ((freeFunctor (sndFunctor T) fun _ => hc _).obj a) ≅
      G'.obj a) := fun a => ⟨α.app (T.obj (𝟙_ D, a)) ≪≫ (hΦ (𝟙_ D) a).some ≪≫
        whiskerRightIso (Functor.Monoidal.εIso G).symm _ ≪≫ λ_ _⟩
  refine ⟨Ψ, inferInstance, hΨa, hΨl, ?_, hΨf, hG, hG'⟩
  -- fullness: only the unit object maps to the unit object
  refine full_of_forall_hom_unit_eq_zero k Ψ fun N hN f hf => ?_
  let iF := freeFunctor (fstFunctor T) fun _ => hc _
  let jF := freeFunctor (sndFunctor T) fun _ => hc _
  obtain ⟨a, c, g, ha, hc', hg⟩ := exists_hom_freeFunctor_tensor_ne_zero k hT hc N
  obtain ⟨r⟩ := nonempty_retract_of_hom_to_simple_ne_zero k g hg
  let p := (hG a).some
  let p' := (hG' c).some
  let q : G.obj a ⊗ G'.obj c ⟶ 𝟙_ M :=
    (p.inv ⊗ₘ p'.inv) ≫ Functor.LaxMonoidal.μ Ψ _ _ ≫ Ψ.map r.r ≫ f
  have hq : q ≠ 0 := fun h0 => hf (by
    have h1 : Ψ.map r.r ≫ f = 0 := by
      rw [← cancel_epi (Functor.LaxMonoidal.μ Ψ _ _), ← cancel_epi (p.inv ⊗ₘ p'.inv), comp_zero,
        comp_zero]
      exact h0
    rw [← Category.id_comp f, ← Ψ.map_id, ← r.retract, Ψ.map_comp, Category.assoc, h1, comp_zero])
  have ha' : mugerCenter D a :=
    mugerCenter_of_hom_tensor_ne_zero k G G' h (fun z => centralize_unit_left _) q hq
  have := IsFusion.simple_unit k (LocalMod E)
  have key : ∀ (W : LocalMod E), Simple W → (iF.obj a ⊗ jF.obj c ≅ W) → Nonempty (N ≅ W) :=
    fun W hW s => by
      have : IsIso (s.inv ≫ g) := isIso_of_hom_simple
        fun h0 => hg ((cancel_epi s.inv).1 (h0.trans comp_zero.symm))
      exact ⟨(asIso (s.inv ≫ g)).symm⟩
  have hunit : ∀ (z : D') [Simple z] (o : G'.obj z ⟶ 𝟙_ M), o ≠ 0 → Nonempty (z ≅ 𝟙_ D') :=
    fun z _ o ho => by
      have := IsFusion.simple_unit k D'
      obtain ⟨o', ho'⟩ := G'.map_surjective (o ≫ ε G')
      have : IsIso o' := isIso_of_hom_simple fun h0 => ho (by
        rw [← cancel_mono (ε G'), ← ho', h0, G'.map_zero, zero_comp])
      exact ⟨asIso o'⟩
  rcases iso_unit_or_iso_map_fermionLine k e he ha' with ⟨⟨ea⟩⟩ | ⟨⟨ea⟩⟩
  · let u : G.obj a ≅ 𝟙_ M := G.mapIso ea ≪≫ (Functor.Monoidal.εIso G).symm
    obtain ⟨ec⟩ := hunit c ((λ_ _).inv ≫ u.inv ▷ _ ≫ q) fun h0 => hq (by
      rwa [← comp_zero (f := (λ_ _).inv), cancel_epi, ← comp_zero (f := u.inv ▷ _),
        cancel_epi] at h0)
    exact key _ inferInstance (((iF.mapIso ea ≪≫ (Functor.Monoidal.εIso iF).symm) ⊗ᵢ
      (jF.mapIso ec ≪≫ (Functor.Monoidal.εIso jF).symm)) ≪≫ λ_ _)
  · obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e'
    let m : G'.obj (e'.obj ψ ⊗ c) ≅ G.obj a ⊗ G'.obj c :=
      (Functor.Monoidal.μIso G' _ _).symm ≪≫ whiskerRightIso (hi.symm ≪≫ G.mapIso ea.symm) _
    have := (simple_of_tensor_self_iso_unit k t)
    have hsimple : Simple (e'.obj ψ ⊗ c) :=
      ((FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).2
        (GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k t)).simple_tensor_left
          k c
    obtain ⟨ec⟩ := hunit (e'.obj ψ ⊗ c) (m.hom ≫ q)
      fun h0 => hq ((cancel_epi m.hom).1 (h0.trans comp_zero.symm))
    let ec' : c ≅ e'.obj ψ := (λ_ c).symm ≪≫ whiskerRightIso t.symm c ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ec ≪≫ ρ_ _
    obtain ⟨d⟩ := nonempty_freeFunctor_diagonal_iso k hE b hbil i φ hμ hc hT
      ((SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e).some) t
    exact key _ inferInstance (((iF.mapIso ea ≪≫ d) ⊗ᵢ jF.mapIso ec') ≪≫
      Functor.Monoidal.μIso jF _ _ ≪≫ jF.mapIso t ≪≫ (Functor.Monoidal.εIso jF).symm)

end Presentation

section Pair

variable {R : Type u₃} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalCategory R]
  [BraidedCategory R] [MonoidalPreadditive R] [MonoidalLinear k R] [HasCoequalizers R]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {T : D × D' ⥤ R} [T.Monoidal] {E : R} [MonObj E] [IsCommMonObj E]
  {Q : Type u₄} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [BraidedCategory Q]

open LocalMod in
omit [CharZero k] [e.Linear k] [e.Faithful] [e'.Linear k] [e'.Faithful] in
/-- A category equivalent to the local modules over `E = 𝟙 ⊕ T (e ψ, e' ψ)` contains centralizing
copies of `D` and `D'` that agree on the odd lines and generate it: the images of the free
modules. -/
theorem exists_pair_of_equivalence (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hE : IsCondensable k E) (hc : ∀ W : R, Centralize W E)
    (b : BinaryBicone (𝟙_ R)
      (T.obj (e.obj (SuperVec.fermionLine k), e'.obj (SuperVec.fermionLine k))))
    (i : E ≅ b.pt) (hbil : b.IsBilimit) (hη : η[E] ≫ i.hom = b.inl)
    (φ : T.obj (e.obj (SuperVec.fermionLine k), e'.obj (SuperVec.fermionLine k)) ⊗
      T.obj (e.obj (SuperVec.fermionLine k), e'.obj (SuperVec.fermionLine k)) ≅ 𝟙_ R)
    (hμ : ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E])
    (K : LocalMod E ⥤ Q) [K.Braided] [K.Additive] [K.Linear k] [K.IsEquivalence] :
    ∃ (F : D ⥤ Q) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (_ : F.Full) (_ : F.Faithful)
      (F' : D' ⥤ Q) (_ : F'.Braided) (_ : F'.Additive) (_ : F'.Linear k) (_ : F'.Full)
      (_ : F'.Faithful),
      (∀ a a', Centralize (F.obj a) (F'.obj a')) ∧
        Nonempty (F.obj (e.obj (SuperVec.fermionLine k)) ≅
          F'.obj (e'.obj (SuperVec.fermionLine k))) ∧
        (∀ N : Q, Simple N → ∃ (a : D) (a' : D') (f : F.obj a ⊗ F'.obj a' ⟶ N),
          Simple a ∧ Simple a' ∧ f ≠ 0) ∧
        (∀ a, Nonempty (F.obj a ≅ K.obj ((freeFunctor (fstFunctor T) fun _ => hc _).obj a))) ∧
        ∀ a, Nonempty (F'.obj a ≅ K.obj ((freeFunctor (sndFunctor T) fun _ => hc _).obj a)) := by
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  let iF := freeFunctor (fstFunctor T) fun _ => hc _
  let jF := freeFunctor (sndFunctor T) fun _ => hc _
  obtain ⟨_, _⟩ : iF.Full ∧ iF.Faithful :=
    freeFunctor_fstFunctor_full_and_faithful k hT hc b hbil i hη
      (SuperVec.hom_unit_map_fermionLine_eq_zero k e')
  obtain ⟨_, _⟩ : jF.Full ∧ jF.Faithful :=
    freeFunctor_sndFunctor_full_and_faithful k hT hc b hbil i hη
      (SuperVec.hom_unit_map_fermionLine_eq_zero k e)
  obtain ⟨d⟩ := nonempty_freeFunctor_diagonal_iso k hE b hbil i φ hμ hc hT
    (SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e).some
    (SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e').some
  refine ⟨iF ⋙ K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    jF ⋙ K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun a a' => Centralize.map K (Centralize.map (freeFunctor (𝟭 R) fun _ => hc _)
      (IsProdBraided.centralize_map_prod hb (centralize_unit_left a).symm
        (centralize_unit_left a'))),
    ⟨K.mapIso d⟩, fun N hN => ?_, fun a => ⟨Iso.refl _⟩, fun a => ⟨Iso.refl _⟩⟩
  have : Simple (K.obj (K.objPreimage N)) := Simple.of_iso (K.objObjPreimageIso N)
  have : Simple (K.objPreimage N) := Functor.simple_of_simple_obj K _
  obtain ⟨a, a', f, ha, ha', hf⟩ :=
    exists_hom_freeFunctor_tensor_ne_zero k hT hc (K.objPreimage N)
  refine ⟨a, a', Functor.LaxMonoidal.μ K _ _ ≫ K.map f ≫ (K.objObjPreimageIso N).hom,
    ha, ha', fun h0 => hf (K.map_injective ?_)⟩
  rw [K.map_zero, ← cancel_epi (Functor.LaxMonoidal.μ K _ _),
    ← cancel_mono (K.objObjPreimageIso N).hom, comp_zero, zero_comp, Category.assoc]
  exact h0

end Pair

variable {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [BraidedCategory Q]

omit [IsAlgClosed k] [CharZero k] in
/-- A braided linear equivalence has a braided linear inverse. -/
theorem exists_braided_inverse {L : Type u₄} [Category.{v} L] [Preadditive L] [Linear k L]
    [MonoidalCategory L] [BraidedCategory L] (H : Q ⥤ L) [H.Braided] [H.IsEquivalence]
    [H.Additive] [H.Linear k] :
    ∃ (K : L ⥤ Q) (_ : K.Braided) (_ : K.Additive) (_ : K.Linear k) (_ : K.IsEquivalence),
      ∀ X, Nonempty (H.obj (K.obj X) ≅ X) := by
  let eH := H.asEquivalence
  let _ : eH.functor.Braided := (inferInstance : H.Braided)
  let _ := inverseBraided eH
  have : eH.functor.Additive := inferInstanceAs H.Additive
  have : eH.functor.Linear k := inferInstanceAs (H.Linear k)
  exact ⟨eH.inverse, inferInstance, inferInstance, inferInstance, inferInstance,
    fun X => ⟨eH.counitIso.app X⟩⟩

namespace IsSuperTensorProduct

variable {e e'}

/-- A tensor product over `sVec` of fusion categories is a fusion category. -/
theorem isFusion (h : IsSuperTensorProduct k e e' Q) : IsFusion k Q := by
  obtain ⟨-, -, R, _, _, _, _, _, _, _, _, _, _, T, _, hT, -, E, _, _, hE,
    ⟨b, i, ⟨hbil⟩, -, φ, hμ⟩, H, _, _, _, _⟩ := h
  have hR : IsFusion k R := hT.isFusion
  have hL : IsFusion k (LocalMod E) := LocalMod.isFusion_of_binaryBicone k E hE b i hbil φ hμ
  obtain ⟨K, _, _, _, _, -⟩ := exists_braided_inverse k H
  exact IsTensorEquivalent.isFusion
    (⟨K, inferInstance, IsTensorFunctor.of_isEquivalence K, inferInstance⟩ :
      IsTensorEquivalent k (LocalMod E) Q)

/-- The dimension of a tensor product over `sVec` is half the product of those of the factors. -/
theorem two_mul_FPdimCat [IsFusion k Q] (h : IsSuperTensorProduct k e e' Q) :
    2 * FPdimCat k Q = FPdimCat k D * FPdimCat k D' := by
  obtain ⟨he, he', R, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, E, _, _, hE,
    ⟨b, i, ⟨hbil⟩, -, φ, hμ⟩, H, _, _, _, _⟩ := h
  have hR : IsFusion k R := hT.isFusion
  have hL : IsFusion k (LocalMod E) := LocalMod.isFusion_of_binaryBicone k E hE b i hbil φ hμ
  rw [FPdimCat_eq_two_mul_localMod k b hbil i φ
      (centralize_diagonalAlgebra k hT hb (he _ (e.obj_mem_essImage _))
        (he' _ (e'.obj_mem_essImage _)) b hbil i) hT,
    FPdimCat_eq_of_isTensorEquivalent k (IsBraidedEquivalent.isTensorEquivalent
      (⟨H, inferInstance, IsTensorFunctor.of_isEquivalence H, inferInstance⟩ :
        IsBraidedEquivalent k Q (LocalMod E)))]

/-- A tensor product over `sVec` contains centralizing copies of the two factors that agree on
the odd lines and generate it. -/
theorem exists_pair (h : IsSuperTensorProduct k e e' Q) :
    ∃ (F : D ⥤ Q) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (_ : F.Full) (_ : F.Faithful)
      (F' : D' ⥤ Q) (_ : F'.Braided) (_ : F'.Additive) (_ : F'.Linear k) (_ : F'.Full)
      (_ : F'.Faithful),
      (∀ a a', Centralize (F.obj a) (F'.obj a')) ∧
        Nonempty (F.obj (e.obj (SuperVec.fermionLine k)) ≅
          F'.obj (e'.obj (SuperVec.fermionLine k))) ∧
        ∀ N : Q, Simple N → ∃ (a : D) (a' : D') (f : F.obj a ⊗ F'.obj a' ⟶ N),
          Simple a ∧ Simple a' ∧ f ≠ 0 := by
  obtain ⟨he, he', R, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, E, _, _, hE,
    ⟨b, i, ⟨hbil⟩, hη, φ, hμ⟩, H, _, _, _, _⟩ := h
  obtain ⟨K, _, _, _, _, hK⟩ := exists_braided_inverse k H
  obtain ⟨F, i₁, i₂, i₃, i₄, i₅, F', j₁, j₂, j₃, j₄, j₅, h₁, h₂, h₃, -, -⟩ :=
    exists_pair_of_equivalence k e e' hT hb hE
      (centralize_diagonalAlgebra k hT hb (he _ (e.obj_mem_essImage _))
        (he' _ (e'.obj_mem_essImage _)) b hbil i) b i hbil hη φ hμ K
  exact ⟨F, i₁, i₂, i₃, i₄, i₅, F', j₁, j₂, j₃, j₄, j₅, h₁, h₂, h₃⟩

variable {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion k M]
  (G : D ⥤ M) [G.Braided] [G.Additive] [G.Linear k] [G.Full] [G.Faithful]
  (G' : D' ⥤ M) [G'.Braided] [G'.Additive] [G'.Linear k] [G'.Full] [G'.Faithful]

omit [G'.Faithful] in
/-- When the image of `e` is the Müger centre, fully faithful braided functors on the factors
with centralizing images that agree on the odd lines extend to a fully faithful braided functor
on a tensor product over `sVec`, along a pair of embeddings that generates it. -/
theorem exists_lift_of_pair (h : IsSuperTensorProduct k e e' Q)
    (he : e.essImage = mugerCenter D) (hc : ∀ a a', Centralize (G.obj a) (G'.obj a'))
    (hi : G.obj (e.obj (SuperVec.fermionLine k)) ≅ G'.obj (e'.obj (SuperVec.fermionLine k))) :
    ∃ (F : D ⥤ Q) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (_ : F.Full) (_ : F.Faithful)
      (F' : D' ⥤ Q) (_ : F'.Braided) (_ : F'.Additive) (_ : F'.Linear k) (_ : F'.Full)
      (_ : F'.Faithful) (Ψ : Q ⥤ M) (_ : Ψ.Braided) (_ : Ψ.Additive) (_ : Ψ.Linear k) (_ : Ψ.Full)
      (_ : Ψ.Faithful),
      (∀ a a', Centralize (F.obj a) (F'.obj a')) ∧
        Nonempty (F.obj (e.obj (SuperVec.fermionLine k)) ≅
          F'.obj (e'.obj (SuperVec.fermionLine k))) ∧
        (∀ N : Q, Simple N → ∃ (a : D) (a' : D') (f : F.obj a ⊗ F'.obj a' ⟶ N),
          Simple a ∧ Simple a' ∧ f ≠ 0) ∧
        (∀ a, Nonempty (Ψ.obj (F.obj a) ≅ G.obj a)) ∧
        ∀ a, Nonempty (Ψ.obj (F'.obj a) ≅ G'.obj a) := by
  obtain ⟨-, he', R, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, E, _, _, hE,
    ⟨b, i, ⟨hbil⟩, hη, φ, hμ⟩, H, _, _, _, _⟩ := h
  have hcE : ∀ W : R, Centralize W E :=
    centralize_diagonalAlgebra k hT hb (he.le _ (e.obj_mem_essImage _))
      (he' _ (e'.obj_mem_essImage _)) b hbil i
  obtain ⟨Ψ₀, _, _, _, _, _, hG, hG'⟩ := exists_fullyFaithful_localMod_of_pair k e e' G G'
    hT hb hE hcE b i hbil hη φ hμ he hc hi
  obtain ⟨K, _, _, _, _, hK⟩ := exists_braided_inverse k H
  obtain ⟨F, i₁, i₂, i₃, i₄, i₅, F', j₁, j₂, j₃, j₄, j₅, h₁, h₂, h₃, hF, hF'⟩ :=
    exists_pair_of_equivalence k e e' hT hb hE hcE b i hbil hη φ hμ K
  refine ⟨F, i₁, i₂, i₃, i₄, i₅, F', j₁, j₂, j₃, j₄, j₅, H ⋙ Ψ₀, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, h₁, h₂, h₃, fun a => ?_, fun a => ?_⟩
  · exact ⟨Ψ₀.mapIso (H.mapIso (hF a).some ≪≫ (hK _).some) ≪≫ (hG a).some⟩
  · exact ⟨Ψ₀.mapIso (H.mapIso (hF' a).some ≪≫ (hK _).some) ≪≫ (hG' a).some⟩

omit [G'.Faithful] in
/-- When the image of `e` is the Müger centre, fully faithful braided functors on the factors
with centralizing images that agree on the odd lines give a fully faithful braided functor on
their tensor products over `sVec`. -/
theorem exists_fullyFaithful_of_pair (h : IsSuperTensorProduct k e e' Q)
    (he : e.essImage = mugerCenter D) (hc : ∀ a a', Centralize (G.obj a) (G'.obj a'))
    (hi : G.obj (e.obj (SuperVec.fermionLine k)) ≅ G'.obj (e'.obj (SuperVec.fermionLine k))) :
    ∃ (Ψ : Q ⥤ M) (_ : Ψ.Braided), Ψ.Additive ∧ Ψ.Linear k ∧ Ψ.Full ∧ Ψ.Faithful := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, Ψ, hΨ, h₁, h₂, h₃, h₄, -⟩ :=
    exists_lift_of_pair k G G' h he hc hi
  exact ⟨Ψ, hΨ, h₁, h₂, h₃, h₄⟩

variable {Q' : Type u₄} [Category.{v} Q'] [Preadditive Q'] [Linear k Q'] [MonoidalCategory Q']
  [BraidedCategory Q']

/-- Being a tensor product over `sVec` is invariant under braided equivalence. -/
theorem of_isBraidedEquivalent (h : IsSuperTensorProduct k e e' Q)
    (hQ : IsBraidedEquivalent k Q' Q) : IsSuperTensorProduct k e e' Q' := by
  obtain ⟨he, he', R, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, E, _, _, hE, hp,
    H, _, _, _, _⟩ := h
  obtain ⟨G, _, ⟨_, _, _, _, _⟩, _⟩ := hQ
  exact ⟨he, he', R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance,
    hT, hb, E, inferInstance, inferInstance, hE, hp, G ⋙ H, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

end IsSuperTensorProduct

end TensorCat

namespace TensorCat

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type (u₁ + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {D' : Type u₂} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D'] [IsFusion k D']
  (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (e' : (SuperVec k).1 ⥤ D') [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

attribute [local instance] matCompletionLinear in
/-- **Existence of tensor products over `sVec`.**  Two braided fusion categories with `sVec`
embedded in their Müger centres have a fusion category as tensor product over `sVec`. -/
theorem exists_isSuperTensorProduct_of_fusion (he : e.essImage ≤ mugerCenter D)
    (he' : e'.essImage ≤ mugerCenter D') :
    ∃ (Q : Type (max (u₁ + 1) u₂ v)) (_ : Category.{v} Q) (_ : Preadditive Q) (_ : Linear k Q)
      (_ : MonoidalCategory Q) (_ : BraidedCategory Q),
      IsFusion k Q ∧ IsSuperTensorProduct k e e' Q := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D')
  have := IsMultitensor.monoidalLinear (k := k) (C := D')
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  let _ : RigidCategory D' := IsMultitensor.rigidCategory k D'
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := IsLocallyFinite.hasFiniteBiproducts k D'
  let T := DeligneProduct.box k D D'
  have hT : IsDeligneProduct k T := DeligneProduct.isDeligneProduct_box k D D'
  have hb : IsProdBraided T := DeligneProduct.isProdBraided_box k D D'
  have hR : IsFusion k (DeligneProduct k D D') := hT.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DeligneProduct k D D')
  have := IsMultitensor.monoidalLinear (k := k) (C := DeligneProduct k D D')
  have := hT.hasFiniteBiproducts
  let _ := IsLocallyFinite.toAbelian k (DeligneProduct k D D')
  let _ : RigidCategory (DeligneProduct k D D') := IsMultitensor.rigidCategory k _
  have : ∀ X : DeligneProduct k D D', PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have : ∀ X : DeligneProduct k D D', PreservesColimitsOfSize.{0, 0} (tensorRight X) := fun X =>
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e
  obtain ⟨t'⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e'
  obtain ⟨E, _, _, hE, b, i, ⟨hbil⟩, hη, φ, hμ⟩ := exists_diagonalAlgebra k hT hb t t'
    (SuperVec.braiding_map_fermionLine k e) (SuperVec.braiding_map_fermionLine k e')
    (SuperVec.hom_unit_map_fermionLine_eq_zero k e)
  exact ⟨LocalMod E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    LocalMod.isFusion_of_binaryBicone k E hE b i hbil φ hμ, he, he', DeligneProduct k D D',
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance, hT, hb, E,
    inferInstance, inferInstance, hE, ⟨b, i, ⟨hbil⟩, hη, φ, hμ⟩, 𝟭 _, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- **Recognition of tensor products over `sVec`.**  Let the image of `e` be the Müger centre.  A
braided fusion category `M` with centralizing copies of `D` and `D'` that agree on the odd lines
is their tensor product over `sVec` as soon as it has half the product of their dimensions. -/
theorem isSuperTensorProduct_of_pair (he : e.essImage = mugerCenter D)
    (he' : e'.essImage ≤ mugerCenter D')
    {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
    [BraidedCategory M] [IsFusion k M]
    (G : D ⥤ M) [G.Braided] [G.Additive] [G.Linear k] [G.Full] [G.Faithful]
    (G' : D' ⥤ M) [G'.Braided] [G'.Additive] [G'.Linear k] [G'.Full] [G'.Faithful]
    (hc : ∀ a a', Centralize (G.obj a) (G'.obj a'))
    (hi : G.obj (e.obj (SuperVec.fermionLine k)) ≅ G'.obj (e'.obj (SuperVec.fermionLine k)))
    (hd : 2 * FPdimCat k M = FPdimCat k D * FPdimCat k D') :
    IsSuperTensorProduct k e e' M := by
  obtain ⟨Q, _, _, _, _, _, _, hQ⟩ := exists_isSuperTensorProduct_of_fusion k e e' he.le he'
  obtain ⟨Ψ, _, _, _, _, _⟩ := hQ.exists_fullyFaithful_of_pair k G G' he hc hi
  have hd' := hQ.two_mul_FPdimCat k
  have : Ψ.EssSurj := essSurj_of_FPdimCat_le k Ψ (by linarith)
  have : Ψ.IsEquivalence := { }
  exact hQ.of_isBraidedEquivalent k
    (IsBraidedEquivalent.symm ⟨Ψ, inferInstance, IsTensorFunctor.of_isEquivalence Ψ, inferInstance⟩)

end TensorCat
