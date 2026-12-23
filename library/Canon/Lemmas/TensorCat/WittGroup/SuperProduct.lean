/-
The tensor product over super vector spaces with a superization is a Deligne product.
-/
import Canon.Lemmas.DeligneProduct.LinearLift
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.LocalModule.BosonCentralize
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.WittGroup.Products
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation
import Canon.Lemmas.TensorCat.WittGroup.Superization
import Canon.TensorCat.SuperTensorProduct

/-!
# The tensor product over `sVec` with `C ⊠ sVec`

Let `C` be a non-degenerate braided fusion category, let `T : C × sVec ⥤ P` exhibit `P` as the
braided Deligne product `C ⊠ sVec`, with `sVec` embedded by `e` as the second factor, and let `Z`
be a braided fusion category with `sVec` embedded by `f` in its Müger centre.  Then the tensor
products of `P` and `Z` over `sVec` are the braided Deligne products of `C` and `Z`:
`(C ⊠ sVec) ⊠_sVec Z = C ⊠ Z`.

In a Deligne product `R` of `P` and `Z` let `E = 𝟙 ⊕ (e ψ ⊠ f ψ)`, for `ψ` the odd line.  The
free modules on the objects `(c ⊠ 𝟙) ⊠ 𝟙` and on the objects `𝟙 ⊠ z` give two braided functors
to the local `E`-modules with centralizing images, the second one fully faithful; as
`FPdim E = 2`, the dimension of the local modules is the product of those of `C` and `Z`, so
these functors exhibit the local modules as a Deligne product
(`TensorCat.isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful`).

* `TensorCat.essImage_eq_mugerCenter_of_iso_sectR`: the image of `e` is the Müger centre
  of `P`.
* `TensorCat.exists_isDeligneProduct_localMod_superization`: the local `E`-modules are a braided
  Deligne product of `C` and `Z`.
* `TensorCat.exists_isDeligneProduct_of_isSuperTensorProduct`: so is every tensor product of `P`
  and `Z` over `sVec`.
* `TensorCat.isSuperTensorProduct_of_isDeligneProduct`: conversely, every braided Deligne product
  of `C` and `Z` is a tensor product of `P` and `Z` over `sVec`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u₁ u₂ u₃ u₄

namespace TensorCat

variable (k : Type v) [Field k]

section SuperVec

variable [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {P : Type u₂} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]

/-- An embedding of super vector spaces as the second factor of a braided Deligne product with a
non-degenerate category has the Müger centre as its image. -/
theorem essImage_eq_mugerCenter_of_iso_sectR (hC : HasTrivialMugerCenter C)
    {T : C × (SuperVec k).1 ⥤ P} [T.Monoidal] (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    {e : (SuperVec k).1 ⥤ P}
    (he : Nonempty (e ≅ CategoryTheory.Prod.sectR (𝟙_ C) (SuperVec k).1 ⋙ T)) :
    e.essImage = mugerCenter P := by
  have := SuperVec.isFusion k
  obtain ⟨α⟩ := he
  rw [← hT.essImage_sndFunctor_eq_mugerCenter hb hC]
  exact Functor.essImage_eq_of_natIso (α ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end SuperVec

variable [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {P : Type u₂} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion k Z]
  (e : (SuperVec k).1 ⥤ P) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (f : (SuperVec k).1 ⥤ Z) [f.Braided] [f.Additive] [f.Linear k] [f.Full] [f.Faithful]

section LocalModules

variable {R : Type u₄} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalCategory R]
  [BraidedCategory R] [MonoidalPreadditive R] [MonoidalLinear k R] [HasCoequalizers R]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open MonObj LocalMod in
omit [e.Linear k] [e.Faithful] [f.Braided] [f.Additive] [f.Linear k] [f.Full] [f.Faithful] in
/-- **The local modules over `𝟙 ⊕ (ψ ⊠ ψ)` in `(C ⊠ sVec) ⊠ Z` are `C ⊠ Z`.**  Let `C` be
non-degenerate, `T : C × sVec ⥤ P` a braided Deligne product, `e : sVec ⥤ P` the second factor
and `f : sVec ⥤ Z` an embedding in the Müger centre.  In a braided Deligne product `R` of `P`
and `Z`, the local modules over a condensable algebra `𝟙 ⊕ (e ψ ⊠ f ψ)`, multiplied by an
isomorphism on the second summand, are a braided Deligne product of `C` and `Z`. -/
theorem exists_isDeligneProduct_localMod_superization (hC : HasTrivialMugerCenter C)
    {T : C × (SuperVec k).1 ⥤ P} [T.Monoidal] (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (he : Nonempty (e ≅ CategoryTheory.Prod.sectR (𝟙_ C) (SuperVec k).1 ⋙ T))
    (hf : f.essImage ≤ mugerCenter Z)
    {T₂ : P × Z ⥤ R} [T₂.Monoidal] (hT₂ : IsDeligneProduct k T₂) (hb₂ : IsProdBraided T₂)
    {E : R} [MonObj E] [IsCommMonObj E] (hE : IsCondensable k E)
    (b : BinaryBicone (𝟙_ R)
      (T₂.obj (e.obj (SuperVec.fermionLine k), f.obj (SuperVec.fermionLine k))))
    (i : E ≅ b.pt) (hbil : b.IsBilimit) (hη : η[E] ≫ i.hom = b.inl)
    (φ : T₂.obj (e.obj (SuperVec.fermionLine k), f.obj (SuperVec.fermionLine k)) ⊗
      T₂.obj (e.obj (SuperVec.fermionLine k), f.obj (SuperVec.fermionLine k)) ≅ 𝟙_ R)
    (hμ : ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E]) :
    ∃ (T' : C × Z ⥤ LocalMod E) (_ : T'.Monoidal),
      IsDeligneProduct k T' ∧ IsProdBraided T' := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have hR : IsFusion k R := hT₂.isFusion
  have hL : IsFusion k (LocalMod E) := isFusion_of_binaryBicone k E hE b i hbil φ hμ
  let ψ := SuperVec.fermionLine k
  have heψ : mugerCenter P (e.obj ψ) :=
    essImage_eq_mugerCenter_of_iso_sectR k hC hT hb he ▸ e.obj_mem_essImage ψ
  have hfψ : mugerCenter Z (f.obj ψ) := hf _ (f.obj_mem_essImage ψ)
  have hc : ∀ W : R, Centralize W E :=
    centralize_diagonalAlgebra k hT₂ hb₂ heψ hfψ b hbil i
  -- the two functors
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have : Fact (IsProdBraided T₂) := ⟨hb₂⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT₂.additive_fstFunctor
  have := hT₂.linear_fstFunctor
  have := hT₂.additive_sndFunctor
  have := hT₂.linear_sndFunctor
  let iC : C ⥤ LocalMod E := freeFunctor (fstFunctor T ⋙ fstFunctor T₂) fun _ => hc _
  let jZ : Z ⥤ LocalMod E := freeFunctor (sndFunctor T₂) fun _ => hc _
  obtain ⟨hjfull, hjfaith⟩ : jZ.Full ∧ jZ.Faithful :=
    freeFunctor_sndFunctor_full_and_faithful k hT₂ hc b hbil i hη
      (SuperVec.hom_unit_map_fermionLine_eq_zero k e)
  -- the images centralize each other
  have hcen : ∀ X Y, Centralize (iC.obj X) (jZ.obj Y) := fun X Y =>
    Centralize.map (freeFunctor (𝟭 R) fun _ => hc _)
      (IsProdBraided.centralize_map_prod hb₂ (centralize_unit_left ((fstFunctor T).obj X)).symm
        (centralize_unit_left Y))
  -- the dimensions
  have hdP : FPdimCat k P = FPdimCat k C * 2 := by
    rw [hT.FPdimCat_eq_mul]
    congr 1
    exact (VecG.FPdimCat_eq k _).trans (by simp)
  have hd : FPdimCat k (LocalMod E) = FPdimCat k C * FPdimCat k Z := by
    have h2 := FPdimCat_eq_two_mul_localMod k b hbil i φ hc hT₂
    rw [hdP] at h2
    linarith
  obtain ⟨h, h', -⟩ :=
    isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful k iC jZ hC hcen hd
  exact ⟨iC.prod jZ ⋙ tensor (LocalMod E), inferInstance, h, h'⟩

end LocalModules

variable {Q : Type u₄} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [BraidedCategory Q]

/-- **A tensor product over `sVec` with `C ⊠ sVec` is a Deligne product with `C`.**  If
`(P, e)` is `C ⊠ sVec` for a non-degenerate `C`, every tensor product of `(P, e)` and `(Z, f)`
over `sVec` is a braided Deligne product of `C` and `Z`. -/
theorem exists_isDeligneProduct_of_isSuperTensorProduct (hC : HasTrivialMugerCenter C)
    {T : C × (SuperVec k).1 ⥤ P} [T.Monoidal] (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (he : Nonempty (e ≅ CategoryTheory.Prod.sectR (𝟙_ C) (SuperVec k).1 ⋙ T))
    (hQ : IsSuperTensorProduct k e f Q) :
    ∃ (T' : C × Z ⥤ Q) (_ : T'.Monoidal), IsDeligneProduct k T' ∧ IsProdBraided T' := by
  obtain ⟨-, hf, R, _, _, _, _, _, _, _, _, _, _, T₂, _, hT₂, hb₂, E, _, _, hE,
    ⟨b, i, ⟨hbil⟩, hη, φ, hμ⟩, H, _, _, _, _⟩ := hQ
  obtain ⟨T', _, hT', hb'⟩ := exists_isDeligneProduct_localMod_superization k e f hC hT hb he hf
    hT₂ hb₂ hE b i hbil hη φ hμ
  have hH : IsBraidedEquivalent k Q (LocalMod E) :=
    ⟨H, inferInstance, IsTensorFunctor.of_isEquivalence H, inferInstance⟩
  exact exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k hT' hb'
    (IsBraidedEquivalent.refl k C) (IsBraidedEquivalent.refl k Z) hH.symm

end TensorCat

namespace TensorCat

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {P : Type (u₂ + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion k Z]
  (e : (SuperVec k).1 ⥤ P) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (f : (SuperVec k).1 ⥤ Z) [f.Braided] [f.Additive] [f.Linear k] [f.Full] [f.Faithful]
  {Q : Type u₄} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [BraidedCategory Q]

attribute [local instance] matCompletionLinear in
/-- **A Deligne product with `C` is a tensor product over `sVec` with `C ⊠ sVec`.**  If `(P, e)`
is `C ⊠ sVec` for a non-degenerate `C` and `f` embeds `sVec` in the Müger centre of `Z`, every
braided Deligne product of `C` and `Z` is a tensor product of `(P, e)` and `(Z, f)` over
`sVec`. -/
theorem isSuperTensorProduct_of_isDeligneProduct (hC : HasTrivialMugerCenter C)
    {T : C × (SuperVec k).1 ⥤ P} [T.Monoidal] (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (he : Nonempty (e ≅ CategoryTheory.Prod.sectR (𝟙_ C) (SuperVec k).1 ⋙ T))
    (hf : f.essImage ≤ mugerCenter Z) {T' : C × Z ⥤ Q} [T'.Monoidal]
    (hT' : IsDeligneProduct k T') (hb' : IsProdBraided T') :
    IsSuperTensorProduct k e f Q := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have := IsMultitensor.monoidalLinear (k := k) (C := P)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Z)
  have := IsMultitensor.monoidalLinear (k := k) (C := Z)
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  let _ : RigidCategory Z := IsMultitensor.rigidCategory k Z
  have := IsLocallyFinite.hasFiniteBiproducts k P
  have := IsLocallyFinite.hasFiniteBiproducts k Z
  -- a Deligne product of `P` and `Z`
  let T₂ := DeligneProduct.box k P Z
  have hT₂ : IsDeligneProduct k T₂ := DeligneProduct.isDeligneProduct_box k P Z
  have hb₂ : IsProdBraided T₂ := DeligneProduct.isProdBraided_box k P Z
  have hR : IsFusion k (DeligneProduct k P Z) := hT₂.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DeligneProduct k P Z)
  have := IsMultitensor.monoidalLinear (k := k) (C := DeligneProduct k P Z)
  have := hT₂.hasFiniteBiproducts
  let _ := IsLocallyFinite.toAbelian k (DeligneProduct k P Z)
  let _ : RigidCategory (DeligneProduct k P Z) := IsMultitensor.rigidCategory k _
  have : ∀ X : DeligneProduct k P Z, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have : ∀ X : DeligneProduct k P Z, PreservesColimitsOfSize.{0, 0} (tensorRight X) := fun X =>
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  -- the diagonal boson
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e
  obtain ⟨t'⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k f
  obtain ⟨E, _, _, hE, b, i, ⟨hbil⟩, hη, φ₀, hμ⟩ := exists_diagonalAlgebra k hT₂ hb₂ t t'
    (SuperVec.braiding_map_fermionLine k e) (SuperVec.braiding_map_fermionLine k f)
    (SuperVec.hom_unit_map_fermionLine_eq_zero k e)
  obtain ⟨T'', _, hT'', hb''⟩ := exists_isDeligneProduct_localMod_superization k e f hC hT hb he
    hf hT₂ hb₂ hE b i hbil hη φ₀ hμ
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsFusion k Q := hT'.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Q)
  obtain ⟨H, _, ⟨_, _, _, _, _⟩, _⟩ := hT'.isBraidedEquivalent hb' hT'' hb''
  exact ⟨(essImage_eq_mugerCenter_of_iso_sectR k hC hT hb he).le, hf, DeligneProduct k P Z,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, inferInstance, inferInstance, T₂, inferInstance, hT₂, hb₂, E, inferInstance,
    inferInstance, hE, ⟨b, i, ⟨hbil⟩, hη, φ₀, hμ⟩, H, inferInstance, inferInstance, inferInstance,
    inferInstance⟩

end TensorCat
