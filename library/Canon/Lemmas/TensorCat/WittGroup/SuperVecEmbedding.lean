/-
Embeddings of super vector spaces are determined by the image of the odd line.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.InvolutionEmbedding
import Canon.Lemmas.TensorCat.WittGroup.SuperProduct
import Canon.TensorCat.SuperWitt

/-!
# Embeddings of `sVec` are determined by the image of the odd line

* `TensorCat.SuperVec.iso_unit_or_fermionLine_of_simple`: a simple super vector space is the
  unit object or the odd line.
* `TensorCat.SuperVec.exists_monoidal_natIso`: two additive linear monoidal functors from super
  vector spaces to a fusion category over an algebraically closed field with isomorphic values at
  the odd line are isomorphic by a monoidal natural isomorphism.
* `TensorCat.IsSuperWittEquivalent.IsRelativeCenter.of_isBraidedEquivalence`: a relative centre
  transported along a braided equivalence that matches the odd lines is a relative centre.
* `TensorCat.IsSuperWittEquivalent.IsRelativeCenter.of_isBraidedEquivalent`: if `sVec` is
  embedded by `f` onto the Müger centre of a relative centre, every braided equivalent category
  is, by any embedding of `sVec` in its Müger centre, a relative centre.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple groupCohomology

universe v u u₁ u₂

namespace TensorCat

variable {k : Type v} [Field k]

namespace SuperVec

/-- A simple super vector space is the unit object or the odd line. -/
theorem iso_unit_or_fermionLine_of_simple (X : (SuperVec k).1) [Simple X] :
    Nonempty (X ≅ 𝟙_ (SuperVec k).1) ∨ Nonempty (X ≅ fermionLine k) := by
  let Y : VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) := X
  have : Simple Y := ‹Simple X›
  obtain ⟨g, hg⟩ := (VecG.simpleClassEquiv k
    (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))).surjective (SimpleClass.mk Y)
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 ((VecG.simpleClassEquiv_apply k _ g) ▸ hg)
  have hcases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  rcases hcases g with rfl | rfl
  · exact Or.inl ⟨e.symm⟩
  · exact Or.inr ⟨e.symm⟩

/-- There is no non-zero morphism from the odd line to the unit object. -/
theorem hom_fermionLine_unit_eq_zero (u : fermionLine k ⟶ 𝟙_ (SuperVec k).1) : u = 0 :=
  VecG.single_hom_eq_zero (by decide) u

variable [IsAlgClosed k]

/-- **Embeddings of `sVec` are determined by the image of the odd line.**  Two additive linear
monoidal functors from super vector spaces to a fusion category over an algebraically closed
field whose values at the odd line are isomorphic are isomorphic by a monoidal natural
isomorphism. -/
theorem exists_monoidal_natIso {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalCategory M] [IsFusion k M] (G₁ G₂ : (SuperVec k).1 ⥤ M) [G₁.Monoidal] [G₂.Monoidal]
    [G₁.Additive] [G₂.Additive] [G₁.Linear k] [G₂.Linear k]
    (i : G₁.obj (fermionLine k) ≅ G₂.obj (fermionLine k)) :
    ∃ e : G₁ ≅ G₂, NatTrans.IsMonoidal e.hom := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  have := IsMultifusion.toIsSemisimple (k := k) (C := (SuperVec k).1)
  have hψs : Simple (fermionLine k) := VecG.single_simple _
  obtain ⟨φ⟩ := nonempty_fermionLine_tensor_iso_unit k
  refine exists_monoidal_natIso_of_involution φ (fun Z => ?_)
    (fun u => IsLocallyFinite.exists_eq_smul_id_of_simple k _ (IsFusion.simple_unit k _) u)
    (fun u => IsLocallyFinite.exists_eq_smul_id_of_simple k _ hψs u)
    (hom_unit_fermionLine_eq_zero k) hom_fermionLine_unit_eq_zero
    (fun u => IsLocallyFinite.exists_eq_smul_id_of_simple k _ (IsFusion.simple_unit k M) u)
    G₁ G₂ i
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  have h : ∀ a : SimpleClass (SuperVec k).1,
      ∃ s : Bool, Nonempty (a.out ≅ cond s (fermionLine k) (𝟙_ _)) := fun a => by
    rcases iso_unit_or_fermionLine_of_simple a.out with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose σ hσ using h
  exact ⟨D.mapIso σ fun a => (hσ a).some⟩

end SuperVec

namespace IsSuperWittEquivalent.IsRelativeCenter

variable [IsAlgClosed k]
  {Z : Type u₁} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion k Z]
  {f : (SuperVec k).1 ⥤ Z} [f.Braided] [f.Additive] [f.Linear k]
  {Q : Type u₂} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [BraidedCategory Q]
  {g : (SuperVec k).1 ⥤ Q} [g.Braided] [g.Additive] [g.Linear k]

/-- A relative centre transported along a braided equivalence `G` that matches the odd lines is
a relative centre. -/
theorem of_isBraidedEquivalence (h : IsRelativeCenter k f) (G : Q ⥤ Z) [G.Braided]
    (hG : IsBraidedEquivalence k G)
    (i : G.obj (g.obj (SuperVec.fermionLine k)) ≅ f.obj (SuperVec.fermionLine k)) :
    IsRelativeCenter k g := by
  obtain ⟨A, _, _, _, _, _, _, s, _, F, _, hA, hsa, hsl, hsf, hsf', hF, α, hα⟩ := h
  have := hG.1.additive
  have := hG.1.linear
  have := hG.2
  have := hF.2
  obtain ⟨e, he⟩ := SuperVec.exists_monoidal_natIso (g ⋙ G) f i
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, s, inferInstance, G ⋙ F, inferInstance, hA, hsa, hsl, hsf, hsf',
    ⟨hG.1.comp hF.1, inferInstance⟩,
    (Functor.associator g (G ⋙ F) (relativeCenter s).ι).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator g G F).symm (relativeCenter s).ι ≪≫
      Functor.associator (g ⋙ G) F (relativeCenter s).ι ≪≫
      Functor.isoWhiskerRight e (F ⋙ (relativeCenter s).ι) ≪≫ α, ?_⟩
  let ι := (relativeCenter s).ι
  change NatTrans.IsMonoidal ((Functor.associator g (G ⋙ F) ι).inv ≫
    Functor.whiskerRight (Functor.associator g G F).inv ι ≫
      (Functor.associator (g ⋙ G) F ι).hom ≫ Functor.whiskerRight e.hom (F ⋙ ι) ≫ α.hom)
  have h : NatTrans.IsMonoidal ((Functor.associator (g ⋙ G) F ι).hom ≫
      Functor.whiskerRight e.hom (F ⋙ ι) ≫ α.hom) := inferInstance
  infer_instance

/-- **Transport of relative centres.**  Let `f` embed `sVec` onto the Müger centre of a relative
centre `Z`, and `g` fully faithfully in the Müger centre of a braided category equivalent to
`Z`; then `g` is a relative centre as well. -/
theorem of_isBraidedEquivalent [f.Full] [f.Faithful] [g.Full] [g.Faithful]
    (h : IsRelativeCenter k f) (hE : IsBraidedEquivalent k Z Q)
    (hf : f.essImage = mugerCenter Z) (hg : g.essImage ≤ mugerCenter Q) :
    IsRelativeCenter k g := by
  obtain ⟨G, _, hG, hGe⟩ := hE.symm
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
  let ψ := SuperVec.fermionLine k
  have hm : f.essImage (G.obj (g.obj ψ)) :=
    hf ▸ mugerCenter_map_of_essSurj G (hg _ (g.obj_mem_essImage ψ))
  obtain ⟨V, ⟨j⟩⟩ := hm
  obtain ⟨φ⟩ := SuperVec.nonempty_fermionLine_tensor_iso_unit k
  let t : V ⊗ V ≅ 𝟙_ (SuperVec k).1 := f.preimageIso
    ((Functor.Monoidal.μIso f V V).symm ≪≫ (j ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso (g ⋙ G) ψ ψ ≪≫
      (g ⋙ G).mapIso φ ≪≫ (Functor.Monoidal.εIso (g ⋙ G)).symm ≪≫ Functor.Monoidal.εIso f)
  have : Simple V := simple_of_tensorIso_unit t t
  rcases SuperVec.iso_unit_or_fermionLine_of_simple V with ⟨⟨r⟩⟩ | ⟨⟨r⟩⟩
  · exfalso
    let u : ψ ≅ 𝟙_ (SuperVec k).1 := (g ⋙ G).preimageIso
      (j.symm ≪≫ f.mapIso r ≪≫ (Functor.Monoidal.εIso f).symm ≪≫
        Functor.Monoidal.εIso (g ⋙ G))
    have h0 := u.inv_hom_id
    rw [SuperVec.hom_fermionLine_unit_eq_zero u.hom, Limits.comp_zero] at h0
    exact id_nonzero (𝟙_ (SuperVec k).1) h0.symm
  · exact h.of_isBraidedEquivalence G ⟨hG, hGe⟩ (j.symm ≪≫ f.mapIso r)

end IsSuperWittEquivalent.IsRelativeCenter

end TensorCat
