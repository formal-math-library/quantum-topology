/-
Braided fusion categories over super vector spaces under the tensor product over them.
-/
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.WittGroup.SuperPairs
import Canon.TensorCat.SuperWittGroup

/-!
# The tensor product of braided fusion categories over `sVec`

Let `D` and `E` be braided fusion categories over `sVec`, each with `sVec` embedded onto its
Müger centre (`TensorCat.SuperBraidedFusionCat`).

* `TensorCat.SuperBraidedFusionCat.exists_isSuperTensorProduct`: they have a tensor product over
  `sVec` that is again a braided fusion category over `sVec`.
* `TensorCat.SuperBraidedFusionCat.isBraidedEquivalent_of_isSuperTensorProduct`: it is unique up
  to braided equivalence.
* `TensorCat.SuperBraidedFusionCat.isSuperTensorProduct_comm`,
  `TensorCat.SuperBraidedFusionCat.isSuperTensorProduct_assoc`: it is commutative and associative.
* `TensorCat.SuperBraidedFusionCat.isSuperTensorProduct_congr`: it depends on the underlying
  braided categories only up to braided equivalence, whatever the embeddings of `sVec`.
* `TensorCat.SuperBraidedFusionCat.exists_isBraidedEquivalent_superVec`,
  `TensorCat.SuperBraidedFusionCat.isBraidedEquivalent_of_FPdimCat_eq_two`: there is a category
  over `sVec` of dimension `2`, and tensoring with one is the identity.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u u₁

namespace TensorCat

namespace SuperBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory embBraided
  isFusion embAdditive embLinear embFull embFaithful

variable {k : Type v} [Field k]

/-- The image of `sVec` in a braided fusion category over it is the Müger centre. -/
theorem essImage_emb_eq_mugerCenter (D : SuperBraidedFusionCat.{v, v} k) :
    D.emb.essImage = mugerCenter D.Obj :=
  D.2.2.2.2.2.2.2.2.2.2.2.2.2

variable [IsAlgClosed k] [CharZero k] {D D₁ E E₁ F P P' Q R : SuperBraidedFusionCat.{v, v} k}

omit [CharZero k] in
/-- A fully faithful functor to a category over `sVec` that sends an odd line to a transparent
object sends it to the odd line. -/
theorem nonempty_map_fermionLine_iso {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
    [MonoidalCategory X] [IsFusion k X] (e : (SuperVec k).1 ⥤ X) [e.Monoidal] [e.Additive]
    [e.Linear k] [e.Full] [e.Faithful] (G : X ⥤ P.Obj) [G.Monoidal] [G.Additive] [G.Linear k]
    [G.Full] [G.Faithful] (h : mugerCenter P.Obj (G.obj (e.obj (SuperVec.fermionLine k)))) :
    Nonempty (G.obj (e.obj (SuperVec.fermionLine k)) ≅
      P.emb.obj (SuperVec.fermionLine k)) := by
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k (e ⋙ G)
  have : Simple (G.obj (e.obj (SuperVec.fermionLine k))) := simple_of_tensor_self_iso_unit k t
  refine (iso_unit_or_iso_map_fermionLine k P.emb (essImage_emb_eq_mugerCenter P) h).resolve_left
    fun ⟨j⟩ => id_nonzero (G.obj (e.obj (SuperVec.fermionLine k))) ?_
  rw [← j.hom_inv_id, SuperVec.hom_map_fermionLine_unit_eq_zero k (e ⋙ G) j.hom, zero_comp]

/-- A tensor product of `D` and `E` over `sVec` has fully faithful braided embeddings of `D` and
`E` with centralizing images, taking the odd lines to the odd line. -/
theorem exists_pair (h : IsSuperTensorProduct k D.emb E.emb P.Obj) :
    ∃ (i : D.Obj ⥤ P.Obj) (_ : i.Braided) (_ : i.Additive) (_ : i.Linear k) (_ : i.Full)
      (_ : i.Faithful) (j : E.Obj ⥤ P.Obj) (_ : j.Braided) (_ : j.Additive) (_ : j.Linear k)
      (_ : j.Full) (_ : j.Faithful),
      (∀ X Y, Centralize (i.obj X) (j.obj Y)) ∧
        Nonempty (i.obj (D.emb.obj (SuperVec.fermionLine k)) ≅
          P.emb.obj (SuperVec.fermionLine k)) ∧
        Nonempty (j.obj (E.emb.obj (SuperVec.fermionLine k)) ≅
          P.emb.obj (SuperVec.fermionLine k)) := by
  obtain ⟨i, i₁, i₂, i₃, i₄, i₅, j, j₁, j₂, j₃, j₄, j₅, hc, ⟨hi⟩, hg⟩ := h.exists_pair k
  obtain ⟨q⟩ := nonempty_map_fermionLine_iso D.emb i (P := P)
    (mugerCenter_map_of_generation k i j hc hg
      (essImage_emb_eq_mugerCenter D ▸ D.emb.obj_mem_essImage _))
  exact ⟨i, i₁, i₂, i₃, i₄, i₅, j, j₁, j₂, j₃, j₄, j₅, hc, ⟨q⟩, ⟨hi.symm ≪≫ q⟩⟩

/-- Embeddings of `D` and `E` with centralizing images that agree on the odd lines exhibit a
tensor product over `sVec` when the dimension is half the product of those of `D` and `E`. -/
theorem isSuperTensorProduct_of_pair (i : D.Obj ⥤ P.Obj) [i.Braided] [i.Additive] [i.Linear k]
    [i.Full] [i.Faithful] (j : E.Obj ⥤ P.Obj) [j.Braided] [j.Additive] [j.Linear k] [j.Full]
    [j.Faithful] (hc : ∀ X Y, Centralize (i.obj X) (j.obj Y))
    (hi : i.obj (D.emb.obj (SuperVec.fermionLine k)) ≅ j.obj (E.emb.obj (SuperVec.fermionLine k)))
    (hd : 2 * FPdimCat k P.Obj = FPdimCat k D.Obj * FPdimCat k E.Obj) :
    IsSuperTensorProduct k D.emb E.emb P.Obj :=
  TensorCat.isSuperTensorProduct_of_pair k D.emb E.emb (essImage_emb_eq_mugerCenter D)
    (essImage_emb_eq_mugerCenter E).le i j hc hi hd

/-- **Existence**: two braided fusion categories over `sVec` have a tensor product over `sVec`
that is again one. -/
theorem exists_isSuperTensorProduct (D E : SuperBraidedFusionCat.{v, v} k) :
    ∃ P : SuperBraidedFusionCat.{v, v} k, IsSuperTensorProduct k D.emb E.emb P.Obj := by
  obtain ⟨Q, i₁, i₂, i₃, i₄, i₅, hQ, h⟩ := exists_isSuperTensorProduct_of_fusion k D.emb E.emb
    (essImage_emb_eq_mugerCenter D).le (essImage_emb_eq_mugerCenter E).le
  obtain ⟨i, _, _, _, _, _, j, _, _, _, _, _, hc, ⟨hi⟩, hg⟩ := h.exists_pair k
  exact ⟨⟨Q, i₁, i₂, i₃, i₄, i₅, D.emb ⋙ i, inferInstance, hQ, inferInstance, inferInstance,
    inferInstance, inferInstance, essImage_comp_eq_mugerCenter_of_generation k D.emb E.emb i j
      (essImage_emb_eq_mugerCenter D) (essImage_emb_eq_mugerCenter E) hc hi hg⟩, h⟩

/-- **Uniqueness**: two tensor products over `sVec` of the same categories are braided
equivalent. -/
theorem isBraidedEquivalent_of_isSuperTensorProduct
    (h : IsSuperTensorProduct k D.emb E.emb P.Obj)
    (h' : IsSuperTensorProduct k D.emb E.emb P'.Obj) : IsBraidedEquivalent k P.Obj P'.Obj := by
  obtain ⟨i, _, _, _, _, _, j, _, _, _, _, _, hc, ⟨p⟩, ⟨q⟩⟩ := exists_pair h'
  obtain ⟨Ψ, _, _, _, _, _⟩ := h.exists_fullyFaithful_of_pair k i j
    (essImage_emb_eq_mugerCenter D) hc (p ≪≫ q.symm)
  have := h.two_mul_FPdimCat k
  have := h'.two_mul_FPdimCat k
  have : Ψ.EssSurj := essSurj_of_FPdimCat_le k Ψ (by linarith)
  have : Ψ.IsEquivalence := { }
  exact ⟨Ψ, inferInstance, IsTensorFunctor.of_isEquivalence Ψ, inferInstance⟩

/-- **Commutativity**: a tensor product of `D` and `E` over `sVec` is one of `E` and `D`. -/
theorem isSuperTensorProduct_comm (h : IsSuperTensorProduct k D.emb E.emb P.Obj) :
    IsSuperTensorProduct k E.emb D.emb P.Obj := by
  obtain ⟨i, _, _, _, _, _, j, _, _, _, _, _, hc, ⟨p⟩, ⟨q⟩⟩ := exists_pair h
  exact isSuperTensorProduct_of_pair j i (fun Y X => (hc X Y).symm) (q ≪≫ p.symm)
    ((h.two_mul_FPdimCat k).trans (mul_comm _ _))

/-- **Invariance**: a tensor product over `sVec` depends on the underlying braided categories
only up to braided equivalence. -/
theorem isSuperTensorProduct_congr (h : IsSuperTensorProduct k D.emb E.emb P.Obj)
    (hD : IsBraidedEquivalent k D₁.Obj D.Obj) (hE : IsBraidedEquivalent k E₁.Obj E.Obj)
    (hP : IsBraidedEquivalent k P.Obj P'.Obj) :
    IsSuperTensorProduct k D₁.emb E₁.emb P'.Obj := by
  obtain ⟨i, _, _, _, _, _, j, _, _, _, _, _, hc, ⟨p⟩, ⟨q⟩⟩ := exists_pair h
  have hd : 2 * FPdimCat k P'.Obj = FPdimCat k D₁.Obj * FPdimCat k E₁.Obj := by
    rw [← FPdimCat_eq_of_isTensorEquivalent k hP.isTensorEquivalent, h.two_mul_FPdimCat k,
      FPdimCat_eq_of_isTensorEquivalent k hD.isTensorEquivalent,
      FPdimCat_eq_of_isTensorEquivalent k hE.isTensorEquivalent]
  obtain ⟨A, _, ⟨_, _, _, _, _⟩, _⟩ := hD
  obtain ⟨B, _, ⟨_, _, _, _, _⟩, _⟩ := hE
  obtain ⟨C, _, ⟨_, _, _, _, _⟩, _⟩ := hP
  have hψ : ∀ {X Y : SuperBraidedFusionCat.{v, v} k} (G : X.Obj ⥤ Y.Obj) [G.Braided] [G.Additive]
      [G.Linear k] [G.IsEquivalence], Nonempty (G.obj (X.emb.obj (SuperVec.fermionLine k)) ≅
        Y.emb.obj (SuperVec.fermionLine k)) := fun {X Y} G _ _ _ _ =>
    nonempty_map_fermionLine_iso X.emb G
      (mugerCenter_map_of_essSurj G (essImage_emb_eq_mugerCenter X ▸ X.emb.obj_mem_essImage _))
  exact isSuperTensorProduct_of_pair (A ⋙ i ⋙ C) (B ⋙ j ⋙ C) (fun X Y => (hc _ _).map C)
    (C.mapIso (i.mapIso (hψ A).some ≪≫ p ≪≫ q.symm ≪≫ j.mapIso (hψ B).some.symm)) hd

/-- **Associativity**: a tensor product of `D ⊠ E` and `F` over `sVec` is one of `D` and
`E ⊠ F`. -/
theorem isSuperTensorProduct_assoc (h : IsSuperTensorProduct k D.emb E.emb P.Obj)
    (h' : IsSuperTensorProduct k P.emb F.emb Q.Obj)
    (h'' : IsSuperTensorProduct k E.emb F.emb R.Obj) :
    IsSuperTensorProduct k D.emb R.emb Q.Obj := by
  obtain ⟨i, _, _, _, _, _, j, _, _, _, _, _, hij, ⟨p⟩, ⟨q⟩⟩ := exists_pair h
  obtain ⟨a, _, _, _, _, _, b, _, _, _, _, _, hab, ⟨r⟩, ⟨s⟩⟩ := exists_pair h'
  obtain ⟨F₁, _, _, _, _, _, F₂, _, _, _, _, _, Ψ, _, _, _, _, _, hc, ⟨hi⟩, hg, h₁, h₂⟩ :=
    h''.exists_lift_of_pair k (j ⋙ a) b (essImage_emb_eq_mugerCenter E)
      (fun Y Z => hab (j.obj Y) Z) (a.mapIso q ≪≫ r ≪≫ s.symm)
  obtain ⟨w⟩ := nonempty_map_fermionLine_iso E.emb F₁ (P := R)
    (mugerCenter_map_of_generation k F₁ F₂ hc hg
      (essImage_emb_eq_mugerCenter E ▸ E.emb.obj_mem_essImage _))
  refine isSuperTensorProduct_of_pair (i ⋙ a) Ψ (fun X N => ?_)
    (a.mapIso (p ≪≫ q.symm) ≪≫ (h₁ _).some.symm ≪≫ Ψ.mapIso w) ?_
  · exact centralize_map_of_generation k F₁ F₂ hg Ψ (a.obj (i.obj X))
      (fun Y => ((hij X Y).map a).of_iso_right (h₁ Y).some.symm)
      (fun Z => (hab (i.obj X) Z).of_iso_right (h₂ Z).some.symm) N
  · have hP := h.two_mul_FPdimCat k
    have hQ := h'.two_mul_FPdimCat k
    have hR := h''.two_mul_FPdimCat k
    have : 2 * (2 * FPdimCat k Q.Obj) = 2 * (FPdimCat k D.Obj * FPdimCat k R.Obj) := by
      rw [hQ, ← mul_assoc, hP, mul_left_comm 2, hR, mul_assoc]
    linarith

/-- **The unit**: tensoring over `sVec` with a category of dimension `2` is the identity. -/
theorem isBraidedEquivalent_of_FPdimCat_eq_two (h : IsSuperTensorProduct k D.emb E.emb P.Obj)
    (hE : FPdimCat k E.Obj = 2) : IsBraidedEquivalent k D.Obj P.Obj := by
  obtain ⟨i, _, _, _, _, _, -⟩ := exists_pair h
  have hd := h.two_mul_FPdimCat k
  rw [hE] at hd
  have : i.EssSurj := essSurj_of_FPdimCat_le k i (by linarith)
  have : i.IsEquivalence := { }
  exact ⟨i, inferInstance, IsTensorFunctor.of_isEquivalence i, inferInstance⟩

omit [CharZero k] in
variable (k) in
/-- Super vector spaces are a braided fusion category over `sVec`, of dimension `2`. -/
theorem exists_isBraidedEquivalent_superVec :
    ∃ U : SuperBraidedFusionCat.{v, v} k,
      IsBraidedEquivalent k U.Obj (SuperVec k).1 ∧ FPdimCat k U.Obj = 2 := by
  have := SuperVec.isFusion k
  obtain ⟨D₀, iD, iP, iL, iM, hF, G, _, _, _⟩ :=
    exists_small_isFusion_isTensorEquivalent.{v, v, v + 1} k (SuperVec k).1
  let _ : BraidedCategory D₀ := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  have hG : IsTensorFunctor k G := ‹_›
  have := hG.additive
  have := hG.linear
  have hDS : IsBraidedEquivalent k D₀ (SuperVec k).1 := ⟨G, inferInstance, hG, inferInstance⟩
  obtain ⟨e, _, _, _, _, he⟩ := exists_braided_inverse k G
  have hcen : e.essImage = mugerCenter D₀ := by
    ext X
    refine ⟨fun _ => (mugerCenter_iff D₀).2 fun Y => Centralize.of_map G ?_,
      fun _ => Functor.EssSurj.mem_essImage (F := e) X⟩
    exact SymmetricCategory.symmetry (G.obj X) (G.obj Y)
  refine ⟨⟨D₀, iD, iP, iL, iM, inferInstance, e, inferInstance, hF, inferInstance, inferInstance,
    inferInstance, inferInstance, hcen⟩, hDS, ?_⟩
  rw [FPdimCat_eq_of_isTensorEquivalent k hDS.isTensorEquivalent]
  exact (VecG.FPdimCat_eq k _).trans (by simp)

end SuperBraidedFusionCat

end TensorCat
