import Canon.Other.Proofs.Lemmas.Category.BasedRing.RealCharacter
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.UnitColumn
import Canon.Other.Proofs.Lemmas.Category.Center.RankBound
import Canon.Other.Proofs.Lemmas.Category.Modular.CentralizingCharacter
import Canon.Other.Proofs.Lemmas.Category.Modular.TwistOrder
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.TransparentFermion

/-!
# An odd simple object of the centre, almost fixed by duality

Let the transparent simple objects of a ribbon fusion category with positive dimensions be the
unit and a fermion `f`. A character of the fusion ring fixed by duality and `-1` at `f` is the
restriction of a row of the S-matrix of the centre to both copies of the category. Its simple
object is moved by `f`, braids twice with `f` by `-1`, and its dual is itself or its product
with `f`.
-/

open CategoryTheory MonoidalCategory

namespace Canon.IsFermion

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [RibbonCategory B] [IsFusionCategory ℂ B] {f : B}
  (hpos : HasPositiveDimensions B) (hf : IsFermion f) (hc : muegerCentre B f)

include hpos hf hc

/-- A transparent fermion gives a character of the fusion rules fixed by duality, `-1` at the
fermion, whose squares do not sum to zero. -/
theorem exists_character [Finite (SimpleClass B)] [Simple f] :
    ∃ χ : SimpleClass B → ℂ,
      (∀ Z Y : SimpleClass B, χ Z * χ Y =
        ∑ W, (multiplicity ℂ (Z.rep ⊗ Y.rep) W : ℂ) * χ W) ∧
      (∀ Y, χ (GrothendieckRing.dualClass ℂ Y) = χ Y) ∧
      χ (unitClass ℂ B) = 1 ∧ χ (SimpleClass.mk f) = -1 ∧ ∑ Z, χ Z * χ Z ≠ 0 := by
  classical
  let _ : CommRing (GrothendieckRing ℂ B) :=
    { GrothendieckRing.instRing ℂ B with mul_comm := GrothendieckRing.mul_comm_of_braided }
  let b := GrothendieckRing.basis ℂ B
  obtain ⟨r⟩ := SimpleClass.rep_mk f
  let π : SimpleClass B → SimpleClass B := fun i =>
    haveI := hf.isInvertibleObject.simple_tensor_right i.rep
    SimpleClass.mk (i.rep ⊗ f)
  have hg : b (SimpleClass.mk f) * b (SimpleClass.mk f) = 1 := by
    rw [GrothendieckRing.basis_mul_basis, GrothendieckRing.one_eq_classOf]
    exact GrothendieckRing.classOf_congr ℂ ((r ⊗ᵢ r) ≪≫ hf.tensor_self.some)
  have hπ : ∀ i, b (SimpleClass.mk f) * b i = b (π i) := fun i => by
    have := hf.isInvertibleObject.simple_tensor_right i.rep
    rw [mul_comm, GrothendieckRing.basis_mul_basis,
      GrothendieckRing.classOf_congr ℂ (whiskerLeftIso i.rep r), GrothendieckRing.classOf_simple]
  have hne : ∀ i, π i ≠ GrothendieckRing.dualClass ℂ i := fun i h => by
    have := hf.isInvertibleObject.simple_tensor_right i.rep
    obtain ⟨a⟩ := (GrothendieckRing.dualClass_eq_iff ℂ i _).1 h.symm
    have := GrothendieckRing.simple_rightDual ℂ i.rep
    exact hf.isEmpty_tensor_iso_of_twistScalar_eq hpos hc i.rep _ (twistScalar_rightDual i.rep)
      ⟨(SimpleClass.rep_mk (i.rep ⊗ f)).some.symm ≪≫ a.symm⟩
  obtain ⟨χ, hχe, hdual, hsum⟩ := BasedRing.exists_ringHom_eq_neg_one (k := ℂ)
    (GrothendieckRing.isBasedInvolution_dualClass (C := B) ℂ) basis_unitClass_eq_one hg hπ hne
  exact ⟨fun Z => χ (b Z), fun Z Y => by
    rw [← map_mul, basis_mul_basis_eq_sum, map_sum]
    simp [b], hdual,
    by simp [b, basis_unitClass_eq_one], hχe, hsum⟩

/-- When the unit and the fermion are the only transparent simple objects, some simple object of
the centre braids twice with the fermion by `-1`, is moved by it, and has itself or its product
with the fermion as dual. -/
theorem exists_odd_selfDual_center
    (hB : ∀ s : B, Simple s → muegerCentre B s →
      Nonempty (s ≅ 𝟙_ B) ∨ Nonempty (s ≅ f)) :
    ∃ x : DrinfeldCenter B, Simple x ∧
      (β_ x ((DrinfeldCenter.ofBraided B).obj f)).hom ≫
          (β_ ((DrinfeldCenter.ofBraided B).obj f) x).hom =
        -𝟙 (x ⊗ (DrinfeldCenter.ofBraided B).obj f) ∧
      ¬ Nonempty (x ⊗ (DrinfeldCenter.ofBraided B).obj f ≅ x) ∧
      (Nonempty (xᘁ ≅ x) ∨ Nonempty (xᘁ ≅ x ⊗ (DrinfeldCenter.ofBraided B).obj f)) := by
  classical
  have : Finite (SimpleClass B) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := hf.simple
  let P : PivotalCategory B := RibbonCategory.pivotalCategory
  have : IsSpherical B := RibbonCategory.isSpherical
  have hdim : globalDim ℂ B ≠ 0 := globalDim_ne_zero_of_charZero ℂ
  have hZ := DrinfeldCenter.isFusionCategory_of_globalDim_ne_zero (k := ℂ) (C := B) hdim
  have := IsMultifusionCategory.finite_simpleClass (C := DrinfeldCenter B) ℂ
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := DrinfeldCenter B)
  have h := isNondegenerateSpherical_of_isFusionCategory ℂ (C := B)
  let R := DrinfeldCenter.ribbonCategory h
  let PZ : PivotalCategory (DrinfeldCenter B) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter B) := RibbonCategory.isSpherical
  have hP : PZ = _ := DrinfeldCenter.ribbonCategory_pivotalCategory h
  have hne : globalDim ℂ (DrinfeldCenter B) ≠ 0 := by
    rw [DrinfeldCenter.globalDim_eq_sq]; exact pow_ne_zero 2 hdim
  have hS : IsUnit (sMatrix ℂ (DrinfeldCenter B)) :=
    (isUnit_sMatrix_iff ℂ).2 ⟨by rwa [← globalDim_eq_sum_qdim_sq],
      DrinfeldCenter.hasTrivialMuegerCentre (k := ℂ)⟩
  have hq : ∀ Z : DrinfeldCenter B, qdim ℂ Z = qdim ℂ Z.1 := fun Z => by
    refine Eq.trans ?_ (DrinfeldCenter.qdim_center (k := ℂ) Z)
    rw [hP]
  let F := DrinfeldCenter.ofBraided B
  let G := DrinfeldCenter.ofBraidedInv B
  have : F.Additive := ⟨fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl⟩
  have : G.Additive := ⟨fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl⟩
  have : F.Linear ℂ := ⟨fun _ _ => DrinfeldCenter.hom_ext rfl⟩
  have : G.Linear ℂ := ⟨fun _ _ => DrinfeldCenter.hom_ext rfl⟩
  have : G.Full := ⟨fun g => ⟨g.f, DrinfeldCenter.hom_ext rfl⟩⟩
  have : G.Faithful := ⟨fun hg => congrArg (fun t => t.f) hg⟩
  set e := SimpleClass.mk f
  obtain ⟨r⟩ := SimpleClass.rep_mk f
  have hbr : ∀ U, (β_ f U).hom = (β_ U f).inv := fun U =>
    (Iso.comp_hom_eq_id _).1 (muegerCentre_iff.1 hc U)
  let J : F.obj f ≅ G.obj f := @Center.isoMk B _ _ (F.obj f) (G.obj f)
    ⟨𝟙 f, fun U => by
      change 𝟙 f ▷ U ≫ (β_ U f).inv = (β_ f U).hom ≫ U ◁ 𝟙 f
      simp [hbr]⟩ (IsIso.id f)
  have := simple_obj_of_fullyFaithful (k := ℂ) F e.rep
  have := simple_obj_of_fullyFaithful (k := ℂ) G e.rep
  have he : simpleImage ℂ F e = simpleImage ℂ G e :=
    SimpleClass.mk_eq_mk_iff.2 ⟨F.mapIso r ≪≫ J ≪≫ G.mapIso r.symm⟩
  let a : (simpleImage ℂ F e).rep ≅ F.obj f :=
    (nonempty_simpleImage_rep_iso F e).some ≪≫ F.mapIso r
  let t : F.obj f ⊗ F.obj f ≅ 𝟙_ (DrinfeldCenter B) :=
    Functor.Monoidal.μIso F f f ≪≫ F.mapIso hf.tensor_self.some ≪≫
      (Functor.Monoidal.εIso F).symm
  have hinv : IsInvertibleObject (simpleImage ℂ F e).rep :=
    ⟨_, ⟨(a ⊗ᵢ a) ≪≫ t⟩, ⟨(a ⊗ᵢ a) ≪≫ t⟩⟩
  have heu : e ≠ unitClass ℂ B := fun h => hf.not_nonempty_iso_unit hpos
    ⟨r.symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫
      (nonempty_unitClass_iso (k := ℂ)).some⟩
  have hFG : ∀ X Y : SimpleClass B, Nonempty (F.obj X.rep ≅ G.obj Y.rep) →
      X = Y ∧ muegerCentre B X.rep := fun X Y ⟨i⟩ =>
    ⟨SimpleClass.eq_of_iso ((DrinfeldCenter.forget B).mapIso i),
      DrinfeldCenter.muegerCentre_of_iso_ofBraidedInv i⟩
  have hshare : ∀ s ∈ sharedClasses (k := ℂ) F G, s = unitClass ℂ B ∨ s = e :=
      fun s hs => by
    simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hmem := (hFG s s ⟨(nonempty_simpleImage_rep_iso (k := ℂ) F s).some.symm ≪≫
      eqToIso (congrArg SimpleClass.rep hs) ≪≫ (nonempty_simpleImage_rep_iso G s).some⟩).2
    rcases hB s.rep inferInstance hmem with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact .inl (SimpleClass.eq_of_iso (i ≪≫ (nonempty_unitClass_iso (k := ℂ)).some.symm))
    · exact .inr (SimpleClass.eq_of_iso (i ≪≫ r.symm))
  have hfree : ∀ X, multiplicity ℂ ((GrothendieckRing.dualClass ℂ X).rep ⊗ X.rep) e = 0 :=
      fun X => by
    have := hf.isInvertibleObject.simple_tensor_right X.rep
    rw [multiplicity_dualClass_tensor, multiplicity_congr ℂ (whiskerLeftIso X.rep r),
      multiplicity_simple, if_neg]
    exact fun hX => hf.isEmpty_tensor_iso hpos hc X.rep
      ⟨(SimpleClass.rep_mk _).some.symm ≪≫ eqToIso (congrArg SimpleClass.rep hX)⟩
  obtain ⟨χ, hχ, hdual, hχ1, hχe, hsum⟩ := hf.exists_character hpos hc
  obtain ⟨x, hxF, -, hfix, hxdual⟩ := exists_restrictsTo_free F G hχ hdual (fun X => hq _)
    (fun X => hq _) hS DrinfeldCenter.globalDim_eq_sq
    (fun X Y => DrinfeldCenter.hom_ext (β_ X Y).hom_inv_id) hFG he heu hshare hχ1 hχe hsum hfree
    hinv (fun z => multiplicity ℂ z.rep.1 (unitClass ℂ B))
    (fun y => by
      have hL := DrinfeldCenter.sum_multiplicity_unit_mul_hopfLinkScalar (k := ℂ) y
      rw [← hP] at hL
      refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) hL
      rw [sMatrix_comm]
      rfl)
    (fun X Y => by
      rw [← DrinfeldCenter.multiplicity_fst_eq_sum]
      exact congrFun (multiplicity_congr ℂ ((DrinfeldCenter.forget B).mapIso
        ((nonempty_simpleImage_rep_iso F X).some ⊗ᵢ
          (nonempty_simpleImage_rep_iso G Y).some))) _)
  have hE : IsInvertibleObject (F.obj f) := ⟨_, ⟨t⟩, ⟨t⟩⟩
  have := hE.simple_tensor_right x.rep
  have hsimple : ∀ z, multiplicity ℂ (x.rep ⊗ (simpleImage ℂ F e).rep) z =
      if SimpleClass.mk (x.rep ⊗ F.obj f) = z then 1 else 0 := fun z => by
    rw [multiplicity_congr ℂ (whiskerLeftIso x.rep a), multiplicity_simple]
  refine ⟨x.rep, inferInstance, ?_, ?_, ?_⟩
  · have hd : qdim ℂ (x.rep ⊗ F.obj f) = qdim ℂ x.rep := by
      rw [qdim_tensor, hq (F.obj f), show (F.obj f).1 = f from rfl, hf.qdim_eq_one hpos, mul_one]
    refine (monodromy_eq_smul (k := ℂ) x.rep (F.obj f) (c := -1) ?_ ?_).trans (neg_one_smul _ _)
    · rw [hd]; exact qdim_simple_ne_zero x.rep
    · rw [hopfLinkScalar_congr (Iso.refl x.rep) a.symm, hd, ← hχe, mul_comm]
      exact hxF e
  · rintro ⟨i⟩
    rw [hsimple, if_pos ((SimpleClass.mk_eq_mk_iff.2 ⟨i⟩).trans (SimpleClass.mk_rep x))] at hfix
    exact one_ne_zero hfix
  · refine hxdual.imp (fun h => (GrothendieckRing.dualClass_eq_iff ℂ x x).1 h) fun h => ?_
    rw [hsimple] at h
    obtain ⟨b⟩ := (GrothendieckRing.dualClass_eq_iff ℂ x _).1
      (of_not_not fun hn => h (if_neg fun h' => hn h'.symm))
    exact ⟨b ≪≫ (SimpleClass.rep_mk _).some⟩

end Canon.IsFermion
