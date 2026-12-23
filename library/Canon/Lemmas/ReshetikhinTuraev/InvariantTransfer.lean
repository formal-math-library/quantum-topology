import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.ReshetikhinTuraev.ValueMap
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Bordism.Basic

/-!
# Transfer of the invariant along fully faithful ribbon functors

A fully faithful linear braided functor between modular categories with finite direct sums and
equally many classes of simple objects is an equivalence.  If it preserves the twists, then the
two categories have the same dimensions of simple objects, the same dimension, the same Gauss
sums and the same invariant of closed oriented 3-manifolds.

## Main results

* `ReshetikhinTuraev.ofFamily_congr`: the normalised sum depends on the family only up to
  reindexing and isomorphism.
* `TensorCat.isEquivalence_of_card_simpleClass_eq`: the criterion for an equivalence.
* `ReshetikhinTuraev.exists_simpleClassEquiv_isInvariant_iff`: the transfer.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Manifold ContDiff

universe w v v' u u'

noncomputable section

namespace TensorCat

/-- A fully faithful linear functor between semisimple locally finite categories over an
algebraically closed field is an equivalence when the source has finite direct sums and the two
categories have equally many classes of simple objects. -/
theorem isEquivalence_of_card_simpleClass_eq (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
    [IsSemisimple C] [HasFiniteBiproducts C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
    [IsSemisimple D] [Finite (SimpleClass D)]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (hcard : Nat.card (SimpleClass C) = Nat.card (SimpleClass D)) : F.IsEquivalence := by
  have hsimple : ∀ a : SimpleClass C, Simple (F.obj a.out) := fun a =>
    simple_of_finrank_end_eq_one k _ <| by
      rw [finrank_hom_map k F a.out a.out]
      exact (isSimpleObject_iff_finrank a.out).1
        ((isSimpleObject_iff_simple_of_isSemisimple k a.out).2 inferInstance)
  let f : SimpleClass C → SimpleClass D := fun a =>
    @SimpleClass.mk D _ _ (F.obj a.out) (hsimple a)
  have hf : Function.Injective f := fun a b hab => by
    have := hsimple a
    have := hsimple b
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hab
    exact SimpleClass.eq_of_nonempty_out_iso ⟨F.preimageIso e⟩
  have : Finite (SimpleClass C) := Finite.of_injective f hf
  have hf' : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
  have : F.EssSurj := ⟨fun Y => by
    obtain ⟨n, S, _, hS, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct
      (exists_bicone_simple k Y)
    have hT : ∀ i, ∃ X : C, Nonempty (F.obj X ≅ S i) := fun i => by
      have := hS i
      obtain ⟨a, ha⟩ := hf'.2 (SimpleClass.mk (S i))
      have := hsimple a
      exact ⟨a.out, (SimpleClass.mk_eq_mk_iff _ _).1 ha⟩
    choose X hX using hT
    exact ⟨⨁ X,
      ⟨F.mapBiproduct X ≪≫ biproduct.mapIso (fun i => (hX i).some) ≪≫ e.symm⟩⟩⟩
  exact { }

end TensorCat

namespace ReshetikhinTuraev

open TensorCat braidClosureValue

section Family

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The normalised sum over the colourings depends on the family only up to reindexing and
isomorphism of its members. -/
theorem ofFamily_congr (θ : 𝟭 C ≅ 𝟭 C) {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (V : I → C) (V' : J → C) [HasBiproduct V] [HasBiproduct V'] (f : ∀ i, V i ≅ V' (e i))
    (d : k) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ofFamily k θ V d w = ofFamily k θ V' d w := by
  classical
  have hdim : ∀ i, ribbonScalarDim k θ (V i) = ribbonScalarDim k θ (V' (e i)) := fun i =>
    ribbonScalarDim_eq_of_iso k θ (f i)
  have hg : gaussSumInv k θ V = gaussSumInv k θ V' :=
    Fintype.sum_equiv e _ _ fun i => by rw [twistScalar_eq_of_iso k θ (f i), hdim]
  have hK : kirbySum k θ V w = kirbySum k θ V' w :=
    Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun col => by
      have hT : colouredTrace θ V w col = colouredTrace θ V' w fun c => e (col c) := by
        rw [colouredTrace_eq_cutTrace, colouredTrace_eq_cutTrace,
          cutTrace_congr_retract θ w (fun c => V (col c)) _ _
            (fun c => biproduct.ι_π_self _ _)
            (fun c => (f (col c)).hom ≫ biproduct.ι V' (e (col c)))
            (fun c => biproduct.π V' (e (col c)) ≫ (f (col c)).inv) fun c => by simp]
        exact congrArg _ (funext fun c => by simp)
      simp only [hT, hdim]
      rfl
  rw [ofFamily, ofFamily, hg, hK]

end Family

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D}
  [HasFiniteBiproducts C] [HasFiniteBiproducts D]

omit [IsAlgClosed k] in
/-- An equivalence that preserves the twists preserves the values of surgery presentations. -/
theorem braidClosureValue_map (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    [F.IsEquivalence] (h : PreservesTwist F θ θ') [Fintype (SimpleClass C)]
    [Fintype (SimpleClass D)] (d : k) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue k θ' d w = braidClosureValue k θ d w := by
  let e := Fintype.equivFin (SimpleClass C)
  calc braidClosureValue k θ' d w
      = ofFamily k θ' (fun j => F.obj (e.symm j).out) d w :=
        (ofFamily_congr θ'
          (e.symm.trans (SimpleClass.equivOfEquivalence F.asEquivalence)) _ _
          (fun j => (SimpleClass.nonempty_out_map_iso F (e.symm j)).some.symm) d w).symm
    _ = ofFamily k θ (fun j => (e.symm j).out) d w := ofFamily_map F h _ d w
    _ = braidClosureValue k θ d w := ofFamily_congr θ e.symm _ _ (fun _ => Iso.refl _) d w

/-- A fully faithful ribbon functor between modular categories with finite direct sums and
equally many classes of simple objects gives a bijection of classes of simple objects keeping
their dimensions; the categories have the same dimension, the same Gauss sums and the same
invariant of closed oriented 3-manifolds. -/
theorem exists_simpleClassEquiv_isInvariant_iff (hθ : TensorCat.IsModular k θ)
    (hθ' : TensorCat.IsModular k θ') (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (h : PreservesTwist F θ θ')
    (hcard : Nat.card (SimpleClass C) = Nat.card (SimpleClass D)) :
    (∃ σ : SimpleClass C ≃ SimpleClass D,
      ∀ a, ribbonScalarDim k θ' (σ a).out = ribbonScalarDim k θ a.out) ∧
      premodularDim k θ = premodularDim k θ' ∧
      (∀ ε, gaussSum k θ ε = gaussSum k θ' ε) ∧
      ∀ (d : k) (M : BordismB.ClosedOrientedManifold 3) (z : k),
        IsInvariant k θ d M.carrier M.orientation z ↔
          IsInvariant k θ' d M.carrier M.orientation z := by
  have := hθ.1.1
  have := hθ'.1.1
  obtain ⟨hfin', -⟩ := hθ'.2
  have := TensorCat.isEquivalence_of_card_simpleClass_eq k F hcard
  let σ := SimpleClass.equivOfEquivalence F.asEquivalence
  refine ⟨⟨σ, ribbonScalarDim_out_map k F h⟩, (premodularDim_map k F h).symm,
    fun ε => (gaussSum_map k F h ε).symm, fun d M z => ?_⟩
  have hS : ∀ X : C, Simple X → IsSimpleObject k X := fun X =>
    (isSimpleObject_iff_simple_of_isSemisimple k X).2
  have hS' : ∀ X : D, Simple X → IsSimpleObject k X := fun X =>
    (isSimpleObject_iff_simple_of_isSemisimple k X).2
  simp only [IsInvariant, and_iff_left hS, and_iff_left hS', hθ, hθ', premodularDim_map k F h]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun τ => and_congr_left fun _ => forall_congr' fun c =>
      exists_congr fun U => and_congr_right fun _ => exists_congr fun n => exists_congr fun w =>
        and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hC, _, hz⟩
    let : Fintype (SimpleClass D) := Fintype.ofFinite _
    exact ⟨inferInstance, inferInstance, hz.trans (braidClosureValue_map F h d w).symm⟩
  · rintro ⟨hD, _, hz⟩
    let : Fintype (SimpleClass C) := Fintype.ofEquiv _ σ.symm
    exact ⟨inferInstance, inferInstance, hz.trans (braidClosureValue_map F h d w)⟩

end ReshetikhinTuraev

end
