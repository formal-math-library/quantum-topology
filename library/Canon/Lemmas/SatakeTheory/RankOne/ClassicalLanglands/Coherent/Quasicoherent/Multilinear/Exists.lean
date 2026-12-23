import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Lifts
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Elementary

/-!
# Existence of universal multilinear maps of K-flat complexes

Along any morphism of schemes, a finite family of K-flat complexes of quasi-coherent sheaves has a
universal multilinear map to such a complex: the tensor product of the inverse images.  It carries
componentwise quasi-isomorphisms to a quasi-isomorphism.

## Main results

* `Scheme.ComplexMultilinearMap.exists_isUniversal_quasiIso`.
* `Scheme.ComplexMultilinearMap.exists_isUniversal`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The image of a homogeneous section under a map of complexes. -/
def GradedSection.mapHom {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L) {U : X.Opens}
    (x : GradedSection K U) : GradedSection L U :=
  ⟨x.1, (φ.f x.1).app U x.2⟩

theorem GradedSection.component_mapHom {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L)
    {U : X.Opens} (x : GradedSection K U) (n : ℤ) :
    (x.mapHom φ).component n = (φ.f n).app U (x.component n) := by
  by_cases h : x.1 = n
  · subst h
    rw [GradedSection.component_self]
    exact GradedSection.component_self (x.mapHom φ)
  · rw [GradedSection.component_of_ne _ h, GradedSection.component_of_ne (x.mapHom φ) h,
      _root_.map_zero]

namespace ComplexMultilinearMap

open _root_.AlgebraicGeometry.Scheme.ComplexMultilinearMap

theorem tensorComplexMap_tensorValue {L L' M M' : CochainComplex X.Modules ℤ} (a : L ⟶ L')
    (b : M ⟶ M') {U : X.Opens} (s : GradedSection L U) (t : GradedSection M U) (n : ℤ) :
    ((tensorComplexMap a b).f n).app U (tensorValue s t n) =
      tensorValue (s.mapHom a) (t.mapHom b) n := by
  obtain ⟨p, v⟩ := s
  obtain ⟨q, w⟩ := t
  by_cases h : p + q = n
  · simp only [GradedSection.mapHom]
    rw [tensorValue_eq p q v w n h, tensorValue_eq p q _ _ n h,
      ← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app,
      show tensorInclusion L M p q n h ≫ (tensorComplexMap a b).f n = _ from
        ι_mapBifunctorMap _ _ _ _ p q n h]
    simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    refine congrArg (Modules.Hom.app _ U) ?_
    refine (congrArg _ (tensorMap_tensorProductSection (a.f p) (𝟙 _) U v w)).trans ?_
    exact tensorMap_tensorProductSection (𝟙 _) (b.f q) U (a.f p |>.app U v) w
  · simp only [tensorValue, GradedSection.mapHom, dif_neg h, _root_.map_zero]

/-- Universal maps to K-flat complexes exist and carry componentwise quasi-isomorphisms to
quasi-isomorphisms. -/
theorem exists_isUniversal_quasiIso (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι]
    (K K' : ι → CochainComplex X.Modules ℤ) (hK : ∀ i, isKFlatQuasicoherent X (K i))
    (hK' : ∀ i, isKFlatQuasicoherent X (K' i)) (φ : ∀ i, K i ⟶ K' i)
    (hφ : ∀ i, QuasiIso (φ i)) :
    ∃ (T T' : CochainComplex Y.Modules ℤ) (u : ComplexMultilinearMap f K T)
      (u' : ComplexMultilinearMap f K' T') (a : T ⟶ T'),
      isKFlatQuasicoherent Y T ∧ isKFlatQuasicoherent Y T' ∧ u.IsUniversal ∧ u'.IsUniversal ∧
        QuasiIso a ∧ ∀ U x n, (a.f n).app (f ⁻¹ᵁ U) (u.app U x n) =
          u'.app U (fun i => (x i).mapHom (φ i)) n := by
  induction hc : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ c ih =>
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨_, _, toUnit f K, toUnit f K', 𝟙 _, isKFlatQuasicoherent_single_unit Y,
        isKFlatQuasicoherent_single_unit Y, isUniversal_toUnit f K, isUniversal_toUnit f K',
        inferInstance, fun U x n => rfl⟩
    · rcases subsingleton_or_nontrivial ι with hs | hn
      · let _ : Unique ι := uniqueOfSubsingleton hι.some
        have := hφ default
        refine ⟨_, _, toPullback f K, toPullback f K',
          ((Modules.pullback f).mapHomologicalComplex _).map (φ default),
          isKFlatQuasicoherent_pullback f (hK default),
          isKFlatQuasicoherent_pullback f (hK' default), isUniversal_toPullback f K,
          isUniversal_toPullback f K', quasiIso_pullback f (hK default) (hK' default) (φ default),
          fun U x n => ?_⟩
        refine Eq.trans ?_ (congrArg (pullbackSec f ((K' default).X n) U)
          (GradedSection.component_mapHom (φ default) (x default) n).symm)
        exact (congr(($((pullbackPushforwardAdjunction f).unit.naturality ((φ default).f n))).app U
          ((x default).component n))).symm
      · obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne ι
        let π : ι → Fin 2 := fun a => if a = a₀ then 0 else 1
        let e : (Σ j, {a : ι // π a = j}) ≃ ι := Equiv.sigmaFiberEquiv π
        have he : ∀ j, StrictMono fun a : {a : ι // π a = j} => e ⟨j, a⟩ := fun j _ _ h => h
        have hlt : ∀ j, Fintype.card {a : ι // π a = j} < c := fun j => by
          subst hc
          fin_cases j
          · exact Fintype.card_subtype_lt (x := a₁) (by simp [π, hne.symm])
          · exact Fintype.card_subtype_lt (x := a₀) (by simp [π])
        choose T T' u u' a hT hT' hu hu' ha hrel using fun j => ih _ (hlt j)
          (fun i => K (e ⟨j, i⟩)) (fun i => K' (e ⟨j, i⟩)) (fun i => hK _) (fun i => hK' _)
          (fun i => φ _) (fun i => hφ _) rfl
        have := ha 0
        have := ha 1
        have key : ∃ (v : ComplexMultilinearMap (𝟙 Y ≫ f) K (tensorComplex (T 0) (T 1)))
            (v' : ComplexMultilinearMap (𝟙 Y ≫ f) K' (tensorComplex (T' 0) (T' 1))),
            v.IsUniversal ∧ v'.IsUniversal ∧ ∀ U x n,
              ((tensorComplexMap (a 0) (a 1)).f n).app ((𝟙 Y ≫ f) ⁻¹ᵁ U) (v.app U x n) =
                v'.app U (fun i => (x i).mapHom (φ i)) n := by
          refine ⟨ComplexMultilinearMap.comp e he u (toTensor T),
            ComplexMultilinearMap.comp e he u' (toTensor T'),
            isUniversal_comp hu he (isUniversal_toTensor T),
            isUniversal_comp hu' he (isUniversal_toTensor T'), fun U x n => ?_⟩
          change ((tensorComplexMap (a 0) (a 1)).f n).app (f ⁻¹ᵁ U)
            (_ • tensorValue (innerValues e u U x 0) (innerValues e u U x 1) n) = _
          rw [Units.smul_def]
          refine (map_zsmul (Modules.Hom.app _ _).hom _ _).trans (congrArg _ ?_)
          refine (tensorComplexMap_tensorValue (a 0) (a 1) _ _ n).trans ?_
          have hin : ∀ j, (innerValues e u U x j).mapHom (a j) =
              innerValues e u' U (fun i => (x i).mapHom (φ i)) j := fun j =>
            Sigma.ext rfl (heq_of_eq (hrel j U _ _))
          rw [hin, hin]
          rfl
        rw [Category.id_comp] at key
        obtain ⟨v, v', hv, hv', hvv⟩ := key
        exact ⟨_, _, v, v', tensorComplexMap (a 0) (a 1),
          isKFlatQuasicoherent_tensorComplex (hT 0) (hT 1),
          isKFlatQuasicoherent_tensorComplex (hT' 0) (hT' 1), hv, hv',
          quasiIso_tensorComplexMap (hT 0) (hT' 0) (hT 1) (hT' 1) (a 0) (a 1), hvv⟩

/-- Universal maps to K-flat complexes exist. -/
theorem exists_isUniversal (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι]
    (K : ι → CochainComplex X.Modules ℤ) (hK : ∀ i, isKFlatQuasicoherent X (K i)) :
    ∃ (T : CochainComplex Y.Modules ℤ) (u : ComplexMultilinearMap f K T),
      isKFlatQuasicoherent Y T ∧ u.IsUniversal := by
  obtain ⟨T, -, u, -, -, hT, -, hu, -⟩ :=
    exists_isUniversal_quasiIso f K K hK hK (fun _ => 𝟙 _) fun _ => inferInstance
  exact ⟨T, u, hT, hu⟩

end ComplexMultilinearMap

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
