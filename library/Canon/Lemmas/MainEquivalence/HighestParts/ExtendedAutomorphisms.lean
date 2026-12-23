import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Canon.Lemmas.SatakeTheory.Unique.SimpleScalars

/-!
# Automorphisms of the representations of a quotient extend

The representations of a quotient of a reductive group are a full subcategory of those of the group,
and their irreducible representations are irreducible. So each automorphism of the identity functor
of the subcategory extends: it acts by scalars on the irreducible representations.

## Main results

* `MainEquivalence.exists_iso_id_app_eq`: the extension for a fully faithful functor between
  semisimple categories.
* `MainEquivalence.exists_extended_automorphism`: the extension for representations.
-/

universe u

open CategoryTheory Limits FDComod SatakeTheory

namespace MainEquivalence

/-- **Automorphisms of the identity functor extend** along fully faithful functors between
semisimple categories that keep simple objects simple. -/
theorem exists_iso_id_app_eq {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Preadditive C]
    [Linear k C] [HasKernels C] [TensorCat.IsSemisimple C] [∀ X : C, FiniteDimensional k (X ⟶ X)]
    [Category* D] [Preadditive D] [Linear k D] [HasKernels D] [TensorCat.IsSemisimple D]
    (J : C ⥤ D) [J.Full] [J.Faithful] [J.Additive] [J.Linear k]
    (hJ : ∀ (S : C) [Simple S], Simple (J.obj S)) (κ : 𝟭 C ≅ 𝟭 C) :
    ∃ κ' : 𝟭 D ≅ 𝟭 D, ∀ V, κ'.hom.app (J.obj V) = J.map (κ.hom.app V) := by
  classical
  let f (T : C) : T ⟶ T := κ.hom.app T
  have hf {T T' : C} (g : T ⟶ T') : g ≫ f T' = f T ≫ g := κ.hom.naturality g
  -- the scalars of the automorphism
  have h (T : C) : ∃ a : k, Simple T → a ≠ 0 ∧ f T = a • 𝟙 T := by
    by_cases hT : Simple T
    · obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k (f T)
      refine ⟨a, fun _ => ⟨?_, ha.symm⟩⟩
      rintro rfl
      have h : f T ≫ κ.inv.app T = 𝟙 T := κ.hom_inv_id_app T
      exact id_nonzero T (by rw [← h, ← ha, zero_smul, zero_comp])
    · exact ⟨0, fun h => absurd h hT⟩
  choose s hs using h
  have hs' {T T' : C} (hT : Simple T) (hT' : Simple T') (e : T ≅ T') : s T = s T' := by
    have h : (s T' - s T) • e.hom = 0 := by
      have h := hf e.hom
      rw [(hs T hT).2, (hs T' hT').2, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
        Category.id_comp] at h
      rw [sub_smul, h, sub_self]
    refine (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right fun h => id_nonzero T ?_)).symm
    rw [← e.hom_inv_id, h, zero_comp]
  let c (S : D) : k := if h : ∃ T : C, Simple T ∧ Nonempty (S ≅ J.obj T) then s h.choose else 1
  have hc {S : D} {T : C} (hT : Simple T) (e : S ≅ J.obj T) : c S = s T := by
    have h : ∃ T : C, Simple T ∧ Nonempty (S ≅ J.obj T) := ⟨T, hT, ⟨e⟩⟩
    exact (dif_pos h).trans (hs' h.choose_spec.1 hT
      (J.preimageIso (h.choose_spec.2.some.symm ≪≫ e)))
  have hc' {S : D} (h : ¬ ∃ T : C, Simple T ∧ Nonempty (S ≅ J.obj T)) : c S = 1 := dif_neg h
  have hc₁ (S S' : D) [Simple S] [Simple S'] (e : Nonempty (S ≅ S')) : c S = c S' := by
    obtain ⟨e⟩ := e
    by_cases h : ∃ T : C, Simple T ∧ Nonempty (S ≅ J.obj T)
    · obtain ⟨T, hT, ⟨e'⟩⟩ := h
      rw [hc hT e', hc hT (e.symm ≪≫ e')]
    · rw [hc' h, hc' fun ⟨T, hT, ⟨e'⟩⟩ => h ⟨T, hT, ⟨e ≪≫ e'⟩⟩]
  have hc₀ (S : D) : c S ≠ 0 := by
    by_cases h : ∃ T : C, Simple T ∧ Nonempty (S ≅ J.obj T)
    · obtain ⟨T, hT, ⟨e⟩⟩ := h
      exact (hc hT e).trans_ne (hs T hT).1
    · exact (hc' h).trans_ne one_ne_zero
  -- the extension and its inverse
  have key (c : D → k) (hc : ∀ (S S' : D) [Simple S] [Simple S'], Nonempty (S ≅ S') → c S = c S') :
      ∃ η : 𝟭 D ⟶ 𝟭 D, ∀ (S M : D) [Simple S] (x : S ⟶ M), x ≫ η.app M = c S • x := by
    obtain ⟨η, hη⟩ := exists_endId c hc
    refine ⟨η, fun S M _ x => (η.naturality x).trans ?_⟩
    rw [hη, Linear.smul_comp]
    exact congrArg (c S • ·) (Category.id_comp x)
  obtain ⟨η, hη⟩ := key c hc₁
  obtain ⟨θ, hθ⟩ := key (fun S => (c S)⁻¹) fun S S' _ _ e => congrArg (·⁻¹) (hc₁ S S' e)
  refine ⟨⟨η, θ, ?_, ?_⟩, fun V => ?_⟩
  · ext M
    refine hom_ext_simple fun S _ x => (Category.assoc _ _ _).symm.trans ?_
    rw [hη S M x, Linear.smul_comp]
    exact (congrArg (c S • ·) (hθ S M x)).trans
      ((smul_inv_smul₀ (hc₀ S) x).trans (Category.comp_id x).symm)
  · ext M
    refine hom_ext_simple fun S _ x => (Category.assoc _ _ _).symm.trans ?_
    rw [hθ S M x, Linear.smul_comp]
    exact (congrArg ((c S)⁻¹ • ·) (hη S M x)).trans
      ((inv_smul_smul₀ (hc₀ S) x).trans (Category.comp_id x).symm)
  · obtain ⟨n, S, i, p, hS, hip⟩ := exists_simple_sum V
    have h (l) : J.map (i l) ≫ η.app (J.obj V) = J.map (i l) ≫ J.map (f V) := by
      have := hS l
      have := hJ (S l)
      rw [← J.map_comp, hf, (hs _ (hS l)).2, Linear.smul_comp, Category.id_comp, J.map_smul]
      exact (hη _ _ (J.map (i l))).trans (congrArg (· • J.map (i l)) (hc (hS l) (Iso.refl _)))
    have h' : J.map (𝟙 V) ≫ η.app (J.obj V) = J.map (𝟙 V) ≫ J.map (f V) := by
      rw [← hip, J.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [J.map_comp, Category.assoc, Category.assoc, h]
    rwa [J.map_id, Category.id_comp, Category.id_comp] at h'

/-- **Automorphisms of the representations of a quotient extend** to all representations. -/
theorem exists_extended_automorphism {k A A' : Type u} [Field k] [IsAlgClosed k] [CommRing A]
    [Bialgebra k A] [CommRing A'] [Bialgebra k A'] [TensorCat.IsSemisimple (FDComod k A)]
    [TensorCat.IsSemisimple (FDComod k A')] {j : A' →ₐc[k] A} (hj : Function.Injective j)
    (κ : 𝟭 (FDComod k A') ≅ 𝟭 _) :
    ∃ κ' : 𝟭 (FDComod k A) ≅ 𝟭 _, ∀ V, κ'.hom.app ((corestrict j.toCoalgHom).obj V) =
      (corestrict j.toCoalgHom).map (κ.hom.app V) := by
  have := LanglandsSatake.full_corestrict (f := j.toCoalgHom) hj
  have := LanglandsSatake.faithful_corestrict (f := j.toCoalgHom)
  have : (corestrict j.toCoalgHom).Additive := ⟨hom_ext rfl⟩
  have : (corestrict j.toCoalgHom).Linear k := ⟨fun _ _ => hom_ext rfl⟩
  have (V : FDComod k A') : FiniteDimensional k (V ⟶ V) :=
    inferInstanceAs (Module.Finite k (homSubmodule V V))
  exact exists_iso_id_app_eq (k := k) (corestrict j.toCoalgHom)
    (fun S _ => LanglandsSatake.simple_corestrictObj_of_injective j.toCoalgHom hj S) κ

end MainEquivalence
