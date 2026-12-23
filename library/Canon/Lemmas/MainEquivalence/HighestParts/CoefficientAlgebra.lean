import Canon.Lemmas.MainEquivalence.HighestParts.BraidedLift
import Canon.Lemmas.MainEquivalence.HighestParts.FixedSimples
import Canon.Lemmas.MainEquivalence.HighestParts.SubBialgebra
import Canon.Lemmas.SatakeCategory.DualGroup.FiniteType

/-!
# The coefficients of a monoidal functor

Let `T` be a monoidal functor to the representations of an affine group. The coefficients of its
values are the functions on a monoid that contains the image of the group, and the values of `T` are
representations of the monoid. If `T` is full and the group is reductive, then these are all the
representations of the monoid.

## Main results

* `FDComod.coeffAlgebra T`: the coefficients.
* `FDComod.exists_braided_corestrict`: the functor to the representations of the monoid.
* `FDComod.exists_full_essSurj_corestrict`: this functor is full and essentially surjective.
* `FDComod.exists_mul_pow_mem_coeffAlgebra`: all functions are coefficients up to powers of a
  character, if this holds for those of the irreducible representations.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal HopfAlgebra Limits
open scoped TensorProduct

noncomputable section

universe v₁ u₁ u

namespace FDComod

variable {k L : Type u} [Field k] [CommRing L] [Bialgebra k L] {𝒞 : Type u₁} [Category.{v₁} 𝒞]
  [MonoidalCategory 𝒞]

/-- Products of coefficients are coefficients of the tensor product. -/
theorem coeffSpan_mul_le (M N : FDComod k L) : coeffSpan M * coeffSpan N ≤ coeffSpan (M ⊗ N) := by
  simp_rw [coeffSpan, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun ξ ζ => Submodule.mul_le.2 ?_
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  exact coeffMap_tensor M N ξ ζ v w ▸ coeffMap_mem_coeffSpan _ _ _

variable (T : 𝒞 ⥤ FDComod k L) [T.Monoidal]

/-- The coefficients of the values of a monoidal functor, as an algebra. -/
def coeffAlgebra : Subalgebra k L :=
  Submodule.toSubalgebra (⨆ V, coeffSpan (T.obj V))
    (by
      have h : coeffMap (𝟙_ (FDComod k L)) (LinearMap.id : k →ₗ[k] k) (1 : k) = 1 := by
        rw [coeffMap_apply]
        exact (TensorProduct.lid_tmul _ _).trans (one_smul k 1)
      exact Submodule.mem_iSup_of_mem (𝟙_ 𝒞) (SatakeCategory.coeffSpan_le_of_injective (ε T)
        ((isIso_iff_bijective_toLinearMap (ε T)).1 inferInstance).1
          (h ▸ coeffMap_mem_coeffSpan _ _ _)))
    fun x y hx hy => by
      have h : (⨆ V, coeffSpan (T.obj V)) * ⨆ V, coeffSpan (T.obj V) ≤
          ⨆ V, coeffSpan (T.obj V) := by
        simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
        exact iSup₂_le fun V W => (coeffSpan_mul_le _ _).trans <|
          (SatakeCategory.coeffSpan_le_of_injective (μ T V W)
            ((isIso_iff_bijective_toLinearMap (μ T V W)).1 inferInstance).1).trans
              (le_iSup (fun V => coeffSpan (T.obj V)) (V ⊗ W))
      exact h (Submodule.mul_mem_mul hx hy)

theorem coeff_mem_coeffAlgebra (V : 𝒞) {d : ℕ} (b : Module.Basis (Fin d) k (T.obj V))
    (p q : Fin d) : coeff (T.obj V) b p q ∈ coeffAlgebra T := by
  refine Submodule.mem_iSup_of_mem V ?_
  rw [coeffSpan_eq_span_of_basis _ b _ (coact_basis _ b)]
  exact Submodule.subset_span ⟨(p, q), rfl⟩

theorem comul_mem_range_coeffAlgebra (a : L) (ha : a ∈ coeffAlgebra T) :
    Coalgebra.comul (R := k) a ∈ (Algebra.TensorProduct.map (coeffAlgebra T).val
      (coeffAlgebra T).val).range := by
  have h : ⨆ V, coeffSpan (T.obj V) ≤ (Subalgebra.toSubmodule (Algebra.TensorProduct.map
      (coeffAlgebra T).val (coeffAlgebra T).val).range).comap Coalgebra.comul := by
    refine iSup_le fun V => ?_
    let b := Module.finBasis k (T.obj V)
    rw [coeffSpan_eq_span_of_basis _ b _ (coact_basis _ b), Submodule.span_le]
    rintro _ ⟨⟨p, q⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, (isComatrix_coeff _ b).1 p q]
    refine sum_mem fun l _ => ?_
    exact ⟨⟨_, coeff_mem_coeffAlgebra T V b p l⟩ ⊗ₜ ⟨_, coeff_mem_coeffAlgebra T V b l q⟩, rfl⟩
  exact h ha

/-- **The coefficients of a monoidal functor** to comodules are a bialgebra, and the functor has
values in its comodules. -/
theorem exists_braided_corestrict [BraidedCategory 𝒞] (T : 𝒞 ⥤ FDComod k L) [T.Braided] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Bialgebra k S) (i : S →ₐc[k] L) (F : 𝒞 ⥤ FDComod k S)
      (_ : F.Braided) (e : F ⋙ corestrict i.toCoalgHom ≅ T), Function.Injective i ∧
        NatTrans.IsMonoidal e.hom ∧ (i : S →ₐ[k] L).range = coeffAlgebra T := by
  obtain ⟨S, _, _, i, hi, hr⟩ := (coeffAlgebra T).exists_bialgebra (comul_mem_range_coeffAlgebra T)
  let _ : (corestrict i.toCoalgHom).Braided :=
    { corestrictMonoidal i with braided := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl) }
  have := LanglandsSatake.full_corestrict (f := i.toCoalgHom) hi
  have := LanglandsSatake.faithful_corestrict (f := i.toCoalgHom)
  obtain ⟨F, _, e, he⟩ := Functor.exists_braided_lift (corestrict i.toCoalgHom) T fun V => by
    let b := Module.finBasis k (T.obj V)
    choose c hc using fun p q => hr.ge (coeff_mem_coeffAlgebra T V b p q)
    exact exists_corestrictObj_iso hi (T.obj V) b c hc
  exact ⟨S, _, _, i, F, _, e, hi, he, hr⟩

/-- **Full functors to comodules are essentially surjective** if all coefficients are coefficients
of their values. -/
theorem essSurj_of_iSup_coeffSpan_eq_top {𝒞 : Type u₁} [Category.{v₁} 𝒞] [Preadditive 𝒞]
    [HasFiniteBiproducts 𝒞] (F : 𝒞 ⥤ FDComod k L) [F.Additive] [F.Full]
    (hs : ∀ V, IsActSemisimple (F.obj V)) (hc : ⨆ V, coeffSpan (F.obj V) = ⊤)
    (hq : ∀ {V} (q : V ⟶ V), ∃ (W : 𝒞) (p : V ⟶ W) (m : W ⟶ V), p ≫ m = q ∧ Epi (F.map p) ∧
      Mono (F.map m)) : F.EssSurj := by
  have h₁ (U : FDComod k L) [Simple U] : F.essImage U := by
    obtain ⟨V, i, r, hir⟩ := exists_retract_of_iSup_coeffSpan_eq_top F.obj hs hc U
    obtain ⟨q, hq'⟩ := F.map_surjective (r ≫ i)
    obtain ⟨W, p, m, rfl, _, _⟩ := hq q
    rw [F.map_comp] at hq'
    refine ⟨W, ⟨⟨F.map m ≫ r, i ≫ F.map p, ?_, ?_⟩⟩⟩
    · refine (cancel_epi (F.map p)).1 ((cancel_mono (F.map m)).1 ?_)
      simp [reassoc_of% hq', hq', reassoc_of% hir]
    · simp [reassoc_of% hq', hir]
  refine ⟨fun U => ?_⟩
  obtain ⟨n, W, b, _, ⟨hb⟩, ⟨e⟩⟩ := (isSemisimple_of_iSup_coeffSpan_eq_top F.obj hs hc).1 U
  have := HasBiproduct.mk ⟨b, hb⟩
  choose V hV using fun j => h₁ (W j)
  exact ⟨⨁ V, ⟨F.mapBiproduct V ≪≫ biproduct.mapIso (fun j => (hV j).some) ≪≫
    (biproduct.uniqueUpToIso W hb).symm ≪≫ e.symm⟩⟩

/-- The coefficients of a corestriction. -/
theorem coeffSpan_corestrictObj_le {S : Type u} [CommRing S] [Bialgebra k S] (i : S →ₗc[k] L)
    (M : FDComod k S) : coeffSpan (corestrictObj i M) ≤ (coeffSpan M).map i.toLinearMap := by
  let b := Module.finBasis k M
  rw [coeffSpan_eq_span_of_basis (corestrictObj i M) b _ (coact_basis (corestrictObj i M) b),
    Submodule.span_le]
  rintro _ ⟨⟨p, q⟩, rfl⟩
  refine ⟨coeff M b p q, ?_, (coeff_corestrictObj i M b p q).symm⟩
  rw [SetLike.mem_coe, coeffSpan_eq_span_of_basis _ b _ (coact_basis _ b)]
  exact Submodule.subset_span ⟨(p, q), rfl⟩

/-- **The coefficients of a full monoidal functor** to the representations of a reductive group are
functions on a monoid, whose representations are the values of the functor. -/
theorem exists_full_essSurj_corestrict [BraidedCategory 𝒞] [Preadditive 𝒞] [HasFiniteBiproducts 𝒞]
    (T : 𝒞 ⥤ FDComod k L) [T.Braided] [T.Additive] [T.Full]
    (hs : ∀ M : FDComod k L, IsActSemisimple M)
    (hq : ∀ {V} (q : V ⟶ V), ∃ (W : 𝒞) (p : V ⟶ W) (m : W ⟶ V), p ≫ m = q ∧ Epi (T.map p) ∧
      Mono (T.map m)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Bialgebra k S) (i : S →ₐc[k] L) (F : 𝒞 ⥤ FDComod k S)
      (_ : F.Braided) (e : F ⋙ corestrict i.toCoalgHom ≅ T), Function.Injective i ∧
        NatTrans.IsMonoidal e.hom ∧ (i : S →ₐ[k] L).range = coeffAlgebra T ∧ F.Full ∧
          F.EssSurj := by
  obtain ⟨S, _, _, i, F, _, e, hi, he, hr⟩ := exists_braided_corestrict T
  have := LanglandsSatake.faithful_corestrict (f := i.toCoalgHom)
  have : (corestrict i.toCoalgHom).Additive := { }
  have hF : F.Full := .of_comp_faithful_iso e
  have : (F ⋙ corestrict i.toCoalgHom).Additive := Functor.additive_of_iso e.symm
  have : F.Additive := Functor.additive_of_comp_faithful F (corestrict i.toCoalgHom)
  refine ⟨S, _, _, i, F, _, e, hi, he, hr, hF, essSurj_of_iSup_coeffSpan_eq_top F
    (fun V => isActSemisimple_of_corestrictObj (i := i.toCoalgHom) hi (hs _))
    (eq_top_iff.2 fun a _ => ?_) fun q => ?_⟩
  · have h : ⨆ V, coeffSpan (T.obj V) ≤
        (⨆ V, coeffSpan (F.obj V)).map i.toCoalgHom.toLinearMap := iSup_le fun V =>
      (SatakeCategory.coeffSpan_le_of_injective (e.inv.app V)
        ((isIso_iff_bijective_toLinearMap (e.inv.app V)).1 inferInstance).1).trans
          ((coeffSpan_corestrictObj_le i.toCoalgHom (F.obj V)).trans
            (Submodule.map_mono (le_iSup (fun V => coeffSpan (F.obj V)) V)))
    obtain ⟨b, hb, hab⟩ := h (hr.le ⟨a, rfl⟩)
    exact hi hab ▸ hb
  · obtain ⟨W, p, m, h, _, _⟩ := hq q
    refine ⟨W, p, m, h, (corestrict i.toCoalgHom).epi_of_epi_map ?_,
      (corestrict i.toCoalgHom).mono_of_mono_map ?_⟩
    · rw [← Functor.comp_map, ← NatIso.naturality_2 e p]
      infer_instance
    · rw [← Functor.comp_map, ← NatIso.naturality_2 e m]
      infer_instance

/-- A character is a coefficient of its line. -/
theorem mem_coeffSpan_characterObj {g : L} (hg : IsGroupLikeElem k g) :
    g ∈ coeffSpan (characterObj g hg) := by
  have h : coeffMap (characterObj g hg) LinearMap.id (1 : k) = g := by
    rw [coeffMap_apply]
    exact (TensorProduct.lid_tmul _ _).trans (one_smul k g)
  have := coeffMap_mem_coeffSpan (characterObj g hg) LinearMap.id (1 : k)
  rwa [h] at this

/-- An element is group-like if its image in a larger bialgebra is. -/
theorem isGroupLikeElem_of_injective {S : Type u} [CommRing S] [Bialgebra k S] {i : S →ₐc[k] L}
    (hi : Function.Injective i) {g : S} (hg : IsGroupLikeElem k (i g)) : IsGroupLikeElem k g where
  counit_eq_one := by rw [← hg.counit_eq_one, CoalgHomClass.counit_comp_apply]
  comul_eq_tmul_self := TensorProduct.map_injective_of_flat_flat (i : S →ₗ[k] L) (i : S →ₗ[k] L)
    hi hi ((CoalgHomClass.map_comp_comul_apply i g).trans hg.comul_eq_tmul_self)

/-- **All functions are coefficients up to powers of a character** if those of the irreducible
representations are. -/
theorem exists_mul_pow_mem_coeffAlgebra {L : Type u} [CommRing L] [HopfAlgebra k L]
    (T : 𝒞 ⥤ FDComod k L) [T.Monoidal] (hs : ∀ M : FDComod k L, IsActSemisimple M) {g : L}
    (hg : IsGroupLikeElem k g) (hgT : g ∈ coeffAlgebra T) (h : ∀ U : FDComod k L, Simple U →
      ∃ (n : ℕ) (V : _) (f : U ⊗ characterObj (g ^ n) hg.pow ⟶ T.obj V),
        Function.Injective (Hom.toLinearMap f)) (a : L) : ∃ n : ℕ, a * g ^ n ∈ coeffAlgebra T := by
  obtain ⟨M, ha⟩ := exists_mem_coeffSpan (k := k) a
  replace ha := LanglandsSatake.coeffSpan_le_of_isActSemisimple (hs M) ha
  induction ha using Submodule.iSup_induction' with
  | zero => exact ⟨0, by rw [zero_mul]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have h₁ := add_mem (mul_mem hm (pow_mem hgT n)) (mul_mem hn (pow_mem hgT m))
    convert h₁ using 1
    ring
  | mem Z x hx =>
    obtain ⟨n, V, f, hf⟩ := h Z.1 Z.2
    exact ⟨n, Submodule.mem_iSup_of_mem V (SatakeCategory.coeffSpan_le_of_injective f hf
      (coeffSpan_mul_le _ _ (Submodule.mul_mem_mul hx (mem_coeffSpan_characterObj _))))⟩

end FDComod

end
