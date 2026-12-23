import Canon.Lemmas.ClassicalLanglands.Representation.RegularRepresentation
import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Canon.Lemmas.MainEquivalence.HighestParts.FibreFunctor
import Canon.Lemmas.SatakeCategory.DualGroup.FixedSimples
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Functors that fix the irreducible representations of a monoid

Let `A` be the functions on a monoid that is the open part of a reductive group where a character
is not zero. A monoidal functor from the representations of the monoid to those of the group that
respects the exchange of factors and fixes the irreducible representations is the restriction: it
is the restriction along a map of the group to itself, which fixes the irreducible
representations of the group, so it is conjugation by a point.

## Main results

* `FDComod.exists_bialgHom_iso_corestrict`: functors over the forgetful functors.
* `SatakeTheory.MainEquivalence.exists_monoidal_iso_corestrict`: the functor is the restriction.
-/

open CategoryTheory MonoidalCategory WithConv Functor.LaxMonoidal HopfAlgebra FDComod

open scoped TensorProduct

noncomputable section

universe u

namespace FDComod

variable {k A B : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing B] [Bialgebra k B]

/-- A monoidal functor with a monoidal isomorphism of the forgetful functors is corestriction. -/
theorem exists_bialgHom_iso_corestrict (F : FDComod k A ⥤ FDComod k B) [F.Monoidal]
    (e : F ⋙ forgetModule ≅ forgetModule) [he : NatTrans.IsMonoidal e.hom] :
    ∃ (f : A →ₐc[k] B) (e : F ≅ corestrict f.toCoalgHom), NatTrans.IsMonoidal e.hom := by
  let eM : ∀ M, F.obj M ≃ₗ[k] M := fun M => (e.app M).toLinearEquiv
  obtain ⟨f, hf⟩ := exists_bialgHom_of_monoidal_functor F eM
    (fun {M N} g => congrArg ModuleCat.Hom.hom (e.hom.naturality g).symm)
    (fun M N => TensorProduct.ext' fun x y =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (he.tensor M N)) (x ⊗ₜ[k] y))
    (LinearMap.ext fun c => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he.unit) c)
  let app : ∀ M, F.obj M ⟶ (corestrict f.toCoalgHom).obj M := fun M =>
    ofHom (N := corestrictObj f.toCoalgHom M) (eM M).toLinearMap (hf M)
  have : ∀ M, IsIso (app M) := fun M =>
    (isIso_iff_bijective_toLinearMap (app M)).2 (eM M).bijective
  refine ⟨f, NatIso.ofComponents (fun M => asIso (app M)) fun {M N} g =>
    hom_ext (congrArg ModuleCat.Hom.hom (e.hom.naturality g)), ?_⟩
  exact { unit := hom_ext (LinearMap.ext fun c =>
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he.unit) c)
          tensor := fun M N => hom_ext (TensorProduct.ext' fun x y =>
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (he.tensor M N)) (x ⊗ₜ[k] y)) }

/-- A comodule is semisimple if it is so over a larger bialgebra. -/
theorem isActSemisimple_of_corestrictObj {i : A →ₗc[k] B} (hi : Function.Injective i)
    {M : FDComod k A} (h : IsActSemisimple (corestrictObj i M)) : IsActSemisimple M := by
  intro W hW
  obtain ⟨W', hW', hst⟩ := h W fun ψ w hw => by
    rw [act_corestrictObj]
    exact hW _ w hw
  refine ⟨W', hW', fun φ w hw => ?_⟩
  obtain ⟨ψ, hψ⟩ := LanglandsSatake.exists_act_corestrictObj_eq i hi φ
  rw [← hψ M]
  exact hst ψ w hw

/-- Isomorphic characters are equal. -/
theorem apply_eq_of_iso {i f : A →ₐc[k] B} {g : A} (hg : IsGroupLikeElem k g)
    (e : corestrictObj f.toCoalgHom (characterObj g hg) ≅
      corestrictObj i.toCoalgHom (characterObj g hg)) : f g = i g := by
  let l : k →ₗ[k] k := Hom.toLinearMap e.hom
  have h : l 1 ⊗ₜ[k] i g = l 1 ⊗ₜ[k] f g := LinearMap.congr_fun (Hom.comm e.hom) (1 : k)
  have hl : l 1 ≠ 0 := fun h0 => one_ne_zero
    (((isIso_iff_bijective_toLinearMap e.hom).1 inferInstance).1 (h0.trans (map_zero l).symm))
  by_contra hne
  refine SatakeTheory.tmul_ne_zero (k := k) hl (sub_ne_zero.2 hne) ?_
  rw [TensorProduct.tmul_sub, h, sub_self]

/-- The matrix of a corestriction. -/
theorem coeff_corestrictObj {d : ℕ} (f : A →ₗc[k] B) (M : FDComod k A)
    (b : Module.Basis (Fin d) k M) (p q : Fin d) :
    coeff (corestrictObj f M) b p q = f (coeff M b p q) := by
  change coordTensor b B p (f.toLinearMap.lTensor M (M.coact (b q))) = _
  rw [coact_basis M b, map_sum, map_sum]
  refine (Finset.sum_eq_single p (fun l _ hl => ?_) (by simp)).trans ?_
  · exact (coordTensor_basis_tmul b p l _).trans (if_neg hl.symm)
  · exact (coordTensor_basis_tmul b p p _).trans (if_pos rfl)

/-- Corestriction in two steps. -/
def corestrictComp {C : Type u} [CommRing C] [Bialgebra k C] (f : A →ₐc[k] B) (g : B →ₐc[k] C) :
    corestrict f.toCoalgHom ⋙ corestrict g.toCoalgHom ≅ corestrict (g.comp f).toCoalgHom :=
  NatIso.ofComponents (corestrictObjComp fun _ => rfl) fun _ => hom_ext rfl

instance {C : Type u} [CommRing C] [Bialgebra k C] (f : A →ₐc[k] B) (g : B →ₐc[k] C) :
    NatTrans.IsMonoidal (corestrictComp f g).hom where
  unit := hom_ext rfl
  tensor _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The product with a character as a map of coalgebras. -/
def mulCharacter {x : B} (hx : IsGroupLikeElem k x) : B →ₗc[k] B where
  __ := LinearMap.mulRight k x
  counit_comp := LinearMap.ext fun y => by simp [hx.counit_eq_one]
  map_comp_comul := LinearMap.ext fun y => by
    have h (t : B ⊗[k] B) : TensorProduct.map (LinearMap.mulRight k x) (LinearMap.mulRight k x) t =
        t * x ⊗ₜ[k] x := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb, add_mul]
      | tmul a b => simp
    exact (h _).trans (by simp [hx.comul_eq_tmul_self])

/-- A comodule with coefficients in a smaller bialgebra comes from it. -/
theorem exists_corestrictObj_iso {i : A →ₐc[k] B} (hi : Function.Injective i) (M : FDComod k B)
    {d : ℕ} (b : Module.Basis (Fin d) k M) (c : Fin d → Fin d → A)
    (hc : ∀ p q, i (c p q) = coeff M b p q) :
    ∃ N : FDComod k A, Nonempty (corestrictObj i.toCoalgHom N ≅ M) := by
  have h : (fun p q => i (c p q)) = coeff M b := funext fun p => funext fun q => hc p q
  have hc' : IsComatrix (k := k) c := .of_map hi (h ▸ isComatrix_coeff M b)
  refine ⟨ofMatrix c hc', ⟨isoOfLinearEquiv (M := corestrictObj i.toCoalgHom (ofMatrix c hc'))
    (N := ofMatrix (coeff M b) (isComatrix_coeff M b)) (.refl k _) ?_ ≪≫ (isoOfMatrix M b).symm⟩⟩
  refine (Pi.basisFun k (Fin d)).ext fun j => ?_
  rw [Pi.basisFun_apply]
  refine (ofMatrix_coact_single _ (isComatrix_coeff M b) j).trans ?_
  have h1 := congrArg (i.toCoalgHom.toLinearMap.lTensor (Fin d → k)) (ofMatrix_coact_single c hc' j)
  rw [map_sum] at h1
  refine Eq.trans ?_ (congrArg (LinearMap.rTensor B (.id : (Fin d → k) →ₗ[k] _)) h1).symm
  rw [LinearMap.rTensor_id, LinearMap.id_apply]
  exact Finset.sum_congr rfl fun p _ => congrArg (fun x : B =>
    (Pi.single p (1 : k) : Fin d → k) ⊗ₜ[k] x) (hc p j).symm

end FDComod

namespace SatakeTheory.MainEquivalence

section Extension

variable {k A H B : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Bialgebra k B] {i : A →ₐc[k] H} {g : A}

/-- A map of bialgebras that takes the character to a unit extends to the group. -/
theorem exists_extension (hi : Function.Injective i) (hg : IsGroupLikeElem k g)
    (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n) (f : A →ₐc[k] B) (hf : IsUnit (f g)) :
    ∃ F : H →ₐc[k] B, F.comp i = f := by
  let _ : Algebra A H := (i : A →ₐ[k] H).toRingHom.toAlgebra
  have : IsScalarTower k A H := .of_algebraMap_eq' (i : A →ₐ[k] H).comp_algebraMap.symm
  have : IsLocalization.Away g H := ⟨by
      rintro ⟨_, n, rfl⟩
      exact (map_pow i g n).symm ▸ (hg.map i).isUnit.pow n, fun x => by
      obtain ⟨n, a, ha⟩ := hloc x
      exact ⟨(a, ⟨g ^ n, n, rfl⟩), (congrArg (x * ·) (map_pow i g n)).trans ha.symm⟩,
    fun {a b} h => ⟨1, by rw [hi h]⟩⟩
  let F : H →ₐ[k] B := IsLocalization.liftAlgHom (M := Submonoid.powers g)
    (f := (f : A →ₐ[k] B)) (by
      rintro ⟨_, n, rfl⟩
      exact (map_pow f g n).symm ▸ hf.pow n)
  have hF (a) : F (i a) = f a := IsLocalization.lift_eq _ a
  refine ⟨.ofAlgHom F ?_ ?_, BialgHom.ext hF⟩
  · refine IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun a => ?_)
    exact (congrArg (Coalgebra.counit (R := k)) (hF a)).trans
      ((CoalgHomClass.counit_comp_apply f a).trans (CoalgHomClass.counit_comp_apply i a).symm)
  · refine IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun a => ?_)
    have h (t : A ⊗[k] A) : Algebra.TensorProduct.map F F
        (TensorProduct.map (i : A →ₗ[k] H) (i : A →ₗ[k] H) t) =
          TensorProduct.map (f : A →ₗ[k] B) (f : A →ₗ[k] B) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => exact congrArg₂ (· ⊗ₜ[k] ·) (hF a) (hF b)
    exact (congrArg (Algebra.TensorProduct.map F F)
      (CoalgHomClass.map_comp_comul_apply i a)).symm.trans ((h _).trans
        ((CoalgHomClass.map_comp_comul_apply f a).trans
          (congrArg (Coalgebra.comul (R := k)) (hF a)).symm))

end Extension

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {A : Type u} [CommRing A] [Bialgebra k A] {i : A →ₐc[k] H} {g : A}

/-- The representations of the monoid are semisimple. -/
theorem isSemisimple_comod (hH : IsReductive k H) (hi : Function.Injective i) :
    TensorCat.IsSemisimple (FDComod k A) :=
  ⟨fun _ => (isActSemisimple_of_corestrictObj (i := i.toCoalgHom) hi
    (hH.isActSemisimple _)).isSemisimpleObject⟩

section Functors

variable (hH : IsReductive k H) (hi : Function.Injective i) (hg : IsGroupLikeElem k g)
  (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)
  (F : FDComod k A ⥤ FDComod k H) [F.Monoidal] [F.Additive] [F.Linear k]
  (hF : ∀ M N : FDComod k A,
    μ F M N ≫ F.map (FDComod.flip M N) = FDComod.flip (F.obj M) (F.obj N) ≫ μ F N M)
  (hfix : ∀ M : FDComod k A, Simple M →
    Nonempty (F.obj M ≅ (corestrict i.toCoalgHom).obj M))

include hH hi hg hloc hF hfix

/-- **A functor on the representations of the monoid that fixes the irreducible ones is the
restriction.** -/
theorem exists_monoidal_iso_corestrict :
    ∃ e : corestrict i.toCoalgHom ≅ F, NatTrans.IsMonoidal e.hom := by
  have := isSemisimple_comod hH hi
  have : TensorCat.IsLocallyFinite k (FDComod k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : (F ⋙ FDComod.forgetModule).PreservesMonomorphisms := ⟨fun f hf => by
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
    have : IsSplitMono f := ⟨⟨g, (cancel_mono f).1 (by rw [Category.assoc, hg, Category.id_comp])⟩⟩
    infer_instance⟩
  have : (F ⋙ FDComod.forgetModule).PreservesEpimorphisms := ⟨fun f hf => by
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
    have : IsSplitEpi f := ⟨⟨g, (cancel_epi f).1 (by rw [hg, Category.comp_id])⟩⟩
    infer_instance⟩
  have hs : Simple (characterObj g hg) := simple_of_finrank_eq_one _ (Module.finrank_self k)
  obtain ⟨j⟩ := hfix (characterObj g hg) hs
  have : ∀ M, Module.Finite k ((F ⋙ forgetModule).obj M) := fun M => (F.obj M).isFinite
  obtain ⟨e, he⟩ := exists_monoidal_iso_forgetModule_of_localization (F ⋙ forgetModule)
    (fun M N x y => LinearMap.congr_fun (congrArg Hom.toLinearMap (hF M N)) (x ⊗ₜ[k] y)) hi hg hloc
    ((forgetModule.mapIso j).toLinearEquiv.finrank_eq.trans (Module.finrank_self k))
  obtain ⟨f, e', he'⟩ := exists_bialgHom_iso_corestrict F e
  have hfg : f g = i g := apply_eq_of_iso hg ((e'.app _).symm ≪≫ j)
  obtain ⟨φ, rfl⟩ := exists_extension hi hg hloc f (hfg ▸ (hg.map i).isUnit)
  have hφ (V : FDComod k H) (hV : Simple V) : Nonempty (corestrictObj φ.toCoalgHom V ≅ V) := by
    let b := Module.finBasis k V
    obtain ⟨n, c, hc⟩ := exists_forall_map_eq hloc fun p : Fin _ × Fin _ => coeff V b p.1 p.2
    have hx : IsGroupLikeElem k (i (g ^ n)) := hg.pow.map i
    have hτ : Function.Injective (mulCharacter hx) := hx.isUnit.mul_left_injective
    obtain ⟨N, ⟨j₁⟩⟩ := exists_corestrictObj_iso hi (corestrictObj (mulCharacter hx) V) b
      (fun p q => c (p, q)) fun p q => (hc (p, q)).trans
        (coeff_corestrictObj (mulCharacter hx) V b p q).symm
    have : Simple (corestrictObj (mulCharacter hx) V) :=
      LanglandsSatake.simple_corestrictObj_of_injective _ hτ V
    have : Simple (corestrictObj i.toCoalgHom N) := Simple.of_iso j₁
    obtain ⟨j₂⟩ := hfix N (LanglandsSatake.simple_of_simple_corestrictObj i.toCoalgHom N)
    have := LanglandsSatake.full_corestrict (mulCharacter hx) hτ
    have := LanglandsSatake.faithful_corestrict (mulCharacter hx)
    have hn : φ (i (g ^ n)) = i (g ^ n) := by
      rw [map_pow, map_pow]
      exact congrArg (· ^ n) hfg
    exact ⟨(corestrict (mulCharacter hx)).preimageIso <|
      corestrictObjComp (h := φ.toCoalgHom.comp (mulCharacter hx)) (fun x =>
        ((map_mul φ x (i (g ^ n))).trans (congrArg (φ x * ·) hn)).symm) V ≪≫
      (corestrictObjComp (fun _ => rfl) V).symm ≪≫
      (corestrict φ.toCoalgHom).mapIso j₁.symm ≪≫
      (corestrictComp i φ).app N ≪≫ (e'.app N).symm ≪≫ j₂ ≪≫ j₁⟩
  let a : H ≃ₐc[k] H := BialgEquiv.ofBijective φ
    (bijective_of_forall_iso_corestrict hH.isActSemisimple φ hφ)
  obtain ⟨p, hp⟩ := hH.exists_eq_pointConjugationEquiv a hφ
  obtain ⟨e₁, he₁⟩ := (exists_monoidal_iso_id_corestrict_iff φ).2 ⟨p, fun ψ => by
    have h := pointConjugationEquiv_relation p ψ
    rwa [← hp] at h⟩
  refine ⟨(corestrict i.toCoalgHom).rightUnitor.symm ≪≫ Functor.isoWhiskerLeft _ e₁ ≪≫
    corestrictComp i φ ≪≫ e'.symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

end Functors

end SatakeTheory.MainEquivalence
end
