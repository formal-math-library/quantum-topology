import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedBundles
import Canon.Lemmas.MainEquivalence.CentralCharacters.InducedMaps
import Canon.Lemmas.MainEquivalence.Isogeny.InducedIntegral
import Canon.Lemmas.MainEquivalence.Isogeny.ReducibleLifts
import Canon.Lemmas.SatakeTheory.RankOne.Hopf.BorelTwo

/-!
# Lifts of irreducible local systems along an isogeny

The image of a parabolic subgroup under an isogeny is parabolic, and a horizontal reduction of a
local system induces one of its image.

## Main results

* `MainEquivalence.IsIsogeny.isParabolic_image`: images of parabolic subgroups.
* `SatakeTheory.MainEquivalence.isIrreducible_small`: lifts of irreducible local systems.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands HopfAlgebra LanglandsSpectral

/-- The kernel of a map of Hopf algebras is a Hopf ideal. -/
theorem BialgHom.isHopfIdeal_ker {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') :
    (RingHom.ker (π : H →ₐ[k] H')).IsHopfIdeal k :=
  SatakeTheory.RankOne.BorelTwo.isHopfIdeal_ker k (π : H →ₐ[k] H') (Bialgebra.comulAlgHom k H')
    (AlgHom.ext fun a ↦ CoalgHomClass.map_comp_comul_apply π a) (Bialgebra.counitAlgHom k H')
    (AlgHom.ext fun a ↦ CoalgHomClass.counit_comp_apply π a) (antipodeAlgHom k H')
    (AlgHom.ext fun a ↦ Hopf.bialgHom_antipode π a)

/-- **Maps of Hopf algebras factor** through a quotient. -/
theorem BialgHom.exists_image {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] (ψ : H →ₐc[k] H') :
    ∃ (K : Type u) (_ : CommRing K) (_ : HopfAlgebra k K) (ρ : H →ₐc[k] K) (ι : K →ₐc[k] H'),
      Function.Surjective ρ ∧ Function.Injective ι ∧ ι.comp ρ = ψ := by
  have := ψ.isHopfIdeal_ker
  let I := RingHom.ker (ψ : H →ₐ[k] H')
  let j : H ⧸ I →ₐ[k] H' := Ideal.Quotient.liftₐ I (ψ : H →ₐ[k] H') fun a ha ↦ ha
  refine ⟨H ⧸ I, _, _, Bialgebra.Quotient.mkBialgHom (R := k) I, .ofAlgHom j ?_ ?_,
    Ideal.Quotient.mk_surjective, (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, rfl⟩
  · exact Ideal.Quotient.algHom_ext k (AlgHom.ext fun a ↦ CoalgHomClass.counit_comp_apply ψ a)
  · refine Ideal.Quotient.algHom_ext k (AlgHom.ext fun a ↦ ?_)
    exact (LinearMap.congr_fun (TensorProduct.map_comp j.toLinearMap j.toLinearMap
      (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap).symm
        (Coalgebra.comul a)).trans (CoalgHomClass.map_comp_comul_apply ψ a)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha

namespace LanglandsSpectral.TorsorMapAlong

variable {k H₁ H₂ H₃ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [CommRing H₃] [HopfAlgebra k H₃] {φ : H₁ →ₐc[k] H₂} {ψ : H₂ →ₐc[k] H₃}

/-- Composites of maps of torsors along maps of groups. -/
def comp {Y : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (.of H₃)).asOver (Spec (.of k))) Y}
    {P : SchemeTorsor ((Spec (.of H₂)).asOver (Spec (.of k))) Y}
    {E : SchemeTorsor ((Spec (.of H₁)).asOver (Spec (.of k))) Y} (v : TorsorMapAlong ψ Q P)
    (w : TorsorMapAlong φ P E) : TorsorMapAlong (ψ.comp φ) Q E where
  hom := v.hom ≫ w.hom
  hom_proj := by rw [Category.assoc, w.hom_proj, v.hom_proj]
  act_hom := by
    rw [reassoc_of% v.act_hom, w.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
    simp only [Category.assoc]
    exact congrArg (fun z ↦ lift (fst _ _ ≫ v.hom ≫ w.hom) (snd _ _ ≫ z) ≫ E.act)
      (algHomEquivSpec_comp _ _).symm

/-- Composites of compatible maps are compatible. -/
theorem exists_comp {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {Q : SchemeTorsor ((Spec (.of H₃)).asOver (Spec (.of k))) (X ⊗ S)}
    {P : SchemeTorsor ((Spec (.of H₂)).asOver (Spec (.of k))) (X ⊗ S)}
    {E : SchemeTorsor ((Spec (.of H₁)).asOver (Spec (.of k))) (X ⊗ S)} {v : TorsorMapAlong ψ Q P}
    {w : TorsorMapAlong φ P E} {b : Q.ConnectionAlongFst} {c : P.ConnectionAlongFst}
    {d : E.ConnectionAlongFst} (hv : v.IsCompatible b c) (hw : w.IsCompatible c d)
    {χ : H₁ →ₐc[k] H₃} (h : ψ.comp φ = χ) : ∃ u : TorsorMapAlong χ Q E, u.IsCompatible b d := by
  subst h
  refine ⟨v.comp w, (v.comp w).isCompatible_of_affinePointAlong fun A _ _ a p hp ↦ ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w.hom)
    (v.pointAlong_comp hv a p hp)).trans ((w.pointAlong_comp hw _ _ _).trans
      (SchemeTorsor.pointAlong_congr _ _ _ _ rfl (Category.assoc _ _ _))))

end LanglandsSpectral.TorsorMapAlong

namespace MainEquivalence.IsIsogeny

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁]
  [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂] {P₁ : Pinning k H₁ X₁}
  {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}

/-- **The image of a parabolic subgroup** under an isogeny is parabolic. -/
theorem isParabolic_image (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f) {H' K : Type u}
    [CommRing H'] [HopfAlgebra k H'] {π : H₁ →ₐc[k] H'} (hπ : IsParabolic π) [CommRing K]
    [HopfAlgebra k K] {ρ : H₂ →ₐc[k] K} (hρ : Function.Surjective ρ)
    (hker : ∀ a, ρ a = 0 → π (φ a) = 0) : IsParabolic ρ := by
  obtain ⟨-, J, hJ, hJπ⟩ := hπ
  obtain ⟨g, hg⟩ := h₁.exists_pointConjugation_mem_borel P₁.toBorelTorus hJ
  refine ⟨hρ, _, minimal_comap (pointConjugationEquiv (g.comp (φ : H₂ →ₐ[k] H₁))) P₂.isBorel,
    fun a ha ↦ ?_⟩
  change pointConjugation (g.comp (φ : H₂ →ₐ[k] H₁)) a ∈ P₂.borel
  rw [← h.mem_borel, StatementNotions.apply_pointConjugation]
  exact hg _ (hJπ (hker a ha))

end MainEquivalence.IsIsogeny

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {f : Λ₂ →+ Λ₁}
  (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) {φd : Hd₁ →ₐc[k] Hd₂}
  (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)

include hd₁ hd₂ hd

/-- **Lifts of irreducible local systems** along an isogeny are irreducible. -/
theorem isIrreducible_small {a : Reduction φd X} (ha : a.bundle.IsIrreducible) :
    a.small.IsIrreducible := by
  intro B hB m H' _ _ π hπ Q c' w hw
  -- the image of the bundle, and of the subgroup
  obtain ⟨P, c, v, hv⟩ := exists_inducedBundle φd B.toBunPoint.torsor B.connection
  let b : Reduction φd X :=
    ⟨⟨⟨B.toBunPoint.algebra, P⟩, c⟩, B.toBunPoint.torsor, B.connection, v, hv⟩
  obtain ⟨n, -⟩ := Reduction.exists_hom (a := a) (b := b) m
  obtain ⟨K, _, _, ρ, ι, hρ, hι, hψ⟩ := (π.comp φd).exists_image
  have : Algebra.FiniteType k K := .of_surjective (ρ : Hd₁ →ₐ[k] K) hρ
  obtain ⟨Q₁, c₁, w₁, hw₁⟩ := exists_inducedBundle ι Q c'
  obtain ⟨P₁, d₁, w₂, hw₂⟩ := exists_inducedBundle ρ Q₁ c₁
  obtain ⟨u, hu⟩ := TorsorMapAlong.exists_comp hw hv rfl
  obtain ⟨u', hu'⟩ := TorsorMapAlong.exists_comp hw₁ hw₂ hψ
  let r : Reduction (π.comp φd) X := ⟨b.bundle, Q, c', u, hu⟩
  let r' : Reduction (π.comp φd) X := ⟨⟨⟨B.toBunPoint.algebra, P₁⟩, d₁⟩, Q, c', u', hu'⟩
  obtain ⟨n', -⟩ := Reduction.exists_hom (a := r) (b := r') (𝟙 r.small)
  have hker (x) (hx : ρ x = 0) : π (φd x) = 0 :=
    (DFunLike.congr_fun hψ x).symm.trans ((congrArg ι hx).trans (map_zero ι))
  have h₁ := ha r'.bundle hB (n.bundle ≫ n'.bundle) _ _ _ ρ (hd.isParabolic_image hd₂ hπ hρ hker) Q₁
    c₁ w₂ hw₂
  -- the subgroup is the whole group, as its image is
  have := isDomain_of_connectedSpace k Hd₂
  have hint : (φd : Hd₁ →+* Hd₂).IsIntegral :=
    IsIntegralHom.SpecMap_iff.1 (isIntegralHom_isogenyHom hd₂ hd₁ hd)
  let _ : Algebra Hd₁ Hd₂ := (φd : Hd₁ →+* Hd₂).toAlgebra
  have : Algebra.IsIntegral Hd₁ Hd₂ := ⟨hint⟩
  have : Nontrivial Hd₁ := RingHom.domain_nontrivial (φd : Hd₁ →+* Hd₂)
  refine (RingHom.injective_iff_ker_eq_bot (π : Hd₂ →+* H')).2 (Ideal.eq_bot_of_comap_eq_bot
    (R := Hd₁) (eq_bot_iff.2 fun x hx ↦ h₁ ?_))
  exact hι ((DFunLike.congr_fun hψ x).trans (hx.trans ((congrArg ι (map_zero ρ)).trans
    (map_zero ι)).symm))

end SatakeTheory.MainEquivalence

end
