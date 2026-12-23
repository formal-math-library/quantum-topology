import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterLines
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.TorusUnique

/-!
# Torsors of a split torus are tuples of classes of line bundles

A torsor of a split torus has a line along each coordinate. The classes of these lines determine the
torsor, and every tuple of classes occurs.

## Main definitions

* `SatakeTheory.Tori.hopfTorsor`: the torsor induced along a homomorphism given on functions.
* `SatakeTheory.Tori.coordinateClass`: the classes of the lines along the coordinates.

## Main results

* `SatakeTheory.Tori.nonempty_mapOver_of_coordinateClass`: the classes determine the torsor.
* `SatakeTheory.Tori.exists_coordinateClass_eq`: every tuple of classes occurs.
* `SatakeTheory.Tori.coordinateClass_hopfTorsor`: torsors induced along a cocharacter.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsTheory.BunPicard
open LanglandsStatement
open ClassicalLanglands.ClassifyingStack

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- The torsor induced along a homomorphism of affine groups that is given on functions. -/
abbrev hopfTorsor {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
    [HopfAlgebra k H'] [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}
    (π : H →ₐc[k] H') (P : SchemeTorsor (hopfGroup k H') Y) : SchemeTorsor (hopfGroup k H) Y :=
  haveI : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := BorelTorus.isMonHom_algHomEquivSpec π
  inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) P

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))}

/-- Torsors of the multiplicative group are related over a map of bases if the classes of their
lines are. -/
theorem nonempty_mapOver_of_mk_eq {P : SchemeTorsor (multiplicativeGroup k) Y}
    {Q : SchemeTorsor (multiplicativeGroup k) Y'} {f : Y' ⟶ Y}
    (h : Scheme.LineClass.mk _ Q.isInvertible_characterLine =
      Scheme.LineClass.along f (Scheme.LineClass.mk _ P.isInvertible_characterLine)) :
    Nonempty (MapOver f Q P) := by
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1 h.symm
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f.left
  have : IsIso ((adj.homEquiv P.characterLine Q.characterLine).symm
      (adj.homEquiv P.characterLine Q.characterLine i.hom)) := by
    rw [Equiv.symm_apply_apply]
    infer_instance
  obtain ⟨t, -, -⟩ := existsUnique_mapOver_of_lineHom
    (adj.homEquiv P.characterLine Q.characterLine i.hom)
  exact ⟨t⟩

/-- The classes of the lines of a torsor of a torus along the coordinates. -/
def coordinateClass {H : Type u} [CommRing H] [HopfAlgebra k H] {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) (P : SchemeTorsor (hopfGroup k H) Y) (i : Fin r) :
    Y.left.LineClass :=
  Scheme.LineClass.mk _ (characterTorsor (coordinate e i) P).isInvertible_characterLine

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {r : ℕ}

/-- The classes along the later coordinates are those of the torsor of the remaining torus. -/
theorem coordinateClass_succ (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin (r + 1) → ℤ))
    (P : SchemeTorsor (hopfGroup k H) Y) (i : Fin r) :
    coordinateClass e P i.succ =
      coordinateClass (BialgEquiv.refl k _) (hopfTorsor (remaining e) P) i := by
  have := BorelTorus.isMonHom_algHomEquivSpec (remaining e)
  have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e i.succ)
  have := BorelTorus.isMonHom_algHomEquivSpec
    (coordinate (BialgEquiv.refl k (AddMonoidAlgebra k (Fin r → ℤ))) i)
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k (Fin r → ℤ))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have h : algHomEquivSpec (coordinate e i.succ : AddMonoidAlgebra k ℤ →ₐ[k] H) =
      algHomEquivSpec (remaining e : AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] H) ≫
        algHomEquivSpec (coordinate (BialgEquiv.refl k _) i : AddMonoidAlgebra k ℤ →ₐ[k] _) :=
    (congrArg algHomEquivSpec (coordinate_succ_algHom e i)).trans (algHomEquivSpec_comp _ _)
  exact lineClassAlong_of_equivariant h.symm
    (toInducedAlong_proj (algHomEquivSpec (remaining e : AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] H)) P)
    (act_toInducedAlong _ P)

/-- **Torsors of a torus are related over a map of bases if the classes of their lines along the
coordinates are.** -/
theorem nonempty_mapOver_of_coordinateClass (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {P : SchemeTorsor (hopfGroup k H) Y} {Q : SchemeTorsor (hopfGroup k H) Y'} {f : Y' ⟶ Y}
    (h : ∀ i, coordinateClass e Q i = Scheme.LineClass.along f (coordinateClass e P i)) :
    Nonempty (MapOver f Q P) := by
  induction r generalizing H with
  | zero => exact nonempty_mapOver_of_isIso_toUnit (isIso_toUnit_of_rank_zero e) P Q f
  | succ r ih =>
    have := isIso_lift_algHomEquivSpec (bijective_pointsPair_coordinate e)
    have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
      inferInstanceAs (IsAffineHom (Spec.map _))
    have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k (Fin r → ℤ))).hom :=
      inferInstanceAs (IsAffineHom (Spec.map _))
    have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e 0)
    have := BorelTorus.isMonHom_algHomEquivSpec (remaining e)
    obtain ⟨t₁⟩ := nonempty_mapOver_of_mk_eq (h 0)
    obtain ⟨t₂⟩ := ih (BialgEquiv.refl k _) (P := hopfTorsor (remaining e) P)
      (Q := hopfTorsor (remaining e) Q) fun i => by
        rw [← coordinateClass_succ, ← coordinateClass_succ, h]
    obtain ⟨t, -⟩ := existsUnique_mapOver_of_induced
      (algHomEquivSpec (coordinate e 0 : AddMonoidAlgebra k ℤ →ₐ[k] H))
      (algHomEquivSpec (remaining e : AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] H)) t₁ t₂
    exact ⟨t⟩

/-- Maps of torsors pull back the classes along the coordinates. -/
theorem coordinateClass_of_mapOver (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {P : SchemeTorsor (hopfGroup k H) Y} {Q : SchemeTorsor (hopfGroup k H) Y'} {f : Y' ⟶ Y}
    (m : MapOver f Q P) (i : Fin r) :
    coordinateClass e Q i = Scheme.LineClass.along f (coordinateClass e P i) :=
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e i)
  mk_characterLine_of_mapOver
    (inducedMapOver (algHomEquivSpec (coordinate e i : AddMonoidAlgebra k ℤ →ₐ[k] H)) m)

/-- **Every tuple of classes is that of a torsor of a torus.** -/
theorem exists_coordinateClass_eq (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (c : Fin r → Y.left.LineClass) :
    ∃ P : SchemeTorsor (hopfGroup k H) Y, coordinateClass e P = c := by
  induction r generalizing H with
  | zero =>
    have : Algebra.FiniteType k H :=
      .equiv (A := AddMonoidAlgebra k (Fin 0 → ℤ)) inferInstance e.symm.toAlgEquiv
    exact ⟨SchemeTorsor.trivial _ Y, Subsingleton.elim _ _⟩
  | succ r ih =>
    have := isIso_lift_algHomEquivSpec (bijective_pointsPair_coordinate e)
    have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
      inferInstanceAs (IsAffineHom (Spec.map _))
    have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k (Fin r → ℤ))).hom :=
      inferInstanceAs (IsAffineHom (Spec.map _))
    have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e 0)
    have := BorelTorus.isMonHom_algHomEquivSpec (remaining e)
    obtain ⟨M, hM, h₀⟩ := Scheme.LineClass.mk_surjective (c 0)
    obtain ⟨T₁, ⟨i₁⟩⟩ := exists_characterLine_iso (k := k) hM
    obtain ⟨T₂, h₂⟩ := ih (BialgEquiv.refl k _) fun i => c i.succ
    obtain ⟨E, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inducedAlong_pair
      (algHomEquivSpec (coordinate e 0 : AddMonoidAlgebra k ℤ →ₐ[k] H))
      (algHomEquivSpec (remaining e : AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] H)) T₁ T₂
    refine ⟨E, funext fun i => Fin.cases ?_ (fun i => ?_) i⟩
    · exact ((mk_characterLine_of_mapOver (.ofIso e₁)).trans (Scheme.LineClass.pullback_id _)).trans
        ((Scheme.LineClass.mk_eq_mk_iff.2 ⟨i₁⟩).trans h₀)
    · rw [coordinateClass_succ]
      exact ((coordinateClass_of_mapOver _ (.ofIso e₂) i).trans
        (Scheme.LineClass.pullback_id _)).trans (congrFun h₂ i)

/-- The lines of a torsor induced along a cocharacter are powers of the line. -/
theorem coordinateClass_hopfTorsor [Algebra.FiniteType k H]
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) (π : H →ₐc[k] AddMonoidAlgebra k ℤ) {i : Fin r}
    {n : ℤ} (h : π.comp (coordinate e i) =
      AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom ℤ n))
    (L : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ℤ)) Y) :
    coordinateClass e (hopfTorsor π L) i =
      Scheme.LineClass.mk _ (SchemeTorsor.isInvertible_characterLine L) ^ n := by
  have := BorelTorus.isMonHom_algHomEquivSpec π
  have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e i)
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have h' : (π : H →ₐ[k] AddMonoidAlgebra k ℤ).comp
      (coordinate e i : AddMonoidAlgebra k ℤ →ₐ[k] H) =
        (AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom ℤ n) : _ →ₐ[k] _) := by
    rw [← h]
    rfl
  have hω : algHomEquivSpec (π : H →ₐ[k] AddMonoidAlgebra k ℤ) ≫
      algHomEquivSpec (coordinate e i : AddMonoidAlgebra k ℤ →ₐ[k] H) = power k n :=
    (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec h')
  exact (lineClassAlong_of_equivariant hω
    (toInducedAlong_proj (algHomEquivSpec (π : H →ₐ[k] AddMonoidAlgebra k ℤ)) L)
      (act_toInducedAlong _ L)).symm.trans (lineClassAlong_power L n)

/-- The cocharacter with given values on a basis, along the coordinates of the basis. -/
theorem comp_coordinate_basis {Λ : Type u} [AddCommGroup Λ] (b : Module.Basis (Fin r) ℤ Λ)
    (d : Fin r → ℤ) (i : Fin r) :
    (AddMonoidAlgebra.mapDomainBialgHom k (b.constr ℤ d).toAddMonoidHom).comp
        (coordinate (AddMonoidAlgebra.domCongrBialgEquiv k k b.equivFun.toAddEquiv) i) =
      AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom ℤ (d i)) := by
  refine AddMonoidAlgebra.bialgHom_ext (fun n => ?_) (by ext)
  have h : b.equivFun.symm (Pi.single i n) = n • b i := by
    rw [LinearEquiv.symm_apply_eq, map_zsmul]
    ext j
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have h₁ : coordinate (AddMonoidAlgebra.domCongrBialgEquiv k k b.equivFun.toAddEquiv) i
      (.single n 1) = .single (n • b i) 1 := by
    let e := AddMonoidAlgebra.domCongrBialgEquiv k k b.equivFun.toAddEquiv
    refine (congrArg e.symm (AddMonoidAlgebra.mapDomainBialgHom_single _ n 1)).trans
      (e.injective ((e.apply_symm_apply _).trans ?_))
    refine Eq.trans ?_
      (AddMonoidAlgebra.domCongr_single (R := k) (A := k) b.equivFun.toAddEquiv _ _).symm
    rw [← h]
    exact congrArg (AddMonoidAlgebra.single · 1) (b.equivFun.apply_symm_apply _).symm
  refine (congrArg (AddMonoidAlgebra.mapDomainBialgHom k (b.constr ℤ d).toAddMonoidHom) h₁).trans ?_
  rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.mapDomainBialgHom_single]
  simp

end SatakeTheory.Tori

end
