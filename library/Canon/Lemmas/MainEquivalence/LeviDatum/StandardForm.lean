import Canon.Lemmas.MainEquivalence.LeviDatum.Conjugation
import Canon.Lemmas.MainEquivalence.Reducible.LeviFiltration

/-!
# The standard form of a Levi datum

A parabolic subgroup with a Levi subgroup and a retraction onto it, given by a one-parameter group,
is isomorphic to the attractor with its limit map, as the retraction respects the one-parameter
group.  So every non-zero representation of the parabolic subgroup contains a non-zero one of the
Levi subgroup.

## Main results

* `MainEquivalence.IsLeviDatum.exists_bialgEquiv`: the isomorphism.
* `MainEquivalence.IsLeviDatum.exists_restrictRep`: the representations.
-/

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic LanglandsSpectral

open scoped TensorProduct

noncomputable section

/-- Subrepresentations that are restrictions, for isomorphic maps of groups. -/
theorem LanglandsSpectral.exists_restrictRep_of_equiv {k A A' B B' : Type u} [Field k] [CommRing A]
    [HopfAlgebra k A] [CommRing A'] [HopfAlgebra k A'] [CommRing B] [HopfAlgebra k B] [CommRing B']
    [HopfAlgebra k B'] (e : A' ≃ₐc[k] A) (e' : B' ≃ₐc[k] B) {ρ : B →ₐc[k] A} {ρ' : B' →ₐc[k] A'}
    (h : ∀ b, ρ (e' b) = e (ρ' b)) (V : FDComod.{u, u} k A)
    (hV : ∃ (U : FDComod.{u, u} k B') (i : restrictRep ρ' U ⟶ restrictRep (e.symm : A →ₐc[k] A') V),
      Function.Injective (FDComod.Hom.toLinearMap i) ∧ Nontrivial U) :
    ∃ (U : FDComod.{u, u} k B) (i : restrictRep ρ U ⟶ V),
      Function.Injective (FDComod.Hom.toLinearMap i) ∧ Nontrivial U := by
  obtain ⟨U, i, hi, hU⟩ := hV
  let f : U →ₗ[k] V := FDComod.Hom.toLinearMap i
  refine ⟨restrictRep (e' : B' →ₐc[k] B) U, FDComod.ofHom (M := restrictRep ρ (restrictRep _ U)) f
    (LinearMap.ext fun u => ?_), hi, hU⟩
  have h₁ (z : V ⊗[k] A) : (e : A' →ₐc[k] A).toCoalgHom.toLinearMap.lTensor V
      ((e.symm : A →ₐc[k] A').toCoalgHom.toLinearMap.lTensor V z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v a => exact congrArg (v ⊗ₜ[k] ·) (e.apply_symm_apply a)
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  have h₂ (z : U ⊗[k] B') : (e : A' →ₐc[k] A).toCoalgHom.toLinearMap.lTensor V
      (f.rTensor A' (ρ'.toCoalgHom.toLinearMap.lTensor U z)) =
        f.rTensor A (ρ.toCoalgHom.toLinearMap.lTensor U
          ((e' : B' →ₐc[k] B).toCoalgHom.toLinearMap.lTensor U z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v b => exact congrArg (f v ⊗ₜ[k] ·) (h b).symm
    | add z z' hz hz' => simp only [map_add, hz, hz']
  exact (h₁ _).symm.trans ((congrArg ((e : A' →ₐc[k] A).toCoalgHom.toLinearMap.lTensor V)
    (FDComod.Hom.comm_apply i u)).trans (h₂ (U.coact u)))

namespace MainEquivalence

variable {k H Λ A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **A Levi datum is isomorphic to the standard one.** -/
theorem IsLeviDatum.exists_bialgEquiv (hD : IsLeviDatum φ l π ι ρ ζ) :
    ∃ (e : (H ⧸ attractorIdeal (innerAction φ) l) ≃ₐc[k] A)
      (e' : (H ⧸ fixedIdeal (innerAction φ) l) ≃ₐc[k] B),
      (∀ a, e (Ideal.Quotient.mk _ a) = π a) ∧ (∀ a, e' (Ideal.Quotient.mk _ a) = ι (π a)) ∧
        ∀ b, ρ (e' b) = e (leviHom (innerAction φ) l b) := by
  let T := innerAction φ
  have hker (a) : π a = 0 ↔ a ∈ attractorIdeal T l := by
    rw [← hD.ker_eq]
    exact Iff.rfl
  have hker' (a) : ι (π a) = 0 ↔ a ∈ fixedIdeal T l := by
    rw [← hD.ker_comp_eq]
    exact Iff.rfl
  have hι (b : B) : ∃ a, ι (π a) = b := by
    obtain ⟨a, ha⟩ := hD.surjective (ρ b)
    exact ⟨a, (congrArg ι ha).trans (DFunLike.congr_fun hD.comp_eq b)⟩
  let e := BialgEquiv.ofBijective (quotientHom π fun a ha => (hker a).2 ha)
    ⟨(injective_iff_map_eq_zero _).2 fun b hb => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker a).1 hb), fun b => by
      obtain ⟨a, rfl⟩ := hD.surjective b
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩⟩
  let e' := BialgEquiv.ofBijective (quotientHom (ι.comp π) fun a ha => (hker' a).2 ha)
    ⟨(injective_iff_map_eq_zero _).2 fun b hb => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker' a).1 hb), fun b => by
      obtain ⟨a, rfl⟩ := hι b
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩⟩
  refine ⟨e, e', fun a => rfl, fun a => rfl, fun b => ?_⟩
  let c : ℤ →+ ULift.{u} ℤ := AddEquiv.ulift.symm.toAddMonoidHom
  let s := c.comp l
  have hs₀ {x : Λ} : s x = 0 ↔ l x = 0 :=
    (AddEquiv.ulift.symm : ℤ ≃+ ULift.{u} ℤ).map_eq_zero_iff
  let ζ' := (AddMonoidAlgebra.mapDomainBialgHom k c).comp (ζ.comp ι)
  have hs : ζ'.comp π = (AddMonoidAlgebra.mapDomainBialgHom k s).comp φ := by
    refine BialgHom.ext fun a => ?_
    exact (congrArg (AddMonoidAlgebra.mapDomainBialgHom k c)
      (DFunLike.congr_fun hD.comp_comp_eq a)).trans
        (AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom ..)
  have hs' : ζ'.comp (ρ.comp (ι.comp π)) = (AddMonoidAlgebra.mapDomainBialgHom k s).comp φ := by
    refine Eq.trans (BialgHom.ext fun a => ?_) hs
    exact congrArg (fun b => AddMonoidAlgebra.mapDomainBialgHom k _ (ζ b))
      (DFunLike.congr_fun hD.comp_eq (ι (π a)))
  classical
  -- the images of the functions on the Levi subgroup have degree zero
  have h₀ (b : B) : part (innerAction ζ') (· = 0) (ρ b) = ρ b := by
    obtain ⟨a, rfl⟩ := hι b
    refine LinearMap.congr_fun (linearMap_ext_grading T
      (f := part (innerAction ζ') (· = 0) ∘ₗ (ρ.comp (ι.comp π)).toCoalgHom.toLinearMap)
      (g := (ρ.comp (ι.comp π)).toCoalgHom.toLinearMap) fun x a ha => ?_) a
    refine (part_of_mem _ _ (map_mem_grading hs' ha)).trans ?_
    split_ifs with hx
    · rfl
    · have h : ι (π a) = 0 := (hker' a).2 (Ideal.subset_span ⟨x, fun h => hx (hs₀.2 h), ha⟩)
      exact ((congrArg ρ h).trans (map_zero ρ)).symm
  have h₁ (a : H) : part (innerAction ζ') (· = 0) (π a) =
      e (leviHom T l (Ideal.Quotient.mk _ a)) := by
    refine LinearMap.congr_fun (linearMap_ext_grading T
      (f := part (innerAction ζ') (· = 0) ∘ₗ π.toCoalgHom.toLinearMap)
      (g := (e : _ →ₐc[k] A).toCoalgHom.toLinearMap ∘ₗ (leviHom T l).toCoalgHom.toLinearMap ∘ₗ
        (Ideal.Quotient.mkₐ k (fixedIdeal T l)).toLinearMap) fun x a ha => ?_) a
    refine (part_of_mem _ _ (map_mem_grading hs ha)).trans ?_
    split_ifs with hx
    · exact (congrArg e (leviHom_of_mem T l ha (hs₀.1 hx))).symm
    · have h : Ideal.Quotient.mk (fixedIdeal T l) a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, fun h => hx (hs₀.2 h), ha⟩)
      exact ((congrArg (fun b => e (leviHom T l b)) h).trans (by simp)).symm
  obtain ⟨a, ha⟩ := hD.surjective (ρ (e' b))
  have hb : Ideal.Quotient.mk (fixedIdeal T l) a = b := e'.injective
    ((congrArg ι ha).trans (DFunLike.congr_fun hD.comp_eq (e' b)))
  rw [← h₀, ← ha, h₁, hb]

/-- Every non-zero representation of a parabolic subgroup contains a non-zero representation of its
Levi subgroup. -/
theorem IsLeviDatum.exists_restrictRep (hD : IsLeviDatum φ l π ι ρ ζ) (V : FDComod.{u, u} k A)
    (hV : Nontrivial V) : ∃ (U : FDComod.{u, u} k B) (i : restrictRep ρ U ⟶ V),
      Function.Injective (FDComod.Hom.toLinearMap i) ∧ Nontrivial U := by
  obtain ⟨e, e', -, -, h⟩ := hD.exists_bialgEquiv
  have : Nontrivial (restrictRep (e.symm : A →ₐc[k] H ⧸ attractorIdeal (innerAction φ) l) V) := hV
  exact exists_restrictRep_of_equiv e e' h V (exists_restrictRep_leviHom _)

end MainEquivalence
