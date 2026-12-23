/-
The map of a family of commuting pairs in a reductive group.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.Lemmas.StatementNotions.GenusOne.Discriminant
import Canon.Lemmas.StatementNotions.GenusOne.TorusFamily

/-!
# The map of a family of commuting pairs

A family of pairs of points of a reductive group, whose members are the conjugates of the points of
two cosets of a torus, is one algebra map on the functions of the pairs.  A function is zero under
this map if and only if it vanishes on the whole family.  On class functions of one of the two
points the map is the restriction to a coset in the maximal torus.

## Main result

* `StatementNotions.GenusOne.exists_familyMap`
-/

noncomputable section

open AddMonoidAlgebra AffineGroup ChainFactorization.ClassicalCharacterVariety SatakeCategory
  StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

/-- Algebra maps carry a tuple of points along. -/
theorem comp_framedLift {H A B : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] {g : ℕ} (χ : A →ₐ[ℂ] B) (ρ : Loops g → Points ℂ H A) :
    χ.comp (framedLift ρ) = framedLift fun i => Points.map χ (ρ i) := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  have h1 := congrArg Points.hom (map_framedLift_universalPoint ρ i)
  have h2 := congrArg Points.hom (map_framedLift_universalPoint (fun i => Points.map χ (ρ i)) i)
  exact (congrArg χ.comp h1).trans h2.symm

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Λ X Z : Type} [AddCommGroup Λ] [AddCommGroup X]
  [AddCommGroup Z]

/-- The values of a family of points of a torus. -/
theorem map_torusFamily (χ : AddMonoidAlgebra H Z →ₐ[ℂ] ℂ)
    (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) (i : X →+ Z) (a : Λ →+ X) :
    Points.map χ (.of (torusFamily H τ (i.comp a))) =
      τ * torusPoints (mapDomainBialgHom ℂ a) (.of (χ.comp (torusFamily H 1 i))) := by
  refine ext_characterValue fun x => ?_
  have h1 : characterValue x (torusPoints (mapDomainBialgHom ℂ a)
      (.of (χ.comp (torusFamily H 1 i)))) = χ (single (i (a x)) 1) := by
    change χ (torusFamily H 1 i (mapDomain a (single x 1))) = _
    rw [mapDomain_single, torusFamily_single, map_one, map_one]
  have h2 (c : ℂ) : (single (i (a x)) (algebraMap ℂ H c) : AddMonoidAlgebra H Z) =
      c • single (i (a x)) 1 := by
    rw [smul_single, Algebra.algebraMap_eq_smul_one]
  rw [map_mul, h1]
  change χ (torusFamily H τ (i.comp a) (single x 1)) = _
  rw [torusFamily_single, AddMonoidHom.comp_apply, h2, map_smul, smul_eq_mul]

/-- Points of a group and of two tori give a value of the functions on the family. -/
theorem exists_comp_torusFamily (y : Points ℂ H ℂ) (s t : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    ∃ χ : AddMonoidAlgebra H (X × X) →ₐ[ℂ] ℂ, χ.comp (IsScalarTower.toAlgHom ℂ H _) = y.hom ∧
      χ.comp (torusFamily H 1 (.inl X X)) = s.hom ∧
        χ.comp (torusFamily H 1 (.inr X X)) = t.hom := by
  let e : Multiplicative (X × X) →* ℂ :=
    ((AddMonoidAlgebra.lift ℂ ℂ X).symm s.hom).comp (AddMonoidHom.fst X X).toMultiplicative *
      ((AddMonoidAlgebra.lift ℂ ℂ X).symm t.hom).comp (AddMonoidHom.snd X X).toMultiplicative
  let χ : AddMonoidAlgebra H (X × X) →ₐ[ℂ] ℂ := liftNCAlgHom y.hom e fun _ _ => Commute.all _ _
  have hχ (x : X × X) (f : H) :
      χ (single x f) = y.hom f * (s.hom (single x.1 1) * t.hom (single x.2 1)) :=
    liftNC_single _ _ _ _
  have h1 (s : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) : s.hom (single 0 1) = 1 := map_one s.hom
  refine ⟨χ, AlgHom.ext fun f => ?_, AddMonoidAlgebra.algHom_ext (fun x => ?_)
    (Subsingleton.elim _ _), AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)⟩
  · change χ (single 0 f) = _
    rw [hχ, Prod.fst_zero, Prod.snd_zero, h1, h1, mul_one, mul_one]
  · rw [AlgHom.comp_apply, torusFamily_single, hχ, map_one, map_one, map_one, one_mul]
    exact (congrArg (_ * ·) (h1 t)).trans (mul_one _)
  · rw [AlgHom.comp_apply, torusFamily_single, hχ, map_one, map_one, map_one, one_mul]
    exact (congrArg (· * _) (h1 s)).trans (one_mul _)

variable [Algebra.FiniteType ℂ H] [Module.Finite ℤ X] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **The map of a family of commuting pairs.** -/
theorem exists_familyMap {τ σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} {n g : Points ℂ H ℂ}
    {a b : Λ →+ X} (h : ∀ s : Points ℂ (AddMonoidAlgebra ℂ X) ℂ,
      g * (n * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) s)) * g⁻¹ =
        torusPoints φ₀ (σ * torusPoints (mapDomainBialgHom ℂ b) s)) :
    ∃ j : FramedRing H 1 →ₐ[ℂ] AddMonoidAlgebra H (X × X),
      (∀ f, j f = 0 ↔ ∀ (y : Points ℂ H ℂ) (s t : Points ℂ (AddMonoidAlgebra ℂ X) ℂ),
        framedLift (Sum.elim
          (fun _ => y * torusPoints φ₀ (τ * torusPoints (mapDomainBialgHom ℂ a) s) * y⁻¹)
          fun _ => y * (n * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) t)) * y⁻¹) f =
            0) ∧
      ∀ f ∈ classFunctions ℂ H,
        j ((universalPoint H 1 (.inl 0)).hom f) =
          torusFamily H τ ((AddMonoidHom.inl X X).comp a) (φ₀ f) ∧
        j ((universalPoint H 1 (.inr 0)).hom f) =
          torusFamily H σ ((AddMonoidHom.inr X X).comp b) (φ₀ f) := by
  let A := AddMonoidAlgebra H (X × X)
  have : AddMonoid.FG (X × X) :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have : Algebra.FiniteType ℂ A := .trans ‹Algebra.FiniteType ℂ H› inferInstance
  have : IsReduced A := isReduced_of_charZero (k := ℂ)
  let y : Points ℂ H A := .of (IsScalarTower.toAlgHom ℂ H A)
  let x₁ : Points ℂ H A := torusPoints φ₀ (.of (torusFamily H τ ((AddMonoidHom.inl X X).comp a)))
  let x₂ : Points ℂ H A := Points.map (Algebra.ofId ℂ A) n *
    torusPoints φ₀ (.of (torusFamily H 1 ((AddMonoidHom.inr X X).comp a)))
  let ρ : Loops 1 → Points ℂ H A := Sum.elim (fun _ => y * x₁ * y⁻¹) fun _ => y * x₂ * y⁻¹
  -- the points of the family
  let Y (χ : A →ₐ[ℂ] ℂ) : Points ℂ H ℂ := .of (χ.comp (IsScalarTower.toAlgHom ℂ H A))
  let S (χ : A →ₐ[ℂ] ℂ) : Points ℂ (AddMonoidAlgebra ℂ X) ℂ :=
    .of (χ.comp (torusFamily H 1 (.inl X X)))
  let T (χ : A →ₐ[ℂ] ℂ) : Points ℂ (AddMonoidAlgebra ℂ X) ℂ :=
    .of (χ.comp (torusFamily H 1 (.inr X X)))
  have h1 (χ : A →ₐ[ℂ] ℂ) : Points.map χ x₁ =
      torusPoints φ₀ (τ * torusPoints (mapDomainBialgHom ℂ a) (S χ)) :=
    congrArg (torusPoints φ₀) (map_torusFamily χ τ (.inl X X) a)
  have h2 (χ : A →ₐ[ℂ] ℂ) : Points.map χ x₂ =
      n * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) (T χ)) := by
    have h3 := congrArg (torusPoints φ₀) (map_torusFamily χ 1 (.inr X X) a)
    rw [one_mul] at h3
    rw [map_mul, ← Points.map_comp, Subsingleton.elim (χ.comp (Algebra.ofId ℂ A)) (AlgHom.id ℂ ℂ),
      Points.map_id]
    exact congrArg (n * ·) h3
  have h3 (χ : A →ₐ[ℂ] ℂ) (x : Points ℂ H A) : Points.map χ (y * x * y⁻¹) =
      Y χ * Points.map χ x * (Y χ)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
    rfl
  have h4 (χ : A →ₐ[ℂ] ℂ) (f) : χ (framedLift ρ f) = framedLift (Sum.elim
      (fun _ => Y χ * torusPoints φ₀ (τ * torusPoints (mapDomainBialgHom ℂ a) (S χ)) * (Y χ)⁻¹)
      fun _ => Y χ * (n * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) (T χ))) * (Y χ)⁻¹)
        f := by
    refine (DFunLike.congr_fun (comp_framedLift χ ρ) f).trans
      (congrArg (fun r => framedLift r f) (funext (Sum.rec (fun _ => ?_) fun _ => ?_)))
    · exact (h3 χ x₁).trans (congrArg (Y χ * · * (Y χ)⁻¹) (h1 χ))
    · exact (h3 χ x₂).trans (congrArg (Y χ * · * (Y χ)⁻¹) (h2 χ))
  have h5 (i) (f) : framedLift ρ ((universalPoint H 1 i).hom f) = (ρ i).hom f :=
    DFunLike.congr_fun (congrArg Points.hom (map_framedLift_universalPoint ρ i)) f
  refine ⟨framedLift ρ, fun f => ⟨fun hf y s t => ?_, fun hf =>
    OpenOrbit.eq_zero_of_forall_point (k := ℂ) _ fun χ => (h4 χ f).trans (hf _ _ _)⟩,
    fun f hf => ⟨?_, ?_⟩⟩
  · obtain ⟨χ, hy, hs, ht⟩ := exists_comp_torusFamily y s t
    obtain rfl : Y χ = y := congrArg Points.of hy
    obtain rfl : S χ = s := congrArg Points.of hs
    obtain rfl : T χ = t := congrArg Points.of ht
    exact (h4 χ f).symm.trans ((congrArg χ hf).trans (map_zero χ))
  · refine sub_eq_zero.1 (OpenOrbit.eq_zero_of_forall_point (k := ℂ) _ fun χ => ?_)
    rw [h5, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun (congrArg Points.hom (h3 χ x₁)) f).trans (apply_conj hf _ _)
  · refine sub_eq_zero.1 (OpenOrbit.eq_zero_of_forall_point (k := ℂ) _ fun χ => ?_)
    rw [h5, map_sub, sub_eq_zero]
    refine (DFunLike.congr_fun (congrArg Points.hom (h3 χ x₂)) f).trans
      ((apply_conj hf _ _).trans ?_)
    rw [h2, ← apply_conj hf g, h]
    exact (DFunLike.congr_fun (congrArg (fun x => (torusPoints φ₀ x).hom)
      (map_torusFamily χ σ (.inr X X) b)) f).symm

end StatementNotions.GenusOne
