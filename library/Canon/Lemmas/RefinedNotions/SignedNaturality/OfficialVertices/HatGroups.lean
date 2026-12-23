/-
The Floer groups of the hat flavour over the integers, as groups with signs.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.Lemmas.ContactCurves.CobordismReduction
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.ClassComplexes

/-!
# Floer groups of the hat flavour

A group is a group with the two signs `1` and `-1`, and homomorphisms that differ by a sign are one
morphism.  The homology of the hat flavour over the integers is the homology of a complex with one
class, the free group on the generators.

## Main definitions

* `RefinedNotions.SignedNaturality.SignedGroup.ofGroup`: a group with the signs `1` and `-1`.
* `RefinedNotions.SignedNaturality.hatComplex`: the complex of the hat flavour.
* `RefinedNotions.SignedNaturality.hatIso`: its homology.

## Main results

* `RefinedNotions.SignedNaturality.SignedGroup.map_eq_iff`: homomorphisms up to sign.
* `RefinedNotions.SignedNaturality.hom_comp_hatIso`: induced maps.
-/

open CategoryTheory FloerAnalysis Finsupp HeegaardFloer
open scoped Polynomial

universe u

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace SignedGroup

variable {A B D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]

variable (A) in
/-- The group `A` with the signs `1` and `-1`. -/
def ofGroup : SignedGroup.{u} where
  carrier := A
  signs := {
    carrier := {1, -1}
    one_mem' := .inl rfl
    mul_mem' := by
      rintro _ _ (rfl | rfl) (rfl | rfl)
      all_goals simp }
  apply_apply := by
    rintro _ (rfl | rfl) x
    exacts [rfl, neg_neg x]

/-- Homomorphisms carry signs to signs. -/
theorem isSigned_ofGroup (f : A →+ B) : IsSigned (ofGroup A) (ofGroup B) f := by
  rintro _ (rfl | rfl)
  exacts [⟨1, .inl rfl, fun _ => rfl⟩, ⟨-1, .inr rfl, fun x => (map_neg f x).symm⟩]

/-- The morphism of a homomorphism. -/
def map (f : A →+ B) : ofGroup A ⟶ ofGroup B :=
  homMk (A := ofGroup A) (B := ofGroup B) f (isSigned_ofGroup f)

/-- **Morphisms are equal** when the homomorphisms agree up to sign. -/
theorem map_eq_iff {f g : A →+ B} : map f = map g ↔ (∀ x, g x = f x) ∨ ∀ x, g x = -f x := by
  refine homMk_eq_iff.trans ⟨?_, ?_⟩
  · rintro ⟨_, rfl | rfl, h⟩
    exacts [.inl h, .inr fun x => (h x).trans (map_neg f x)]
  · rintro (h | h)
    exacts [⟨1, .inl rfl, h⟩, ⟨-1, .inr rfl, fun x => (h x).trans (map_neg f x).symm⟩]

/-- The isomorphism of an isomorphism. -/
def mapIso (e : A ≃+ B) : ofGroup A ≅ ofGroup B :=
  isoMk (A := ofGroup A) (B := ofGroup B) e (isSigned_ofGroup e.toAddMonoidHom)
    (isSigned_ofGroup e.symm.toAddMonoidHom)

end SignedGroup

/-- In a complex with one class the signs of the homology are `1` and `-1`. -/
theorem ClassComplex.mem_signs_iff {C : ClassComplex} (hC : ∀ x y, C.classes x y)
    {δ : AddMonoid.End C.Homology} : δ ∈ C.signs ↔ (∀ x, δ x = x) ∨ ∀ x, δ x = -x := by
  have key : ∀ {ε : C.basis → ℤˣ} (μ : ℤˣ) (h : C.IsClassSign ε) (x : C.Homology),
      (∀ x, ε x = μ) → h.isMarkedMap.map x = (μ : ℤ) • x := fun {ε} μ h x e => by
    obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
    exact congrArg (Submodule.mkQ _) (Subtype.ext (Finsupp.ext fun x =>
      (signChange_apply s x).trans (by rw [e]; rfl)))
  constructor
  · rintro ⟨ε, hε, h⟩
    rcases isEmpty_or_nonempty C.basis with _ | ⟨⟨x₀⟩⟩
    · exact .inl fun x => by
        obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
        obtain rfl : s = 0 := Subsingleton.elim _ _
        exact map_zero δ
    · rcases Int.units_eq_one_or (ε x₀) with h0 | h0
      · exact .inl fun x => by
          rw [h, key 1 hε x fun x => (hε x x₀ (hC x x₀)).trans h0, Units.val_one, one_smul]
      · exact .inr fun x => by
          rw [h, key (-1) hε x fun x => (hε x x₀ (hC x x₀)).trans h0, Units.val_neg, Units.val_one,
            neg_one_smul]
  · have hμ : ∀ μ : ℤˣ, C.IsClassSign fun _ => μ := fun _ _ _ _ => rfl
    rintro (h | h)
    · exact ⟨_, hμ 1, fun x => by rw [key 1 (hμ 1) x fun _ => rfl, h, Units.val_one, one_smul]⟩
    · exact ⟨_, hμ (-1), fun x => by
        rw [key (-1) (hμ (-1)) x fun _ => rfl, h, Units.val_neg, Units.val_one, neg_one_smul]⟩

variable {G G' : Type}

variable (G) in
/-- The chains of the hat flavour are those of the generators, as there is one level. -/
def hatChains : (G × Flavour.hat.levels →₀ ℤ) ≃ₗ[ℤ] (G →₀ ℤ) :=
  Finsupp.domLCongr (Equiv.prodUnique G ({0} : Set ℤ))

/-- The chain of a generator. -/
theorem hatChains_symm_single (x : G) (r : ℤ) :
    (hatChains G).symm (single x r) = single (x, ⟨0, rfl⟩) r :=
  Finsupp.domLCongr_single _ _ _

/-- The complex of the hat flavour with the coefficients `c`, in one class. -/
def hatComplex (c : G → G → ℤ → ℤ) : ClassComplex where
  basis := G
  classes := ⊤
  differential := (hatChains G).conj (levelDifferential c Flavour.hat.levels)
  rel_of_ne _ := trivial

/-- **The coefficients of a map of the hat flavour** are those of the multiplicity zero. -/
theorem hatChains_levelMap [Finite G'] (c : G → G' → ℤ → ℤ) (x : G) (y : G') :
    hatChains G' (levelMap c Flavour.hat.levels ((hatChains G).symm (single x 1))) y = c x y 0 := by
  have : Finite Flavour.hat.levels := (Set.finite_singleton (0 : ℤ)).to_subtype
  have : Finite (G' × Flavour.hat.levels) := Finite.instProd
  rw [hatChains_symm_single, levelMap, linearCombination_single, one_smul]
  have e := ((applyAddHom y).comp (hatChains G').toLinearMap.toAddMonoidHom).map_finsum
    (f := fun p : G' × Flavour.hat.levels => single p (c x p.1 ((0 : ℤ) - p.2))) (Set.toFinite _)
  refine e.trans ((finsum_eq_single _ (y, ⟨0, rfl⟩) fun p hp => ?_).trans ?_)
  · exact (DFunLike.congr_fun (Finsupp.domLCongr_single (R := ℤ) _ p _) y).trans
      (single_eq_of_ne fun h => hp (Prod.ext h.symm (Subtype.ext p.2.2)))
  · exact (DFunLike.congr_fun (Finsupp.domLCongr_single (R := ℤ) _ _ _) y).trans
      (single_eq_same.trans (congrArg (c x y) (sub_self 0)))

variable {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}

variable (c) in
/-- The class of a cycle of the hat flavour. -/
def hatClass (s : G →₀ ℤ) (hs : (hatComplex c).differential s = 0) :
    levelHomology c Flavour.hat.levels :=
  PolynomialHomology.cycleClass (ContactCurves.CobordismReduction.commute_lowerLevel_hat c)
    ((hatChains G).symm s) ((hatChains G).map_eq_zero_iff.1 hs)

/-- The class of a boundary. -/
theorem hatClass_eq_zero_iff {s : G →₀ ℤ} (hs : (hatComplex c).differential s = 0) :
    hatClass c s hs = 0 ↔ s ∈ LinearMap.range (hatComplex c).differential := by
  refine (PolynomialHomology.cycleClass_eq_zero _).trans ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    refine ⟨hatChains G t, ?_⟩
    show hatChains G (levelDifferential c _ ((hatChains G).symm (hatChains G t))) = s
    rw [LinearEquiv.symm_apply_apply, ht, LinearEquiv.apply_symm_apply]
  · rintro ⟨t, rfl⟩
    exact ⟨(hatChains G).symm t, ((hatChains G).symm_apply_apply _).symm⟩

variable (c) in
/-- The map from the homology of the complex to the Floer group. -/
def hatHom : (hatComplex c).Homology →+ levelHomology c Flavour.hat.levels :=
  (Submodule.liftQ _ (AddMonoidHom.toIntLinearMap
    { toFun := fun s => hatClass c s.1 s.2.2
      map_zero' := congrArg Submodule.Quotient.mk (Subtype.ext
        (congrArg (Module.AEval'.of _) (map_zero (hatChains G).symm)))
      map_add' := fun s t => congrArg Submodule.Quotient.mk (Subtype.ext
        (congrArg (Module.AEval'.of _) (map_add (hatChains G).symm s.1 t.1))) })
    fun s hs => (hatClass_eq_zero_iff s.2.2).2 hs).toAddMonoidHom

/-- The homology of the complex is the Floer group. -/
theorem bijective_hatHom : Function.Bijective (hatHom c) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := ClassComplex.exists_cycleClass x
    exact (Submodule.Quotient.mk_eq_zero
      ((LinearMap.range (hatComplex c).differential).submoduleOf _)).2
        ((hatClass_eq_zero_iff hs).1 hx)
  · obtain ⟨v, hv, rfl⟩ := PolynomialHomology.exists_cycleClass_eq
      (ContactCurves.CobordismReduction.commute_lowerLevel_hat c) x
    have e := (hatChains G).symm_apply_apply v
    exact ⟨ClassComplex.cycleClass (C := hatComplex c) (hatChains G v)
      ((hatChains G).map_eq_zero_iff.2 ((congrArg _ e).trans hv)),
        congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (Module.AEval'.of _) e))⟩

variable (c) in
/-- **The Floer group** with the signs `1` and `-1` is the homology of the complex. -/
def hatIso : (hatComplex c).group ≅ SignedGroup.ofGroup (levelHomology c Flavour.hat.levels) :=
  SignedGroup.isoMk (A := (hatComplex c).group) (B := SignedGroup.ofGroup _)
    (AddEquiv.ofBijective (hatHom c) bijective_hatHom)
    (by
      rintro _ (rfl | rfl)
      · exact ⟨1, Submonoid.one_mem _, fun _ => rfl⟩
      · exact ⟨-1, (ClassComplex.mem_signs_iff fun _ _ => trivial).2 (.inr fun _ => rfl),
          fun x => (map_neg (hatHom c) x).symm⟩)
    (by
      intro δ hδ
      rcases (ClassComplex.mem_signs_iff fun _ _ => trivial).1 hδ with h | h
      · exact ⟨1, .inl rfl, fun x => h _⟩
      · exact ⟨-1, .inr rfl, fun x => (h _).trans (map_neg _ x).symm⟩)

/-- **Induced maps** of Floer groups. -/
theorem hom_comp_hatIso {F : (G × Flavour.hat.levels →₀ ℤ) →ₗ[ℤ] (G' × Flavour.hat.levels →₀ ℤ)}
    {e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (h : InducesOnHomology F e) (h₀ : (hatComplex c).IsMap (hatComplex c')
      ((hatChains G').toLinearMap ∘ₗ F ∘ₗ (hatChains G).symm.toLinearMap)) :
    ClassComplex.hom _ h₀ ≫ (hatIso c').hom = (hatIso c).hom ≫
      SignedGroup.map e.toAddMonoidHom := by
  refine SignedGroup.homMk_eq_iff.2 ⟨1, Submonoid.one_mem _, fun x => ?_⟩
  obtain ⟨s, hs, rfl⟩ := ClassComplex.exists_cycleClass x
  obtain ⟨hF, e₁⟩ := h.2.2 ((hatChains G).symm s) ((PolynomialHomology.mem_stableCycles
    (ContactCurves.CobordismReduction.commute_lowerLevel_hat c)).2
      ((hatChains G).map_eq_zero_iff.1 hs))
  exact e₁.trans (congrArg Submodule.Quotient.mk (Subtype.ext
    (congrArg (Module.AEval'.of _) ((hatChains G').symm_apply_apply _).symm)))

end RefinedNotions.SignedNaturality

end
