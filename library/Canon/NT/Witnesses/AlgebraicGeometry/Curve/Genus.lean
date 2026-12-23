import Canon.AlgebraicGeometry.Curve.Genus
import Canon.AlgebraicGeometry.Curve.Genus.Sanity
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Data.Nat.Prime.Int
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Curve.Genus

open Scheme

section Integral

variable {X : Scheme.{u}} [IsIntegral X]

lemma germToFunctionField_res {U V : X.Opens} (h : V ≤ U) [Nonempty V] [Nonempty U]
    (s : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE h).op s) = X.germToFunctionField U s := by
  simp only [germToFunctionField, TopCat.Presheaf.germ_res_apply]

/-- A rational function lying in every stalk over `U` is the germ of a section over `U`. -/
lemma exists_section_of_mem_stalks (U : X.Opens) [Nonempty U] (g : X.functionField)
    (h : ∀ x ∈ U, g ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) :
    ∃ s : Γ(X, U), X.germToFunctionField U s = g := by
  choose t ht using h
  choose W hxW s hs using fun x : U ↦ X.presheaf.exists_germ_eq (t x.1 x.2)
  let V : U → X.Opens := fun x ↦ W x ⊓ U
  have hV (x : U) : Nonempty (V x) := ⟨⟨x.1, hxW x, x.2⟩⟩
  let sf : ∀ x : U, Γ(X, V x) := fun x ↦ X.presheaf.map (homOfLE inf_le_left).op (s x)
  have hsf (x : U) : X.germToFunctionField (V x) (sf x) = g := by
    have := hV x
    have : Nonempty (W x) := ⟨⟨x.1, hxW x⟩⟩
    rw [germToFunctionField_res, ← ht x.1 x.2, ← hs x,
      algebraMap_germ_eq_germToFunctionField]
  have hinter (x y : U) : Nonempty (V x ⊓ V y : X.Opens) := by
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (V x).isOpen (V y).isOpen
      ⟨x.1, hxW x, x.2⟩ ⟨y.1, hxW y, y.2⟩
    exact ⟨⟨z, hz⟩⟩
  obtain ⟨s0, hs0, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x ↦ homOfLE inf_le_right)
    (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW _, hy⟩) sf (by
      intro x y
      have := hinter x y
      have := hV x
      have := hV y
      apply germToFunctionField_injective X (V x ⊓ V y)
      change X.germToFunctionField _ (X.presheaf.map (homOfLE inf_le_left).op (sf x)) =
        X.germToFunctionField _ (X.presheaf.map (homOfLE inf_le_right).op (sf y))
      rw [germToFunctionField_res (U := V x), germToFunctionField_res (U := V y), hsf, hsf])
  obtain ⟨x⟩ := ‹Nonempty U›
  have := hV x
  refine ⟨s0, ?_⟩
  rw [← hsf x, ← hs0 x]
  exact (germToFunctionField_res (inf_le_right : V x ≤ U) _).symm

end Integral

section Dedekind

variable (R : CommRingCat.{u}) [IsDedekindDomain R]

/-- On `Spec R`, a nonzero rational function with `ord ≥ 0` at `x` (if `x` has codimension one)
lies in the stalk at `x`. -/
lemma mem_range_stalk (x : Spec R) (g : (Spec R).functionField) (hg : g ≠ 0)
    (h : coheight x = 1 → 0 ≤ ord g x) :
    g ∈ Set.range (algebraMap ((Spec R).presheaf.stalk x) (Spec R).functionField) := by
  let S := (Spec R).presheaf.stalk x
  have : x.asIdeal.IsPrime := x.isPrime
  let : Algebra R S := StructureSheaf.stalkAlgebra R x
  have : IsLocalization.AtPrime S x.asIdeal := StructureSheaf.IsLocalization.to_stalk R x
  by_cases hx : x.asIdeal = ⊥
  · have h0 : coheight x = 0 := by
      rw [← idealHeight_eq_coheight, hx]
      exact Ideal.height_eq_zero_iff_eq_bot.mpr rfl
    have hdim : ringKrullDim S = 0 := by
      rw [ringKrullDim_stalk_eq_coheight, h0]; rfl
    have : Ring.KrullDimLE 0 S := Ring.krullDimLE_iff.mpr hdim.le
    have hS : IsField S := Ring.KrullDimLE.isField_of_isDomain
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) g
    obtain ⟨c, hc⟩ := hS.mul_inv_cancel (nonZeroDivisors.ne_zero hb)
    refine ⟨a * c, ?_⟩
    have hb' : algebraMap S (Spec R).functionField b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [map_mul, eq_div_iff hb', mul_assoc, ← map_mul, mul_comm c, hc, map_one, mul_one]
  · have : IsDiscreteValuationRing S :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hx S
    have hcoh : coheight x = 1 := by
      have := ringKrullDim_stalk_eq_coheight x
      rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at this
      exact_mod_cast this.symm
    have hord := h hcoh
    rw [le_ord_iff hcoh hg, ordHom] at hord
    rw [← RingHom.coe_range]
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := S) _ g fun v ↦ ?_
    have hv : v = IsDiscreteValuationRing.maximalIdeal S := by
      ext1
      exact (IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal v.ne_bot))
    subst hv
    rw [Ring.ordFrac_eq_valuation_inv] at hord
    rw [ofAdd_zero, WithZero.coe_one] at hord
    by_contra hc
    exact absurd hord (not_le.mpr (inv_lt_one_of_one_lt₀ (not_le.mp hc)))

/-- A section of the `𝒪_X`-module `𝒪_X` is a function. -/
def secOf {U : (Spec R).Opens} (s : Γ(SheafOfModules.unit (Spec R).ringCatSheaf, U)) :
    Γ(Spec R, U) := s

/-- Sections of `𝒪_X` on `U` as rational functions (`0` on the empty open). -/
def unitToFunctionField (U : (Spec R).Opens)
    (s : Γ(SheafOfModules.unit (Spec R).ringCatSheaf, U)) : (Spec R).functionField :=
  open scoped Classical in
  if _ : Nonempty U then (Spec R).germToFunctionField U (secOf R s) else 0

lemma unitToFunctionField_of_nonempty (U : (Spec R).Opens) [Nonempty U]
    (s : Γ(SheafOfModules.unit (Spec R).ringCatSheaf, U)) :
    unitToFunctionField R U s = (Spec R).germToFunctionField U (secOf R s) := by
  rw [unitToFunctionField, dif_pos ‹_›]

/-- `𝒪_X ≅ O(0)` on `X = Spec R`, `R` a Dedekind domain: a section is its rational function. -/
def unitDivisorSheafIsoZero :
    Scheme.Modules.DivisorSheafIso (SheafOfModules.unit (Spec R).ringCatSheaf)
      (0 : AlgebraicCycle (Spec R) ℤ) where
  toFun := unitToFunctionField R
  mem U s := by
    by_cases h : Nonempty U
    · rw [unitToFunctionField_of_nonempty]
      intro hs x hx
      have hs0 : secOf R s ≠ 0 := fun h0 ↦ hs (by rw [h0, map_zero])
      have := ord_le_smul hx hs0 (1 : (Spec R).functionField)
      rw [ord_one_eq_zero, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] at this
      simpa using this
    · rw [unitToFunctionField, dif_neg h]
      exact zero_mem_divisorSections _ _
  bijective U _ := by
    constructor
    · intro s t hst
      have := congrArg Subtype.val hst
      simp only [unitToFunctionField_of_nonempty] at this
      exact germToFunctionField_injective (Spec R) U this
    · rintro ⟨f, hf⟩
      by_cases hf0 : f = 0
      · subst hf0
        exact ⟨0, Subtype.ext ((unitToFunctionField_of_nonempty R U 0).trans (map_zero _))⟩
      obtain ⟨s, hs⟩ := exists_section_of_mem_stalks U f fun x hx ↦
        mem_range_stalk R x f hf0 fun _ ↦ by simpa using hf hf0 x hx
      exact ⟨s, Subtype.ext ((unitToFunctionField_of_nonempty R U s).trans hs)⟩
  map_add U s t := by
    by_cases h : Nonempty U
    · simp only [unitToFunctionField_of_nonempty]
      exact map_add _ _ _
    · simp [unitToFunctionField, dif_neg h]
  map_smul U _ a s := by
    simp only [unitToFunctionField_of_nonempty]
    exact map_mul _ a (secOf R s)
  map_restrict U V h _ s := by
    have : Nonempty U := ⟨⟨_, h (Classical.arbitrary V).2⟩⟩
    simp only [unitToFunctionField_of_nonempty]
    exact germToFunctionField_res h (secOf R s)

end Dedekind

/-- **`𝒪 ≅ O(0)` on `Spec ℤ`**: every section of the structure sheaf over a nonempty open `U` is a
rational number with no pole at the primes of `U`, and conversely. -/
def specIntUnitDivisorSheafIsoZero :
    Scheme.Modules.DivisorSheafIso (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)
      (0 : AlgebraicCycle (Spec (.of ℤ)) ℤ) :=
  unitDivisorSheafIsoZero (.of ℤ)

/-- **`𝒪 ≅ O(0)` on the affine line `𝔸¹_ℚ = Spec ℚ[t]`**, a curve over `ℚ`. -/
def affineLineUnitDivisorSheafIsoZero :
    Scheme.Modules.DivisorSheafIso (SheafOfModules.unit (Spec (.of (Polynomial ℚ))).ringCatSheaf)
      (0 : AlgebraicCycle (Spec (.of (Polynomial ℚ))) ℤ) :=
  unitDivisorSheafIsoZero (.of (Polynomial ℚ))

section Twist

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {M : X.Modules}

/-- `M ≅ O(D)` gives `M ≅ O(D + div g)` through `f ↦ f / g`. -/
def twist {D D' : AlgebraicCycle X ℤ} (e : M.DivisorSheafIso D) {g : X.functionField}
    (hg : g ≠ 0) (h : ∀ x, D' x = D x + ord g x) : M.DivisorSheafIso D' := by
  have hmem (U : X.Opens) (f : X.functionField) :
      f ∈ divisorSections D U ↔ f * g⁻¹ ∈ divisorSections D' U := by
    by_cases hf : f = 0
    · simp [divisorSections, hf]
    have hfg : f * g⁻¹ ≠ 0 := mul_ne_zero hf (inv_ne_zero hg)
    simp only [divisorSections, Set.mem_ofPred_eq, ne_eq, hf, hfg, not_false_eq_true,
      forall_const, h, ord_mul hf (inv_ne_zero hg), ord_inv_eq_neg hg]
    exact forall₂_congr fun x _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine { toFun := fun U s ↦ e.toFun U s * g⁻¹,
           mem := fun U s ↦ (hmem U _).mp (e.mem U s),
           bijective := fun U _ ↦ ⟨fun s t hst ↦ ?_, fun f ↦ ?_⟩,
           map_add := fun U s t ↦ by rw [e.map_add, add_mul],
           map_smul := fun U _ a s ↦ by rw [e.map_smul, mul_assoc],
           map_restrict := fun U V hUV _ s ↦ by rw [e.map_restrict] }
  · refine (e.bijective U).1 (Subtype.ext ?_)
    exact mul_right_cancel₀ (inv_ne_zero hg) (congrArg Subtype.val hst)
  · obtain ⟨s, hs⟩ := (e.bijective U).2
      ⟨f.1 * g, (hmem U _).mpr (by rw [mul_inv_cancel_right₀ hg]; exact f.2)⟩
    refine ⟨s, Subtype.ext ?_⟩
    change e.toFun U s * g⁻¹ = f.1
    rw [show e.toFun U s = f.1 * g from congrArg Subtype.val hs, mul_inv_cancel_right₀ hg]

end Twist

section DivTwo

/-- The closed point `(2)` of `Spec ℤ`. -/
def pointTwo : Spec (.of ℤ) :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two⟩

lemma eq_pointTwo_of_two_mem (x : Spec (.of ℤ)) (h : (2 : ℤ) ∈ x.asIdeal) : x = pointTwo := by
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime := (Ideal.span_singleton_prime two_ne_zero).mpr
    Int.prime_two
  have hm : (Ideal.span {(2 : ℤ)}).IsMaximal := hp.isMaximal (by simp)
  exact PrimeSpectrum.ext (hm.eq_of_le x.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr h)).symm

lemma algebraMap_functionField_ne_zero (R : CommRingCat.{u}) [IsDomain R] {r : R} (hr : r ≠ 0) :
    algebraMap R (Spec R).functionField r ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hr

lemma two_ne_zero_functionField : (2 : (Spec (.of ℤ)).functionField) ≠ 0 := by
  have := algebraMap_functionField_ne_zero (.of ℤ) (r := 2) two_ne_zero
  rwa [map_ofNat] at this

/-- `2` has order `0` away from `(2)`. -/
lemma ord_two_eq_zero (x : Spec (.of ℤ)) (hx : x ≠ pointTwo) :
    ord (2 : (Spec (.of ℤ)).functionField) x = 0 := by
  by_cases hc : coheight x = 1
  swap
  · exact ord_eq_zero_of_coheight_neq_one hc _
  have h2 : (2 : ℤ) ∉ x.asIdeal := fun h ↦ hx (eq_pointTwo_of_two_mem x h)
  let S := (Spec (.of ℤ)).presheaf.stalk x
  have : x.asIdeal.IsPrime := x.isPrime
  let : Algebra ℤ S := StructureSheaf.stalkAlgebra _ x
  have : IsLocalization.AtPrime S x.asIdeal := StructureSheaf.IsLocalization.to_stalk _ x
  have : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le hc.le
  have hu : IsUnit (algebraMap ℤ S 2) := IsLocalization.map_units S (⟨2, h2⟩ : x.asIdeal.primeCompl)
  have h2K : (2 : (Spec (.of ℤ)).functionField) =
      algebraMap S (Spec (.of ℤ)).functionField (algebraMap ℤ S 2) := by
    rw [map_ofNat (algebraMap ℤ S) 2, map_ofNat]
  rw [ord_eq_iff hc two_ne_zero_functionField, ordHom, h2K, Ring.ordFrac_of_isUnit hu, ofAdd_zero,
    WithZero.coe_one]

/-- The principal divisor `div 2 = [(2)]` on `Spec ℤ`. -/
def divTwo : AlgebraicCycle (Spec (.of ℤ)) ℤ where
  toFun x := ord (2 : (Spec (.of ℤ)).functionField) x
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' _ _ := ⟨Set.univ, Filter.univ_mem,
    (Set.finite_singleton pointTwo).subset fun x hx ↦
      by_contra fun h ↦ hx.2 (ord_two_eq_zero x h)⟩

/-- `div 2` has multiplicity `1` at `(2)`, so it is not the zero divisor. -/
theorem divTwo_pointTwo : divTwo pointTwo = 1 := by
  have hm : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two).isMaximal (by simp)
  have hc : coheight pointTwo = 1 := by
    rw [← idealHeight_eq_coheight]
    have : pointTwo.asIdeal.IsMaximal := hm
    exact IsPrincipalIdealRing.height_eq_one_of_isMaximal (R := ℤ) _ Int.not_isField
  let S := (Spec (.of ℤ)).presheaf.stalk pointTwo
  have : pointTwo.asIdeal.IsPrime := pointTwo.isPrime
  let : Algebra ℤ S := StructureSheaf.stalkAlgebra _ pointTwo
  have : IsLocalization.AtPrime S pointTwo.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ pointTwo
  have : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (CommRingCat.of ℤ)
      (P := pointTwo.asIdeal) (by simp [pointTwo]) S
  have hirr : Irreducible (algebraMap ℤ S 2) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal pointTwo.asIdeal S]
    change Ideal.map _ (Ideal.span {(2 : ℤ)}) = _
    rw [Ideal.map_span, Set.image_singleton]
  have h2K : (2 : (Spec (.of ℤ)).functionField) =
      algebraMap S (Spec (.of ℤ)).functionField (algebraMap ℤ S 2) := by
    rw [map_ofNat (algebraMap ℤ S) 2, map_ofNat]
  change ord (2 : (Spec (.of ℤ)).functionField) pointTwo = 1
  rw [ord_eq_iff hc two_ne_zero_functionField, ordHom, h2K, Ring.ordFrac_irreducible hirr]
  rfl

/-- **`𝒪 ≅ O(div 2)` on `Spec ℤ`**: sections of `O([(2)])` are the rationals with at most a simple
pole at `2`; `s ↦ s / 2` identifies them with `𝒪`. -/
def specIntUnitDivisorSheafIsoDivTwo :
    Scheme.Modules.DivisorSheafIso (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf) divTwo :=
  twist specIntUnitDivisorSheafIsoZero two_ne_zero_functionField fun x ↦ by
    change ord _ x = 0 + ord _ x
    rw [zero_add]

end DivTwo

section ProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `ℚ[X₀, X₁]` by total degree. -/
abbrev projLineGrading : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

/-- The projective line `ℙ¹_ℚ = Proj ℚ[X₀, X₁]`. -/
abbrev projLine : Scheme := Proj projLineGrading

/-- The constants `ℚ → ℚ[X₀, X₁]₀`. -/
def constToDegreeZero : ℚ →+* projLineGrading 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext MvPolynomial.C_mul
  map_zero' := Subtype.ext MvPolynomial.C_0
  map_add' _ _ := Subtype.ext MvPolynomial.C_add

/-- `ℙ¹_ℚ` as a `ℚ`-scheme: `Proj ℚ[X₀, X₁] → Spec ℚ[X₀, X₁]₀ → Spec ℚ`. -/
instance projLineOver : projLine.Over (Spec (.of ℚ)) :=
  ⟨Proj.toSpecZero projLineGrading ≫ Spec.map (CommRingCat.ofHom constToDegreeZero)⟩
end ProjectiveLine

end NT.Witnesses.AlgebraicGeometry.Curve.Genus
