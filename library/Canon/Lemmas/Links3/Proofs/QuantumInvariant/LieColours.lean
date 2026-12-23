/-
Colours of link components and their values in the proofs on quantum invariants.
-/
import Canon.Lemmas.Export.QuantumGroup.WeylFinite
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.ColouredBraid
import Canon.Published3.QuantumInvariant.LieColour
import Canon.Bridge.Proofs.QuantumGroup.WeylModules
import Canon.Bridge.Proofs.QuantumLie.SimpleDatum
import Canon.Export.Invariant.ExistsColouredBraidInvariant.Proofs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredSplitCurl
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ColourClasses
import Mathlib.LinearAlgebra.Multilinear.DFinsupp

/-!
# Colours, the Kirby colour and the values of coloured links

The proofs on quantum invariants record the module `V_μ` of a dominant weight by its natural
coordinates and colour the components of a closed braid by finite combinations of such modules.
These are the official colours.  For a Cartan datum of finite type the quantum dimensions and the
Kirby colours agree.  If moreover the least symmetrizer divides the others, as in every
indecomposable datum, the coloured invariants of closed braids agree and so do their values in
colours.  An example without this condition, where they differ, is
`Published3.Links.ColouredBraid.not_isBraidQuantumTrace_twoThree`.

The proofs work at a complex root `ζ` of the quantum parameter, whose power with the determinant of
the Cartan matrix as exponent is the parameter itself.

## Main definitions and results

* `Published3.Links.LieColours.colourEquiv`: the colours of the proofs are the official colours.
* `Published3.Links.LieColours.isRootColour_iff`: the root colours agree.
* `Published3.Links.LieColours.weylQuantumDimension_eq`: the quantum dimensions agree.
* `Published3.Links.LieColours.colourEquiv_kirbyCandidate`: the Kirby colours agree.
* `Published3.Links.LieColours.isColouredInvariant_iff`: the coloured invariants agree.
* `Published3.Links.LieColours.isColourValue_iff`: the values in colours agree.
-/

open QuantumGroup
open Canon (LusztigSpecialisation)

noncomputable section

namespace Published3.Links.LieColours

section Dimension

variable {I : Type} [Fintype I] {C : CartanDatum I} {k : Type} [Field k] [CharZero k]

/-- The quantum dimensions of the Weyl modules agree. -/
theorem weylQuantumDimension_eq (hC : C.IsFiniteType) (v : kˣ) (w : I → ℕ) :
    C.toOther.weylQuantumDimension v w = weylQuantumDim C v fun i => w i := by
  obtain ⟨e, -, he⟩ := Tilting.exists_weylModuleOtherEquiv C k v w
  rw [weylQuantumDim, ← LinearMap.trace_conj' _ e]
  refine congrArg _ (LinearMap.ext fun z => ?_)
  rw [LinearEquiv.conj_apply_apply]
  refine Eq.trans ?_ (he _ _).symm
  rw [e.apply_symm_apply, RestrictedUq.otherEquiv_K, ← C.twoRho_toOther hC]
  rfl

end Dimension

section Colours

variable {I : Type} {C : CartanDatum I} {R : Type} [Semiring R]

variable (C) in
/-- The dominant weights are the weights with natural coordinates. -/
def dominantEquiv : (I → ℕ) ≃ ↥{μ : I → ℤ | C.IsDominant μ} where
  toFun w := ⟨fun i => w i, fun i => Int.natCast_nonneg (w i)⟩
  invFun μ i := (μ.1 i).toNat
  left_inv _ := rfl
  right_inv μ := Subtype.ext (funext fun i => Int.toNat_of_nonneg (μ.2 i))

variable (C R) in
/-- A colour of the proofs as an official colour: a module goes to the module of the same highest
weight. -/
def colourEquiv : Canon.CartanDatum.Colour I R ≃ₗ[R] lieColours C R :=
  Finsupp.domLCongr (dominantEquiv C) ≪≫ₗ
    (Finsupp.supportedEquivFinsupp {μ : I → ℤ | C.IsDominant μ}).symm

/-- The coefficients of a colour stay the same. -/
theorem colourEquiv_apply (c : Canon.CartanDatum.Colour I R) (w : I → ℕ) :
    (colourEquiv C R c).1 (fun i => (w i : ℤ)) = c w := by
  have h : Finsupp.supportedEquivFinsupp {μ : I → ℤ | C.IsDominant μ} (colourEquiv C R c) =
      Finsupp.domLCongr (R := R) (dominantEquiv C) c := LinearEquiv.apply_symm_apply _ _
  refine Eq.trans ?_ ((DFunLike.congr_fun h (dominantEquiv C w)).trans ?_)
  · rfl
  · simp

/-- The colour of one module goes to the colour of this module. -/
theorem colourEquiv_single (w : I → ℕ) :
    colourEquiv C R (Finsupp.single w 1) = moduleColour C R (dominantEquiv C w) := by
  refine (LinearEquiv.eq_symm_apply _).1 (Finsupp.ext fun v => ?_)
  refine Eq.trans ?_ (colourEquiv_apply (C := C) _ v)
  rw [LinearEquiv.apply_symm_apply]
  rcases eq_or_ne v w with rfl | h
  · exact (Finsupp.single_eq_same.trans Finsupp.single_eq_same.symm)
  · refine (Finsupp.single_eq_of_ne h).trans (Finsupp.single_eq_of_ne fun h' => h ?_).symm
    exact (dominantEquiv C).injective (Subtype.ext h')

/-- The root colours agree. -/
theorem isRootColour_iff [Fintype I] (c : Canon.CartanDatum.Colour I R) :
    C.toOther.IsRootColour c ↔ IsRootColour (colourEquiv C R c) := by
  constructor
  · intro h μ hμ
    obtain ⟨w, hw⟩ := (dominantEquiv C).surjective
      ⟨μ, (Finsupp.mem_supported R _).1 (colourEquiv C R c).2 (Finsupp.mem_support_iff.2 hμ)⟩
    obtain rfl : (fun i => (w i : ℤ)) = μ := congrArg Subtype.val hw
    rw [colourEquiv_apply] at hμ
    exact (C.mem_range_rootHom_toOther_iff _).1 (h w (Finsupp.mem_support_iff.2 hμ))
  · intro h w hw
    refine (C.mem_range_rootHom_toOther_iff _).2 (h _ ?_)
    rw [colourEquiv_apply]
    exact Finsupp.mem_support_iff.1 hw

end Colours

section Kirby

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The Kirby colours agree.**  The colour of the proofs at `ζ` is the official Kirby colour at
`ζ ^ D`, where `D` is the determinant of the Cartan matrix. -/
theorem colourEquiv_kirbyCandidate (hC : C.IsFiniteType) (ζ : ℂˣ) :
    colourEquiv C ℂ (C.toOther.kirbyCandidate ζ) = kirbyColour C (ζ ^ C.index) := by
  have hi : ζ ^ C.index = ζ ^ C.toOther.connectionIndex := by
    rw [← C.natCast_connectionIndex_toOther hC, zpow_natCast]
  have hbox : ∀ w : I → ℕ,
      (∀ i, w i < 2 * orderOf (ζ ^ (2 * C.toOther.connectionIndex)) * C.toOther.connectionIndex) ↔
        ∀ i, (w i : ℤ) < 2 * orderOf ((ζ ^ C.index) ^ 2) * C.index := fun w =>
    forall_congr' fun i => by
      rw [hi, ← C.natCast_connectionIndex_toOther hC, ← pow_mul, mul_comm _ 2]
      norm_cast
  rw [Canon.CartanDatum.kirbyCandidate, map_sum, ← finsum_mem_coe_finset]
  refine finsum_mem_eq_of_bijOn (dominantEquiv C)
    ⟨fun w hw => ?_, (dominantEquiv C).injective.injOn, fun μ hμ => ?_⟩ fun w _ => ?_
  · exact (hbox w).1 (by simpa using hw)
  · obtain ⟨w, rfl⟩ := (dominantEquiv C).surjective μ
    exact ⟨w, by simpa using (hbox w).2 hμ, rfl⟩
  · rw [← colourEquiv_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, hi]
    exact congrArg _ (congrArg _ (weylQuantumDimension_eq hC _ w))

end Kirby

section Value

open RestrictedUq
open Canon.LusztigSpecialisation (IsColouredInvariant)

variable {I : Type} {C : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}

/-- The official Weyl module of a dominant weight, as a module of the quantum group of the proofs,
is isomorphic to the Weyl module of the proofs. -/
theorem nonempty_linearEquiv (x : I → ℤ) (hx : ∀ i, 0 ≤ x i) :
    letI := otherModule C ζ (Tilting.WeylModule.action C k ζ x)
    Nonempty (Tilting.WeylModule C k ζ x ≃ₗ[LusztigSpecialisation C.toOther ζ]
      LusztigSpecialisation.WeylModule C.toOther ζ fun i => (x i).toNat) := by
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, (fun i => (n i : ℤ)) = x :=
    ⟨fun i => (x i).toNat, funext fun i => Int.toNat_of_nonneg (hx i)⟩
  let _ := otherModule C ζ (Tilting.WeylModule.action C k ζ fun i => (n i : ℤ))
  obtain ⟨e, -, he⟩ := Tilting.exists_weylModuleOtherEquiv C k ζ n
  exact ⟨{ e with
    map_smul' := fun u v => (he ((otherEquiv C k ζ).symm u) v).trans
      (congrArg (· • e v) ((otherEquiv C k ζ).apply_symm_apply u)) }⟩

variable [Fintype I] [DecidableEq I] {J : Type} [Fintype J] {n : ℕ} {β : Braid.BraidGroup n}
  {component : Fin n → J} {g : J → I → ℕ}

/-- The number of a coloured braid in the proofs is its official coloured invariant. -/
theorem eq_of_isColouredBraidInvariant (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i)
    (hsurj : Function.Surjective component) {x y : k}
    (hx : IsColouredInvariant C.toOther ζ s
      (fun j => LusztigSpecialisation.WeylModule C.toOther ζ (g j)) (Bridge.Braid.groupEquiv n β)
      component x)
    (hy : Export.IsColouredBraidInvariant C ζ s β (fun p i => (g (component p) i : ℤ)) y) :
    x = y := by
  classical
  obtain ⟨hC, hl, h⟩ := hy
  let T := Set.range fun p i => (g (component p) i : ℤ)
  have : Fintype T := Fintype.ofFinite T
  have (c : T) : Module.Finite k (Tilting.WeylModule C k ζ (c : I → ℤ)) :=
    Export.finite_weylModule hC k ζ (hl c)
  let _ (c : T) := otherModule C ζ (Tilting.WeylModule.action C k ζ (c : I → ℤ))
  have (c : T) := isScalarTower_otherModule C ζ (Tilting.WeylModule.action C k ζ (c : I → ℤ))
  have hrep : (fun c : T => otherRep C ζ (Tilting.WeylModule C k ζ (c : I → ℤ))) =
      fun c : T => Tilting.WeylModule.action C k ζ (c : I → ℤ) :=
    funext fun c => otherRep_otherModule C ζ _
  have hV : ∀ c : T, Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ
      (Tilting.WeylModule C k ζ (c : I → ℤ)) := fun c => by
    rw [← isTypeOne_otherRep, otherRep_otherModule]
    exact Tilting.WeylModule.isTypeOne C k ζ c
  have h1 := (ColouredBraid.isColouredInvariant_iff (s := s) hd hV β
    (Set.rangeFactorization fun p i => (g (component p) i : ℤ)) y).2 (by rwa [hrep])
  have hD := C.isFiniteType_toOther hC
  have hs : s ^ C.toOther.weightDenominator = ζ := by
    obtain ⟨-, -, -, -, ⟨_, _, _, hR, _⟩, -⟩ := hx
    exact hR.1
  obtain ⟨z, hz⟩ := Canon.LusztigSpecialisation.exists_isColouredInvariant_weylModule
    (fun (c : T) i => ((c : I → ℤ) i).toNat) hD hs (Bridge.Braid.groupEquiv n β)
    (Set.rangeFactorization fun p i => (g (component p) i : ℤ)) h1.2.2.2.1
  rw [h1.eq_of_equiv hD (fun c : T => (nonempty_linearEquiv (c : I → ℤ) (hl c)).some) hz]
  refine Canon.LusztigSpecialisation.IsColouredInvariant.eq_of_rename
    (g := fun (c : T) i => ((c : I → ℤ) i).toNat) hD
    (fun j => ⟨fun i => (g j i : ℤ), ?_⟩) hx hz
  obtain ⟨p, rfl⟩ := hsurj j
  exact ⟨p, rfl⟩

/-- **The coloured invariants agree.**  A scalar is the number of the proofs for the closure of a
braid whose components carry Weyl modules exactly when it is the official coloured invariant. -/
theorem isColouredInvariant_iff (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i)
    (hsurj : Function.Surjective component)
    (hcol : ∀ p, component (Braid.BraidGroup.toPerm n β p) = component p) (x : k) :
    IsColouredInvariant C.toOther ζ s
        (fun j => LusztigSpecialisation.WeylModule C.toOther ζ (g j))
        (Bridge.Braid.groupEquiv n β) component x ↔
      Export.IsColouredBraidInvariant C ζ s β (fun p i => (g (component p) i : ℤ)) x := by
  constructor
  · intro hx
    have hC := (FurtherNotions.isFiniteType_toOther_iff C).1 hx.1
    have hs : s ^ C.formDenominator = ζ := by
      obtain ⟨-, -, -, -, ⟨_, _, _, hR, _⟩, -⟩ := id hx
      rw [← RMatrixRoot.weightDenominator_toOther hd]
      exact hR.1
    obtain ⟨y, hy⟩ := Export.exists_isColouredBraidInvariant_proved C hC ζ s hs
      (fun j i => (g j i : ℤ)) (fun _ _ => Int.natCast_nonneg _) β component hcol
    rwa [eq_of_isColouredBraidInvariant hd hsurj hx hy]
  · intro hy
    obtain ⟨hC, hl, hs, -⟩ := id hy
    obtain ⟨x, hx⟩ := Canon.LusztigSpecialisation.exists_isColouredInvariant_weylModule g
      (ζ := ζ) (s := s) (C.isFiniteType_toOther hC)
      (by rw [RMatrixRoot.weightDenominator_toOther hd, hs]) (Bridge.Braid.groupEquiv n β)
      component fun p => by rw [Braid.toPerm_groupEquiv, hcol]
    rwa [← eq_of_isColouredBraidInvariant hd hsurj hx hy]

end Value

section ColourValue

/-- A function of tuples of basis vectors is the restriction of a multilinear map. -/
theorem exists_multilinearMap {ι κ R M : Type} [Finite ι] [CommSemiring R] [AddCommMonoid M]
    [Module R M] (b : (κ →₀ R) ≃ₗ[R] M) (v : (ι → κ) → R) :
    ∃ F : MultilinearMap R (fun _ : ι => M) R,
      ∀ g : ι → κ, F (fun i => b (Finsupp.single (g i) 1)) = v g := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨(MultilinearMap.fromDFinsuppEquiv (fun _ : ι => κ) R
    (fun g => v g • MultilinearMap.mkPiAlgebra R ι R)).compLinearMap
      (fun _ => (b.symm ≪≫ₗ finsuppLequivDFinsupp R).toLinearMap), fun g => ?_⟩
  simp

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {J : Type} [Fintype J] {n : ℕ}
  {β : Braid.BraidGroup n} {component : Fin n → J}

/-- **The values of coloured links agree.**  The components of the closure of a braid are the cycles
of its permutation; the proofs name them by any finite type. -/
theorem isColourValue_iff (hC : C.IsFiniteType) (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i) (ζ : ℂˣ)
    (e : J ≃ Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)))
    (he : ∀ p, e (component p) = Quotient.mk _ p) (c : J → Canon.CartanDatum.Colour I ℂ) (x : ℂ) :
    C.toOther.IsColourValue ζ (Bridge.Braid.groupEquiv n β) component c x ↔
      IsColourValue C (C.toOther.quantumParameter ζ) (C.toOther.rMatrixRoot ζ) β
        (fun q => colourEquiv C ℂ (c (e.symm q))) x := by
  classical
  have hsurj : Function.Surjective component := fun j => by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (e j)
    exact ⟨p, e.injective ((he p).trans hp)⟩
  have hcyc : ∀ p q, component p = component q ↔
      (Braid.BraidGroup.toPerm n β).SameCycle p q := fun p q => by
    rw [← e.injective.eq_iff, he, he]
    exact Quotient.eq
  have hcol : ∀ p, component (Braid.BraidGroup.toPerm n β p) = component p := fun p =>
    (hcyc _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  have key : ∀ {x}, IsColourValue C (C.toOther.quantumParameter ζ) (C.toOther.rMatrixRoot ζ) β
        (fun q => colourEquiv C ℂ (c (e.symm q))) x →
      C.toOther.IsColourValue ζ (Bridge.Braid.groupEquiv n β) component c x := by
    rintro _ ⟨F, hF, rfl⟩
    let G := F.domDomCongr e.symm
    refine ⟨⟨hsurj, fun p q => by rw [Braid.toPerm_groupEquiv, hcyc]⟩,
      fun g => G fun j => moduleColour C ℂ (dominantEquiv C (g j)), fun g _ => ?_, ?_⟩
    · refine (isColouredInvariant_iff hd hsurj hcol _).2 ?_
      have h := hF fun q => dominantEquiv C (g (e.symm q))
      simp only [← he, e.symm_apply_apply] at h
      exact h
    · have hc : ∀ j, colourEquiv C ℂ (c j) =
          ∑ w ∈ (c j).support, c j w • moduleColour C ℂ (dominantEquiv C w) := fun j => by
        conv_lhs => rw [← (c j).sum_single]
        simp only [Finsupp.sum, map_sum, ← colourEquiv_single, ← map_smul, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      change G (fun j => colourEquiv C ℂ (c j)) = _
      simp_rw [hc]
      rw [G.map_sum_finset]
      exact Finset.sum_congr rfl fun g _ => G.map_smul_univ _ _
  refine ⟨fun hx => ?_, key⟩
  have hD := C.isFiniteType_toOther hC
  choose v hv using fun g : J → I → ℕ =>
    Canon.LusztigSpecialisation.exists_isColouredInvariant_weylModule g hD (hD.rMatrixRoot_pow ζ)
      (Bridge.Braid.groupEquiv n β) component fun p => by rw [Braid.toPerm_groupEquiv, hcol]
  obtain ⟨F, hF⟩ := exists_multilinearMap (colourEquiv C ℂ) v
  have hy : IsColourValue C (C.toOther.quantumParameter ζ) (C.toOther.rMatrixRoot ζ) β
      (fun q => colourEquiv C ℂ (c (e.symm q)))
        (F.domDomCongr e fun q => colourEquiv C ℂ (c (e.symm q))) := by
    refine ⟨F.domDomCongr e, fun μ => ?_, rfl⟩
    obtain ⟨g, rfl⟩ : ∃ g : J → I → ℕ, (fun q => dominantEquiv C (g (e.symm q))) = μ :=
      ⟨fun j => (dominantEquiv C).symm (μ (e j)), funext fun q => by simp⟩
    have h := (isColouredInvariant_iff hd hsurj hcol _).1 (hv g)
    simp only [← hF, colourEquiv_single] at h
    simp only [← he, e.symm_apply_apply, MultilinearMap.domDomCongr_apply]
    exact h
  obtain ⟨-, value, hv, rfl⟩ := hx
  obtain ⟨-, value', hv', h⟩ := key hy
  convert hy
  rw [h]
  exact Finset.sum_congr rfl fun g hg => congrArg _ ((hv g hg).unique hD (hv' g hg))

end ColourValue

end Published3.Links.LieColours
