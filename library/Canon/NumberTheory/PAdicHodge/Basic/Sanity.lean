import Canon.AlgebraicGeometry.Morphisms.Etale
import Canon.NumberTheory.PAdicHodge.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.ZMod
import Mathlib.Topology.Algebra.Module.FiniteDimension

open IsLocalRing
open scoped NNReal

namespace PAdicFieldData

variable (p : ℕ) [Fact p.Prime]

/-- Any two ring maps `ℤ_p → 𝔽_p` agree (both kernels are the maximal ideal). -/
theorem padicInt_ringHom_ext (f g : ℤ_[p] →+* ZMod p) : f = g :=
  ZMod.ringHom_eq_of_ker_eq f g <| by
    rw [eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f (ZMod.ringHom_surjective f)),
      eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g (ZMod.ringHom_surjective g))]

/-- `W(𝔽_p) ≅ ℤ_p → 𝔽_p` is `x ↦ x_0`. -/
theorem toZMod_toPadicInt (y : WittVector p (ZMod p)) :
    PadicInt.toZMod (WittVector.toPadicInt p y) = y.coeff 0 := by
  have h := congrArg (fun f : ℤ_[p] →+* ZMod p => f (WittVector.toPadicInt p y))
    (padicInt_ringHom_ext p PadicInt.toZMod
      ((WittVector.constantCoeff : WittVector p (ZMod p) →+* ZMod p).comp
        (WittVector.fromPadicInt p)))
  have h2 : WittVector.fromPadicInt p (WittVector.toPadicInt p y) = y :=
    WittVector.fromPadicInt_comp_toPadicInt_ext p y
  simp only [RingHom.comp_apply] at h
  rw [h, h2]
  rfl

/-- The standing data of `ℚ_p`: `𝒪_K = ℤ_p`, `k = 𝔽_p`, and `W(k) → 𝒪_K` the comparison
isomorphism `W(𝔽_p) ≅ ℤ_p` (Mathlib's `WittVector.toPadicInt`). -/
noncomputable def padicInt : PAdicFieldData p ℤ_[p] where
  isAdicComplete := inferInstance
  charZero := inferInstance
  charP_residueField :=
    charP_of_injective_ringHom (f := (PadicInt.residueField (p := p)).symm.toRingHom)
      (PadicInt.residueField (p := p)).symm.injective p
  perfectField := by
    have : Finite (ResidueField ℤ_[p]) :=
      Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
    exact PerfectField.ofFinite
  witt := (WittVector.toPadicInt p).comp (WittVector.map (PadicInt.residueField (p := p)).toRingHom)
  residue_witt x := by
    apply (PadicInt.residueField (p := p)).injective
    have h := toZMod_toPadicInt p (WittVector.map (PadicInt.residueField (p := p)).toRingHom x)
    rw [PadicInt.toZMod_eq_residueField_comp_residue, WittVector.map_coeff] at h
    exact h

/-- The standing data of `ℚ_3` (Fontaine–Ouyang §3.5.1, `K = ℚ_p`): `𝒪_K = ℤ_3`, `k = 𝔽_3`, and
`W(𝔽_3) → ℤ_3` the comparison isomorphism; every parameter concrete.
Catalogue: nt-con-standing-p-adic-field-data-o-k-k-w-k-k-0-e-k-frobenius. -/
noncomputable def padicIntThree : PAdicFieldData 3 ℤ_[3] := padicInt 3

/-- Characterisation: `W(k) → 𝒪_K → k` sends the Teichmüller lift `[x]` to `x`.
Catalogue: nt-con-standing-p-adic-field-data-o-k-k-w-k-k-0-e-k-frobenius. -/
theorem residue_witt_teichmuller {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (D : PAdicFieldData p O) (x : ResidueField O) :
    residue O (D.witt (WittVector.teichmuller p x)) = x := by
  rw [D.residue_witt, WittVector.teichmuller_coeff_zero]

/-- Non-instance: the equal-characteristic field `𝔽_p((t))`, with `𝒪 = 𝔽_p[[t]]`, carries no
standing `p`-adic field data.
Catalogue: nt-con-standing-p-adic-field-data-o-k-k-w-k-k-0-e-k-frobenius. -/
theorem isEmpty_powerSeries : IsEmpty (PAdicFieldData p (PowerSeries (ZMod p))) := by
  refine ⟨fun D => ?_⟩
  have := D.charZero
  have := charP_of_injective_ringHom (algebraMap (ZMod p) (PowerSeries (ZMod p))).injective p
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    (CharP.cast_eq_zero (PowerSeries (ZMod p)) p)

/-- `ℚ_p` is absolutely unramified: its maximal unramified subfield `K_0` is `ℚ_p`.
Catalogue: nt-con-standing-p-adic-field-data-o-k-k-w-k-k-0-e-k-frobenius. -/
theorem baseField_padicInt : (padicInt p).baseField ℚ_[p] = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℤ_[p] z
  have hsurj : Function.Surjective (padicInt p).witt :=
    (WittVector.equiv p).surjective.comp
      (WittVector.map_surjective _ (PadicInt.residueField (p := p)).surjective)
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a', rfl⟩) (Subfield.subset_closure ⟨b', rfl⟩)

end PAdicFieldData

namespace AddValuation

variable {C : Type*} [Field C] (v : AddValuation C (WithTop ℝ))

/-- Characterisation: `O_L = {x ∈ L | v(x) ≥ 0}`.
Catalogue: nt-not-valuation-ring-maximal-ideal-residue-field-and-completion-of. -/
theorem mem_valuationSubringOf_iff (L : Subfield C) (x : L) :
    x ∈ v.valuationSubringOf L ↔ 0 ≤ v (x : C) := by
  change (v.comap L.subtype).expNeg x ≤ 1 ↔ 0 ≤ v (x : C)
  rw [AddValuation.expNeg_apply]
  change (if h : v (x : C) = ⊤ then (0 : ℝ≥0) else (Real.exp (-(v (x : C)).untop h)).toNNReal) ≤ 1
    ↔ 0 ≤ v (x : C)
  generalize v (x : C) = r
  induction r using WithTop.recTopCoe with
  | top => simp
  | coe r => simp [Real.toNNReal_le_one, Real.exp_le_one_iff]

/-- Characterisation: `m_L = {x ∈ O_L | v(x) > 0}`.
Catalogue: nt-not-valuation-ring-maximal-ideal-residue-field-and-completion-of. -/
theorem mem_maximalIdeal_valuationSubringOf_iff (L : Subfield C) (x : v.valuationSubringOf L) :
    x ∈ maximalIdeal (v.valuationSubringOf L) ↔ 0 < v ((x : L) : C) := by
  rw [ValuationSubring.valuation_lt_one_iff]
  change ((v.comap L.subtype).expNeg.valuationSubring).valuation (x : L) < 1 ↔ _
  rw [← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one,
    AddValuation.expNeg_apply]
  change (if h : v ((x : L) : C) = ⊤ then (0 : ℝ≥0)
    else (Real.exp (-(v ((x : L) : C)).untop h)).toNNReal) < 1 ↔ 0 < v ((x : L) : C)
  generalize v ((x : L) : C) = r
  induction r using WithTop.recTopCoe with
  | top => simp
  | coe r => simp [Real.toNNReal_lt_one, Real.exp_lt_one_iff]

end AddValuation

namespace IsLocalRing

/-- `id : A → A` is a local homomorphism. -/
instance (A : Type*) [CommRing A] : IsLocalHom (algebraMap A A) := isLocalHom_id A

/-- A field extension with surjective structure map is separable. -/
theorem isSeparable_of_surjective_algebraMap {F E : Type*} [Field F] [Field E] {_ : Algebra F E}
    (hs : Function.Surjective (algebraMap F E)) : Algebra.IsSeparable F E :=
  ⟨fun x => by obtain ⟨y, rfl⟩ := hs x; exact isSeparable_algebraMap y⟩

/-- Every local ring is a (trivial) unramified extension of itself.
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedExtension_self (A : Type*) [CommRing A] [IsLocalRing A] :
    IsUnramifiedExtension A A := by
  refine ⟨Ideal.map_id _, isSeparable_of_surjective_algebraMap fun y => ?_⟩
  obtain ⟨a, rfl⟩ := residue_surjective y
  exact ⟨residue A a, rfl⟩

/-- Characterisation: if `p` generates the maximal ideal of `A`, as in the source, then an extension
`B` is unramified exactly when `p` generates the maximal ideal of `B` and the residue extension is
separable.
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedExtension_iff_span {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] {p : ℕ}
    (h : maximalIdeal A = Ideal.span {(p : A)}) :
    IsUnramifiedExtension A B ↔ maximalIdeal B = Ideal.span {(p : B)} ∧
      Algebra.IsSeparable (ResidueField A) (ResidueField B) := by
  have e : (maximalIdeal A).map (algebraMap A B) = Ideal.span {(p : B)} := by
    rw [h, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨fun u => ⟨u.map_maximalIdeal ▸ e, u.isSeparable⟩, fun u => ⟨e.trans u.1.symm, u.2⟩⟩

/-- Agreement: for a local extension essentially of finite type this is Mathlib's notion of a
formally unramified algebra.
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedExtension_iff_formallyUnramified {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.EssFiniteType A B] :
    IsUnramifiedExtension A B ↔ Algebra.FormallyUnramified A B :=
  Iff.trans ⟨fun u => ⟨u.isSeparable, u.map_maximalIdeal⟩, fun u => ⟨u.2, u.1⟩⟩
    Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.symm

/-- Agreement with unramified local homomorphisms, whose residue extension is finite.
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedLocalHom_iff {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] :
    Algebra.IsUnramifiedLocalHom A B ↔
      IsUnramifiedExtension A B ∧ Module.Finite (ResidueField A) (ResidueField B) :=
  ⟨fun u => ⟨⟨u.1, u.3⟩, u.2⟩, fun u => ⟨u.1.1, u.2, u.1.2⟩⟩

/-- Agreement with unramified extensions of discrete valuation rings, defined by uniformisers.
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedExtension_iff_uniformiser {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] :
    IsDiscreteValuationRing.IsUnramifiedExtension A B ↔ IsUnramifiedExtension A B := by
  have e {ϖ : A} (h : Irreducible ϖ) :
      (maximalIdeal A).map (algebraMap A B) = Ideal.span {algebraMap A B ϖ} := by
    rw [h.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible A
  exact ⟨fun u => ⟨(e h).trans (u.1 ϖ h), u.2⟩, fun u => ⟨fun _ h' => (e h').symm.trans u.1, u.2⟩⟩

/-- Non-instance: `𝔽_p → 𝔽_p[[t]]` is not unramified: `0` does not generate `(t)`.
Catalogue: nt-def-unramified-extension-2. -/
theorem not_isUnramifiedExtension_powerSeries (p : ℕ) [Fact p.Prime] :
    ¬ IsUnramifiedExtension (ZMod p) (PowerSeries (ZMod p)) := by
  intro h
  have hX : (PowerSeries.X : PowerSeries (ZMod p)) ∈ maximalIdeal (PowerSeries (ZMod p)) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  rw [← h.map_maximalIdeal, maximalIdeal_eq_bot, Ideal.map_bot, Ideal.mem_bot] at hX
  exact PowerSeries.X_ne_zero hX

end IsLocalRing

namespace Subfield

variable (A K Ks C : Type*) [CommRing A] [Field K] [Field Ks] [Algebra A K] [Algebra K Ks]
  [Algebra A Ks] [IsScalarTower A K Ks] [Field C] [Algebra Ks C] [TopologicalSpace C]
  [IsTopologicalDivisionRing C]

/-- Characterisation: `P` is closed in `C` (it is complete when `C` is).
Catalogue: nt-con-completion-of-the-maximal-unramified-extension. -/
theorem isClosed_completedMaxUnramified : IsClosed (completedMaxUnramified A K Ks C : Set C) :=
  isClosed_topologicalClosure _

/-- Characterisation: `K^{ur} ⊆ P`.
Catalogue: nt-con-completion-of-the-maximal-unramified-extension. -/
theorem map_maxUnramified_le_completedMaxUnramified :
    (IntermediateField.maxUnramified A K Ks).toSubfield.map (algebraMap Ks C) ≤
      completedMaxUnramified A K Ks C :=
  le_topologicalClosure _

/-- Characterisation: `P` is the smallest closed subfield of `C` containing `K^{ur}`.
Catalogue: nt-con-completion-of-the-maximal-unramified-extension. -/
theorem completedMaxUnramified_le {L : Subfield C} (hL : IsClosed (L : Set C))
    (h : (IntermediateField.maxUnramified A K Ks).toSubfield.map (algebraMap Ks C) ≤ L) :
    completedMaxUnramified A K Ks C ≤ L :=
  topologicalClosure_minimal _ h hL

/-- Characterisation: every finite subextension `L ⊆ Ks` of `K` with `𝒪_L` formally unramified
over `A` lies in `P` (fails when `K^{ur}` is replaced by `K`).
Catalogue: nt-con-completion-of-the-maximal-unramified-extension. -/
theorem map_le_completedMaxUnramified (L : IntermediateField K Ks) [FiniteDimensional K L]
    [Algebra.FormallyUnramified A (integralClosure A L)] :
    L.toSubfield.map (algebraMap Ks C) ≤ completedMaxUnramified A K Ks C :=
  le_trans (Set.image_mono (f := algebraMap Ks C)
    (le_iSup₂_of_le L ‹_› (le_iSup_of_le ‹_› le_rfl) :
      L ≤ IntermediateField.maxUnramified A K Ks)) (le_topologicalClosure _)

/-- Characterisation: `P` lies in the closure of any subextension `M ⊆ Ks` of `K` containing
every finite subextension with `𝒪_L` formally unramified over `A` (fails when `K^{ur}` is replaced
by `Ks`).
Catalogue: nt-con-completion-of-the-maximal-unramified-extension. -/
theorem completedMaxUnramified_le_topologicalClosure (M : IntermediateField K Ks)
    (hM : ∀ L : IntermediateField K Ks, FiniteDimensional K L →
      Algebra.FormallyUnramified A (integralClosure A L) → L ≤ M) :
    completedMaxUnramified A K Ks C ≤ (M.toSubfield.map (algebraMap Ks C)).topologicalClosure :=
  topologicalClosure_minimal _
    (le_trans (Set.image_mono (f := algebraMap Ks C)
      (iSup₂_le fun L h₁ => iSup_le fun h₂ => hM L h₁ h₂ :
        IntermediateField.maxUnramified A K Ks ≤ M)) (le_topologicalClosure _))
    (isClosed_topologicalClosure _)

end Subfield

namespace Field

/-- `ℂ` is an algebraic closure of `ℝ`. -/
instance : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩

/-- `K̄ = ℂ` itself, with its natural `Gal(ℂ/ℝ)`-action, as a `K̄`-representation of `G_ℝ`.
Catalogue: nt-def-k-representation-of-g-k. -/
noncomputable def complexGaloisRep : SemilinearGaloisRep ℝ ℂ ℂ where
  act := DistribMulAction.toAddMonoidEnd (absoluteGaloisGroupOf ℝ ℂ) ℂ
  finiteDimensional := inferInstance
  map_smul g a x := by
    change g (a * x) = g a * g x
    exact map_mul g a x
  continuous_act := continuous_prod_of_discrete_left.2 fun g =>
    g.toAlgHom.toLinearMap.continuous_of_finiteDimensional

/-- Degenerate: the zero space, with the trivial action, is a `K̄`-representation of `G_K`.
Catalogue: nt-def-k-representation-of-g-k. -/
theorem nonempty_semilinearGaloisRep_punit (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] [TopologicalSpace Ks] [IsTopologicalDivisionRing Ks] :
    Nonempty (SemilinearGaloisRep K Ks PUnit) :=
  ⟨{ act := 1
     finiteDimensional := inferInstance
     map_smul := fun _ _ _ => Subsingleton.elim _ _
     continuous_act := continuous_of_const fun _ _ => Subsingleton.elim _ _ }⟩

/-- Non-instance: the trivial action of `Gal(ℂ/ℝ)` on `ℂ` is not semilinear, so it is not a
`ℂ`-representation of `G_ℝ`.
Catalogue: nt-def-k-representation-of-g-k. -/
theorem act_ne_one (r : SemilinearGaloisRep ℝ ℂ ℂ) : r.act ≠ 1 := by
  intro h
  have h1 := r.map_smul Complex.conjAe Complex.I 1
  rw [h] at h1
  have h2 := congrArg Complex.im h1
  simp [Complex.conjAe_coe] at h2
  norm_num at h2

end Field

namespace PAdicHodgeSanity

/-- `ℤ` with the indiscrete topology. -/
def IndiscreteInt : Type := Multiplicative ℤ

instance : Group IndiscreteInt := inferInstanceAs (Group (Multiplicative ℤ))

instance : TopologicalSpace IndiscreteInt := ⊤

/-- The sign character `n ↦ (-1)^n` of `ℤ` on `𝔽_3`. -/
noncomputable def signRep : Rep (ZMod 3) IndiscreteInt :=
  Rep.of ((Algebra.lsmul (ZMod 3) (A := ZMod 3) (ZMod 3) (ZMod 3)).toRingHom.toMonoidHom.comp
    ((Units.coeHom (ZMod 3)).comp (zpowersHom (ZMod 3)ˣ (-1))) :
      Representation (ZMod 3) IndiscreteInt (ZMod 3))

/-- `signRep` sends the generator to `-1`. -/
theorem signRep_apply (v : ZMod 3) :
    signRep.ρ (Multiplicative.ofAdd (1 : ℤ) : IndiscreteInt) v = -v := by
  change (((-1 : (ZMod 3)ˣ) ^ (1 : ℤ) : (ZMod 3)ˣ) : ZMod 3) * v = -v
  simp

end PAdicHodgeSanity

open PAdicHodgeSanity

/-- Degenerate: the trivial one-dimensional representation of the discrete group `ℤ` is a mod `p`
representation.
Catalogue: nt-not-mod-p-galois-representation. -/
theorem exists_modPRep_trivial (p : ℕ) [Fact p.Prime] :
    ∃ V : ModPRep p (Multiplicative ℤ), V.obj = Rep.trivial (ZMod p) (Multiplicative ℤ) (ZMod p) :=
  ⟨⟨Rep.trivial (ZMod p) (Multiplicative ℤ) (ZMod p),
    inferInstanceAs (FiniteDimensional (ZMod p) (ZMod p)), by
      let _ : TopologicalSpace (ZMod p) := ⊥
      have : DiscreteTopology (ZMod p) := ⟨rfl⟩
      exact continuous_of_discreteTopology⟩, rfl⟩

/-- Non-instance: the sign character of `ℤ` on `𝔽_3`, for the indiscrete topology on `ℤ`, is not
continuous for the discrete topology on `𝔽_3`, so it is not a mod `3` representation.
Catalogue: nt-not-mod-p-galois-representation. -/
theorem signRep_not_modPRep (V : ModPRep 3 IndiscreteInt) : V.obj ≠ signRep := by
  obtain ⟨obj, -, hc⟩ := V
  intro (h : obj = signRep)
  subst h
  let _ : TopologicalSpace signRep := ⊥
  have : DiscreteTopology signRep := ⟨rfl⟩
  have hf : Continuous fun g : IndiscreteInt => signRep.ρ g (1 : ZMod 3) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have ho := hf.isOpen_preimage {(1 : ZMod 3)} (isOpen_discrete _)
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
  · have h1 : (1 : IndiscreteInt) ∈
        (fun g : IndiscreteInt => signRep.ρ g (1 : ZMod 3)) ⁻¹' {(1 : ZMod 3)} := by
      change signRep.ρ 1 (1 : ZMod 3) = (1 : ZMod 3)
      rw [map_one]
      rfl
    rw [h] at h1
    exact h1
  · have h1 : (Multiplicative.ofAdd (1 : ℤ) : IndiscreteInt) ∈
        (fun g : IndiscreteInt => signRep.ρ g (1 : ZMod 3)) ⁻¹' {(1 : ZMod 3)} := h ▸ Set.mem_univ _
    have h2 : signRep.ρ (Multiplicative.ofAdd (1 : ℤ) : IndiscreteInt) (1 : ZMod 3) =
        (1 : ZMod 3) := h1
    rw [signRep_apply] at h2
    exact (by decide : ((-1 : ZMod 3) = 1) → False) h2

namespace Field

variable {K Ks Kvs : Type*} (Kv : Type*) [Field K] [Field Ks] [Field Kv] [Field Kvs]
  [Algebra K Ks] [Algebra K Kv] [Algebra Kv Kvs] [Algebra K Kvs] [IsScalarTower K Kv Kvs]
  [IsSepClosure K Ks] [IsSepClosure Kv Kvs]

/-- Characterisation: the image `g` of `τ` satisfies `σ ∘ g = τ ∘ σ` (`g = σ⁻¹ τ σ`).
Catalogue: nt-con-embedding-the-local-galois-group-into-the-global-one. -/
theorem localToGlobalGalois_apply (σ : Ks →ₐ[K] Kvs) (τ : absoluteGaloisGroupOf Kv Kvs) (x : Ks) :
    σ (localToGlobalGalois Kv σ τ x) = τ (σ x) := by
  let _ : Algebra Ks Kvs := σ.toRingHom.toAlgebra
  have : IsScalarTower K Ks Kvs := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) Ks x

/-- Agreement: the image of `G_{K_v} → G_K` is the decomposition group `D_σ` of the embedding.
Catalogue: nt-con-embedding-the-local-galois-group-into-the-global-one. -/
theorem range_localToGlobalGalois (σ : Ks →ₐ[K] Kvs) :
    (localToGlobalGalois Kv σ).range = decompositionSubgroup Kv σ := by
  ext g
  rw [MonoidHom.mem_range, mem_decompositionSubgroup]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ, localToGlobalGalois_apply Kv σ τ⟩
  · rintro ⟨τ, h⟩
    exact ⟨τ, AlgEquiv.ext fun x =>
      (σ : Ks →+* Kvs).injective ((localToGlobalGalois_apply Kv σ τ x).trans (h x).symm)⟩

end Field

namespace IsLocalRing.UnramPrep

/-- The residue field `𝔽_9` of `W(𝔽_9)`. -/
abbrev F9 : Type := GaloisField 3 2

/-- The ring map `ℤ_3 ≅ W(𝔽_3) → W(𝔽_9)`. -/
noncomputable def padicToWitt : ℤ_[3] →+* WittVector 3 F9 :=
  (WittVector.map (algebraMap (ZMod 3) F9)).comp (WittVector.fromPadicInt 3)

/-- `W(𝔽_9)` as a `ℤ_3`-algebra. -/
noncomputable local instance algebraPadicIntWitt : Algebra ℤ_[3] (WittVector 3 F9) :=
  padicToWitt.toAlgebra

/-- `ℤ_3 → W(𝔽_9)` is a local homomorphism: nonunits `3b` go to nonunits `3 f(b)`. -/
instance isLocalHom_padicIntWitt : IsLocalHom (algebraMap ℤ_[3] (WittVector 3 F9)) := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have hm : a ∈ maximalIdeal ℤ_[3] := h
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
  obtain ⟨b, rfl⟩ := hm
  rw [map_mul, map_natCast] at ha
  exact (WittVector.irreducible 3 (k := F9)).not_isUnit (isUnit_of_mul_isUnit_right ha)

/-- `W(𝔽_9) → 𝔽_9`, `x ↦ x_0`, is surjective (Teichmüller lifts). -/
theorem constantCoeff_surjective :
    Function.Surjective (WittVector.constantCoeff : WittVector 3 F9 →+* F9) :=
  fun x => ⟨WittVector.teichmuller 3 x, WittVector.teichmuller_coeff_zero 3 x⟩

/-- The residue field of `W(𝔽_9)` is `𝔽_9`. -/
noncomputable def residueFieldEquiv : ResidueField (WittVector 3 F9) ≃+* F9 :=
  (Ideal.quotEquivOfEq (eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective _ constantCoeff_surjective))).symm.trans
    (RingHom.quotientKerEquivOfSurjective constantCoeff_surjective)

/-- The residue field of `W(𝔽_9)` is finite. -/
instance finite_residueFieldWitt : Finite (ResidueField (WittVector 3 F9)) :=
  Finite.of_equiv _ residueFieldEquiv.symm.toEquiv

/-- The residue field of `ℤ_3` is finite (it is `𝔽_3`). -/
instance finite_residueFieldPadicInt : Finite (ResidueField ℤ_[3]) :=
  Finite.of_equiv _ (PadicInt.residueField (p := 3)).symm.toEquiv

/-- The residue field of `W(𝔽_9)` has `9` elements. -/
theorem card_residueField_witt : Nat.card (ResidueField (WittVector 3 F9)) = 9 := by
  rw [Nat.card_congr residueFieldEquiv.toEquiv, GaloisField.card 3 2 (by norm_num)]
  norm_num

end IsLocalRing.UnramPrep

namespace IsLocalRing

attribute [local instance] UnramPrep.algebraPadicIntWitt

/-- The residue extension `𝔽_9/𝔽_3` of `ℤ_3 → W(𝔽_9)` is separable, like every extension
of finite fields. -/
theorem isSeparable_of_finite (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F]
    [Finite E] : Algebra.IsSeparable F E :=
  have : PerfectField F := PerfectField.ofFinite
  have : Module.Finite F E := Module.Finite.of_finite
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- The unramified quadratic extension `ℚ_9/ℚ_3`, on rings of integers `ℤ_3 → W(𝔽_9)`: `3` is a
uniformiser of `W(𝔽_9)` and the residue extension `𝔽_9/𝔽_3` is separable.
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedExtension_prepWitness :
    IsUnramifiedExtension ℤ_[3] (WittVector 3 UnramPrep.F9) :=
  (isUnramifiedExtension_iff_span PadicInt.maximalIdeal_eq_span_p).2
    ⟨(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible 3),
      isSeparable_of_finite _ _⟩

/-- Non-degeneracy of `isUnramifiedExtension_prepWitness`: the extension `ℤ_3 → W(𝔽_9)` is
unramified and proper, its residue field `𝔽_9` having `9` elements (that of `ℤ_3` has `3`).
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedExtension_prepWitness_card :
    IsUnramifiedExtension ℤ_[3] (WittVector 3 UnramPrep.F9) ∧
      Nat.card (ResidueField (WittVector 3 UnramPrep.F9)) = 9 :=
  ⟨isUnramifiedExtension_prepWitness, UnramPrep.card_residueField_witt⟩

end IsLocalRing

namespace IsLocalRing.SqrtPrep

attribute [local instance] UnramPrep.algebraPadicIntWitt

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] {ϖ : R}

/-- `a + b √ϖ` is a unit exactly when `a` is one, for `ϖ` in the maximal ideal. -/
theorem isUnit_iff_isUnit_re (h : ϖ ∈ maximalIdeal R) (z : QuadraticAlgebra R ϖ 0) :
    IsUnit z ↔ IsUnit z.re := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_def, ← not_iff_not,
    ← mem_nonunits_iff, ← mem_nonunits_iff, ← mem_maximalIdeal, ← mem_maximalIdeal]
  have h2 : ϖ * z.im * z.im ∈ maximalIdeal R :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)
  rw [zero_mul, zero_mul, add_zero, sub_eq_add_neg, Ideal.add_mem_iff_left _ (neg_mem h2)]
  exact ⟨fun hz => ((maximalIdeal.isMaximal R).isPrime.mem_or_mem hz).elim id id,
    fun hz => Ideal.mul_mem_left _ _ hz⟩

/-- `R[√ϖ]` is a local ring for `ϖ` in the maximal ideal of `R`. -/
theorem isLocalRing_sqrt (h : ϖ ∈ maximalIdeal R) : IsLocalRing (QuadraticAlgebra R ϖ 0) := by
  have : Nontrivial (QuadraticAlgebra R ϖ 0) :=
    ⟨0, 1, fun h0 => zero_ne_one (congrArg QuadraticAlgebra.re h0)⟩
  refine .of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, isUnit_iff_isUnit_re h, ← mem_nonunits_iff] at ha hb ⊢
  exact nonunits_add ha hb

/-- If `ϖ` generates the maximal ideal of `R`, then `√ϖ` generates that of `R[√ϖ]`. -/
theorem maximalIdeal_sqrt (h : maximalIdeal R = Ideal.span {ϖ})
    [IsLocalRing (QuadraticAlgebra R ϖ 0)] :
    maximalIdeal (QuadraticAlgebra R ϖ 0) = Ideal.span {QuadraticAlgebra.omega} := by
  have hϖ : ϖ ∈ maximalIdeal R := h ▸ Ideal.mem_span_singleton_self _
  ext z
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_re hϖ, ← mem_nonunits_iff,
    ← mem_maximalIdeal, h, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨z.im, a⟩, by ext <;> simp [← ha, mul_comm]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.im, by simp [mul_comm]⟩

/-- `R → R[√ϖ]` is a local homomorphism for `ϖ` in the maximal ideal of `R`. -/
theorem isLocalHom_sqrt (h : ϖ ∈ maximalIdeal R) :
    IsLocalHom (algebraMap R (QuadraticAlgebra R ϖ 0)) :=
  ⟨fun a ha => by simpa using (isUnit_iff_isUnit_re h _).1 ha⟩

/-- A ring map `f : R → S` induces `R[√ϖ] → S[√ϖ']` for `ϖ' = f(ϖ)`. -/
def mapSqrt (f : R →+* S) {ϖ' : S} (h : f ϖ = ϖ') :
    QuadraticAlgebra R ϖ 0 →+* QuadraticAlgebra S ϖ' 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp [h]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The residue field of `R[√ϖ]` is that of `R`. -/
theorem residueFieldMap_sqrt_bijective (h : maximalIdeal R = Ideal.span {ϖ})
    [IsLocalRing (QuadraticAlgebra R ϖ 0)] [IsLocalHom (algebraMap R (QuadraticAlgebra R ϖ 0))] :
    Function.Bijective (ResidueField.map (algebraMap R (QuadraticAlgebra R ϖ 0))) := by
  refine ⟨RingHom.injective _, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := residue_surjective y
  refine ⟨residue R z.re, ?_⟩
  rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    maximalIdeal_sqrt h, Ideal.mem_span_singleton']
  exact ⟨algebraMap R _ (-z.im), by ext <;> simp⟩

/-- `ℤ_p[√p]`, the ring of integers of the ramified extension `ℚ_p(√p)` of `ℚ_p`. -/
abbrev PadicSqrt (p : ℕ) [Fact p.Prime] : Type := QuadraticAlgebra ℤ_[p] (p : ℤ_[p]) 0

/-- `W(𝔽_9)[√3]`, the ring of integers of `ℚ_9(√3)`. -/
abbrev WittSqrt : Type := QuadraticAlgebra (WittVector 3 UnramPrep.F9) 3 0

/-- `p` lies in the maximal ideal of `ℤ_p`. -/
theorem natCast_mem_maximalIdeal_padicInt (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] :=
  PadicInt.maximalIdeal_eq_span_p (p := p) ▸ Ideal.mem_span_singleton_self _

instance (p : ℕ) [Fact p.Prime] : IsLocalRing (PadicSqrt p) :=
  isLocalRing_sqrt (natCast_mem_maximalIdeal_padicInt p)

instance (p : ℕ) [Fact p.Prime] : IsLocalHom (algebraMap ℤ_[p] (PadicSqrt p)) :=
  isLocalHom_sqrt (natCast_mem_maximalIdeal_padicInt p)

/-- `3` generates the maximal ideal of `W(𝔽_9)`. -/
theorem maximalIdeal_witt : maximalIdeal (WittVector 3 UnramPrep.F9) = Ideal.span {3} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible 3)

/-- `3` lies in the maximal ideal of `W(𝔽_9)`. -/
theorem three_mem_maximalIdeal_witt :
    (3 : WittVector 3 UnramPrep.F9) ∈ maximalIdeal (WittVector 3 UnramPrep.F9) :=
  maximalIdeal_witt ▸ Ideal.mem_span_singleton_self _

instance : IsLocalRing WittSqrt := isLocalRing_sqrt three_mem_maximalIdeal_witt

instance : IsLocalHom (algebraMap (WittVector 3 UnramPrep.F9) WittSqrt) :=
  isLocalHom_sqrt three_mem_maximalIdeal_witt

/-- `W(𝔽_9)[√3]` as an algebra over `ℤ_3[√3]`. -/
noncomputable local instance algebraPadicSqrtWittSqrt : Algebra (PadicSqrt 3) WittSqrt :=
  (mapSqrt UnramPrep.padicToWitt (map_natCast _ 3)).toAlgebra

instance : IsLocalHom (algebraMap (PadicSqrt 3) WittSqrt) :=
  ⟨fun z hz => (isUnit_iff_isUnit_re (natCast_mem_maximalIdeal_padicInt 3) z).2
    (isUnit_of_map_unit (algebraMap ℤ_[3] (WittVector 3 UnramPrep.F9)) _
      ((isUnit_iff_isUnit_re three_mem_maximalIdeal_witt _).1 hz))⟩

end IsLocalRing.SqrtPrep

namespace IsLocalRing

open SqrtPrep

attribute [local instance] algebraPadicSqrtWittSqrt

/-- Non-instance: `ℤ_p → ℤ_p[√p]` is ramified: `p` does not generate the maximal ideal `(√p)`,
although the residue field does not change.
Catalogue: nt-def-unramified-extension-2. -/
theorem not_isUnramifiedExtension_padicSqrt (p : ℕ) [Fact p.Prime] :
    ¬ IsUnramifiedExtension ℤ_[p] (PadicSqrt p) := by
  intro h
  have hω : (QuadraticAlgebra.omega : PadicSqrt p) ∈ maximalIdeal (PadicSqrt p) :=
    maximalIdeal_sqrt (PadicInt.maximalIdeal_eq_span_p (p := p)) ▸ Ideal.mem_span_singleton_self _
  rw [((isUnramifiedExtension_iff_span PadicInt.maximalIdeal_eq_span_p).1 h).1,
    Ideal.mem_span_singleton'] at hω
  obtain ⟨z, hz⟩ := hω
  have h1 := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_im] at h1
  exact natCast_mem_maximalIdeal_padicInt p (IsUnit.of_mul_eq_one_right _ (by simpa using h1))

/-- An unramified extension of a ramified ring: `ℤ_3[√3] → W(𝔽_9)[√3]`, with the uniformiser `√3`
of both rings and the residue extension `𝔽_9/𝔽_3`. The maximal ideals are not generated by `3`.
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedExtension_wittSqrt : IsUnramifiedExtension (PadicSqrt 3) WittSqrt := by
  have hR := residueFieldMap_sqrt_bijective (PadicInt.maximalIdeal_eq_span_p (p := 3))
  have hS := residueFieldMap_sqrt_bijective maximalIdeal_witt
  have : Finite (ResidueField (PadicSqrt 3)) := Finite.of_surjective _ hR.2
  have : Finite (ResidueField WittSqrt) := Finite.of_surjective _ hS.2
  refine ⟨?_, isSeparable_of_finite _ _⟩
  rw [maximalIdeal_sqrt (PadicInt.maximalIdeal_eq_span_p (p := 3)),
    maximalIdeal_sqrt maximalIdeal_witt, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun z : WittSqrt => Ideal.span {z}) <|
    QuadraticAlgebra.ext (map_zero UnramPrep.padicToWitt) (map_one UnramPrep.padicToWitt)

/-- The residue field of `W(𝔽_9)[√3]` has `9` elements.
Catalogue: nt-def-unramified-extension-2. -/
theorem card_residueField_wittSqrt : Nat.card (ResidueField WittSqrt) = 9 := by
  rw [← Nat.card_eq_of_bijective _ (residueFieldMap_sqrt_bijective maximalIdeal_witt),
    UnramPrep.card_residueField_witt]

/-- Characterisation: an extension of fields is unramified if it is separable and algebraic.
Catalogue: nt-def-unramified-extension-2. -/
theorem isUnramifiedExtension_field {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsLocalHom (algebraMap F E)] : IsUnramifiedExtension F E ↔ Algebra.IsSeparable F E := by
  have e := Algebra.IsSeparable.iff_of_equiv_equiv
    (RingEquiv.ofBijective (residue F) ⟨(residue F).injective, residue_surjective⟩)
    (RingEquiv.ofBijective (residue E) ⟨(residue E).injective, residue_surjective⟩)
    (he := show (algebraMap (ResidueField F) (ResidueField E)).comp (residue F) =
      (residue E).comp (algebraMap F E) from rfl)
  refine ⟨fun h => e.2 h.isSeparable, fun h => ⟨?_, e.1 h⟩⟩
  rw [maximalIdeal_eq_bot, maximalIdeal_eq_bot, Ideal.map_bot]

/-- Non-instance: `𝔽_2(t)` over itself through the Frobenius `x ↦ x ^ 2`, a purely inseparable
extension of degree `2`, is not unramified, although both maximal ideals are zero.
Catalogue: nt-def-unramified-extension-2. -/
theorem not_isUnramifiedExtension_frobenius :
    letI := (frobenius (RatFunc (ZMod 2)) 2).toAlgebra
    ¬ IsUnramifiedExtension (RatFunc (ZMod 2)) (RatFunc (ZMod 2)) := by
  let := (frobenius (RatFunc (ZMod 2)) 2).toAlgebra
  intro h
  have := isUnramifiedExtension_field.1 h
  have : IsPurelyInseparable (RatFunc (ZMod 2)) (RatFunc (ZMod 2)) :=
    (isPurelyInseparable_iff_pow_mem _ 2).2 fun x =>
      ⟨1, x, by rw [pow_one]; exact frobenius_def 2 x⟩
  obtain ⟨y, hy⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable
    (RatFunc (ZMod 2)) (RatFunc (ZMod 2)) RatFunc.X
  simp only [RingHom.algebraMap_toAlgebra, frobenius_def] at hy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact RatFunc.X_ne_zero hy.symm
  have hd := congrArg RatFunc.intDegree hy
  rw [pow_two, RatFunc.intDegree_mul hy0 hy0, RatFunc.intDegree_X] at hd
  omega

end IsLocalRing

namespace PAdicHodgeSanity

/-- Agreement (Fontaine–Ouyang §2.1.1, Definition 2.2 with `B = ℚ_p`, `p`-adic topology): a
`ℚ_p`-linear representation `V` of `Γ` is an object of `PadicRep p Γ` iff `V ≅ ℚ_p^d` for some
`d` and `Γ × ℚ_p^d → ℚ_p^d` is continuous for the product (`p`-adic) topology.
Catalogue: nt-not-p-adic-galois-representation. -/
theorem padicRep_agreement (p : ℕ) [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (V : Rep ℚ_[p] Γ) :
    (∃ W : PadicRep p Γ, W.obj = V) ↔ ∃ (d : ℕ) (e : V ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])),
      Continuous fun x : Γ × (Fin d → ℚ_[p]) => e (V.ρ x.1 (e.symm x.2)) := by
  let := moduleTopology ℚ_[p] V
  have : IsModuleTopology ℚ_[p] V := ⟨rfl⟩
  have : ContinuousAdd V := ModuleTopology.continuousAdd ℚ_[p] V
  have : ContinuousSMul ℚ_[p] V := ModuleTopology.continuousSMul ℚ_[p] V
  have hcont : ∀ {d : ℕ} (e : V ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])), Continuous e ∧ Continuous e.symm :=
    fun e => ⟨IsModuleTopology.continuous_of_linearMap e.toLinearMap,
      IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩
  constructor
  · rintro ⟨⟨W, hfd, hc⟩, rfl⟩
    let e := (Module.finBasis ℚ_[p] W).equivFun
    refine ⟨_, e, ?_⟩
    exact (hcont e).1.comp (hc.comp (continuous_fst.prodMk ((hcont e).2.comp continuous_snd)))
  · rintro ⟨d, e, hc⟩
    refine ⟨⟨V, LinearEquiv.finiteDimensional e.symm, ?_⟩, rfl⟩
    have h : (fun x : Γ × V => V.ρ x.1 x.2) = fun x => e.symm
        ((fun y : Γ × (Fin d → ℚ_[p]) => e (V.ρ y.1 (e.symm y.2))) (x.1, e x.2)) := by
      funext x
      simp
    change Continuous fun x : Γ × V => V.ρ x.1 x.2
    rw [h]
    exact (hcont e).2.comp (hc.comp (continuous_fst.prodMk ((hcont e).1.comp continuous_snd)))

end PAdicHodgeSanity

