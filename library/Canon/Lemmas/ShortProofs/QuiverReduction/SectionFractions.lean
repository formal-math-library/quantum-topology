/-
The sections of the sheaf of algebras on the basic open sets: fractions and the structure map.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentNormalise
import Canon.Lemmas.ShortProofs.QuiverReduction.CentralLocalization
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusSections

/-!
# Fractions and the structure map

Semi-invariant fractions are sections, and they multiply as fractions.  Quantum Frobenius gives the
structure map, with central values, as soon as it takes the ideal of the fibre into the moment ideal
and semi-invariants to semi-invariants.

## Main results

* `ShortProofs.QuiverReduction.exists_section`: semi-invariant fractions are sections.
* `ShortProofs.QuiverReduction.exists_isFrobeniusSectionsMap`: the structure map.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius

namespace ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}
  (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ}

/-- The semi-invariants of degree `N` of the quantum algebra, for the standard action. -/
abbrev quantumSemi (θ : Q.I₀ → ℤ) (N : ℕ) : Set (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  QuantumGlModuleAlgebra.semiInvariants
    (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ N

/-- The semi-invariants of degree `N` of the framed coordinate ring, for the natural action. -/
abbrev classicalSemi (ℓ : ℕ) (θ : Q.I₀ → ℤ) (N : ℕ) : Set (FramedCoordinateRing ℂ Q d) :=
  (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ N

/-- A semi-invariant of the quantum algebra normalises the moment ideal. -/
theorem mul_mem_of_semiInvariant {N : ℕ} {r : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hr : r ∈ quantumSemi hℓ hℓ1 hq ξ θ N) {z : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hz : z ∈ reductionIdeal q ξ) : z * r ∈ reductionIdeal q ξ :=
  mul_mem_reductionIdeal
    (fun v => ⟨(hr.2 v).1, fun p => (hr.2 v).2 p 1 one_ne_zero⟩) hz

section General

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z} {I : Ideal Z}
  {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d} {hFr : ∀ z b, Fr z * b = b * Fr z} {m : ℕ}
  {f : σ.semiInvariants I θ m} {s t : CentralSections hℓ hℓ1 hq ξ hFr f}

variable (hFr f) in
/-- **Every semi-invariant fraction is a section.** -/
theorem exists_section {k : ℕ} {r : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hr : r ∈ quantumSemi hℓ hℓ1 hq ξ θ (m * k)) :
    ∃ s : CentralSections hℓ hℓ1 hq ξ hFr f, s.IsFraction r k := by
  obtain ⟨ψ, hψ⟩ := exists_end (I := localizedIdeal (Fr f) (reductionIdeal q ξ))
    (x := frac _ r k) fun y hy =>
      mul_frac_mem_localizedIdeal (fun j hj => mul_mem_of_semiInvariant hℓ hℓ1 hq ξ hr hj) k hy
  exact ⟨(⟨MulOpposite.op ψ, Algebra.subset_adjoin ⟨k, r, hr, hψ⟩⟩ :
    fractionAlgebra hℓ hℓ1 hq ξ θ m (Fr f)), hψ⟩

/-- A section is determined by its value on the class of one. -/
theorem sections_ext
    (h : s.toEnd (Submodule.Quotient.mk 1) = t.toEnd (Submodule.Quotient.mk 1)) : s = t :=
  Subtype.ext (MulOpposite.unop_injective (end_ext h))

/-- The value of a product of sections is the product of the values. -/
theorem toEnd_mul {x y : CentralLocalization (Fr f)}
    (hs : s.toEnd (Submodule.Quotient.mk 1) = Submodule.Quotient.mk x)
    (ht : t.toEnd (Submodule.Quotient.mk 1) = Submodule.Quotient.mk y) :
    (s * t).toEnd (Submodule.Quotient.mk 1) = Submodule.Quotient.mk (x * y) := by
  change t.toEnd (s.toEnd _) = _
  rw [hs]
  exact (end_apply ht x).1

/-- The product of two fractions is the fraction of the products. -/
theorem isFraction_mul {r r' : DetLocalizedQuantumQuiverAlgebra q Q d} {k k' : ℕ}
    (hs : s.IsFraction r k) (ht : t.IsFraction r' k') : (s * t).IsFraction (r * r') (k + k') :=
  (toEnd_mul hℓ hℓ1 hq ξ hs ht).trans (congrArg Submodule.Quotient.mk (frac_mul _ r r' k k'))

end General

/-- Semi-invariant fractions are sections over the spectrum of the centre. -/
theorem exists_isFraction {m : ℕ} (f : classicalSemi (d := d) ξ ℓ θ m) {k : ℕ}
    {r : DetLocalizedQuantumQuiverAlgebra q Q d} (hr : r ∈ quantumSemi hℓ hℓ1 hq ξ θ (m * k)) :
    ∃ s : FrobeniusSections (d := d) hℓ hℓ1 hq ξ θ f, s.IsFraction r k :=
  exists_section hℓ hℓ1 hq ξ (frobeniusEmbedding_comm hℓ hℓ1 hq) f hr

variable (hcen : ∀ z, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ Subalgebra.center ℂ
    (DetLocalizedQuantumQuiverAlgebra q Q d))
  (hFr : ∀ M, ∀ z ∈ classicalSemi
      (d := d) ξ ℓ θ M, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ quantumSemi hℓ hℓ1 hq ξ θ M)

include hcen hFr in
/-- **The structure map.**  If quantum Frobenius takes the ideal of the fibre into the moment
ideal, the classical fractions act on the sections through central fractions. -/
theorem exists_isFrobeniusSectionsMap
    (hI : ∀ z ∈ reductionFibre (Q := Q)
        (d := d) ℓ ξ, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ) {m : ℕ}
    (f : classicalSemi (d := d) ξ ℓ θ m) :
    ∃ φ : (FramedCoordinateRing.action Q d).sections
        (reductionFibre ℓ ξ) θ f →ₐ[ℂ] FrobeniusSections (d := d) hℓ hℓ1 hq ξ θ f,
      IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ ∧ ∀ s r, φ.toRingHom s * r = r * φ.toRingHom s := by
  set a := frobeniusImage hℓ hℓ1 hq ξ θ f
  set J := reductionIdeal (Q := Q) (d := d) q ξ
  set fbar := Ideal.Quotient.mk (reductionFibre ℓ ξ) (f : FramedCoordinateRing ℂ Q d)
  let E := (Module.End (CentralLocalization a) (CentralLocalization a ⧸ localizedIdeal a J))ᵐᵒᵖ
  have hz : ∀ z x, x * frobeniusEmbedding Q d hℓ hℓ1 hq z = frobeniusEmbedding Q d hℓ hℓ1 hq z * x
      := fun z => Subalgebra.mem_center_iff.1 (hcen z)
  have hone : ∀ w, ∀ y ∈ localizedIdeal a J, (∀ x, Commute w x) → y * w ∈ localizedIdeal a J :=
    fun w y hy hw => by rw [← (hw y).eq]; exact Ideal.mul_mem_left _ _ hy
  choose op hop using fun z => exists_end (I := localizedIdeal a J) (x := frac a
      (frobeniusEmbedding Q d hℓ hℓ1 hq z) 0)
    fun y hy => hone _ y hy (commute_frac a (hz z) 0)
  obtain ⟨inv, hinv⟩ := exists_end (I := localizedIdeal a J) (x := invLoc a)
    fun y hy => hone _ y hy (commute_invLoc a)
  have hcentre : ∀ {ψ : Module.End (CentralLocalization a) _} {w}, (∀ x, Commute w x) →
      ψ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk w →
      MulOpposite.op ψ ∈ Subalgebra.center ℂ E := fun {ψ w} hw hψ => by
    refine Subalgebra.mem_center_iff.2 fun χ => MulOpposite.unop_injective (end_ext ?_)
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (χ.unop (Submodule.Quotient.mk 1))
    change ψ (χ.unop _) = χ.unop (ψ _)
    rw [← hy, hψ, (end_apply hψ y).1, (end_apply hy.symm w).1, (hw y).eq]
  let G : FramedCoordinateRing ℂ Q d →ₐ[ℂ] Subalgebra.center ℂ E :=
    { toFun := fun z => ⟨MulOpposite.op (op z), hcentre (commute_frac a (hz z) 0) (hop z)⟩
      map_one' := Subtype.ext (MulOpposite.unop_injective (end_ext ((hop 1).trans (by
        rw [map_one, frac_one_zero]; rfl))))
      map_zero' := Subtype.ext (MulOpposite.unop_injective (end_ext ((hop 0).trans (by
        rw [map_zero, frac_zero, map_zero]; rfl))))
      map_add' := fun x y => Subtype.ext (MulOpposite.unop_injective (end_ext ((hop _).trans (by
        change _ = op x _ + op y _
        rw [hop, hop, map_add, frac_zero, frac_zero, frac_zero, map_add]; rfl))))
      map_mul' := fun x y => Subtype.ext (MulOpposite.unop_injective (end_ext ((hop _).trans (by
        change _ = op y (op x _)
        rw [hop x, (end_apply (hop y) _).1, map_mul, frac_mul]))))
      commutes' := fun z => Subtype.ext (MulOpposite.unop_injective (end_ext ((hop _).trans (by
        change _ = Submodule.Quotient.mk (z • (1 : CentralLocalization a))
        rw [AlgHom.commutes, frac_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one])))) }
  have hG : ∀ z, (G z : E).unop (Submodule.Quotient.mk 1) =
      Submodule.Quotient.mk (frac a (frobeniusEmbedding Q d hℓ hℓ1 hq z) 0) := hop
  let GI := Ideal.Quotient.liftₐ (reductionFibre ℓ ξ) G fun z hzI =>
    Subtype.ext (MulOpposite.unop_injective (end_ext ((hG z).trans (by
      rw [frac_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 (toLoc_mem_localizedIdeal a (hI z hzI))))))
  let u : Subalgebra.center ℂ E := ⟨MulOpposite.op inv, hcentre (commute_invLoc a) hinv⟩
  have hfu : GI fbar * u = 1 := Subtype.ext (MulOpposite.unop_injective (end_ext (by
    change inv (op (f : FramedCoordinateRing ℂ Q d) _) = _
    rw [hop, (end_apply hinv _).1, frac_zero]
    exact congrArg Submodule.Quotient.mk (toLoc_mul_invLoc a))))
  have hlift : ∀ y : Submonoid.powers fbar, IsUnit (GI y) := by
    rintro ⟨_, k, rfl⟩
    simpa using (IsUnit.of_mul_eq_one _ hfu).pow k
  let ψ : Localization.Away fbar →ₐ[ℂ] E :=
    (Subalgebra.center ℂ E).val.comp (IsLocalization.liftAlgHom hlift)
  have hψ : ∀ y, ψ (algebraMap _ (Localization.Away fbar) y) = (GI y : E) :=
    fun y => congrArg Subtype.val (IsLocalization.lift_eq _ _)
  have hval : ∀ (w : Localization.Away fbar) (k : ℕ) (r : FramedCoordinateRing ℂ Q d),
      w * algebraMap _ _ fbar ^ k = algebraMap _ _ (Ideal.Quotient.mk (reductionFibre ℓ ξ) r) →
      (ψ w).unop (Submodule.Quotient.mk 1) = fractionClass a J
          (frobeniusEmbedding Q d hℓ hℓ1 hq r) k := by
    intro w k r e
    have e' : ψ w = (G r : E) * (u : E) ^ k := by
      have h1 : ψ w * (GI fbar : E) ^ k = (G r : E) := by
        rw [← hψ, ← map_pow, ← map_mul, e, hψ]; rfl
      rw [← h1, mul_assoc, ← Commute.mul_pow
        ((Subalgebra.mem_center_iff.1 (GI fbar).2 (u : E)).symm)]
      rw [show ((GI fbar : E) * (u : E)) = 1 from congrArg Subtype.val hfu, one_pow, mul_one]
    have hu : ∀ j, ((u : E) ^ j).unop (Submodule.Quotient.mk 1) =
        Submodule.Quotient.mk (invLoc a ^ j) := fun j => by
      induction j with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ j ih =>
        rw [pow_succ]
        change inv _ = _
        rw [ih, (end_apply hinv _).1, pow_succ]
    rw [e']
    change ((u : E) ^ k).unop ((G r : E).unop _) = _
    rw [hG, (end_apply (hu k) _).1, frac_zero, ← frac_eq]
    rfl
  have hmem : ∀ z : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f,
      ψ z ∈ frobeniusFractions hℓ hℓ1 hq ξ θ f := by
    intro z
    refine Algebra.adjoin_le (S := (frobeniusFractions hℓ hℓ1 hq ξ θ f).comap ψ) ?_ z.2
    rintro w ⟨k, r, hr, e⟩
    exact Algebra.subset_adjoin ⟨k, frobeniusEmbedding Q d hℓ hℓ1 hq r, hFr _ r hr, hval w k r e⟩
  refine ⟨(ψ.comp ((FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f).val
    ).codRestrict _ hmem, fun k r z _ e => hval _ k r e, fun s r => Subtype.ext ?_⟩
  exact (Subalgebra.mem_center_iff.1 ((IsLocalization.liftAlgHom hlift) s.1).2 (r.1 : E)).symm

end ShortProofs.QuiverReduction

end
