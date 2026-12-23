import Canon.NumberTheory.GaloisRepresentation.Conductor
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Topology.Instances.ZMod

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace GaloisRepresentation.Sanity

/-- A trivially acting subgroup has invariants of codimension `0`. -/
lemma finrank_quot_invariants_eq_zero {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) (H : Subgroup G)
    (h : ∀ g ∈ H, ρ g = 1) :
    Module.finrank k (V ⧸ Representation.invariants (ρ.comp H.subtype)) = 0 := by
  have htop : Representation.invariants (ρ.comp H.subtype) = ⊤ :=
    eq_top_iff.2 fun v _ => (Representation.mem_invariants _ v).2 fun g => by
      show ρ g v = v
      rw [h g g.2, Module.End.one_apply]
  rw [htop]
  have := Submodule.finrank_quotient_add_finrank (⊤ : Submodule k V)
  rw [finrank_top] at this
  omega

/-- The sign representation of `ℤˣ = {±1}` on `ℚ`, `u • v = u v`. -/
def signRep : Representation ℚ ℤˣ ℚ :=
  Representation.ofDistribMulAction ℚ ℤˣ ℚ

/-- The tame filtration of `ℤˣ`: all of `ℤˣ` for `u ≤ 0`, trivial for `u > 0`. -/
def tameFiltration (u : ℝ) : Subgroup ℤˣ :=
  if u ≤ 0 then ⊤ else ⊥

/-- `ρ^{ℤˣ} = 0` for the sign character, so its codimension is `1`. -/
lemma finrank_quot_invariants_signRep_top :
    Module.finrank ℚ (ℚ ⧸ Representation.invariants (signRep.comp (⊤ : Subgroup ℤˣ).subtype)) =
      1 := by
  have hbot : Representation.invariants (signRep.comp (⊤ : Subgroup ℤˣ).subtype) = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    have h := (Representation.mem_invariants _ v).1 hv ⟨-1, Subgroup.mem_top _⟩
    change ((-1 : ℤˣ) • v) = v at h
    rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
    rw [Submodule.mem_bot]
    linarith
  rw [hbot]
  have := Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℚ ℚ)
  rw [finrank_bot, Module.finrank_self] at this
  omega

/-- The trivial subgroup has invariants of codimension `0`. -/
lemma finrank_quot_invariants_bot {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) :
    Module.finrank k (V ⧸ Representation.invariants (ρ.comp (⊥ : Subgroup G).subtype)) = 0 :=
  finrank_quot_invariants_eq_zero ρ ⊥ fun g hg => by rw [Subgroup.mem_bot.1 hg, map_one]

/-- The kernel of a mod `ℓ` representation is open (its image is finite). Catches a carrier
whose topology on `k` is not the discrete one (indiscrete, or an ambient instance), under which
continuity says nothing about the kernel.
Catalogue: nt-def-mod-galois-representation. -/
theorem ModGaloisRepresentation.isOpen_ker {k : Type*} [Field k] [Finite k] [TopologicalSpace k]
    [DiscreteTopology k] {d : ℕ} (ρ : ModGaloisRepresentation k d) :
    IsOpen ((ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin d) k).ker :
      Set Gal(AlgebraicClosure ℚ/ℚ)) := by
  rw [MonoidHom.coe_ker]
  exact ρ.continuous.isOpen_preimage _ (isOpen_discrete _)

/-- `GL_1(𝔽_2) = 1`: every one-dimensional mod `2` representation is trivial (`ZMod 2`
with Mathlib's discrete topology). Catches a carrier valued in matrices rather than invertible
matrices (where `0` would be a value).
Catalogue: nt-def-mod-galois-representation. -/
theorem ModGaloisRepresentation.apply_eq_one_of_zmod_two (ρ : ModGaloisRepresentation (ZMod 2) 1)
    (σ : Gal(AlgebraicClosure ℚ/ℚ)) : ρ σ = 1 := by
  have key : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
  have h : (ρ σ : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0 *
      ((ρ σ)⁻¹ : GL (Fin 1) (ZMod 2)) 0 0 = 1 := by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M 0 0) (Units.mul_inv (ρ σ))
    simpa [Matrix.mul_apply] using this
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Units.val_one, Matrix.one_apply_eq]
  exact key _ _ h

/-- The kernel of an Artin representation is closed. Catches a carrier that drops continuity
(plain homomorphisms `G_ℚ → GL_d(ℂ)`).
Catalogue: nt-def-artin-representation. -/
theorem ArtinRepresentation.isClosed_ker {d : ℕ} (ρ : ArtinRepresentation d) :
    IsClosed ((ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin d) ℂ).ker :
      Set Gal(AlgebraicClosure ℚ/ℚ)) := by
  rw [MonoidHom.coe_ker]
  exact isClosed_singleton.preimage ρ.continuous

/-- Degenerate case `d = 0`: there is at most one Artin representation of dimension `0`.
Catches a carrier carrying extra data beyond the homomorphism (a dimension-`0` object that is
not unique).
Catalogue: nt-def-artin-representation. -/
theorem ArtinRepresentation.subsingleton_zero : Subsingleton (ArtinRepresentation 0) :=
  ⟨fun _ _ => ContinuousMonoidHom.ext fun _ => Units.ext (Matrix.ext fun i _ => i.elim0)⟩

variable {k : Type*} [Field k] [TopologicalSpace k] {n : ℕ}

/-- `σ` acts on `kⁿ` by the matrix `ρ(σ)` on column vectors. Catches a module that forgets the
action, or acts by the transpose (row vectors) or the inverse.
Catalogue: nt-def-invariants-and-coinvariants-of-a-group-representation. -/
theorem toRepresentation_apply (ρ : GaloisRepresentation k n) (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (v : Fin n → k) : ρ.toRepresentation σ v = Matrix.mulVec (ρ σ : Matrix (Fin n) (Fin n) k) v :=
  rfl

/-- Degenerate case `H = 1`: every vector is invariant, `ρ^{1} = kⁿ`. Catches invariants that
ignore `H` (global invariants `ρ^{G_ℚ}`).
Catalogue: nt-def-invariants-and-coinvariants-of-a-group-representation. -/
theorem invariants_bot (ρ : GaloisRepresentation k n) : ρ.invariants ⊥ = ⊤ := by
  refine eq_top_iff.2 fun v _ => (Representation.mem_invariants _ v).2 fun ⟨g, hg⟩ => ?_
  rw [Subgroup.mem_bot] at hg
  subst hg
  show ρ.toRepresentation 1 v = v
  rw [map_one, Module.End.one_apply]

/-- Degenerate case `H = 1`: there are no coinvariant relations, `kⁿ → ρ_{1}` is injective.
Catches coinvariants that ignore `H` (global coinvariants `ρ_{G_ℚ}`).
Catalogue: nt-def-invariants-and-coinvariants-of-a-group-representation. -/
theorem coinvariants_mk_bot_injective (ρ : GaloisRepresentation k n) :
    Function.Injective
      (Representation.Coinvariants.mk _ : (Fin n → k) →ₗ[k] ρ.coinvariants ⊥) := by
  rw [← LinearMap.ker_eq_bot]
  show LinearMap.ker (Submodule.mkQ _) = ⊥
  rw [Submodule.ker_mkQ, Representation.Coinvariants.ker, Submodule.span_eq_bot]
  rintro _ ⟨⟨⟨g, hg⟩, v⟩, rfl⟩
  rw [Subgroup.mem_bot] at hg
  subst hg
  show ρ.toRepresentation 1 v - v = 0
  rw [map_one, Module.End.one_apply, sub_self]

/-- Characterisation: `v ∈ ρ^H` iff `ρ(h) v = v` for every `h ∈ H`. Catches invariants that admit
every vector (`ρ^H = kⁿ` for every `H`).
Catalogue: nt-def-invariants-and-coinvariants-of-a-group-representation. -/
theorem mem_invariants_iff (ρ : GaloisRepresentation k n) (H : Subgroup Gal(AlgebraicClosure ℚ/ℚ))
    (v : Fin n → k) :
    v ∈ ρ.invariants H ↔ ∀ h ∈ H, Matrix.mulVec (ρ h : Matrix (Fin n) (Fin n) k) v = v :=
  (Representation.mem_invariants _ v).trans ⟨fun hv h hh => hv ⟨h, hh⟩, fun hv h => hv h h.2⟩

/-- Relations: for `h ∈ H`, `ρ(h) v` and `v` have the same image in `ρ_H`. Catches coinvariants
with no relations (`ρ_H = kⁿ` for every `H`).
Catalogue: nt-def-invariants-and-coinvariants-of-a-group-representation. -/
theorem coinvariants_mk_apply_of_mem (ρ : GaloisRepresentation k n)
    {H : Subgroup Gal(AlgebraicClosure ℚ/ℚ)} {h : Gal(AlgebraicClosure ℚ/ℚ)} (hh : h ∈ H)
    (v : Fin n → k) :
    (Representation.Coinvariants.mk _ (ρ.toRepresentation h v) : ρ.coinvariants H) =
      Representation.Coinvariants.mk _ v :=
  Representation.Coinvariants.mk_self_apply (ρ.toRepresentation.comp H.subtype) ⟨h, hh⟩ v

variable {K : Type*} [Field K] [TopologicalSpace K] {d : ℕ} (O : ValuationSubring K)
  [Finite (IsLocalRing.ResidueField O)] [TopologicalSpace (IsLocalRing.ResidueField O)]
  [DiscreteTopology (IsLocalRing.ResidueField O)]

/-- Degenerate case: the trivial representation reduces to the trivial representation. Catches a
relation that is never satisfied (e.g. an integrality condition that cannot be met).
Catalogue: nt-def-residual-mod-representation. -/
theorem isResidualRepresentation_one :
    IsResidualRepresentation O (1 : GaloisRepresentation K d) 1 := by
  refine ⟨1, fun σ i j => ?_⟩
  by_cases hij : i = j
  · exact ⟨1, by simp [hij], by simp [hij]⟩
  · exact ⟨0, by simp [Matrix.one_apply_ne hij], by simp [Matrix.one_apply_ne hij]⟩

/-- Every residual representation of the trivial representation is trivial. Catches a relation
that drops the reduction condition (only integrality of a conjugate), which would accept every
`ρ̄` as residual.
Catalogue: nt-def-residual-mod-representation. -/
theorem IsResidualRepresentation.eq_one
    {ρbar : ModGaloisRepresentation (IsLocalRing.ResidueField O) d}
    (h : IsResidualRepresentation O (1 : GaloisRepresentation K d) ρbar)
    (σ : Gal(AlgebraicClosure ℚ/ℚ)) : ρbar σ = 1 := by
  obtain ⟨g, hg⟩ := h
  refine Units.ext (Matrix.ext fun i j => ?_)
  obtain ⟨x, hx, hres⟩ := hg σ i j
  simp only [ContinuousMonoidHom.coe_one, Pi.one_apply, mul_one, mul_inv_cancel,
    Units.val_one] at hx
  rw [← hres, Units.val_one]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq] at hx
    rw [show x = 1 from Subtype.ext hx, map_one, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij] at hx
    rw [show x = 0 from Subtype.ext hx, map_zero, Matrix.one_apply_ne hij]

/-- Characterisation: residual representations depend only on the `GL_d(K)`-conjugacy class of
`ρ`. Catches a relation that requires `ρ` itself to be integral in the given basis (no conjugation).
Catalogue: nt-def-residual-mod-representation. -/
theorem IsResidualRepresentation.of_conj {ρ ρ' : GaloisRepresentation K d}
    {ρbar : ModGaloisRepresentation (IsLocalRing.ResidueField O) d} (h : GL (Fin d) K)
    (hρ' : ∀ σ, ρ' σ = h * ρ σ * h⁻¹) (hres : IsResidualRepresentation O ρ ρbar) :
    IsResidualRepresentation O ρ' ρbar := by
  obtain ⟨g, hg⟩ := hres
  refine ⟨g * h⁻¹, fun σ i j => ?_⟩
  have : g * h⁻¹ * ρ' σ * (g * h⁻¹)⁻¹ = g * ρ σ * g⁻¹ := by
    rw [hρ']
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [this]
  exact hg σ i j

end GaloisRepresentation.Sanity

namespace Representation.Sanity

variable {k G : Type*} [Field k] [Group G]

/-- Degenerate case: the zero representation is its own semisimplification. Catches a relation
that is never satisfied (e.g. one demanding a nonempty composition series).
Catalogue: nt-def-semisimplification-of-a-representation. -/
theorem isJordanHolderSemisimplification_punit :
    (1 : Representation k G Unit).IsJordanHolderSemisimplification
      (1 : Representation k G Unit) := by
  have h1 : Subsingleton (1 : Representation k G Unit).asModule :=
    inferInstanceAs (Subsingleton Unit)
  have h2 : Subsingleton (Submodule (MonoidAlgebra k G) (1 : Representation k G Unit).asModule) :=
    (Submodule.subsingleton_iff _).2 h1
  have h3 : ComplementedLattice
      (Submodule (MonoidAlgebra k G) (1 : Representation k G Unit).asModule) :=
    Subsingleton.instComplementedLattice
  let s0 : CompositionSeries
      (Submodule (MonoidAlgebra k G) (1 : Representation k G Unit).asModule) :=
    RelSeries.singleton _ ⊥
  exact ⟨⟨⟩, s0, s0, _root_.Equiv.refl (Fin s0.length), rfl, h2.elim _ _, rfl, h2.elim _ _,
    fun i => i.elim0⟩

/-- Non-instance: the zero representation is not a semisimplification of the trivial line `k`;
they have different Jordan–Hölder factors. Catches a relation that drops the Jordan–Hölder
condition (any semisimple `σ` would do).
Catalogue: nt-def-semisimplification-of-a-representation. -/
theorem not_isJordanHolderSemisimplification_one_punit :
    ¬ (1 : Representation k G k).IsJordanHolderSemisimplification
      (1 : Representation k G Unit) := by
  rintro ⟨-, s, t, e, hs0, hs1, -, -, -⟩
  have hne : (⊥ : Submodule (MonoidAlgebra k G) (1 : Representation k G k).asModule) ≠ ⊤ := by
    intro h
    have hmem : (Representation.asModuleEquiv (1 : Representation k G k)).symm 1 ∈
        (⊥ : Submodule (MonoidAlgebra k G) (1 : Representation k G k).asModule) :=
      h ▸ Submodule.mem_top
    exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 ((Submodule.mem_bot _).1 hmem))
  have hlen : s.length ≠ 0 := by
    intro h0
    apply hne
    rw [← hs0, ← hs1]
    show s 0 = s (Fin.last _)
    congr 1
    ext
    simp [h0]
  have h1 : Subsingleton (1 : Representation k G Unit).asModule :=
    inferInstanceAs (Subsingleton Unit)
  have h2 : Subsingleton (Submodule (MonoidAlgebra k G) (1 : Representation k G Unit).asModule) :=
    (Submodule.subsingleton_iff _).2 h1
  exact (JordanHolderLattice.lt_of_isMaximal (t.step (e ⟨0, Nat.pos_of_ne_zero hlen⟩))).ne
    (h2.elim _ _)

/-- The unipotent representation `a ↦ [[1, a], [0, 1]]` of the additive group of `ℚ` on `ℚ²`. -/
def unipRep : Representation ℚ (Multiplicative ℚ) (ℚ × ℚ) where
  toFun a := LinearMap.id +
    Multiplicative.toAdd a • (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
  map_one' := LinearMap.ext fun v => Prod.ext (by simp) (by simp)
  map_mul' a b := LinearMap.ext fun v => Prod.ext (by simp; ring) (by simp)

/-- `unipRep a (x, y) = (x + a y, y)`. -/
lemma unipRep_apply (a : Multiplicative ℚ) (v : ℚ × ℚ) :
    unipRep a v = (v.1 + Multiplicative.toAdd a * v.2, v.2) :=
  Prod.ext (by simp [unipRep]) (by simp [unipRep])

/-- The line `ℚ × 0` is a subrepresentation of `unipRep` without a complement. -/
lemma not_isSemisimpleModule_unipRep :
    ¬ IsSemisimpleModule (MonoidAlgebra ℚ (Multiplicative ℚ)) unipRep.asModule := by
  intro h
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule unipRep).2 h
  let L : Subrepresentation unipRep := ⟨LinearMap.ker (LinearMap.snd ℚ ℚ ℚ), fun a v hv => by
    simpa [unipRep_apply] using hv⟩
  obtain ⟨C, hC⟩ := exists_isCompl L
  have hsup : L.toSubmodule ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.codisjoint.eq_top
  have hinf : L.toSubmodule ⊓ C.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hC.disjoint.eq_bot
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := ((0, 1) : ℚ × ℚ)))
  have hy2 : y.2 = 0 := hy
  have hz2 : z.2 = 1 := by simpa [hy2] using congrArg Prod.snd hyz
  have hw : unipRep (Multiplicative.ofAdd 1) z - z ∈ L.toSubmodule ⊓ C.toSubmodule :=
    ⟨show (unipRep _ z - z).2 = 0 by simp [unipRep_apply],
      C.toSubmodule.sub_mem (C.apply_mem_toSubmodule _ hz) hz⟩
  rw [hinf, Submodule.mem_bot, unipRep_apply] at hw
  simpa [hz2] using congrArg Prod.fst hw

/-- Non-instance: the non-semisimple unipotent representation is not its own semisimplification.
Catches a relation that drops the semisimplicity of `σ` (it would accept `(ρ, ρ)` for every
finite-length `ρ`, taking the same composition series twice).
Catalogue: nt-def-semisimplification-of-a-representation. -/
theorem not_isJordanHolderSemisimplification_unipRep_self :
    ¬ unipRep.IsJordanHolderSemisimplification unipRep :=
  fun h => not_isSemisimpleModule_unipRep h.1

open GaloisRepresentation.Sanity

/-- Degenerate case (unramified): along the trivial filtration the conductor exponent is `0`.
Catches an integrand that is not the codimension of the invariants (e.g. their dimension).
Catalogue: nt-def-artin-conductor-2. -/
theorem conductorExponent_bot {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) : ρ.conductorExponent (fun _ => ⊥) = 0 :=
  (lintegral_congr fun u => by simp only [finrank_quot_invariants_bot, Nat.cast_zero]).trans
    (lintegral_zero)

/-- Tame case: the sign character of `ℤˣ` with `ℤˣ` as inertia and trivial wild inertia has
conductor exponent `codim ρ^I = 1`. Catches an integral from `0` instead of `-1` (which forgets
the tame term `codim ρ^I`).
Catalogue: nt-def-artin-conductor-2. -/
theorem conductorExponent_signRep_tame : signRep.conductorExponent tameFiltration = 1 := by
  have h : ∀ u : ℝ, (Module.finrank ℚ
      (ℚ ⧸ Representation.invariants (signRep.comp (tameFiltration u).subtype)) : ℝ≥0∞) =
      (Set.Iic (0 : ℝ)).indicator 1 u := by
    intro u
    by_cases hu : u ≤ 0
    · rw [show tameFiltration u = ⊤ from if_pos hu, finrank_quot_invariants_signRep_top,
        Set.indicator_of_mem (Set.mem_Iic.2 hu), Pi.one_apply, Nat.cast_one]
    · rw [show tameFiltration u = ⊥ from if_neg hu, finrank_quot_invariants_bot,
        Set.indicator_of_notMem (fun h => hu (Set.mem_Iic.1 h)), Nat.cast_zero]
  rw [Representation.conductorExponent, lintegral_congr h,
    lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Set.inter_comm, Set.Ioi_inter_Iic, Real.volume_Ioc]
  norm_num

/-- Divergence is recorded: for the constant filtration `fun _ => ⊤` (the whole group at every
level), the sign representation has infinite conductor exponent. A Bochner integral would
instead return the junk value `0` on divergence.
Catalogue: nt-def-artin-conductor-2. -/
theorem conductorExponent_signRep_top : signRep.conductorExponent (fun _ => ⊤) = ⊤ := by
  rw [Representation.conductorExponent]
  simp only [finrank_quot_invariants_signRep_top, Nat.cast_one, setLIntegral_one,
    Real.volume_Ioi]

end Representation.Sanity

namespace GaloisRepresentation.Sanity

variable {k : Type*} [Field k] [TopologicalSpace k] {n : ℕ}

/-- `ρ(σ) = 1` makes `σ` act trivially on `kⁿ`. -/
lemma toRepresentation_eq_one {ρ : GaloisRepresentation k n} {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (h : ρ σ = 1) : ρ.toRepresentation σ = 1 :=
  LinearMap.ext fun v => by
    rw [toRepresentation_apply, h, Units.val_one, Matrix.one_mulVec, Module.End.one_apply]

omit [TopologicalSpace k] in
/-- For a trivial representation every subgroup has invariants of codimension `0`. -/
lemma finrank_quot_invariants_eq_zero_of_forall {G V : Type*} [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) (h : ∀ g, ρ g = 1)
    (H : Subgroup G) : Module.finrank k (V ⧸ Representation.invariants (ρ.comp H.subtype)) = 0 :=
  finrank_quot_invariants_eq_zero ρ H fun g _ => h g

/-- Degenerate case: the trivial representation has conductor `0` at every prime. Catches a
local conductor counting the dimension rather than the codimension of the invariants.
Catalogue: nt-def-artin-conductor-2. -/
theorem localConductor_one (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p) :
    (1 : GaloisRepresentation k n).localConductor p ι = 0 := by
  have h1 : ∀ σ, (1 : GaloisRepresentation k n).toRepresentation σ = 1 := fun σ =>
    toRepresentation_eq_one (by simp only [ContinuousMonoidHom.coe_one, Pi.one_apply])
  exact (lintegral_congr fun u => by
    simp only [finrank_quot_invariants_eq_zero_of_forall _ h1, Nat.cast_zero]).trans lintegral_zero

/-- Characterisation (unramified at `p`): a representation trivial on the decomposition group at
`ι` has conductor `0` at `p`. Catches a local conductor that uses global invariants `ρ^{G_ℚ}` (or
any subgroup not inside `G_p`) instead of the transported filtration `I_p^u`.
Catalogue: nt-def-artin-conductor-2. -/
theorem localConductor_eq_zero_of_decomposition (ρ : GaloisRepresentation k n) (p : ℕ)
    [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p)
    (h : ∀ σ ∈ Rat.galoisTransport ι (⊤ : Subgroup Gal(PadicAlgCl p/ℚ_[p])), ρ σ = 1) :
    ρ.localConductor p ι = 0 := by
  have hu : ∀ (u : ℝ) (σ : Gal(AlgebraicClosure ℚ/ℚ)), σ ∈ Rat.galoisTransport ι
      (InfiniteGalois.upperRamificationGroup ℤ_[p] ℚ_[p] (PadicAlgCl p) u) →
      ρ.toRepresentation σ = 1 := by
    rintro u σ ⟨τ, -, hτ⟩
    exact toRepresentation_eq_one (h σ ⟨τ, Subgroup.mem_top τ, hτ⟩)
  exact (lintegral_congr fun u => by
      simp only [finrank_quot_invariants_eq_zero _ _ (hu u), Nat.cast_zero]).trans lintegral_zero

/-- Degenerate case: the trivial representation has conductor `N = 1`. Catches a conductor that
sums the local factors (or otherwise gives `0` on the empty/trivial product).
Catalogue: nt-def-artin-conductor. -/
theorem conductor_one (S : Set ℕ) : (1 : GaloisRepresentation k n).conductor S = 1 := by
  simp only [GaloisRepresentation.conductor, localConductor_one, ENNReal.iSup_zero,
    ENNReal.zero_ne_top, if_false, ENNReal.toReal_zero, ENNReal.rpow_zero, finprod_one]

/-- Degenerate case: the conductor away from a set containing every prime is `1`. Catches a
conductor that ignores the excluded set `S` (product over all primes).
Catalogue: nt-def-artin-conductor. -/
theorem conductor_eq_one_of_forall_prime_mem (ρ : GaloisRepresentation k n) (S : Set ℕ)
    (hS : ∀ p, p.Prime → p ∈ S) : ρ.conductor S = 1 :=
  calc ρ.conductor S = ∏ᶠ _ : ℕ, (1 : ℝ≥0∞) := finprod_congr fun p =>
        haveI : IsEmpty (p.Prime ∧ p ∉ S) := ⟨fun h => h.2 (hS p h.1)⟩
        finprod_of_isEmpty _
    _ = 1 := finprod_one

/-- `N(ρ) = ∏ p^{m_p}` in hypothesis form: if `m_{p₀}(ρ) = m ≠ ∞` at every place above a
prime `p₀ ∉ S` and `m_p(ρ) = 0` at every other prime, then `N(ρ) = p₀^m`. Catches a conductor
whose factors are `m_p` rather than `p^{m_p}`, or that sends the factor at `p₀` to `1`.
Catalogue: nt-def-artin-conductor. -/
theorem conductor_eq_rpow_of_localConductor (ρ : GaloisRepresentation k n) (S : Set ℕ)
    (p₀ : ℕ) [Fact p₀.Prime] (hp₀ : p₀ ∉ S) {m : ℝ≥0∞} (hm : m ≠ ⊤)
    (h₀ : ∀ ι, ρ.localConductor p₀ ι = m)
    (h : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p), p ≠ p₀ →
      ρ.localConductor p ι = 0) :
    ρ.conductor S = (p₀ : ℝ≥0∞) ^ m.toReal := by
  classical
  have : Nonempty (AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p₀) := ⟨IsAlgClosed.lift⟩
  rw [GaloisRepresentation.conductor, finprod_eq_single _ p₀ fun p hp => ?_]
  · rw [finprod_eq_dif, dif_pos ⟨Fact.out, hp₀⟩]
    simp only [h₀, iSup_const, hm, if_false]
  · rw [finprod_eq_dif]
    by_cases hpS : p.Prime ∧ p ∉ S
    · have : Fact p.Prime := ⟨hpS.1⟩
      rw [dif_pos hpS]
      simp only [h p _ hp, ENNReal.iSup_zero, ENNReal.zero_ne_top, if_false,
        ENNReal.toReal_zero, ENNReal.rpow_zero]
    · rw [dif_neg hpS]

/-- A mod `ℓ` representation over a generic finite field `k` (discrete topology) with the
module's API: the trivial one has conductor `N = 1` away from `ℓ = ringChar k`. Catches a carrier
that fixes its own topology on `k`, under which `conductor` does not elaborate on it.
Catalogue: nt-def-mod-galois-representation. -/
theorem ModGaloisRepresentation.conductor_one [Finite k] [DiscreteTopology k] {d : ℕ} :
    (1 : ModGaloisRepresentation k d).conductor {ringChar k} = 1 :=
  GaloisRepresentation.Sanity.conductor_one _

end GaloisRepresentation.Sanity

end
