import Canon.NumberTheory.PAdicHodge.FieldOfNorms
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

variable (p : ℕ) [Fact p.Prime] (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]

namespace cyclotomicCharacter

/-- `χ` on `G_K` is the arithmetic cyclotomic character: `g(ζ) = ζ^{χ(g) mod p^n}` for every
`ζ ∈ K̄` with `ζ^{p^n} = 1` (when `K̄` has all `p`-power roots of unity). -/
theorem galHom_spec [∀ i, HasEnoughRootsOfUnity Kbar (p ^ i)] (g : Gal(Kbar/K)) {n : ℕ}
    (t : Kbar) (ht : t ^ p ^ n = 1) :
    g t = t ^ ((galHom p K Kbar g).val.toZModPow n).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut Gal(Kbar/K) Kbar g) t ht

/-- An element of `G_K` with `χ(g) = 1` (i.e. in `H_K'`) is trivial in `Γ_K' = G_K/H_K'`. -/
theorem galQuot_mk_eq_one {g : Gal(Kbar/K)} (hg : galHom p K Kbar g = 1) :
    (g : galQuot p K Kbar) = 1 :=
  (QuotientGroup.eq_one_iff g).2 (MonoidHom.mem_ker.2 hg)

/-- An element with `χ(g) = 1 + p` (of infinite order in `ℤ_p^×`) is not in `Δ_K`. -/
theorem mk_not_mem_torsion {g : Gal(Kbar/K)} (hg : (galHom p K Kbar g : ℤ_[p]) = 1 + p) :
    (g : galQuot p K Kbar) ∉ torsion p K Kbar := by
  rw [torsion, Subgroup.mem_comap, CommGroup.mem_torsion, QuotientGroup.kerLift_mk]
  intro h
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h1 := congrArg Units.val hpow
  rw [Units.val_pow_eq_pow_val, hg, Units.val_one] at h1
  have h2 : (1 + p) ^ n = 1 := by exact_mod_cast h1
  have h3 : 1 < (1 + p) ^ n :=
    Nat.one_lt_pow hn.ne' (by have := (Fact.out : p.Prime).pos; omega)
  omega

/-- An element with `χ(g) = -1` (of order two in `ℤ_p^×`) is trivial in `Γ_K = Γ_K'/Δ_K`. -/
theorem rankOneQuot_mk_eq_one {g : Gal(Kbar/K)} (hg : galHom p K Kbar g = -1) :
    ((g : galQuot p K Kbar) : rankOneQuot p K Kbar) = 1 := by
  rw [QuotientGroup.eq_one_iff, torsion, Subgroup.mem_comap, CommGroup.mem_torsion,
    QuotientGroup.kerLift_mk, hg]
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [neg_one_sq]⟩

/-- The degenerate case: if `K̄` has no primitive `p`-th root of unity, `χ` is trivial on `G_K`
(Mathlib's convention for `cyclotomicCharacter` when `K̄` lacks `p`-power roots of unity). -/
theorem galHom_eq_one_of_not_exists_primitiveRoot (h : ¬∃ ζ : Kbar, IsPrimitiveRoot ζ p) :
    galHom p K Kbar = 1 := by
  have H : ¬∀ i : ℕ, ∃ ζ : Kbar, IsPrimitiveRoot ζ (p ^ i) := fun H => h (by simpa using H 1)
  ext g
  simp [galHom, cyclotomicCharacter, cyclotomicCharacter.toFun, dif_neg H]

/-- In the degenerate case (no primitive `p`-th root of unity in `K̄`), `Γ_K'` is trivial. -/
theorem subsingleton_galQuot_of_not_exists_primitiveRoot
    (h : ¬∃ ζ : Kbar, IsPrimitiveRoot ζ p) : Subsingleton (galQuot p K Kbar) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  exact QuotientGroup.eq.2 (MonoidHom.mem_ker.2 (by
    rw [galHom_eq_one_of_not_exists_primitiveRoot p K Kbar h, MonoidHom.one_apply]))

end cyclotomicCharacter

namespace IntermediateField

/-- An element of `G_K` with `χ(g) = -1` lies in `H_K = Gal(K̄/K^∞)`. -/
theorem mem_cyclotomicZpGal_of_eq_neg_one {g : Gal(Kbar/K)}
    (hg : cyclotomicCharacter.galHom p K Kbar g = -1) : g ∈ cyclotomicZpGal p K Kbar := by
  rw [cyclotomicZpGal, Subgroup.mem_comap, QuotientGroup.mk'_apply, cyclotomicCharacter.torsion,
    Subgroup.mem_comap, CommGroup.mem_torsion, QuotientGroup.kerLift_mk, hg]
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [neg_one_sq]⟩

/-- `H_K' = ker χ ⊆ H_K`, i.e. `K^∞ ⊆ K^cyc`. -/
theorem ker_le_cyclotomicZpGal :
    (cyclotomicCharacter.galHom p K Kbar).ker ≤ cyclotomicZpGal p K Kbar := fun g hg => by
  rw [cyclotomicZpGal, Subgroup.mem_comap, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff g).2 hg]
  exact Subgroup.one_mem _

/-- An element with `χ(g) = 1 + p` is not in `H_K`: `G_K/H_K = Γ_K` is not trivial. -/
theorem not_mem_cyclotomicZpGal {g : Gal(Kbar/K)}
    (hg : (cyclotomicCharacter.galHom p K Kbar g : ℤ_[p]) = 1 + p) :
    g ∉ cyclotomicZpGal p K Kbar := by
  rw [cyclotomicZpGal, Subgroup.mem_comap, QuotientGroup.mk'_apply]
  exact cyclotomicCharacter.mk_not_mem_torsion p K Kbar hg

/-- Every element of `K^∞` is fixed by each `g ∈ G_K` with `χ(g) = -1`. -/
theorem cyclotomicZpExtension_fixed {x : Kbar} (hx : x ∈ cyclotomicZpExtension p K Kbar)
    {g : Gal(Kbar/K)} (hg : cyclotomicCharacter.galHom p K Kbar g = -1) : g x = x := by
  rw [cyclotomicZpExtension, mem_fixedField_iff] at hx
  exact hx g (mem_cyclotomicZpGal_of_eq_neg_one p K Kbar hg)

end IntermediateField

namespace Subfield

variable {F : Type*} [Field F] [MulSemiringAction Gal(Kbar/K) F] (Es : Subfield F)

/-- Every element of `E_K' = (E^s)^{H_K'}` is fixed by each `h ∈ G_K` with `χ(h) = 1`. -/
theorem cyclotomicInvariants_smul {x : F} (hx : x ∈ Es.cyclotomicInvariants p K Kbar)
    {h : Gal(Kbar/K)} (hh : cyclotomicCharacter.galHom p K Kbar h = 1) : h • x = x :=
  (Subfield.mem_inf.1 hx).2 ⟨h, MonoidHom.mem_ker.2 hh⟩

/-- Every element of `E_K = (E^s)^{H_K}` is fixed by each `g ∈ G_K` with `χ(g) = -1`. -/
theorem zpInvariants_smul {x : F} (hx : x ∈ Es.zpInvariants p K Kbar) {g : Gal(Kbar/K)}
    (hg : cyclotomicCharacter.galHom p K Kbar g = -1) : g • x = x :=
  (Subfield.mem_inf.1 hx).2 ⟨g, IntermediateField.mem_cyclotomicZpGal_of_eq_neg_one p K Kbar hg⟩

/-- `E_K ⊆ E_K'`, as `E_K = (E_K')^{Δ_K}`. -/
theorem zpInvariants_le_cyclotomicInvariants :
    Es.zpInvariants p K Kbar ≤ Es.cyclotomicInvariants p K Kbar := fun _ hx =>
  Subfield.mem_inf.2 ⟨(Subfield.mem_inf.1 hx).1, fun h =>
    (Subfield.mem_inf.1 hx).2 ⟨h, IntermediateField.ker_le_cyclotomicZpGal p K Kbar h.2⟩⟩

/-- Every `p`-power root of unity of `K̄` lies in `E_K'` for `E^s = K̄` (when `K̄` has all
`p`-power roots of unity): `H_K' = ker χ` fixes `μ_{p^∞}`. -/
theorem mem_cyclotomicInvariants_of_pow_eq_one [∀ i, HasEnoughRootsOfUnity Kbar (p ^ i)]
    {n : ℕ} (t : Kbar) (ht : t ^ p ^ n = 1) :
    t ∈ (⊤ : Subfield Kbar).cyclotomicInvariants p K Kbar := by
  refine Subfield.mem_inf.2 ⟨Subfield.mem_top t, fun ⟨h, hh⟩ => ?_⟩
  change h t = t
  rw [cyclotomicCharacter.galHom_spec p K Kbar h t ht, MonoidHom.mem_ker.1 hh]
  rcases n with _ | n
  · rw [pow_zero, pow_one] at ht
    subst ht
    rw [one_pow]
  · have : Fact (1 < p ^ (n + 1)) :=
      ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
    simp only [Units.val_one, map_one, ZMod.val_one, pow_one]

/-- `(E_K')^{Δ_K} ⊆ E_K` ((4.6), right to left): an element of `E_K'` fixed by `H_K` is in `E_K`. -/
theorem mem_zpInvariants_of_mem_cyclotomicInvariants {x : F}
    (hx : x ∈ Es.cyclotomicInvariants p K Kbar)
    (hfix : ∀ g ∈ IntermediateField.cyclotomicZpGal p K Kbar, g • x = x) :
    x ∈ Es.zpInvariants p K Kbar :=
  Subfield.mem_inf.2 ⟨(Subfield.mem_inf.1 hx).1, fun ⟨g, hg⟩ => hfix g hg⟩

/-- Every element of `ℰ = (E^ur)^{H_K}` is fixed by `H_K`. -/
theorem unramifiedZpInvariants_smul (Eur : Subfield F) {x : F}
    (hx : x ∈ Eur.unramifiedZpInvariants p K Kbar) {h : Gal(Kbar/K)}
    (hh : h ∈ IntermediateField.cyclotomicZpGal p K Kbar) : h • x = x :=
  (Subfield.mem_inf.1 hx).2 ⟨h, hh⟩

/-- `ℰ ⊆ E^ur`. -/
theorem unramifiedZpInvariants_le (Eur : Subfield F) : Eur.unramifiedZpInvariants p K Kbar ≤ Eur :=
  fun _ hx => (Subfield.mem_inf.1 hx).1

/-- An element of `E^ur` fixed by all of `G_K` lies in `ℰ`. -/
theorem mem_unramifiedZpInvariants_of_fixed (Eur : Subfield F) {x : F} (hx : x ∈ Eur)
    (hfix : ∀ g : Gal(Kbar/K), g • x = x) : x ∈ Eur.unramifiedZpInvariants p K Kbar :=
  Subfield.mem_inf.2 ⟨hx, fun h => hfix h⟩

/-- Every element of `ℰ = (E^ur)^{H_K}` is fixed by each `g ∈ G_K` with `χ(g) = -1`. -/
theorem unramifiedZpInvariants_smul_of_eq_neg_one (Eur : Subfield F) {x : F}
    (hx : x ∈ Eur.unramifiedZpInvariants p K Kbar) {g : Gal(Kbar/K)}
    (hg : cyclotomicCharacter.galHom p K Kbar g = -1) : g • x = x :=
  unramifiedZpInvariants_smul p K Kbar Eur hx
    (IntermediateField.mem_cyclotomicZpGal_of_eq_neg_one p K Kbar hg)

/-- `ℰ = (E^ur)^{H_K} ⊆ (E^ur)^{H_K'}`, as `H_K' = ker χ ⊆ H_K`. -/
theorem unramifiedZpInvariants_le_cyclotomicInvariants (Eur : Subfield F) :
    Eur.unramifiedZpInvariants p K Kbar ≤ Eur.cyclotomicInvariants p K Kbar := fun _ hx =>
  Subfield.mem_inf.2 ⟨unramifiedZpInvariants_le p K Kbar Eur hx, fun h =>
    unramifiedZpInvariants_smul p K Kbar Eur hx
      (IntermediateField.ker_le_cyclotomicZpGal p K Kbar h.2)⟩

/-- `((E^ur)^{H_K'})^{Δ_K} ⊆ ℰ`: an element of `(E^ur)^{H_K'}` fixed by `H_K` lies in `ℰ`. -/
theorem mem_unramifiedZpInvariants_of_mem_cyclotomicInvariants (Eur : Subfield F) {x : F}
    (hx : x ∈ Eur.cyclotomicInvariants p K Kbar)
    (hfix : ∀ g ∈ IntermediateField.cyclotomicZpGal p K Kbar, g • x = x) :
    x ∈ Eur.unramifiedZpInvariants p K Kbar :=
  mem_zpInvariants_of_mem_cyclotomicInvariants p K Kbar Eur hx hfix

end Subfield

namespace WittVector

/-- The `G`-action on `W(F)` is coefficientwise: `(g • w)_n = g • w_n`. -/
theorem smul_coeff (G : Type*) [Monoid G] {F : Type*} [CommRing F] [MulSemiringAction G F]
    (g : G) (w : WittVector p F) (n : ℕ) : (g • w).coeff n = g • w.coeff n :=
  WittVector.map_coeff _ w n

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (πε : WittVector p R)

/-- `(1 - πε)⁻¹ = Σ_{n ≥ 0} πε^n` lies in `W[[πε]]` whenever `1 - πε` is invertible in `W(R)`. -/
theorem mem_powerSeriesSubring_of_mul_one_sub {x : WittVector p R} (hx : x * (1 - πε) = 1) :
    x ∈ powerSeriesSubring p (k := k) πε := by
  rw [powerSeriesSubring, Subring.mem_adicClosure]
  intro n
  refine ⟨∑ i ∈ Finset.range n, πε ^ i, Subring.sum_mem _ fun i _ =>
    Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))) i, ?_⟩
  have h := mul_neg_geom_sum πε n
  rw [show x - ∑ i ∈ Finset.range n, πε ^ i = πε ^ n * x by
    linear_combination (-x) * h + (∑ i ∈ Finset.range n, πε ^ i) * hx]
  exact (Ideal.span _ ^ n).mul_mem_right x
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) n)

/-- `(1 - p)⁻¹ = Σ_{n ≥ 0} p^n` lies in `O_ℰ0`: `O_ℰ0` is `p`-adically closed. -/
theorem mem_cohenSubring_of_mul_one_sub_p {F : Type*} [CommRing F] [Algebra R F]
    {x : WittVector p F} (hx : x * (1 - (p : WittVector p F)) = 1) :
    x ∈ cohenSubring p (k := k) (F := F) πε := by
  rw [cohenSubring, Subring.mem_adicClosure]
  intro n
  refine ⟨∑ i ∈ Finset.range n, (p : WittVector p F) ^ i, Subring.sum_mem _ fun i _ =>
    Subring.pow_mem _ (natCast_mem _ p) i, ?_⟩
  have h := mul_neg_geom_sum (p : WittVector p F) n
  rw [show x - ∑ i ∈ Finset.range n, (p : WittVector p F) ^ i = (p : WittVector p F) ^ n * x by
    linear_combination (-x) * h + (∑ i ∈ Finset.range n, (p : WittVector p F) ^ i) * hx]
  exact (Ideal.span _ ^ n).mul_mem_right x
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n)

/-- `πε` is invertible in `O_ℰ0` when it is invertible in `W(Fr R)`. -/
theorem exists_inv_mem_cohenSubring {F : Type*} [CommRing F] [Algebra R F]
    (hu : IsUnit (map (algebraMap R F) πε)) :
    ∃ y ∈ cohenSubring p (k := k) (F := F) πε, y * map (algebraMap R F) πε = 1 := by
  refine ⟨Ring.inverse (map (algebraMap R F) πε), ?_, Ring.inverse_mul_cancel _ hu⟩
  rw [cohenSubring, Subring.mem_adicClosure]
  exact fun n => ⟨_, Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _)),
    by rw [sub_self]; exact Ideal.zero_mem _⟩

/-- The junk value: if `πε` is not a unit of `W(Fr R)`, `Ring.inverse` adjoins `0`, so `O_ℰ0` is
the `p`-adic closure of the image of `W[[πε]]` alone (`πε` is not inverted). -/
theorem cohenSubring_eq_of_not_isUnit {F : Type*} [CommRing F] [Algebra R F]
    (hu : ¬IsUnit (map (algebraMap R F) πε)) :
    cohenSubring p (k := k) (F := F) πε =
      (Subring.closure (((powerSeriesSubring p (k := k) πε).map (map (algebraMap R F)) :
        Set _))).adicClosure (Ideal.span {(p : WittVector p F)}) := by
  rw [cohenSubring, Ring.inverse_non_unit _ hu,
    Set.union_eq_left.2 (Set.singleton_subset_iff.2 (Subring.zero_mem _))]

/-- `O_ℰ0 ⊆ ℰ0` inside `B̃`. -/
theorem algebraMap_mem_cohenField {F : Type*} [Field F] [CharP F p] [Algebra R F]
    {x : WittVector p F} (hx : x ∈ cohenSubring p (k := k) (F := F) πε) :
    algebraMap (WittVector p F) (BTilde p F) x ∈ cohenField p (k := k) (F := F) πε :=
  Subfield.subset_closure ⟨x, hx, rfl⟩

end WittVector

namespace BTilde

variable (F : Type*) [Field F] [CharP F p] [PerfectRing F p]

/-- `ϕ([a]) = [a^p]` on Teichmüller representatives in `B̃`. -/
theorem frobenius_teichmuller (a : F) :
    frobenius p F (algebraMap (WittVector p F) (BTilde p F) (WittVector.teichmuller p a)) =
      algebraMap (WittVector p F) (BTilde p F) (WittVector.teichmuller p (a ^ p)) := by
  rw [frobenius, WittVector.FractionRing.frobenius,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  rw [WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
    WittVector.map_teichmuller, frobenius_def]

omit [PerfectRing F p] in
/-- The action of `G` on `B̃` extends its action on `W(Fr R)`: `g • w = g(w)` for `w ∈ W(Fr R)`. -/
theorem smul_algebraMap (G : Type*) [Group G] [MulSemiringAction G F] (g : G)
    (w : WittVector p F) :
    g • algebraMap (WittVector p F) (BTilde p F) w =
      algebraMap (WittVector p F) (BTilde p F) (g • w) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (MulSemiringAction.toRingEquiv G (WittVector p F) g) w

/-- The Frobenius of `B̃` commutes with the Galois action: `ϕ(g a) = g ϕ(a)`. -/
theorem frobenius_smul (G : Type*) [Group G] [MulSemiringAction G F] (g : G) (x : BTilde p F) :
    frobenius p F (g • x) = g • frobenius p F x := by
  have key : ∀ w : WittVector p F, frobenius p F (g • algebraMap _ (BTilde p F) w) =
      g • frobenius p F (algebraMap _ (BTilde p F) w) := by
    intro w
    change frobenius p F (IsFractionRing.ringEquivOfRingEquiv
        (MulSemiringAction.toRingEquiv G (WittVector p F) g) (algebraMap _ (BTilde p F) w)) =
      IsFractionRing.ringEquivOfRingEquiv (MulSemiringAction.toRingEquiv G (WittVector p F) g)
        (frobenius p F (algebraMap _ (BTilde p F) w))
    simp only [frobenius, WittVector.FractionRing.frobenius,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    ext n
    change (WittVector.frobenius (g • w)).coeff n = (g • WittVector.frobenius w).coeff n
    rw [WittVector.coeff_frobenius_charP, WittVector.smul_coeff, WittVector.smul_coeff,
      WittVector.coeff_frobenius_charP, smul_pow']
  have hjk : (frobenius p F).toRingHom.comp (MulSemiringAction.toRingHom G (BTilde p F) g) =
      (MulSemiringAction.toRingHom G (BTilde p F) g).comp (frobenius p F).toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p F)) (RingHom.ext key)
  exact RingHom.congr_fun hjk x

end BTilde

namespace cyclotomicCharacter

/-- Regime record: when `K` has characteristic `0` and `K̄` is an algebraic closure of `K`, `χ` is
the arithmetic cyclotomic character, `g(ζ) = ζ^{χ(g) mod p^n}` for every `ζ ∈ K̄` with
`ζ^{p^n} = 1`, with no hypothesis on roots of unity left over. -/
theorem galHom_spec_of_isAlgClosure [CharZero K] [IsAlgClosure K Kbar] (g : Gal(Kbar/K))
    {n : ℕ} (t : Kbar) (ht : t ^ p ^ n = 1) :
    g t = t ^ ((galHom p K Kbar g).val.toZModPow n).val := by
  have : IsAlgClosed Kbar := IsAlgClosure.isAlgClosed K
  have : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  have : NeZero ((p : ℕ) : Kbar) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut Gal(Kbar/K) Kbar g) t ht

/-- `χ` is not trivial on `Gal(ℚ̄/ℚ)` at `p = 3`: some automorphism sends a primitive cube root
of unity `ω` to `ω²`, which `χ = 1` would forbid.
Catalogue: nt-def-the-torsion-subgroup-k-of-k-and-the-rank-one-quotient-k. -/
theorem galHom_three_rat_ne_one : galHom 3 ℚ (AlgebraicClosure ℚ) ≠ 1 := by
  intro h
  have hA : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert (inferInstance :
      @IsAlgClosure ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ (R := ℚ)) _)
    exact Subsingleton.elim _ _
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) 3
  have hω2 : IsPrimitiveRoot (ω ^ 2) 3 := hω.pow_of_coprime 2 (by norm_num)
  have hc : Polynomial.aeval ω (minpoly ℚ (ω ^ 2)) = 0 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hω2 (by norm_num),
      Polynomial.cyclotomic_eq_minpoly_rat hω (by norm_num)]
    exact minpoly.aeval ℚ ω
  obtain ⟨τ, hτ⟩ :=
    IntermediateField.exists_algHom_of_splits_of_aeval (normal_iff.mp inferInstance) hc
  let σ : Gal(AlgebraicClosure ℚ/ℚ) := AlgEquiv.ofBijective τ (τ.normal_bijective _ _ _)
  have hs := galHom_spec_of_isAlgClosure 3 ℚ (AlgebraicClosure ℚ) σ (n := 1) ω
    (by rw [pow_one]; exact hω.pow_eq_one)
  have : Fact (1 < 3 ^ 1) := ⟨by norm_num⟩
  rw [h] at hs
  simp only [MonoidHom.one_apply, Units.val_one, map_one, ZMod.val_one, pow_one] at hs
  have hs2 : ω ^ 2 = ω := by
    have hστ : σ (ω ^ 2) = ω := hτ
    rw [map_pow, hs] at hστ
    exact hστ
  apply hω.ne_one (by norm_num)
  have hm : ω * (ω - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hs2, sub_self]
  rcases mul_eq_zero.1 hm with h' | h'
  · exact absurd h' (hω.ne_zero (by norm_num))
  · exact sub_eq_zero.1 h'

end cyclotomicCharacter

