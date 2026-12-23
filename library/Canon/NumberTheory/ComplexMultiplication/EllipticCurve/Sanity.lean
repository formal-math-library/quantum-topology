import Canon.NumberTheory.ComplexMultiplication.EllipticCurve
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.Countable
import Mathlib.NumberTheory.Real.Irrational

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open NumberField Complex
open scoped nonZeroDivisors

namespace ComplexMultiplicationSanity

private lemma pair_indep (τ : ℂ) (hτ : τ.im ≠ 0) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im] at hre him
  have ht : t = 0 := by
    rcases mul_eq_zero.1 (show t * τ.im = 0 by linarith) with h | h
    · exact h
    · exact absurd h hτ
  subst ht
  exact ⟨by linarith, rfl⟩

/-- The Gaussian lattice `ℤ + ℤi` as a period pair. -/
def gaussianPair : PeriodPair := ⟨1, I, pair_indep I (by simp)⟩

/-- The lattice `ℤ + ℤ(√2 + i)`, which has no complex multiplication. -/
def genericPair : PeriodPair := ⟨1, (√2 : ℂ) + I, pair_indep _ (by simp)⟩

private lemma mem_lattice_iff (L : PeriodPair) (x : ℂ) :
    x ∈ L.lattice ↔ ∃ a b : ℤ, (a : ℂ) * L.ω₁ + b * L.ω₂ = x := by
  simp only [PeriodPair.lattice, Submodule.mem_span_pair, zsmul_eq_mul]

/-- The generic lattice `ℤ + ℤ(√2 + i)` has `End(E) = ℤ`. -/
theorem multiplierRing_genericPair : genericPair.lattice.multiplierRing = ⊥ := by
  refine le_antisymm (fun α hα => ?_) bot_le
  obtain ⟨a, b, hab⟩ := (mem_lattice_iff _ _).1 (hα 1 ((mem_lattice_iff _ _).2 ⟨1, 0, by
    simp [genericPair]⟩))
  obtain ⟨c, d, hcd⟩ := (mem_lattice_iff _ _).1 (hα ((√2 : ℂ) + I) ((mem_lattice_iff _ _).2
    ⟨0, 1, by simp [genericPair]⟩))
  simp only [genericPair, mul_one] at hab hcd
  rw [← hab] at hcd
  have him := congrArg Complex.im hcd
  simp [Complex.mul_im, Complex.mul_re] at him
  have hb : b = 0 := by
    by_contra hb
    apply (Irrational.intCast_mul irrational_sqrt_two (m := 2 * b)
      (mul_ne_zero two_ne_zero hb)).ne_int (d - a)
    push_cast
    linarith
  subst hb
  exact Subring.mem_bot.2 ⟨a, by simpa using hab⟩

/-- The generic lattice has no complex multiplication by any `R`. -/
theorem not_hasComplexMultiplication_genericPair (R : Subring ℂ) :
    ¬ genericPair.HasComplexMultiplication R := fun h =>
  h.2 (h.1.symm.trans multiplierRing_genericPair)

/-- `i ∈ End(E(ℤ + ℤi))`. -/
theorem I_mem_multiplierRing_gaussianPair : I ∈ gaussianPair.lattice.multiplierRing := by
  intro x hx
  obtain ⟨a, b, rfl⟩ := (mem_lattice_iff _ _).1 hx
  refine (mem_lattice_iff _ _).2 ⟨-b, a, ?_⟩
  simp only [gaussianPair]
  push_cast
  linear_combination (-(b : ℂ)) * I_sq

/-- `E(ℤ + ℤi)` has complex multiplication (by its endomorphism ring, which contains `i`). -/
theorem hasComplexMultiplication_gaussianPair :
    gaussianPair.HasComplexMultiplication gaussianPair.lattice.multiplierRing := by
  refine ⟨rfl, fun h => ?_⟩
  have := I_mem_multiplierRing_gaussianPair
  rw [h] at this
  obtain ⟨n, hn⟩ := Subring.mem_bot.1 this
  simpa using congrArg Complex.im hn

/-- Degenerate: `End(E) = ℤ` is never complex multiplication. -/
theorem not_hasComplexMultiplication_bot (L : PeriodPair) : ¬ L.HasComplexMultiplication ⊥ :=
  fun h => h.2 rfl

/-- The class of `ℤ + ℤi` lies in `Ell(End(E(ℤ + ℤi)))`. -/
theorem gaussian_mem_cmCurveClasses :
    Quotient.mk _ gaussianPair.lattice ∈
      PeriodPair.cmCurveClasses gaussianPair.lattice.multiplierRing :=
  ⟨gaussianPair, hasComplexMultiplication_gaussianPair, rfl⟩

/-- Degenerate: `Ell(ℤ) = ∅`. -/
theorem cmCurveClasses_bot : PeriodPair.cmCurveClasses ⊥ = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨L, hL, _⟩ => not_hasComplexMultiplication_bot L hL

variable {k : Type*} [Field k]

/-- Non-instance: the trivial group has no complex multiplication by `ℤ` (`i(0) = i(1)`). -/
theorem not_nonempty_complexMultiplication_int_unit :
    ¬ Nonempty (ComplexMultiplication ℤ (𝟙_ (Over (Spec (.of k))))) := fun ⟨i⟩ =>
  zero_ne_one (i.injective (toUnit_unique (i.toFun 0) (i.toFun 1)))

/-- Degenerate: the trivial group has complex multiplication by the zero ring. -/
theorem nonempty_complexMultiplication_punit_unit :
    Nonempty (ComplexMultiplication PUnit (𝟙_ (Over (Spec (.of k))))) :=
  ⟨{ toFun := fun _ => 𝟙 _
     isMonHom := fun _ => inferInstance
     map_add := fun _ _ => toUnit_unique _ _
     map_mul := fun _ _ => (Category.comp_id _).symm
     map_one := rfl
     injective := fun _ _ _ => Subsingleton.elim _ _
     surjective := fun _ _ => ⟨0, toUnit_unique _ _⟩ }⟩

/-- Degenerate: the zero ring acting on the trivial group over `ℚ`. -/
def degenerateComplexMultiplication :
    ComplexMultiplication (k := ℚ) PUnit (𝟙_ (Over (Spec (.of ℚ)))) :=
  Classical.choice nonempty_complexMultiplication_punit_unit

section CM

open MonObj

variable {R : Type*} [CommRing R] {E : Over (Spec (.of k))} [GrpObj E] [IsCommMonObj E]
  (i : ComplexMultiplication R E)

private lemma toFun_zero : i.toFun 0 = 1 := by
  have h := i.map_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (a := i.toFun 0) (by rw [_root_.mul_one, ← h])

/-- `Ker(R) = 0`. -/
theorem ker_top (T : Over (Spec (.of k))) : i.ker ⊤ T = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have h := hx 1 Submodule.mem_top
  rw [i.map_one, Category.comp_id] at h
  exact h

/-- `Ker((0)) = E`. -/
theorem ker_bot (T : Over (Spec (.of k))) : i.ker ⊥ T = ⊤ := by
  refine le_antisymm le_top (fun x _ a ha => ?_)
  rw [(Submodule.mem_bot R).1 ha, toFun_zero]
  exact MonObj.comp_one x

/-- The `j`-th coordinate of `φ_𝔞 : E → 𝔞·E ⊆ Eⁿ` is `a_j`. -/
theorem idealIsogeny_coord {n : ℕ} (a : Fin n → R) (j : Fin n) :
    (i.idealIsogeny a).left ≫ (i.idealMap a).left.imageι ≫ (Pi.π _ j : _ ⟶ E).left =
      (i.toFun (a j)).left := by
  change (i.idealMap a).left.toImage ≫ _ ≫ _ = _
  rw [Scheme.Hom.toImage_imageι_assoc, ← Over.comp_left, ComplexMultiplication.idealMap,
    Pi.lift_π]

/-- For `𝔞 = (1) = R`, `φ_𝔞` is a section of the projection: `𝔞·E ≅ E`. -/
theorem idealIsogeny_one_coord :
    (i.idealIsogeny ![1]).left ≫ (i.idealMap ![1]).left.imageι ≫ (Pi.π _ 0 : _ ⟶ E).left =
      𝟙 _ := by
  rw [idealIsogeny_coord]
  simp [i.map_one]

/-- `φ_𝔞`, followed by an isomorphism `𝔞·E ≅ E'` onto a group for which it is a homomorphism, is
an `𝔞`-isogeny. -/
theorem isIdealIsogeny_idealIsogeny {n : ℕ} (a : Fin n → R) {E' : Over (Spec (.of k))}
    [GrpObj E'] (u : i.idealTwist a ≅ E') [IsMonHom (i.idealIsogeny a ≫ u.hom)] :
    i.IsIdealIsogeny (Ideal.span (Set.range a)) (i.idealIsogeny a ≫ u.hom) :=
  ⟨inferInstance, n, a, rfl, u, rfl⟩

/-- An `𝔞`-isogeny `ψ` kills `Ker(𝔞)`: `ψ ∘ x = 0` for every `T`-point `x ∈ Ker(𝔞)(T)`. -/
theorem comp_eq_one_of_mem_ker {𝔞 : Ideal R} {E' : Over (Spec (.of k))} [GrpObj E']
    {ψ : E ⟶ E'} (hψ : i.IsIdealIsogeny 𝔞 ψ) {T : Over (Spec (.of k))} {x : T ⟶ E}
    (hx : x ∈ i.ker 𝔞 T) : x ≫ ψ = 1 := by
  obtain ⟨hψ, n, a, ha, u, rfl⟩ := hψ
  have hmap : x ≫ i.idealMap a = (1 : T ⟶ E) ≫ i.idealMap a := by
    refine Pi.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, ComplexMultiplication.idealMap, Pi.lift_π]
    rw [hx (a j) (ha ▸ Ideal.subset_span ⟨j, rfl⟩), MonObj.one_comp]
  have key : x ≫ i.idealIsogeny a = (1 : T ⟶ E) ≫ i.idealIsogeny a := by
    refine Over.OverMorphism.ext ((cancel_mono (i.idealMap a).left.imageι).1 ?_)
    change (x.left ≫ (i.idealMap a).left.toImage) ≫ (i.idealMap a).left.imageι =
      ((1 : T ⟶ E).left ≫ (i.idealMap a).left.toImage) ≫ (i.idealMap a).left.imageι
    rw [Category.assoc, Category.assoc, Scheme.Hom.toImage_imageι, ← Over.comp_left,
      ← Over.comp_left, hmap]
  rw [← Category.assoc, key, Category.assoc, MonObj.one_comp]

/-- Degenerate: a `(0)`-isogeny is the zero map (`Ker((0)) = E` is killed). -/
theorem eq_one_of_isIdealIsogeny_bot {E' : Over (Spec (.of k))} [GrpObj E'] {ψ : E ⟶ E'}
    (hψ : i.IsIdealIsogeny ⊥ ψ) : ψ = 1 := by
  have h := comp_eq_one_of_mem_ker i hψ (x := 𝟙 E) (by rw [ker_bot i E]; trivial)
  rwa [Category.id_comp] at h

/-- Ideals in `Ell_k` of the zero ring: every curve with CM by the zero ring is trivial. -/
theorem cmCurveClasses_punit (x) (hx : x ∈ cmCurveClasses k PUnit) :
    ∃ E : CommGrp (Over (Spec (.of k))), Quotient.mk _ E = x ∧ 𝟙 E.X = 1 := by
  obtain ⟨E, hE, -, -, -, ⟨i⟩⟩ := hx
  refine ⟨E, hE, ?_⟩
  rw [← i.map_one, show (1 : PUnit) = 0 from rfl, toFun_zero]

/-- Transport of a CM structure along a ring isomorphism `R ≃+* R'`. -/
def cmOfRingEquiv {R' : Type*} [CommRing R'] (e : R ≃+* R') : ComplexMultiplication R' E where
  toFun r := i.toFun (e.symm r)
  isMonHom _ := i.isMonHom _
  map_add r s := by rw [e.symm.map_add]; exact i.map_add _ _
  map_mul r s := by rw [e.symm.map_mul]; exact i.map_mul _ _
  map_one := by rw [e.symm.map_one]; exact i.map_one
  injective := i.injective.comp e.symm.injective
  surjective α _ := by
    obtain ⟨r, hr⟩ := i.surjective α
    exact ⟨e r, by simpa using hr⟩

end CM

/-- `Ell_k(R)` depends on `R` only up to ring isomorphism. -/
theorem cmCurveClasses_congr {R R' : Type*} [CommRing R] [CommRing R'] (e : R ≃+* R') :
    cmCurveClasses k R = cmCurveClasses k R' := by
  ext x
  constructor
  · rintro ⟨E, h1, h2, h3, h4, ⟨i⟩⟩
    exact ⟨E, h1, h2, h3, h4, ⟨cmOfRingEquiv i e⟩⟩
  · rintro ⟨E, h1, h2, h3, h4, ⟨i⟩⟩
    exact ⟨E, h1, h2, h3, h4, ⟨cmOfRingEquiv i e.symm⟩⟩

/-- `N(R) = 1`. -/
theorem idealDegree_top (R : Type*) [CommRing R] :
    ComplexMultiplication.idealDegree (⊤ : Ideal R) = 1 :=
  Submodule.cardQuot_top R R

/-- `N(2ℤ) = 2`. -/
theorem idealDegree_two : ComplexMultiplication.idealDegree (Ideal.span {(2 : ℤ)}) = 2 := by
  simp [ComplexMultiplication.idealDegree, Submodule.cardQuot, Int.index_zmultiples]

private lemma G_four_eq_zero (L : PeriodPair) (ζ : ℂ) (hζ : ζ ∈ L.lattice.multiplierRing)
    (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) : L.G 4 = 0 := by
  have hζ2 := L.lattice.multiplierRing.pow_mem hζ 2
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨ζ * l, hζ _ l.2⟩
      invFun := fun l => ⟨ζ ^ 2 * l, hζ2 _ l.2⟩
      left_inv := fun l => Subtype.ext (by
        change ζ ^ 2 * (ζ * l) = l; rw [← mul_assoc, ← pow_succ, h3, one_mul])
      right_inv := fun l => Subtype.ext (by
        change ζ * (ζ ^ 2 * l) = l; rw [← mul_assoc, ← pow_succ', h3, one_mul]) }
  have h4 : ζ ^ 4 = ζ := by rw [pow_succ, h3, one_mul]
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at h3
  have key : L.G 4 = ζ⁻¹ * L.G 4 := by
    calc L.G 4 = ∑' l : L.lattice, (((e l : ℂ)) ^ 4)⁻¹ :=
          (e.tsum_eq (fun l : L.lattice => ((l : ℂ) ^ 4)⁻¹)).symm
      _ = ∑' l : L.lattice, ζ⁻¹ * ((l : ℂ) ^ 4)⁻¹ := by
          congr 1; funext l; change ((ζ * l) ^ 4)⁻¹ = _; rw [mul_pow, mul_inv, h4]
      _ = ζ⁻¹ * L.G 4 := tsum_mul_left
  have : (1 - ζ⁻¹) * L.G 4 = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
  refine (mul_eq_zero.1 this).resolve_left fun h => h1 ?_
  rw [sub_eq_zero, eq_comm, inv_eq_one] at h
  exact h

/-- `j = 0` for a lattice with an automorphism `ζ` of order `3` (e.g. `ℤ + ℤe^{2πi/3}`). -/
theorem jInvariant_eq_zero_of_cube_root (L : PeriodPair) (ζ : ℂ)
    (hζ : ζ ∈ L.lattice.multiplierRing) (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) :
    L.lattice.jInvariant = 0 := by
  have h : ∃ L' : PeriodPair, L'.lattice = L.lattice := ⟨L, rfl⟩
  rw [Submodule.jInvariant, dif_pos h]
  have hG := G_four_eq_zero h.choose ζ (by rw [h.choose_spec]; exact hζ) h3 h1
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    PeriodPair.weierstrassCurve, PeriodPair.g₂, hG]

/-- Degenerate: `j(0) = 0`, `0` not being a lattice. -/
theorem jInvariant_bot : (⊥ : Submodule ℤ ℂ).jInvariant = 0 := by
  rw [Submodule.jInvariant, dif_neg]
  rintro ⟨L, hL⟩
  have h := L.ω₁_mem_lattice
  rw [hL, Submodule.mem_bot] at h
  exact L.indep.ne_zero 0 (by simpa using h)

/-- Degenerate: `j` of the zero fractional ideal is `0`. -/
theorem fractionalIdeal_jInvariant_zero (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] :
    FractionalIdeal.jInvariant K 0 = 0 := by
  simp [FractionalIdeal.jInvariant, FractionalIdeal.complexLattice, jInvariant_bot]

/-- `complexLattice e 1` is the image of `A`: `x ∈ e(1)` iff `x = e(a)` for some `a ∈ A`. -/
theorem mem_complexLattice_one {A F : Type*} [CommRing A] [Field F] [Algebra A F]
    {S : Submonoid A} (e : F →+* ℂ) (x : ℂ) :
    x ∈ FractionalIdeal.complexLattice e (1 : FractionalIdeal S F) ↔
      ∃ a : A, e (algebraMap A F a) = x := by
  simp [FractionalIdeal.complexLattice, Submodule.mem_one]

private lemma G_congr {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n := by
  unfold PeriodPair.G
  rw [h]

private lemma jInvariant_lattice_eq (L : PeriodPair) :
    L.lattice.jInvariant = L.weierstrassCurve.c₄ ^ 3 / L.weierstrassCurve.Δ := by
  have h : ∃ L' : PeriodPair, L'.lattice = L.lattice := ⟨L, rfl⟩
  have hw : h.choose.weierstrassCurve = L.weierstrassCurve := by
    simp only [PeriodPair.weierstrassCurve, PeriodPair.g₂, PeriodPair.g₃,
      G_congr h.choose_spec]
  rw [Submodule.jInvariant, dif_pos h, hw]

private lemma jInvariant_lattice_eq_g (L : PeriodPair) :
    L.lattice.jInvariant = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  rw [jInvariant_lattice_eq]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, PeriodPair.weierstrassCurve]
  congr 1 <;> ring

/-- `j(Λ) = 1728` when `g₃(Λ) = 0 ≠ g₂(Λ)` (`c₄ = 12g₂`, `Δ = g₂³ - 27g₃²`). -/
theorem jInvariant_eq_1728_of_g₃_eq_zero (L : PeriodPair) (h3 : L.g₃ = 0) (h2 : L.g₂ ≠ 0) :
    L.lattice.jInvariant = 1728 := by
  rw [jInvariant_lattice_eq_g, h3, zero_pow two_ne_zero, mul_zero, sub_zero, mul_div_assoc,
    div_self (pow_ne_zero 3 h2), mul_one]

/-- `j(Λ)` is Mathlib's `WeierstrassCurve.j` of `E(Λ)` when that curve is elliptic. -/
theorem jInvariant_lattice (L : PeriodPair) [L.weierstrassCurve.IsElliptic] :
    L.lattice.jInvariant = L.weierstrassCurve.j := by
  rw [jInvariant_lattice_eq, WeierstrassCurve.j, Units.val_inv_eq_inv_val,
    WeierstrassCurve.coe_Δ', div_eq_mul_inv, mul_comm]

variable (K : Type*) [Field K] [Algebra K ℂ]

/-- `i ∈ K*`: `K*` contains the roots of unity. -/
theorem I_mem_kroneckerField : I ∈ kroneckerField K :=
  IntermediateField.subset_adjoin K _ (Or.inr ⟨4, by norm_num, I_pow_four⟩)

/-- `j(𝒪_K) ∈ K*` (the Hilbert class field lies in `K*`). -/
theorem jInvariant_ringOfIntegers_mem_kroneckerField :
    Submodule.jInvariant ((orderOfConductor K 1).toAddSubgroup.toIntSubmodule.map
      (algebraMap K ℂ).toAddMonoidHom.toIntLinearMap) ∈ kroneckerField K :=
  IntermediateField.subset_adjoin K _ (Or.inl ⟨1, one_pos, rfl⟩)

/-- Degenerate: `ℚ* = ℚ(μ_∞)`; the orders of `ℚ` lie in `ℝ`, are not lattices and have `j = 0`. -/
theorem kroneckerField_rat :
    kroneckerField ℚ = IntermediateField.adjoin ℚ {x : ℂ | ∃ n : ℕ, 0 < n ∧ x ^ n = 1} := by
  have hj : ∀ f : ℕ, Submodule.jInvariant ((orderOfConductor ℚ f).toAddSubgroup.toIntSubmodule.map
      (algebraMap ℚ ℂ).toAddMonoidHom.toIntLinearMap) = 0 := by
    intro f
    rw [Submodule.jInvariant, dif_neg]
    rintro ⟨L, hL⟩
    have real : ∀ z ∈ L.lattice, z.im = 0 := by
      intro z hz
      rw [hL] at hz
      obtain ⟨q, -, rfl⟩ := Submodule.mem_map.1 hz
      simp
    have h1 := real _ L.ω₁_mem_lattice
    have h2 := real _ L.ω₂_mem_lattice
    have h := LinearIndependent.pair_iff.1 L.indep L.ω₂.re (-L.ω₁.re) (by
      apply Complex.ext <;> simp [h1, h2]; ring)
    exact L.indep.ne_zero 0 (Complex.ext (by simpa using h.2) (by simpa using h1))
  refine le_antisymm ?_ (IntermediateField.adjoin.mono _ _ _ Set.subset_union_right)
  rw [kroneckerField, IntermediateField.adjoin_le_iff]
  rintro x (⟨f, -, rfl⟩ | hx)
  · rw [hj]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ hx

omit [Algebra K ℂ] in
/-- `K* ≠ ℂ`: `K*` is generated over the countable field `K` by countably many numbers. -/
theorem kroneckerField_ne_top (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] :
    kroneckerField K ≠ ⊤ := by
  intro htop
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  set s : Set ℂ := {x | ∃ f : ℕ, 0 < f ∧ x = Submodule.jInvariant
      ((orderOfConductor K f).toAddSubgroup.toIntSubmodule.map
        (algebraMap K ℂ).toAddMonoidHom.toIntLinearMap)} ∪ {x | ∃ n : ℕ, 0 < n ∧ x ^ n = 1}
  have hs : s.Countable := by
    refine Set.Countable.union ((Set.countable_range fun f : ℕ => Submodule.jInvariant
      ((orderOfConductor K f).toAddSubgroup.toIntSubmodule.map
        (algebraMap K ℂ).toAddMonoidHom.toIntLinearMap)).mono ?_) ?_
    · rintro x ⟨f, -, rfl⟩
      exact ⟨f, rfl⟩
    · refine (Set.countable_iUnion fun n : ℕ =>
        ((Polynomial.nthRoots n (1 : ℂ)).toFinset.countable_toSet)).mono ?_
      rintro x ⟨n, hn, hx⟩
      exact Set.mem_iUnion.2 ⟨n, by simpa [Polynomial.mem_nthRoots hn] using hx⟩
  have hle := IntermediateField.lift_cardinalMk_adjoin_le K s
  have hK : Cardinal.lift.{0} (Cardinal.mk K) ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0
  have hs' : Cardinal.lift (Cardinal.mk s) ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.2 (Cardinal.le_aleph0_iff_set_countable.2 hs)
  have hadj : ((IntermediateField.adjoin K s : IntermediateField K ℂ) : Set ℂ).Countable :=
    Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lift_le_aleph0.1
      (hle.trans (sup_le (sup_le hK hs') le_rfl)))
  refine not_countable_complex ?_
  have h : (kroneckerField K : Set ℂ) = Set.univ := by
    rw [htop, IntermediateField.coe_top]
  rw [← h]
  exact hadj

/-- Degenerate: with no curve having CM by `R = ℤ`, the trivial map satisfies the law. -/
theorem nonempty_classGroupGaloisHom_bot : Nonempty (ClassGroupGaloisHom K ⊥) :=
  ⟨⟨1, fun _ _ hL => absurd (Subring.map_bot _) hL.2⟩⟩

/-- `σ(j(Λ)) = j(𝔞⁻¹Λ)` for some `𝔞` in the class `φ(σ)`, from `E(Λ)^σ ≅ E(𝔞⁻¹Λ)` (the law). -/
theorem exists_jInvariant_eq_of_classGroupGaloisHom {K : Type*} [Field K] [NumberField K]
    [Algebra K ℂ] {R : Subring K} (φ : ClassGroupGaloisHom K R) (σ : ℂ ≃ₐ[K] ℂ) (L : PeriodPair)
    (hL : L.HasComplexMultiplication (R.map (algebraMap K ℂ))) :
    ∃ 𝔞 : (FractionalIdeal R⁰ (FractionRing R))ˣ, ClassGroup.mk _ 𝔞 = φ.toMonoidHom σ ∧
      ∃ L' : PeriodPair, L'.lattice = FractionalIdeal.complexLattice (S := R⁰)
        (IsFractionRing.lift (K := FractionRing R) (g := (algebraMap K ℂ).comp R.subtype)
          ((algebraMap K ℂ).injective.comp Subtype.val_injective)) ↑𝔞⁻¹ * L.lattice ∧
        σ L.lattice.jInvariant = L'.lattice.jInvariant := by
  obtain ⟨𝔞, h𝔞, L', hL', C, hC⟩ := φ.conj_iso σ L hL
  refine ⟨𝔞, h𝔞, L', hL', ?_⟩
  rw [jInvariant_lattice_eq, jInvariant_lattice_eq, ← hC, WeierstrassCurve.variableChange_c₄,
    WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    mul_pow, ← pow_mul, map_div₀, map_pow]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ (Units.ne_zero _))).symm

/-- `𝒪_ℚ = ℤ` inside `ℂ`. -/
theorem ringOfIntegers_rat_eq_bot :
    (integralClosure ℤ ℂ).toSubring ⊓ (algebraMap ℚ ℂ).range = ⊥ := by
  refine le_antisymm (fun x ⟨hx, q, hq⟩ => ?_) bot_le
  subst hq
  have h : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 hx
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact Subring.mem_bot.2 ⟨n, by simp⟩

/-- Degenerate: over `K = ℚ` no curve has CM by `𝒪_K = ℤ`, so the trivial map satisfies the law. -/
theorem nonempty_rayClassTorsionHom_rat (m : ℕ) : Nonempty (RayClassTorsionHom ℚ m) :=
  ⟨⟨1, fun _ _ hL => absurd ringOfIntegers_rat_eq_bot hL.2⟩⟩

/-- `σ(j(Λ)) = j(𝔞⁻¹Λ)` for some `𝔞 ∈ Id(m)` in the class `φ(σ)`, from the isomorphism
`(x, y) ↦ (u²x, u³y) : E(𝔞⁻¹Λ) ≅ E(Λ)^σ` of the law. -/
theorem exists_jInvariant_eq_of_rayClassTorsionHom {K : Type*} [Field K] [NumberField K]
    [Algebra K ℂ] {m : ℕ} (φ : RayClassTorsionHom K m) (σ : ℂ ≃ₐ[K] ℂ) (L : PeriodPair)
    (hL : L.HasComplexMultiplication ((integralClosure ℤ ℂ).toSubring ⊓ (algebraMap K ℂ).range)) :
    ∃ 𝔞 : idealsPrimeTo K (Ideal.span {(m : 𝓞 K)}), QuotientGroup.mk 𝔞 = φ.toMonoidHom σ ∧
      σ L.lattice.jInvariant = (FractionalIdeal.complexLattice (S := (𝓞 K)⁰)
        (algebraMap K ℂ) ↑(𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹ * L.lattice).jInvariant := by
  obtain ⟨𝔞, h𝔞, L', hL', u, h2, h3, -⟩ := φ.torsion_eq σ L hL
  refine ⟨𝔞, h𝔞, ?_⟩
  have hu : (u : ℂ) ^ 12 ≠ 0 := pow_ne_zero _ u.ne_zero
  rw [← hL', jInvariant_lattice_eq_g, jInvariant_lattice_eq_g, map_div₀, map_sub, map_mul,
    map_mul, map_pow, map_pow, h2, h3, map_ofNat, map_ofNat,
    show 1728 * ((u : ℂ) ^ 4 * L'.g₂) ^ 3 = (u : ℂ) ^ 12 * (1728 * L'.g₂ ^ 3) by ring,
    show ((u : ℂ) ^ 4 * L'.g₂) ^ 3 - 27 * ((u : ℂ) ^ 6 * L'.g₃) ^ 2 =
      (u : ℂ) ^ 12 * (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) by ring, mul_div_mul_left _ _ hu]

end ComplexMultiplicationSanity
