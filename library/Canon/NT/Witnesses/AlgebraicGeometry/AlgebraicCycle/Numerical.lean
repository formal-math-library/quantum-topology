import Canon.AlgebraicGeometry.AlgebraicCycle.Numerical
import Canon.AlgebraicGeometry.AlgebraicCycle.Numerical.Sanity
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.KrullDimension.Polynomial

universe u

open CategoryTheory Limits AlgebraicGeometry Order TopologicalSpace Polynomial

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.AlgebraicCycle.Numerical

/-- The structure morphism `𝔸¹_ℚ = Spec ℚ[X] ⟶ Spec ℚ`. -/
def lineStructure : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- The origin `Spec ℚ ⟶ 𝔸¹_ℚ`, the closed point `X = 0`. -/
def origin : Spec (.of ℚ) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

instance : IsClosedImmersion origin :=
  IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨C a, by simp⟩

instance : Smooth lineStructure := by
  rw [lineStructure, HasRingHomProperty.Spec_iff (P := @Smooth)]
  simp only [CommRingCat.hom_ofHom]
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

instance : IsVariety lineStructure where
  toIsSeparated := inferInstance
  toLocallyOfFiniteType := by
    rw [lineStructure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    simp only [CommRingCat.hom_ofHom]
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  toQuasiCompact := inferInstance

theorem origin_comp_lineStructure : origin ≫ lineStructure = 𝟙 _ := by
  rw [origin, lineStructure, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

/-- The origin of the affine line over `ℚ` is a smooth pair `(Spec ℚ, 𝔸¹_ℚ)`: the point
`0 ∈ 𝔸¹_ℚ`, a nonsingular subvariety of the nonsingular variety `𝔸¹_ℚ` (Milne, Lectures on étale
cohomology, §16, p. 108). -/
theorem isSmoothPair_origin : Scheme.Hom.IsSmoothPair origin lineStructure :=
  ⟨inferInstance, inferInstance, inferInstance, by
    rw [origin_comp_lineStructure]; infer_instance⟩

section Concentrated
variable {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] (φ : ∀ n, A n →+ ℤ) (ψ : ∀ n, ℤ →+ A n)
  (hψφ : ∀ n a, ψ n (φ n a) = a) (hφψ : ∀ m, φ 0 (ψ 0 m) = m)
  (hsub : ∀ n, n ≠ 0 → Subsingleton (A n))

theorem sigma_mk_ψ {n m : ℕ} (h : n = m) (z : ℤ) :
    (⟨n, ψ n z⟩ : GradedMonoid A) = ⟨m, ψ m z⟩ := by subst h; rfl

omit [∀ n, AddCommGroup (A n)] in
include hsub in
theorem sigma_eq_of_ne_zero {n m : ℕ} (h : n = m) (hn : n ≠ 0) (x : A n) (y : A m) :
    (⟨n, x⟩ : GradedMonoid A) = ⟨m, y⟩ := by
  subst h; have := hsub n hn; rw [Subsingleton.elim x y]

/-- The graded commutative ring `ℤ` concentrated in degree `0`. -/
@[instance_reducible]
def concentratedGCommRing : DirectSum.GCommRing A :=
  have hφψ' : ∀ n, n = 0 → ∀ m, φ n (ψ n m) = m := by rintro n rfl; exact hφψ
  { one := ψ 0 1
    mul := fun {i j} a b ↦ ψ (i + j) (φ i a * φ j b)
    one_mul := by
      rintro ⟨i, a⟩
      show (⟨0 + i, ψ (0 + i) (φ 0 (ψ 0 1) * φ i a)⟩ : GradedMonoid A) = ⟨i, a⟩
      rw [hφψ, one_mul, sigma_mk_ψ ψ (zero_add i), hψφ]
    mul_one := by
      rintro ⟨i, a⟩
      show (⟨i + 0, ψ (i + 0) (φ i a * φ 0 (ψ 0 1))⟩ : GradedMonoid A) = ⟨i, a⟩
      rw [hφψ, mul_one, sigma_mk_ψ ψ (add_zero i), hψφ]
    mul_assoc := by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
      show (⟨i + j + k, ψ (i + j + k) (φ (i + j) (ψ (i + j) (φ i a * φ j b)) * φ k c)⟩ :
        GradedMonoid A) = ⟨i + (j + k), ψ _ (φ i a * φ (j + k) (ψ (j + k) (φ j b * φ k c)))⟩
      by_cases h : i + j + k = 0
      · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
        rw [hφψ' (0 + 0) rfl, hφψ' (0 + 0) rfl, mul_assoc]
      · exact sigma_eq_of_ne_zero hsub (add_assoc i j k) h _ _
    gnpow := fun n {i} a ↦ ψ (n • i) (φ i a ^ n)
    gnpow_zero' := by
      rintro ⟨i, a⟩
      show (⟨0 • i, ψ (0 • i) (φ i a ^ 0)⟩ : GradedMonoid A) = ⟨0, ψ 0 1⟩
      rw [pow_zero, sigma_mk_ψ ψ (zero_smul ℕ i)]
    gnpow_succ' := by
      rintro n ⟨i, a⟩
      show (⟨(n + 1) • i, ψ _ (φ i a ^ (n + 1))⟩ : GradedMonoid A) =
        ⟨n • i + i, ψ _ (φ (n • i) (ψ (n • i) (φ i a ^ n)) * φ i a)⟩
      by_cases h : i = 0
      · subst h
        rw [hφψ' (n • 0) (smul_zero n), pow_succ, sigma_mk_ψ ψ (succ_nsmul 0 n)]
      · exact sigma_eq_of_ne_zero hsub (succ_nsmul i n) (by simp [h]) _ _
    mul_comm := by
      rintro ⟨i, a⟩ ⟨j, b⟩
      show (⟨i + j, ψ (i + j) (φ i a * φ j b)⟩ : GradedMonoid A) = ⟨j + i, ψ _ (φ j b * φ i a)⟩
      rw [mul_comm, sigma_mk_ψ ψ (add_comm i j)]
    mul_zero := fun a ↦ by simp
    zero_mul := fun b ↦ by simp
    mul_add := fun a b c ↦ by simp [mul_add]
    add_mul := fun a b c ↦ by simp [add_mul]
    natCast := fun n ↦ ψ 0 n
    natCast_zero := by simp
    natCast_succ := fun n ↦ by simp
    intCast := fun n ↦ ψ 0 n
    intCast_ofNat := fun n ↦ rfl
    intCast_negSucc_ofNat := fun n ↦ by rw [Int.negSucc_eq, ← map_neg]; push_cast; rfl }

end Concentrated

section Point
variable (K : Type u) [Field K]
local notation "P" => Spec (CommRingCat.of K)

instance : Subsingleton P := inferInstanceAs (Subsingleton (PrimeSpectrum K))

theorem coheight_spec_field (x : P) : coheight x = 0 :=
  coheight_eq_zero.2 fun y _ ↦ (Subsingleton.elim y x).le

theorem cycles_spec_field_eq_bot {n : ℕ} (hn : n ≠ 0) : (P).cycles n = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun c hc ↦
    Function.locallyFinsuppWithin.ext fun x ↦ by_contra fun hx ↦ hn ?_
  have := (show ∀ x, c x ≠ 0 → coheight x = n from hc) x hx
  rw [coheight_spec_field] at this
  exact_mod_cast this.symm

theorem mem_cycles_zero_spec_field (c : AlgebraicCycle P ℤ) : c ∈ (P).cycles 0 :=
  fun x _ ↦ by rw [coheight_spec_field]; rfl

theorem rationalEquivalence_zero_eq_bot (X : Scheme.{u}) : X.rationalEquivalence 0 = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 fun c hc ↦ ?_
  obtain ⟨W, ι, _, _, _, g, _, h, _⟩ := hc
  simp at h

/-- Evaluation of a cycle on `Spec K` at its point. -/
def evalPt : AlgebraicCycle P ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun c ↦ c default) fun _ _ ↦ rfl

@[simp] theorem evalPt_apply (c : AlgebraicCycle P ℤ) : evalPt K c = c default := rfl

instance subsingleton_chowGroup_succ (n : ℕ) : Subsingleton ((P).ChowGroup (n + 1)) := by
  have : Subsingleton ((P).cycles (n + 1)) := by
    rw [cycles_spec_field_eq_bot K (n := n + 1) n.succ_ne_zero]; infer_instance
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  induction b using QuotientAddGroup.induction_on with | H b => ?_
  rw [Subsingleton.elim a b]

theorem chowDegree_ker (n : ℕ) : ((P).rationalEquivalence n).addSubgroupOf ((P).cycles n) ≤
    ((evalPt K).comp ((P).cycles n).subtype).ker := by
  rintro ⟨c, hc⟩ h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [AddSubgroup.mem_addSubgroupOf, rationalEquivalence_zero_eq_bot] at h
    simp only [AddSubgroup.mem_bot] at h
    subst h; simp
  · rw [cycles_spec_field_eq_bot K hn] at hc
    simp only [AddSubgroup.mem_bot] at hc
    subst hc; simp

/-- `φ n : CH^n(Spec K) → ℤ`, the coefficient at the point. -/
def chowCoeff (n : ℕ) : (P).ChowGroup n →+ ℤ :=
  QuotientAddGroup.lift _ ((evalPt K).comp ((P).cycles n).subtype) (chowDegree_ker K n)

open scoped Classical in
/-- The point cycle `[pt] ∈ Z^0(Spec K)`. -/
def pointCycle : (P).cycles 0 :=
  ⟨Function.locallyFinsuppWithin.single default 1, mem_cycles_zero_spec_field K _⟩

/-- `ψ n : ℤ → CH^n(Spec K)`, `m ↦ m [pt]` in degree `0`. -/
def chowOf : (n : ℕ) → ℤ →+ (P).ChowGroup n
  | 0 => (QuotientAddGroup.mk' _).comp (zmultiplesHom _ (pointCycle K))
  | _ + 1 => 0

open scoped Classical in
theorem chowOf_chowCoeff (n : ℕ) (a : (P).ChowGroup n) : chowOf K n (chowCoeff K n a) = a := by
  rcases n with _ | n
  · induction a using QuotientAddGroup.induction_on with | H c => ?_
    refine congrArg _ (Subtype.ext (Function.locallyFinsuppWithin.ext fun x ↦ ?_))
    obtain rfl : x = default := Subsingleton.elim _ _
    simp [chowCoeff, pointCycle]
  · exact Subsingleton.elim _ _

open scoped Classical in
theorem chowCoeff_chowOf (m : ℤ) : chowCoeff K 0 (chowOf K 0 m) = m := by
  simp [chowCoeff, chowOf, pointCycle]

theorem subsingleton_chowGroup {n : ℕ} (hn : n ≠ 0) : Subsingleton ((P).ChowGroup n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact subsingleton_chowGroup_succ K m

/-- A nonempty closed subscheme of `Spec K` has fundamental cycle `[pt]`. -/
theorem fundamentalCycle_spec_field {Y : Scheme.{u}} (i : Y ⟶ P) [IsClosedImmersion i]
    [NoetherianSpace Y] [Nonempty Y] (x : P) : i.fundamentalCycle x = 1 := by
  have : Surjective i := ⟨fun x ↦ ⟨Classical.arbitrary Y, Subsingleton.elim _ _⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective i
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
  have : Subsingleton Y := i.isClosedEmbedding.injective.subsingleton
  have hS : i ⁻¹' {x} ∩ genericPoints Y = {genericPoint Y} := by
    rw [genericPoints_eq_singleton]
    exact Set.inter_eq_right.2 fun y _ ↦ Subsingleton.elim _ _
  simp only [Scheme.Hom.fundamentalCycle, Function.locallyFinsuppWithin.coe_mk, hS,
    finsum_mem_singleton]
  rw [show Module.length (Y.presheaf.stalk (genericPoint Y)) (Y.presheaf.stalk (genericPoint Y))
    = 1 from Module.length_eq_one (R := Y.functionField) (M := Y.functionField)]
  rfl

@[simp] theorem chowCoeff_mk (n : ℕ) (c : (P).cycles n) :
    chowCoeff K n (QuotientAddGroup.mk c) = (c : AlgebraicCycle P ℤ) default := rfl

/-- The Chow ring of the point `Spec K`: `CH^•(Spec K) = ℤ [pt]` in codimension `0`. -/
def intersectionProductSpec : IntersectionProduct (𝟙 P) where
  gcommRing := concentratedGCommRing (chowCoeff K) (chowOf K) (chowOf_chowCoeff K)
    (chowCoeff_chowOf K) fun _ hn ↦ subsingleton_chowGroup K hn
  one_eq h := by
    show chowOf K 0 1 = _
    rw [← chowOf_chowCoeff K 0 (QuotientAddGroup.mk _), chowCoeff_mk,
      fundamentalCycle_spec_field K]
  mul_fundamentalCycle := by
    intro Z W ιZ ιW _ _ _ _ _ _ _ r s hZ hW hZW
    show chowOf K (r + s) (chowCoeff K r _ * chowCoeff K s _) = _
    rcases eq_or_ne (r + s) 0 with h | h
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      rw [← chowOf_chowCoeff K _ (QuotientAddGroup.mk ⟨_, hZW⟩)]
      congr 1
      simp only [chowCoeff_mk]
      by_cases hz : Nonempty Z
      · by_cases hw : Nonempty W
        · obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ιZ) (g := ιW)
            (Classical.arbitrary Z) (Classical.arbitrary W) (Subsingleton.elim _ _)
          have : Nonempty (pullback ιZ ιW : Scheme.{u}) := ⟨p⟩
          rw [fundamentalCycle_spec_field K ιZ, fundamentalCycle_spec_field K ιW,
            fundamentalCycle_spec_field K (pullback.fst ιZ ιW ≫ ιZ), mul_one]
        · rw [not_nonempty_iff] at hw
          have : IsEmpty (pullback ιZ ιW : Scheme.{u}) :=
            ⟨fun p ↦ isEmptyElim (pullback.snd ιZ ιW p)⟩
          rw [Scheme.Hom.fundamentalCycle_eq_zero_of_isEmpty ιW,
            Scheme.Hom.fundamentalCycle_eq_zero_of_isEmpty (pullback.fst ιZ ιW ≫ ιZ)]
          simp
      · rw [not_nonempty_iff] at hz
        have : IsEmpty (pullback ιZ ιW : Scheme.{u}) := ⟨fun p ↦ isEmptyElim (pullback.fst ιZ ιW p)⟩
        rw [Scheme.Hom.fundamentalCycle_eq_zero_of_isEmpty ιZ,
          Scheme.Hom.fundamentalCycle_eq_zero_of_isEmpty (pullback.fst ιZ ιW ≫ ιZ)]
        simp
    · exact (subsingleton_chowGroup K h).elim _ _

end Point

section Line
variable (K : Type u) [Field K]
local notation "L" => Spec (CommRingCat.of K[X])

theorem ringKrullDim_polynomial_field : ringKrullDim K[X] = 1 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]; rfl

theorem line_coheight_eq_height (x : L) : coheight x = x.asIdeal.height :=
  (idealHeight_eq_coheight _ x).symm

theorem line_coheight_of_ne_bot {x : L} (hx : x.asIdeal ≠ ⊥) : coheight x = 1 := by
  rw [line_coheight_eq_height]
  have h1 : (x.asIdeal.height : WithBot ℕ∞) ≤ 1 := by
    have := x.isPrime
    rw [← ringKrullDim_polynomial_field K]; exact Ideal.height_le_ringKrullDim_of_isPrime
  have h0 : x.asIdeal.height ≠ 0 := fun h ↦ hx (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have h1' : x.asIdeal.height ≤ 1 := by exact_mod_cast h1
  exact le_antisymm h1' (Order.one_le_iff_ne_zero.2 h0)

theorem line_coheight_of_eq_bot {x : L} (hx : x.asIdeal = ⊥) : coheight x = 0 := by
  rw [line_coheight_eq_height, hx, Ideal.height_bot]

theorem line_coheight_le_one (x : L) : coheight x ≤ 1 := by
  by_cases hx : x.asIdeal = ⊥
  · rw [line_coheight_of_eq_bot K hx]; exact zero_le_one
  · rw [line_coheight_of_ne_bot K hx]

theorem line_genericPoint_asIdeal : (genericPoint L).asIdeal = ⊥ := by
  rw [genericPoint_eq_bot_of_affine]; rfl

theorem line_eq_genericPoint {x : L} (hx : x.asIdeal = ⊥) : x = genericPoint L :=
  PrimeSpectrum.ext (hx.trans (line_genericPoint_asIdeal K).symm)

theorem line_cycles_eq_bot {n : ℕ} (hn : 2 ≤ n) : (L).cycles n = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun c hc ↦
    Function.locallyFinsuppWithin.ext fun x ↦ by_contra fun hx ↦ ?_
  have h := (show ∀ x, c x ≠ 0 → coheight x = n from hc) x hx
  have := h ▸ line_coheight_le_one K x
  have : n ≤ 1 := by exact_mod_cast this
  omega

instance nonempty_top_opens (X : Scheme.{u}) [Nonempty X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨Classical.arbitrary X, trivial⟩⟩

/-- The polynomial generating the prime of a point of `𝔸¹`. -/
def linePoly (x : L) : K[X] := Submodule.IsPrincipal.generator x.asIdeal

theorem line_asIdeal_eq (x : L) : x.asIdeal = Ideal.span {linePoly K x} :=
  (Ideal.span_singleton_generator x.asIdeal).symm

/-- The function `p_x` on `𝔸¹` as a global section. -/
def lineSection (x : L) : Γ(L, ⊤) := (Scheme.ΓSpecIso (.of K[X])).inv (linePoly K x)

theorem line_mem_basicOpen_iff (x w : L) :
    w ∈ (L).basicOpen (lineSection K x) ↔ linePoly K x ∉ w.asIdeal := by
  rw [lineSection, basicOpen_eq_of_affine]; rfl

theorem line_germ_eq (x w : L) :
    (L).presheaf.germ ⊤ w trivial (lineSection K x) =
      @algebraMap (CommRingCat.of K[X]) _ _ _ (StructureSheaf.stalkAlgebra _ w) (linePoly K x) :=
  rfl

theorem linePoly_ne_zero {x : L} (hx : x.asIdeal ≠ ⊥) : linePoly K x ≠ 0 := fun h ↦
  hx (by rw [line_asIdeal_eq, h, Ideal.span_singleton_eq_bot])

theorem lineFun_ne_zero {x : L} (hx : x.asIdeal ≠ ⊥) :
    (L).germToFunctionField ⊤ (lineSection K x) ≠ 0 := by
  rw [Ne, ← map_zero ((L).germToFunctionField ⊤).hom,
    (Scheme.germToFunctionField_injective (L) ⊤).eq_iff, lineSection, ← map_zero
    (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv.hom,
    ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1).eq_iff]
  exact linePoly_ne_zero K hx

theorem line_ord_self {x : L} (hx : x.asIdeal ≠ ⊥) :
    Scheme.ord ((L).germToFunctionField ⊤ (lineSection K x)) x = 1 := by
  have hc := line_coheight_of_ne_bot K hx
  have hf := lineFun_ne_zero K hx
  rw [Scheme.ord_eq_iff hc hf, Scheme.ordHom, ← Scheme.algebraMap_germ_eq_germToFunctionField _
    (show x ∈ (⊤ : (L).Opens) from trivial)]
  have := x.isPrime
  let _ : Algebra (CommRingCat.of K[X]) ((L).presheaf.stalk x) := StructureSheaf.stalkAlgebra _ x
  have : IsLocalization.AtPrime ((L).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ x
  have : IsDiscreteValuationRing ((L).presheaf.stalk x) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain K[X] hx _
  have hirr : Irreducible ((L).presheaf.germ ⊤ x trivial (lineSection K x)) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal, line_asIdeal_eq, Ideal.map_span,
      Set.image_singleton, line_germ_eq]
    rfl
  rw [Ring.ordFrac_irreducible hirr]
  rfl

theorem line_ord_of_ne {x w : L} (hx : x.asIdeal ≠ ⊥) (hw : w ≠ x) :
    Scheme.ord ((L).germToFunctionField ⊤ (lineSection K x)) w = 0 := by
  by_cases hw1 : w.asIdeal = ⊥
  · exact Scheme.ord_eq_zero_of_coheight_neq_one (by rw [line_coheight_of_eq_bot K hw1]; simp) _
  have hmem : w ∈ (L).basicOpen (lineSection K x) := by
    rw [line_mem_basicOpen_iff]
    intro h
    have := x.isPrime
    have hmax : x.asIdeal.IsMaximal := this.isMaximal hx
    have hle : x.asIdeal ≤ w.asIdeal := by
      rw [line_asIdeal_eq, Ideal.span_singleton_le_iff_mem]; exact h
    exact hw (PrimeSpectrum.ext (hmax.eq_of_le w.isPrime.ne_top hle).symm)
  have : Nonempty ((L).basicOpen (lineSection K x)) := ⟨⟨w, hmem⟩⟩
  have hu : IsUnit ((L).presheaf.map (homOfLE le_top).op (lineSection K x) :
      Γ(L, (L).basicOpen (lineSection K x))) :=
    (L).toRingedSpace.isUnit_res_basicOpen (lineSection K x)
  have := Scheme.ord_of_isUnit hu hmem
  convert this using 2
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

open scoped Classical in
theorem line_single_mem_rationalEquivalence {x : L} (hx : x.asIdeal ≠ ⊥) :
    Function.locallyFinsuppWithin.single x (1 : ℤ) ∈ (L).rationalEquivalence 1 := by
  refine AddSubgroup.subset_closure ⟨L, 𝟙 L, inferInstance, inferInstance, inferInstance,
    (L).germToFunctionField ⊤ (lineSection K x), lineFun_ne_zero K hx, ?_, fun w ↦ ?_,
    fun y h ↦ (h y rfl).elim⟩
  · show coheight (genericPoint L) + 1 = ((1 : ℕ) : ℕ∞)
    rw [line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)]
    simp
  · show Function.locallyFinsuppWithin.single x (1 : ℤ) w = _
    rw [Function.locallyFinsuppWithin.single_apply]
    split_ifs with h
    · subst h; exact (line_ord_self K hx).symm
    · exact (line_ord_of_ne K hx h).symm

/-- Evaluation of a cycle at a point. -/
def evalAt {Y : Scheme.{u}} (y : Y) : AlgebraicCycle Y ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun c ↦ c y) fun _ _ ↦ rfl

@[simp] theorem evalAt_apply {Y : Scheme.{u}} (y : Y) (c : AlgebraicCycle Y ℤ) :
    evalAt y c = c y := rfl

theorem line_asIdeal_ne_bot_of_coheight {x : L} (h : coheight x = 1) : x.asIdeal ≠ ⊥ := by
  intro hx; rw [line_coheight_of_eq_bot K hx] at h; simp at h

open scoped Classical in
theorem line_cycles_one_le : (L).cycles 1 ≤ (L).rationalEquivalence 1 := by
  intro c hc
  have hfin := (c.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ)
  have hsum : c = ∑ x ∈ hfin.toFinset, c x • Function.locallyFinsuppWithin.single x (1 : ℤ) := by
    refine Function.locallyFinsuppWithin.ext fun y ↦ ?_
    have := map_sum (evalAt y) (fun x ↦ c x • Function.locallyFinsuppWithin.single x (1 : ℤ))
      hfin.toFinset
    simp only [evalAt_apply, map_zsmul, Function.locallyFinsuppWithin.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [this, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hy
      exact h (hfin.mem_toFinset.2 ⟨trivial, hy⟩)
  rw [hsum]
  refine AddSubgroup.sum_mem _ fun x hx ↦ AddSubgroup.zsmul_mem _ ?_ _
  simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_univ, true_and,
    Function.mem_support] at hx
  exact line_single_mem_rationalEquivalence K
    (line_asIdeal_ne_bot_of_coheight K ((show ∀ x, c x ≠ 0 → coheight x = 1 from hc) x hx))

theorem line_cycles_le {n : ℕ} (hn : n ≠ 0) : (L).cycles n ≤ (L).rationalEquivalence n := by
  rcases eq_or_ne n 1 with rfl | h1
  · exact line_cycles_one_le K
  · rw [line_cycles_eq_bot K (by omega)]; exact bot_le

theorem line_subsingleton_chowGroup {n : ℕ} (hn : n ≠ 0) : Subsingleton ((L).ChowGroup n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h0 (a : (L).ChowGroup n) : a = 0 := by
    induction a using QuotientAddGroup.induction_on with | H c => ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact line_cycles_le K hn c.2
  rw [h0 a, h0 b]

open scoped Classical in
theorem line_cycles_zero_eq (c : AlgebraicCycle L ℤ) (hc : c ∈ (L).cycles 0) :
    c = c (genericPoint L) • Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ) := by
  refine Function.locallyFinsuppWithin.ext fun y ↦ ?_
  have := (evalAt y).map_zsmul (c (genericPoint L))
    (Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ))
  simp only [evalAt_apply, Function.locallyFinsuppWithin.single_apply, smul_eq_mul] at this
  rw [this]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]
    by_contra hy
    have h0 := (show ∀ x, c x ≠ 0 → coheight x = 0 from hc) y hy
    rw [line_coheight_eq_height, Ideal.height_eq_zero_iff_eq_bot] at h0
    exact h (line_eq_genericPoint K h0)

theorem line_chowCoeff_ker (n : ℕ) :
    ((L).rationalEquivalence n).addSubgroupOf ((L).cycles n) ≤
      ((evalAt (genericPoint L)).comp ((L).cycles n).subtype).ker := by
  rintro ⟨c, hc⟩ h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [AddSubgroup.mem_addSubgroupOf, rationalEquivalence_zero_eq_bot] at h
    simp only [AddSubgroup.mem_bot] at h
    subst h; simp
  · simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
      AddSubgroup.coe_subtype, evalAt_apply]
    by_contra hne
    have h0 := (show ∀ x, c x ≠ 0 → coheight x = n from hc) _ hne
    rw [line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)] at h0
    exact hn (by exact_mod_cast h0.symm)

/-- `CH^n(𝔸¹) → ℤ`, the coefficient at the generic point. -/
def lineChowCoeff (n : ℕ) : (L).ChowGroup n →+ ℤ :=
  QuotientAddGroup.lift _ ((evalAt (genericPoint L)).comp ((L).cycles n).subtype)
    (line_chowCoeff_ker K n)

open scoped Classical in
/-- The fundamental cycle `[𝔸¹] ∈ Z^0(𝔸¹)`. -/
def lineCycle : (L).cycles 0 :=
  ⟨Function.locallyFinsuppWithin.single (genericPoint L) 1, fun x hx ↦ by
    rw [Function.locallyFinsuppWithin.single_apply] at hx
    split_ifs at hx with h
    · rw [h, line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)]; rfl
    · exact (hx rfl).elim⟩

/-- `ℤ → CH^n(𝔸¹)`, `m ↦ m [𝔸¹]` in codimension `0`. -/
def lineChowOf : (n : ℕ) → ℤ →+ (L).ChowGroup n
  | 0 => (QuotientAddGroup.mk' _).comp (zmultiplesHom _ (lineCycle K))
  | _ + 1 => 0

@[simp] theorem lineChowCoeff_mk (n : ℕ) (c : (L).cycles n) :
    lineChowCoeff K n (QuotientAddGroup.mk c) = (c : AlgebraicCycle L ℤ) (genericPoint L) := rfl

theorem lineChowOf_chowCoeff (n : ℕ) (a : (L).ChowGroup n) :
    lineChowOf K n (lineChowCoeff K n a) = a := by
  rcases n with _ | n
  · induction a using QuotientAddGroup.induction_on with | H c => ?_
    refine congrArg _ (Subtype.ext ?_)
    exact (line_cycles_zero_eq K c c.2).symm
  · exact (line_subsingleton_chowGroup K n.succ_ne_zero).elim _ _

open scoped Classical in
theorem lineChowCoeff_chowOf (m : ℤ) : lineChowCoeff K 0 (lineChowOf K 0 m) = m := by
  show (m • Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ)) (genericPoint L) = m
  rw [← evalAt_apply, map_zsmul, evalAt_apply, Function.locallyFinsuppWithin.single_apply,
    if_pos rfl, smul_eq_mul, mul_one]

/-- A closed subscheme of `𝔸¹` meeting the generic point is all of `𝔸¹`: its cycle has
coefficient `1` there. -/
theorem line_fundamentalCycle_eq_one {Y : Scheme.{u}} (i : Y ⟶ L) [IsClosedImmersion i]
    [NoetherianSpace Y] (y : Y) (hy : i y = genericPoint L) :
    i.fundamentalCycle (genericPoint L) = 1 := by
  have hsurj : Function.Surjective i := by
    have hcl : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
    have h := hcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 ⟨y, hy⟩)
    rw [genericPoint_closure] at h
    exact fun z ↦ h (Set.mem_univ z)
  have : Surjective i := ⟨hsurj⟩
  have := isIso_of_isClosedImmersion_of_surjective i
  have : Nonempty Y := ⟨y⟩
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
  have hg := genericPoint_eq_of_isOpenImmersion i
  have hS : i ⁻¹' {genericPoint L} ∩ genericPoints Y = {genericPoint Y} := by
    rw [genericPoints_eq_singleton]
    exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hg)
  simp only [Scheme.Hom.fundamentalCycle, Function.locallyFinsuppWithin.coe_mk, hS,
    finsum_mem_singleton]
  rw [show Module.length (Y.presheaf.stalk (genericPoint Y)) (Y.presheaf.stalk (genericPoint Y))
    = 1 from Module.length_eq_one (R := Y.functionField) (M := Y.functionField)]
  rfl

/-- A closed subscheme of `𝔸¹` missing the generic point has coefficient `0` there. -/
theorem line_fundamentalCycle_eq_zero {Y : Scheme.{u}} (i : Y ⟶ L) [IsClosedImmersion i]
    [NoetherianSpace Y] (h : ∀ y, i y ≠ genericPoint L) :
    i.fundamentalCycle (genericPoint L) = 0 := by
  have hS : i ⁻¹' {genericPoint L} ∩ genericPoints Y = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ h y hy.1
  simp only [Scheme.Hom.fundamentalCycle, Function.locallyFinsuppWithin.coe_mk, hS,
    finsum_mem_empty]

/-- The structure morphism `𝔸¹_K ⟶ Spec K`. -/
def lineStr : L ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K[X]))

/-- The Chow ring of the affine line: `CH^•(𝔸¹_K) = ℤ [𝔸¹]`, concentrated in codimension `0`
(`CH^1(𝔸¹) = 0`: the point `x = V(p)` is `div p`). -/
def intersectionProductLine : IntersectionProduct (lineStr K) where
  gcommRing := concentratedGCommRing (lineChowCoeff K) (lineChowOf K) (lineChowOf_chowCoeff K)
    (lineChowCoeff_chowOf K) fun _ hn ↦ line_subsingleton_chowGroup K hn
  one_eq h := by
    show lineChowOf K 0 1 = _
    rw [← lineChowOf_chowCoeff K 0 (QuotientAddGroup.mk _), lineChowCoeff_mk,
      line_fundamentalCycle_eq_one K (𝟙 L) (genericPoint L) rfl]
  mul_fundamentalCycle := by
    intro Z W ιZ ιW _ _ _ _ _ _ _ r s hZ hW hZW
    show lineChowOf K (r + s) (lineChowCoeff K r _ * lineChowCoeff K s _) = _
    rcases eq_or_ne (r + s) 0 with h | h
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      rw [← lineChowOf_chowCoeff K _ (QuotientAddGroup.mk ⟨_, hZW⟩)]
      congr 1
      simp only [lineChowCoeff_mk]
      have hcond (p : (pullback ιZ ιW : Scheme.{u})) :
          ιZ (pullback.fst ιZ ιW p) = ιW (pullback.snd ιZ ιW p) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      by_cases hz : ∃ z, ιZ z = genericPoint L
      · by_cases hw : ∃ w, ιW w = genericPoint L
        · obtain ⟨z, hz⟩ := hz
          obtain ⟨w, hw⟩ := hw
          obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ιZ) (g := ιW)
            z w (hz.trans hw.symm)
          rw [line_fundamentalCycle_eq_one K ιZ z hz, line_fundamentalCycle_eq_one K ιW w hw,
            line_fundamentalCycle_eq_one K (pullback.fst ιZ ιW ≫ ιZ) p
              (by rw [Scheme.Hom.comp_apply, hp, hz]), mul_one]
        · have hw' : ∀ w, ιW w ≠ genericPoint L := fun w h ↦ hw ⟨w, h⟩
          rw [line_fundamentalCycle_eq_zero K ιW hw', line_fundamentalCycle_eq_zero K
            (pullback.fst ιZ ιW ≫ ιZ) fun p ↦ by rw [Scheme.Hom.comp_apply, hcond]; exact hw' _,
            mul_zero]
      · have hz' : ∀ z, ιZ z ≠ genericPoint L := fun z h ↦ hz ⟨z, h⟩
        rw [line_fundamentalCycle_eq_zero K ιZ hz', line_fundamentalCycle_eq_zero K
          (pullback.fst ιZ ιW ≫ ιZ) fun p ↦ by rw [Scheme.Hom.comp_apply]; exact hz' _, zero_mul]
    · exact (line_subsingleton_chowGroup K h).elim _ _

end Line
/-- The Chow ring of the affine line over `ℚ`: `CH^•(𝔸¹_ℚ) = ℤ [𝔸¹]` in codimension `0`, with
unit `[𝔸¹]` and `[Z] · [W] = [Z ×_{𝔸¹} W]` for smooth closed subschemes meeting properly.
The Chow ring of `𝔸¹` (Milne, Lectures on étale cohomology, p. 141, for the Chow ring). -/
def intersectionProductAffineLine : IntersectionProduct lineStructure :=
  intersectionProductLine ℚ

end NT.Witnesses.AlgebraicGeometry.AlgebraicCycle.Numerical
