import Canon.NumberTheory.FunctionField.Adele

universe u

open CategoryTheory IsLocalRing

noncomputable section

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The normalised absolute value is nonnegative. -/
theorem Place.normalizedAbs_nonneg (x : Place k F) (a : x.Completion) : 0 ≤ x.normalizedAbs a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A uniformizer `π_x` has normalised absolute value `q_x⁻¹` (the source's defining value). -/
theorem Place.normalizedAbs_uniformizer (x : Place k F) (π : x.integers)
    (hπ : x.IsUniformizer π) : x.normalizedAbs π = (x.residueCard : ℚ)⁻¹ := by
  have hle : x.integers.toAddSubgroup.map (AddMonoidHom.mulLeft (π : x.Completion)) ≤
      x.integers.toAddSubgroup := by
    rintro _ ⟨b, hb, rfl⟩
    exact x.integers.mul_mem π.2 hb
  let I : AddSubgroup x.integers := (maximalIdeal x.integers).toAddSubgroup
  have hsub : (x.integers.toAddSubgroup.map (AddMonoidHom.mulLeft (π : x.Completion))).addSubgroupOf
      x.integers.toAddSubgroup = I := by
    ext b
    rw [AddSubgroup.mem_addSubgroupOf]
    change _ ↔ (⟨b.1, b.2⟩ : x.integers) ∈ maximalIdeal x.integers
    rw [hπ, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, hc, hcb⟩
      exact ⟨⟨c, hc⟩, Subtype.ext ((mul_comm c (π : x.Completion)).trans hcb)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, c.2, (mul_comm _ _).trans (congrArg Subtype.val hc)⟩
  unfold Place.normalizedAbs
  rw [AddSubgroup.relIndex_eq_one.2 hle, AddSubgroup.relIndex, hsub, Nat.cast_one, one_div]
  rfl

/-- An element of `O_x` has normalised absolute value at most `1`. -/
theorem Place.normalizedAbs_le_one (x : Place k F) {a : x.Completion} (ha : a ∈ x.integers) :
    x.normalizedAbs a ≤ 1 := by
  have hle : x.integers.toAddSubgroup.map (AddMonoidHom.mulLeft a) ≤ x.integers.toAddSubgroup := by
    rintro _ ⟨b, hb, rfl⟩
    exact x.integers.mul_mem ha hb
  have key : ∀ n : ℕ, (1 : ℚ) / n ≤ 1 := fun n => by
    rcases n with _ | n
    · simp
    · rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_pos n
  unfold Place.normalizedAbs
  rw [AddSubgroup.relIndex_eq_one.2 hle, Nat.cast_one]
  exact key _

/-- A unit of `O_x` has normalised absolute value `1`. -/
theorem Place.normalizedAbs_eq_one_of_mul_eq_one (x : Place k F) {a b : x.Completion}
    (ha : a ∈ x.integers) (hb : b ∈ x.integers) (hab : a * b = 1) : x.normalizedAbs a = 1 := by
  have he : x.integers.toAddSubgroup.map (AddMonoidHom.mulLeft a) = x.integers.toAddSubgroup := by
    apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      exact x.integers.mul_mem ha hc
    · intro c hc
      exact ⟨b * c, x.integers.mul_mem hb hc, by simp [← mul_assoc, hab]⟩
  rw [Place.normalizedAbs, he, AddSubgroup.relIndex_self, Nat.cast_one, div_one]

/-- An idele integral at every place has idelic norm at most `1`. -/
theorem idelicNorm_le_one (a : (AdeleRing k F)ˣ) (ha : ∀ x, (a : AdeleRing k F) x ∈ x.integers) :
    idelicNorm k F a ≤ 1 := by
  unfold idelicNorm
  by_cases h : (Function.mulSupport fun x : Place k F =>
      x.normalizedAbs ((a : AdeleRing k F) x)).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset _ h.coe_toFinset.ge]
    exact Finset.prod_le_one (fun x _ => Place.normalizedAbs_nonneg x _)
      (fun x _ => Place.normalizedAbs_le_one x (ha x))
  · rw [finprod_of_infinite_mulSupport h]

/-- An idele that is a unit of `O_x` at every place has idelic norm `1`. -/
theorem idelicNorm_eq_one (a : (AdeleRing k F)ˣ) (ha : ∀ x, (a : AdeleRing k F) x ∈ x.integers)
    (ha' : ∀ x, ((a⁻¹ : (AdeleRing k F)ˣ) : AdeleRing k F) x ∈ x.integers) :
    idelicNorm k F a = 1 := by
  have h : ∀ x : Place k F, x.normalizedAbs ((a : AdeleRing k F) x) = 1 := fun x =>
    Place.normalizedAbs_eq_one_of_mul_eq_one x (ha x) (ha' x) (by
      rw [← RestrictedProduct.mul_apply, Units.mul_inv, RestrictedProduct.one_apply])
  simp only [idelicNorm, h, finprod_one]

/-- The normalised absolute value of `1` is `1`. -/
theorem Place.normalizedAbs_one (x : Place k F) : x.normalizedAbs 1 = 1 := by
  have h : x.integers.toAddSubgroup.map (AddMonoidHom.mulLeft (1 : x.Completion)) =
      x.integers.toAddSubgroup := by
    ext; simp
  rw [Place.normalizedAbs, h, AddSubgroup.relIndex_self, Nat.cast_one, div_one]

open Classical in
/-- The idele equal to a uniformizer `π_x` at `x` and to `1` elsewhere has idelic norm `q_x⁻¹`
(the source's defining value (2.1), globally). -/
theorem idelicNorm_mulSingle_uniformizer (x : Place k F) (π : x.integers)
    (hπ : x.IsUniformizer π) (u : (AdeleRing k F)ˣ)
    (hu : (u : AdeleRing k F) =
      RestrictedProduct.mulSingle (fun y : Place k F => y.integers) x (π : x.Completion)) :
    idelicNorm k F u = (x.residueCard : ℚ)⁻¹ := by
  unfold idelicNorm
  rw [finprod_eq_single _ x fun y hy => by
    rw [hu, RestrictedProduct.mulSingle_eq_of_ne _ _ hy, Place.normalizedAbs_one], hu,
    RestrictedProduct.mulSingle_eq_same, Place.normalizedAbs_uniformizer x π hπ]

end FunctionField

namespace AlgebraicGeometry.Scheme.AlgClosedGeometricPoint

variable {X : Scheme.{u}}

/-- Every morphism `Spec Ω → X` with `Ω` algebraically closed is a geometric point (no further
condition, in particular no algebraicity, is imposed). -/
theorem mk_hom (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (f : Spec (.of Ω) ⟶ X) :
    (AlgClosedGeometricPoint.mk Ω f).hom = f :=
  rfl

/-- The empty scheme has no geometric points. -/
theorem isEmpty_empty : IsEmpty (AlgClosedGeometricPoint (∅ : Scheme.{u})) :=
  ⟨fun g => IsEmpty.false (g.hom (closedPoint g.field))⟩

/-- A geometric point is localised at exactly one point. -/
theorem IsLocalizedAt.unique {g : X.AlgClosedGeometricPoint} {x y : X} (hx : g.IsLocalizedAt x)
    (hy : g.IsLocalizedAt y) : x = y :=
  hx.symm.trans hy

/-- The geometric point `Spec Ω → Spec k(x) → X` attached to `x` and `σ : k(x) → Ω` is localised
at `x`. -/
theorem isLocalizedAt_ofResidueField (x : X) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (σ : X.residueField x ⟶ .of Ω) :
    (AlgClosedGeometricPoint.mk Ω ((SpecToEquivOfField Ω X).symm ⟨x, σ⟩)).IsLocalizedAt x := by
  unfold IsLocalizedAt
  rw [Equiv.apply_symm_apply]

/-- `Spec k(x)‾ → Spec k(x) → X` is an algebraic geometric point. -/
theorem isAlgebraic_algebraicClosure (x : X) :
    (AlgClosedGeometricPoint.mk (AlgebraicClosure (X.residueField x))
      ((SpecToEquivOfField _ X).symm ⟨x, CommRingCat.ofHom
        (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))⟩)).IsAlgebraic := by
  unfold IsAlgebraic
  rw [Equiv.apply_symm_apply]
  exact Algebra.IsIntegral.isIntegral

/-- The algebraic geometric point attached to `x̄` is algebraic. -/
theorem toAlgebraic_isAlgebraic (g : X.AlgClosedGeometricPoint) : g.toAlgebraic.IsAlgebraic := by
  let _ := (SpecToEquivOfField g.field X g.hom).2.hom.toAlgebra
  unfold IsAlgebraic toAlgebraic
  dsimp only
  rw [Equiv.apply_symm_apply]
  exact Algebra.IsIntegral.isIntegral

/-- The algebraic geometric point attached to `x̄` is localised where `x̄` is. -/
theorem toAlgebraic_isLocalizedAt {g : X.AlgClosedGeometricPoint} {x : X}
    (hx : g.IsLocalizedAt x) : g.toAlgebraic.IsLocalizedAt x := by
  unfold IsLocalizedAt toAlgebraic at *
  dsimp only
  rw [Equiv.apply_symm_apply]
  exact hx

/-- The geometric point `Spec 𝔽̄₂ → Spec 𝔽₂` of Deligne's base `Spec F_q` (here `q = 2`), given by
the inclusion of `𝔽₂` in its algebraic closure `𝔽̄₂`.
See more: Deligne, La conjecture de Weil II, (0.3). -/
def specAlgebraicClosureZModTwo : AlgClosedGeometricPoint (Spec (.of (ZMod 2))) :=
  AlgClosedGeometricPoint.mk (AlgebraicClosure (ZMod 2))
    (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))))

/-- Not every geometric point is algebraic: `Spec (𝔽₂(t))‾ → Spec 𝔽₂` is not, since `t` is
transcendental over `𝔽₂`. -/
theorem not_isAlgebraic_algebraicClosure_ratFunc :
    ¬ (AlgClosedGeometricPoint.mk (AlgebraicClosure (RatFunc (ZMod 2)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (AlgebraicClosure (RatFunc (ZMod 2))))))
      ).IsAlgebraic := by
  set Ω := AlgebraicClosure (RatFunc (ZMod 2))
  set R := CommRingCat.of (ZMod 2)
  set p := SpecToEquivOfField Ω (Spec R) (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) Ω)))
  intro h
  change p.2.hom.IsIntegral at h
  have hmax : p.1.asIdeal.IsMaximal := p.1.isPrime.isMaximal'
  have hφ : CommRingCat.ofHom (algebraMap (ZMod 2) Ω) = CommRingCat.ofHom
      (algebraMap R p.1.asIdeal.ResidueField) ≫ (Spec.residueFieldIso R p.1).inv ≫ p.2 := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, Category.assoc,
      Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    exact ((SpecToEquivOfField Ω (Spec R)).symm_apply_apply _).symm
  have hint : (algebraMap (ZMod 2) Ω).IsIntegral := by
    have := congrArg CommRingCat.Hom.hom hφ
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp] at this
    rw [this]
    refine RingHom.IsIntegral.trans _ _
      (RingHom.isIntegral_of_surjective _ p.1.asIdeal.algebraMap_residueField_surjective)
      (RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _
        (Spec.residueFieldIso R p.1).commRingCatIsoToRingEquiv.symm.surjective) h)
  have : Algebra.IsIntegral (ZMod 2) Ω := algebraMap_isIntegral_iff.1 hint
  exact ((transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod 2)) Ω).injective).2
    (RatFunc.transcendental_X (K := ZMod 2)))
    (Algebra.IsIntegral.isIntegral (R := ZMod 2) _).isAlgebraic

end AlgebraicGeometry.Scheme.AlgClosedGeometricPoint

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {k : Type u} [Field k] [Finite k]

/-- `f_z⁻¹` is the arithmetic Frobenius of `k`: `a ↦ a^{|k(y)|^{[k : k(y)]}}` (`= a^{|k|}`). -/
theorem frobeniusRelative_inv_apply (z : Spec (.of k) ⟶ X)
    (a : AlgebraicClosure (X.residueField (SpecToEquivOfField k X z).1)) :
    letI : Algebra (X.residueField (SpecToEquivOfField k X z).1) k :=
      (SpecToEquivOfField k X z).2.hom.toAlgebra
    (frobeniusRelative z)⁻¹ a = a ^ (Nat.card (X.residueField (SpecToEquivOfField k X z).1) ^
      Module.finrank (X.residueField (SpecToEquivOfField k X z).1) k) := by
  simp only [frobeniusRelative]
  rw [inv_pow, inv_inv, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Fintype.card_eq_nat_card]

/-- `f_z` is geometric: it inverts the `|k(y)|^{[k : k(y)]}`-power map. -/
theorem frobeniusRelative_apply_pow (z : Spec (.of k) ⟶ X)
    (a : AlgebraicClosure (X.residueField (SpecToEquivOfField k X z).1)) :
    letI : Algebra (X.residueField (SpecToEquivOfField k X z).1) k :=
      (SpecToEquivOfField k X z).2.hom.toAlgebra
    frobeniusRelative z (a ^ (Nat.card (X.residueField (SpecToEquivOfField k X z).1) ^
      Module.finrank (X.residueField (SpecToEquivOfField k X z).1) k)) = a := by
  rw [← frobeniusRelative_inv_apply z a]
  exact (frobeniusRelative z).apply_symm_apply a

/-- `f_z` fixes the image of `k` under every `k(y)`-embedding `e : k → k(y)‾`: it is the geometric
Frobenius of `k`. -/
theorem frobeniusRelative_algHom_apply (z : Spec (.of k) ⟶ X)
    (e : letI : Algebra (X.residueField (SpecToEquivOfField k X z).1) k :=
        (SpecToEquivOfField k X z).2.hom.toAlgebra
      k →ₐ[X.residueField (SpecToEquivOfField k X z).1]
        AlgebraicClosure (X.residueField (SpecToEquivOfField k X z).1))
    (c : k) : frobeniusRelative z (e c) = e c := by
  let _ : Algebra (X.residueField (SpecToEquivOfField k X z).1) k :=
    (SpecToEquivOfField k X z).2.hom.toAlgebra
  have : Finite (X.residueField (SpecToEquivOfField k X z).1) :=
    Finite.of_injective _ (SpecToEquivOfField k X z).2.hom.injective
  have hcard : Nat.card (X.residueField (SpecToEquivOfField k X z).1) ^
      Module.finrank (X.residueField (SpecToEquivOfField k X z).1) k = Nat.card k :=
    Module.natCard_eq_pow_finrank.symm
  have h := frobeniusRelative_inv_apply z (e c)
  have : Fintype k := Fintype.ofFinite k
  rw [hcard, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card] at h
  conv_lhs => rw [← h]
  exact (frobeniusRelative z).apply_symm_apply (e c)

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Functor

variable {F : Type u} [Field F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) (A : Type u) [CommRing A]
  [Algebra F A]

/-- In `G(F)\G(A)` the class of `γ g` is that of `g` for `γ ∈ G(F)` (right cosets). -/
theorem adelicQuotient_mk_mul (g : G.obj (CommAlgCat.of F A)) {γ : G.obj (CommAlgCat.of F A)}
    (hγ : γ ∈ G.principalSubgroup A) :
    (_root_.Quotient.mk _ (γ * g) : G.adelicQuotient A) = _root_.Quotient.mk _ g :=
  _root_.Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using inv_mem hγ))

/-- `G(F)\G(F)` is a point. -/
theorem adelicQuotient_self_subsingleton : Subsingleton (G.adelicQuotient F) := by
  have hf : CommAlgCat.ofHom (Algebra.ofId F F) = 𝟙 (CommAlgCat.of F F) := by
    ext
  have htop : G.principalSubgroup F = ⊤ := by
    rw [eq_top_iff]
    intro g _
    exact ⟨g, by rw [hf, G.map_id]; rfl⟩
  refine ⟨fun a b => _root_.Quotient.inductionOn₂ a b fun x y =>
    _root_.Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)⟩
  rw [htop]
  exact Subgroup.mem_top _

variable {k : Type u} [Field k] (H : CommAlgCat.{u} k ⥤ GrpCat.{u}) {K O : Type u} [CommRing K]
  [Algebra k K] [CommRing O] [Algebra k O] [Algebra k A]

/-- In `G(A)/G(K)` the class of `g γ` is that of `g` for `γ ∈ G(K)`. -/
theorem automorphicSpace_mk_mul (ι : K →ₐ[k] A) (g γ : H.obj (CommAlgCat.of k A))
    (hγ : γ ∈ (H.map (CommAlgCat.ofHom ι)).hom.range) :
    (QuotientGroup.mk (g * γ) : H.automorphicSpace A ι) = QuotientGroup.mk g :=
  QuotientGroup.eq.2 (by simpa using inv_mem hγ)

/-- In `G(O)\G(A)/G(K)` the class of `h g γ` is that of `g` for `h ∈ G(O)`, `γ ∈ G(K)`. -/
theorem unramifiedAutomorphicSpace_mk_eq (j : O →ₐ[k] A) (ι : K →ₐ[k] A)
    (g h γ : H.obj (CommAlgCat.of k A)) (hh : h ∈ (H.map (CommAlgCat.ofHom j)).hom.range)
    (hγ : γ ∈ (H.map (CommAlgCat.ofHom ι)).hom.range) :
    (DoubleCoset.mk _ _ (h * g * γ) : H.unramifiedAutomorphicSpace A j ι) =
      DoubleCoset.mk _ _ g :=
  (DoubleCoset.eq _ _ _ _).2 ⟨h⁻¹, inv_mem hh, γ⁻¹, inv_mem hγ, by simp [mul_assoc]⟩

/-- With `A = K` and `ι = id`, `G(K)/G(K)` is a point. -/
theorem automorphicSpace_id_subsingleton :
    Subsingleton (H.automorphicSpace K (AlgHom.id k K)) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  exact QuotientGroup.eq.mpr ⟨a⁻¹ * b, by simp⟩

/-- With `A = K = O` and `j = ι = id`, `G(K)\G(K)/G(K)` is a point. -/
theorem unramifiedAutomorphicSpace_id_subsingleton :
    Subsingleton (H.unramifiedAutomorphicSpace K (AlgHom.id k K) (AlgHom.id k K)) := by
  refine ⟨fun a b => ?_⟩
  induction a using _root_.Quotient.inductionOn with | h a => ?_
  induction b using _root_.Quotient.inductionOn with | h b => ?_
  apply _root_.Quotient.sound
  exact DoubleCoset.rel_iff.mpr ⟨b * a⁻¹, ⟨b * a⁻¹, by simp⟩, 1, one_mem _, by group⟩

end CategoryTheory.Functor

namespace LaurentSeries

variable {κ R : Type*} [Field κ] [CommMonoid R]

/-- `Res(t^{-1} dt) = 1`: `ψ_{dt}(t^{-1}) = ψ̄(1)`. -/
theorem residueAddChar_single_neg_one (ψ : AddChar κ R) :
    residueAddChar ψ (1 : LaurentSeries κ) (HahnSeries.single (-1) 1) = ψ 1 := by
  simp [residueAddChar]

/-- A holomorphic `a dt` has residue `0`: `ψ_{dt}` is trivial on `κ[[t]]`. -/
theorem residueAddChar_powerSeries (ψ : AddChar κ R) (f : PowerSeries κ) :
    residueAddChar ψ (1 : LaurentSeries κ) (f : LaurentSeries κ) = 1 := by
  simp [residueAddChar, PowerSeries.coeff_coe]

/-- The zero differential gives the trivial character. -/
theorem residueAddChar_zero (ψ : AddChar κ R) : residueAddChar ψ (0 : LaurentSeries κ) = 1 := by
  ext a
  simp [residueAddChar]

end LaurentSeries

end
