import Canon.NumberTheory.Automorphic.FunctionField.LanglandsParameter
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
  Polynomial TensorProduct
open scoped MatrixGroups

namespace LanglandsDual.ArthurParameterSanity

/-- The coefficient field `Q̄ = AlgebraicClosure ℚ`. -/
local notation "Qbar" => AlgebraicClosure ℚ

/-- The chosen topology on `Q̄`: the discrete one, a ring topology. -/
local instance qbarTopology : TopologicalSpace Qbar := ⊥

local instance : DiscreteTopology Qbar := ⟨rfl⟩

/-- `Q̄` is algebraic over `ℚ` (for the `ℚ`-algebra structure that instance search finds). -/
local instance qbarIsAlgebraic : Algebra.IsAlgebraic ℚ Qbar := by
  convert AlgebraicClosure.isAlgebraic ℚ <;> rfl

/-- If `T^m = 1`, every eigenvalue `x` of `T` satisfies `x^m = 1`. -/
theorem pow_eq_one_of_hasEigenvalue {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {T : Module.End K M} {m : ℕ} (hT : T ^ m = 1) {x : K} (hx : T.HasEigenvalue x) :
    x ^ m = 1 := by
  obtain ⟨v, hv⟩ := hx.exists_hasEigenvector
  have h := hv.pow_apply m
  rw [hT, Module.End.one_apply] at h
  have h2 : (x ^ m - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv.2)

/-- A root of unity in a field of characteristic `0` is algebraic over `ℚ` and every complex root
of its minimal polynomial has absolute value `1`. -/
theorem pure_of_pow_eq_one {K : Type*} [Field K] [CharZero K] {x : K} {m : ℕ} (hm : 0 < m)
    (hx : x ^ m = 1) : IsAlgebraic ℚ x ∧ ∀ z ∈ (minpoly ℚ x).aroots ℂ, ‖z‖ = 1 := by
  have hroot : aeval x (X ^ m - C 1 : ℚ[X]) = 0 := by simp [hx]
  refine ⟨⟨_, X_pow_sub_C_ne_zero hm 1, hroot⟩, fun z hz => ?_⟩
  obtain ⟨c, hc⟩ := minpoly.dvd ℚ x hroot
  have h : aeval z (X ^ m - C 1 : ℚ[X]) = 0 := by rw [hc, map_mul, (mem_aroots.1 hz).2, zero_mul]
  exact Complex.norm_eq_one_of_pow_eq_one (by simpa [sub_eq_zero] using h) hm.ne'

/-- `(g^k)^2 = 1` in a group when `g^2 = 1`. -/
theorem zpow_sq_eq_one {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1) (k : ℤ) :
    (g ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]

/-- If `g^m = 1`, the unit `f g` of a monoid hom `f : G → Mˣ` has `(f g)^m = 1` in `M`. -/
theorem val_pow_of {G M : Type*} [Group G] [Monoid M] (f : G →* Mˣ) (g : G) (m : ℕ)
    (hg : g ^ m = 1) : ((f g : Mˣ) : M) ^ m = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one]

/-- If a power `g^i`, `i ≠ 0`, of `g ∈ K` never lies in the normal `Z`, then `K/(Z ∩ K)` is
infinite. -/
theorem not_finite_quotient {G : Type*} [Group G] {K Z : Subgroup G} (hZ : Z.Normal) (g : G)
    (hg : g ∈ K) (h : ∀ i : ℕ, i ≠ 0 → g ^ i ∉ Z) : ¬ Finite (K ⧸ Z.subgroupOf K) := by
  intro hf
  have : (Z.subgroupOf K).Normal := hZ.subgroupOf K
  have hfi := Subgroup.finiteIndex_of_finite_quotient (H := Z.subgroupOf K)
  exact h _ hfi.index_ne_zero
    (by simpa using Subgroup.mem_subgroupOf.1 ((Z.subgroupOf K).pow_index_mem ⟨g, hg⟩))

/-- The coordinates of the image in `Ĝ(Ω)` of an `E`-point `g ∈ Ĝ(E)` are those of `g`, in `E`. -/
theorem pointCoord_map_algebraMap {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {N : CommAlgCat.{0} E ⥤ GrpCat.{0}} [(N ⋙ forget GrpCat).IsCorepresentable]
    (g : N.obj (.of E E)) (f) :
    pointCoord ((N.map (CommAlgCat.ofHom (Algebra.ofId E Ω))).hom g) f =
      algebraMap E Ω (pointCoord g f) := by
  unfold pointCoord
  rw [show (N.map (CommAlgCat.ofHom (Algebra.ofId E Ω))).hom g =
      (N ⋙ forget GrpCat).map (CommAlgCat.ofHom (Algebra.ofId E Ω)) g from rfl,
    ← Functor.CorepresentableBy.homEquiv_symm_comp]
  rfl

/-- The coordinates of the image of an `E`-point lie in `E = ⊥`. -/
theorem pointCoord_map_mem_bot {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {N : CommAlgCat.{0} E ⥤ GrpCat.{0}} [(N ⋙ forget GrpCat).IsCorepresentable]
    (g : N.obj (.of E E)) (f) :
    pointCoord ((N.map (CommAlgCat.ofHom (Algebra.ofId E Ω))).hom g) f ∈
      (⊥ : IntermediateField E Ω) := by
  rw [pointCoord_map_algebraMap]
  exact IntermediateField.mem_bot.2 ⟨_, rfl⟩

/-- `⊥ : IntermediateField E Ω` is finite-dimensional over `E`. -/
theorem finiteDimensional_bot (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] :
    FiniteDimensional E (⊥ : IntermediateField E Ω) :=
  (IntermediateField.botEquiv E Ω).toLinearEquiv.symm.finiteDimensional

section Conj

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {N : CommAlgCat.{0} E ⥤ GrpCat.{0}}
  [(N ⋙ forget GrpCat).IsCorepresentable]

/-- Coordinates of a point `g ∈ N(R)`. -/
abbrev coordOf {R : CommAlgCat.{0} E} (g : N.obj R) :
    ringOfFunctions (C := CommAlgCat.{0} E) (N ⋙ forget GrpCat) →ₐ[E] R :=
  ((N ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom

/-- The coordinates of `N(φ)(g)` are those of `g` followed by `φ`. -/
theorem coordOf_map {R S : CommAlgCat.{0} E} (φ : R ⟶ S) (g : N.obj R) :
    coordOf ((N.map φ).hom g) = φ.hom.comp (coordOf g) := by
  rw [coordOf, show (N.map φ).hom g = (N ⋙ forget GrpCat).map φ g from rfl,
    ← Functor.CorepresentableBy.homEquiv_symm_comp, CommAlgCat.hom_comp]

/-- Evaluation `Ω ⊗[E] O(Ĝ) → Ω` at a point `b ∈ Ĝ(Ω)`. -/
def evAt (b : N.obj (.of E Ω)) :
    Ω ⊗[E] ringOfFunctions (C := CommAlgCat.{0} E) (N ⋙ forget GrpCat) →ₐ[Ω] Ω :=
  Algebra.TensorProduct.lift (Algebra.ofId Ω Ω) (pointCoord b) fun _ _ => Commute.all _ _

/-- `evAt b (w ⊗ a) = w · a(b)`. -/
theorem evAt_tmul (b : N.obj (.of E Ω)) (w : Ω) (a) : evAt b (w ⊗ₜ a) = w * pointCoord b a := by
  simp [evAt]

/-- For fixed `n, c ∈ Ĝ(Ω)`, every coordinate of `n b c` is an `Ω`-linear combination of
coordinates of `b`. -/
theorem exists_coord_mul_mul (n c : N.obj (.of E Ω)) (f) :
    ∃ T : Ω ⊗[E] ringOfFunctions (C := CommAlgCat.{0} E) (N ⋙ forget GrpCat),
      ∀ b, pointCoord (n * b * c) f = evAt b T := by
  let R : CommAlgCat.{0} E :=
    .of E (Ω ⊗[E] ringOfFunctions (C := CommAlgCat.{0} E) (N ⋙ forget GrpCat))
  let u : N.obj R := (N ⋙ forget GrpCat).corepresentableBy.homEquiv
    (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
  let iL : CommAlgCat.of E Ω ⟶ R := CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := E))
  refine ⟨coordOf ((N.map iL).hom n * u * (N.map iL).hom c) f, fun b => ?_⟩
  let e : R ⟶ CommAlgCat.of E Ω := CommAlgCat.ofHom ((evAt b).restrictScalars E)
  have hL : iL ≫ e = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    change evAt b (x ⊗ₜ 1) = x
    rw [evAt_tmul, map_one, mul_one])
  have hm : ∀ x : N.obj (.of E Ω), (N.map e).hom ((N.map iL).hom x) = x := fun x => by
    rw [← GrpCat.comp_apply, ← Functor.map_comp, hL, CategoryTheory.Functor.map_id]
    rfl
  have hu : (N.map e).hom u = b := by
    refine ((N ⋙ forget GrpCat).corepresentableBy.homEquiv_comp e _).symm.trans ?_
    convert Equiv.apply_symm_apply (N ⋙ forget GrpCat).corepresentableBy.homEquiv b using 2
    exact CommAlgCat.hom_ext (AlgHom.ext fun a => by
      change evAt b (1 ⊗ₜ a) = pointCoord b a
      rw [evAt_tmul, one_mul])
  have := congrArg (fun g => coordOf g f) (show (N.map e).hom
      ((N.map iL).hom n * u * (N.map iL).hom c) = n * b * c by rw [map_mul, map_mul, hm, hm, hu])
  simp only [coordOf_map] at this
  exact this.symm

/-- The `Ĝ`-component of `inl n · g · (inl n)⁻¹` is `n · g_Ĝ · c`, with `c` depending only on the
`Γf`-component of `g`. -/
theorem conj_left {M G : Type*} [Group M] [Group G] {φ : G →* MulAut M} (n : M) (g : M ⋊[φ] G) :
    (SemidirectProduct.inl n * g * (SemidirectProduct.inl n)⁻¹).left = n * g.left *
      (SemidirectProduct.inr g.right * SemidirectProduct.inl n⁻¹ *
        (SemidirectProduct.inr g.right)⁻¹ : M ⋊[φ] G).left := by
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]

/-- The points of `Ĝ(Ω)` with coordinates in `K` form the subgroup `Ĝ(K) ⊆ Ĝ(Ω)`. -/
theorem mem_range_map_iff (K : IntermediateField E Ω) (a : N.obj (.of E Ω)) :
    a ∈ (N.map (CommAlgCat.ofHom K.val)).hom.range ↔ ∀ f, pointCoord a f ∈ K := by
  constructor
  · rintro ⟨a', rfl⟩ f
    change coordOf ((N.map (CommAlgCat.ofHom K.val)).hom a') f ∈ K
    rw [coordOf_map]
    exact (coordOf a' f).2
  · intro h
    refine ⟨(N ⋙ forget GrpCat).corepresentableBy.homEquiv
      (CommAlgCat.ofHom ((pointCoord a).codRestrict K.toSubalgebra h)), ?_⟩
    refine ((N ⋙ forget GrpCat).corepresentableBy.homEquiv_comp _ _).symm.trans ?_
    convert Equiv.apply_symm_apply (N ⋙ forget GrpCat).corepresentableBy.homEquiv a using 2
    exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

omit [(N ⋙ forget GrpCat).IsCorepresentable] in
/-- Conjugate endomorphisms have the same eigenvalues. -/
theorem hasEigenvalue_of_conj {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (U T : (Module.End K M)ˣ) {x : K}
    (h : Module.End.HasEigenvalue ((U * T * U⁻¹ : (Module.End K M)ˣ) : Module.End K M) x) :
    Module.End.HasEigenvalue (T : Module.End K M) x := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (↑U⁻¹ : Module.End K M) v)
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 => hv.2 ?_⟩)
  · have h1 := congrArg (↑U⁻¹ : Module.End K M) hv.1
    simp only [Units.val_mul, Module.End.mul_apply, map_smul] at h1
    rw [← h1, ← Module.End.mul_apply (↑U⁻¹ : Module.End K M) (U : Module.End K M),
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
  · have h1 := congrArg (U : Module.End K M) h0
    rwa [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Module.End.one_apply, map_zero] at h1

end Conj

/-- `√2` as a unit of `ℝ`. -/
def sqrtTwo : ℝˣ := Units.mk0 (Real.sqrt 2) (by positivity)

/-- `√2² = 2 = |F_2|`. -/
theorem sqrtTwo_sq : (sqrtTwo : ℝ) ^ 2 = Fintype.card (ZMod 2) := by
  rw [sqrtTwo, Units.val_mk0, ZMod.card, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The geometric Frobenius `F`, an element of the Weil group `⟨F⟩` of `F̄_2/F_2`. -/
def frobW : (zpowersHom Gal(AlgebraicClosure (ZMod 2)/ZMod 2)
    (FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)))).range.comap
      (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)) :=
  ⟨FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)),
    ⟨Multiplicative.ofAdd 1, by simp⟩⟩

/-- `F²` in the Weil group. -/
def frobW2 : (zpowersHom Gal(AlgebraicClosure (ZMod 2)/ZMod 2)
    (FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)))).range.comap
      (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)) :=
  frobW ^ 2

/-- Deligne's degree of the geometric Frobenius is `1`. -/
theorem weilDegree_frobW :
    (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilDegree frobW =
      Multiplicative.ofAdd 1 := by
  simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq]
  apply Subtype.ext
  change FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) =
    zpowersHom _ (FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)))
      (Multiplicative.ofAdd 1)
  simp

/-- Deligne's degree of `F²` is `2`. -/
theorem weilDegree_frobW2 :
    (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilDegree frobW2 =
      Multiplicative.ofAdd 2 := by
  rw [frobW2, map_pow, weilDegree_frobW]
  rfl

/-- `𝔾_m` over `ℚ`. -/
abbrev Gm : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := multiplicativeGroup ℚ

/-- `ᴸT(Q̄) = 𝔾_m(Q̄) ⋊ 1` for the split torus. -/
abbrev LGm : Type := SemidirectLGroup (1 : Unit →* Aut Gm) (.of ℚ Qbar)

/-- A point of `𝔾_m(Q̄) = Q̄ˣ`. -/
def gmPt (t : Qbarˣ) : Gm.obj (.of ℚ Qbar) := t

/-- `2 ∈ Q̄ˣ`. -/
def two : Qbarˣ := Units.mk0 2 two_ne_zero

/-- `𝔾_m(Q̄)` is commutative. -/
theorem gm_mul_comm (a b : Gm.obj (.of ℚ Qbar)) : a * b = b * a := mul_comm (G := Qbarˣ) a b

/-- Conjugation by `Ĝ(Q̄)` is trivial on the split `ᴸT(Q̄)`. -/
theorem inl_conj (n : Gm.obj (.of ℚ Qbar)) (g : LGm) :
    SemidirectProduct.inl n * g * (SemidirectProduct.inl n)⁻¹ = g := by
  refine SemidirectProduct.ext ?_ (Subsingleton.elim _ _)
  change n * g.left * n⁻¹ = g.left
  rw [gm_mul_comm n g.left, mul_inv_cancel_right]

/-- `-1 ∈ 𝔾_m(Q̄)` is the image of `-1 ∈ 𝔾_m(ℚ)`. -/
theorem gmPt_neg_one : gmPt (-1) =
    (Gm.map (CommAlgCat.ofHom (Algebra.ofId ℚ Qbar))).hom (show Gm.obj (.of ℚ ℚ) from (-1 : ℚˣ)) :=
  Units.ext (by
    change (-1 : Qbar) = Algebra.ofId ℚ Qbar (-1)
    simp)

/-- The standard representation `t ↦ t` of `𝔾_m` on the line `ℚ`. -/
def scalarRep : Representation Gm ℚ where
  app R := GrpCat.ofHom (Units.map (algebraMap R (Module.End R (R ⊗[ℚ] ℚ))).toMonoidHom)
  naturality R S φ := GrpCat.hom_ext <| MonoidHom.ext fun t => Units.ext <|
    LinearMap.ext fun x => by
    change (algebraMap S (Module.End S (S ⊗[ℚ] ℚ)) (φ.hom (Units.val (α := R) t))) x =
      Module.End.baseChangeAlgHom φ.hom (algebraMap R (Module.End R (R ⊗[ℚ] ℚ))
        (Units.val (α := R) t)) x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The character `n ↦ tⁿ` of `ℤ` into the split torus, trivial on `SL₂`. -/
def charParam (t : Qbarˣ) : Multiplicative ℤ × SL(2, Qbar) →* LGm :=
  SemidirectProduct.inl.comp ((zpowersHom _ (gmPt t)).comp (MonoidHom.fst _ _))

/-- The `Ĝ`-component of `charParam t (n, h)` is `tⁿ`. -/
theorem charParam_left (t : Qbarˣ) (x : Multiplicative ℤ × SL(2, Qbar)) :
    (charParam t x).left = gmPt t ^ Multiplicative.toAdd x.1 := rfl

/-- No inertia at the closed points `v ∈ ℕ`. -/
def inertiaN : ℕ → Subgroup (Multiplicative ℤ) := fun _ => ⊥

/-- Frobenius `1 ∈ ℤ` at every closed point. -/
def frobN : ℕ → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1

/-- `t ↦ t^k` on `𝔾_m`. -/
def powHom (k : ℤ) : Gm ⟶ Gm where
  app _ := GrpCat.ofHom (zpowGroupHom k)
  naturality _ _ φ := GrpCat.hom_ext <| MonoidHom.ext fun t =>
    (map_zpow (Units.map φ.hom.toRingHom.toMonoidHom) t k).symm

/-- `t ↦ t^u` (`u = ±1`), an automorphism of `𝔾_m`. -/
def powIso (u : ℤˣ) : Gm ≅ Gm where
  hom := powHom u
  inv := powHom ↑u⁻¹
  hom_inv_id := NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun t => by
    change (t ^ (u : ℤ)) ^ ((u⁻¹ : ℤˣ) : ℤ) = t
    rw [← zpow_mul, Units.mul_inv, zpow_one]))
  inv_hom_id := NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun t => by
    change (t ^ ((u⁻¹ : ℤˣ) : ℤ)) ^ (u : ℤ) = t
    rw [← zpow_mul, Units.inv_mul, zpow_one]))

/-- `ℤˣ = {±1}` acting on `𝔾_m` by `t ↦ t^{±1}`: the dual of a non-split torus. -/
def invAct : ℤˣ →* Aut Gm where
  toFun := powIso
  map_one' := Iso.ext (NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun t => by
    change t ^ ((1 : ℤˣ) : ℤ) = t
    rw [Units.val_one, zpow_one])))
  map_mul' u v := Iso.ext (NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun t => by
    change t ^ ((u * v : ℤˣ) : ℤ) = (t ^ (v : ℤ)) ^ (u : ℤ)
    rw [← zpow_mul, Units.val_mul, mul_comm])))

/-- The toy Galois group `ℤ` with the indiscrete topology. -/
def IndZ : Type := Multiplicative ℤ

/-- `IndZ` is the group `ℤ`. -/
instance : CommGroup IndZ := inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- The indiscrete topology on `IndZ`. -/
instance : TopologicalSpace IndZ := ⊤

/-- `π : ℤ → ℤˣ`, `m ↦ (-1)^m`, not locally constant for the indiscrete topology. -/
def piInd : IndZ →* ℤˣ := zpowersHom ℤˣ (-1)

/-- No inertia at the closed points `v ∈ ℕ` of the indiscrete toy. -/
def inertiaInd : ℕ → Subgroup IndZ := fun _ => ⊥

/-- Frobenius `1 ∈ ℤ` at every closed point of the indiscrete toy. -/
def frobInd : ℕ → IndZ := fun _ => Multiplicative.ofAdd (1 : ℤ)

/-- `ψ = inr ∘ π ∘ pr₁` into `𝔾_m ⋊ ℤˣ` (`ℤˣ` acting by inversion). -/
def psiInd : IndZ × SL(2, Qbar) →* SemidirectLGroup invAct (.of ℚ Qbar) :=
  SemidirectProduct.inr.comp (piInd.comp (MonoidHom.fst _ _))

/-- `SL₂` as a group functor on `ℚ`-algebras. -/
def slTwo : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of SL(2, R)
  map φ := GrpCat.ofHom (Matrix.SpecialLinearGroup.map φ.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))

/-- `ψ(γ, h) = h`, from `Gal(F̄_2/F_2) × SL₂(ℝ)` into the split `SL₂(ℝ)`. -/
def psiSL : Gal(AlgebraicClosure (ZMod 2)/ZMod 2) × SL(2, ℝ) →*
    SemidirectLGroup (1 : Unit →* Aut slTwo) (.of ℚ ℝ) :=
  SemidirectProduct.inl.comp (MonoidHom.snd _ _)

/-- `σψ(γ)` for `ψ(γ, h) = h` is `diag(s^{-deg γ}, s^{deg γ})`. -/
theorem arthurLanglandsParameter_psiSL_left
    (γ : (zpowersHom Gal(AlgebraicClosure (ZMod 2)/ZMod 2)
      (FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)))).range.comap
        (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2))) :
    Subtype.val (α := Matrix (Fin 2) (Fin 2) ℝ) (arthurLanglandsParameter (1 : Unit →* Aut slTwo)
      (MonoidHom.id _) psiSL sqrtTwo sqrtTwo_sq γ).left =
      !![((sqrtTwo⁻¹ ^ Multiplicative.toAdd ((MonoidHom.id _).weilDegree γ) : ℝˣ) : ℝ), 0;
        0, (((sqrtTwo⁻¹ ^ Multiplicative.toAdd ((MonoidHom.id _).weilDegree γ))⁻¹ : ℝˣ) : ℝ)] :=
  rfl

/-- The generic matrix `(x_{ij})` over `ℚ[x_{ij}]`. -/
def genericMatrix : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) ℚ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The ideal `(det (x_{ij}) - 1)`. -/
def sl2Ideal : Ideal (MvPolynomial (Fin 2 × Fin 2) ℚ) :=
  Ideal.span {genericMatrix.det - 1}

/-- The coordinate ring `ℚ[x_{ij}] / (det - 1)` of `SL₂`. -/
abbrev sl2Ring : Type := MvPolynomial (Fin 2 × Fin 2) ℚ ⧸ sl2Ideal

/-- Evaluation of `ℚ[x_{ij}]` at a matrix. -/
def evalAt {R : Type} [CommRing R] [Algebra ℚ R] (M : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2 × Fin 2) ℚ →ₐ[ℚ] R :=
  MvPolynomial.aeval fun ij => M ij.1 ij.2

/-- Evaluating the generic determinant at `M` gives `det M`. -/
theorem evalAt_det {R : Type} [CommRing R] [Algebra ℚ R] (M : Matrix (Fin 2) (Fin 2) R) :
    evalAt M genericMatrix.det = M.det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [evalAt, genericMatrix]

/-- The generic determinant is `1` in `ℚ[x_{ij}] / (det - 1)`. -/
theorem mk_det : Ideal.Quotient.mk sl2Ideal genericMatrix.det = 1 := by
  rw [← map_one (Ideal.Quotient.mk sl2Ideal), Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

/-- The evaluation `ℚ[x_{ij}] / (det - 1) → R` at a point of `SL₂(R)`. -/
def evalSL {R : Type} [CommRing R] [Algebra ℚ R] (M : SL(2, R)) : sl2Ring →ₐ[ℚ] R :=
  Ideal.Quotient.liftₐ sl2Ideal (evalAt (M : Matrix (Fin 2) (Fin 2) R)) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_sub, map_one, evalAt_det, M.2, sub_self, mul_zero]

/-- The point of `SL₂(R)` of a homomorphism `ℚ[x_{ij}] / (det - 1) → R`. -/
def pointOf {R : Type} [CommRing R] [Algebra ℚ R] (f : sl2Ring →ₐ[ℚ] R) : SL(2, R) :=
  ⟨Matrix.of fun i j => f (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))), by
    have h := congrArg f mk_det
    rw [map_one, ← Ideal.Quotient.mkₐ_eq_mk ℚ, ← AlgHom.comp_apply, AlgHom.map_det] at h
    rw [← h]
    congr 1⟩

/-- `SL₂ = Spec ℚ[x_{ij}] / (det - 1)`: `slTwo` is corepresented by its coordinate ring. -/
def sl2Corep : (slTwo ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ sl2Ring) where
  homEquiv {R} :=
    { toFun := fun f => (pointOf f.hom : SL(2, R))
      invFun := fun M => CommAlgCat.ofHom (evalSL (show SL(2, R) from M))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro ij
        simp only [evalSL, evalAt, pointOf, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [Ideal.Quotient.lift_mk]
        simp
      right_inv := fun (M : SL(2, R)) => by
        apply Subtype.ext
        ext i j
        change evalAt (M : Matrix (Fin 2) (Fin 2) R) (MvPolynomial.X (i, j)) = M i j
        simp [evalAt] }
  homEquiv_comp _ _ := rfl

instance : (slTwo ⋙ forget GrpCat).IsCorepresentable := sl2Corep.isCorepresentable

/-- Every coordinate of a point `h ∈ SL₂(Q̄)` is a fixed polynomial over `ℚ` in the entries of
`h`. -/
theorem pointCoord_slTwo (f) : ∃ P : MvPolynomial (Fin 2 × Fin 2) ℚ, ∀ h : SL(2, Qbar),
    pointCoord (N := slTwo) (Ω := Qbar) h f =
      MvPolynomial.eval₂ (algebraMap ℚ Qbar) (fun ij => h ij.1 ij.2) P := by
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective
    (((slTwo ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
      (sl2Corep.homEquiv (𝟙 (CommAlgCat.of ℚ sl2Ring)))).hom f)
  refine ⟨P, fun h => ?_⟩
  have hh : h = (slTwo ⋙ forget GrpCat).map
      (sl2Corep.homEquiv.symm (show (slTwo ⋙ forget GrpCat).obj (.of ℚ Qbar) from h))
      (sl2Corep.homEquiv (𝟙 _)) := by
    rw [← sl2Corep.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  refine (congrArg (fun x => pointCoord (N := slTwo) (Ω := Qbar) x f) hh).trans ?_
  unfold pointCoord
  rw [← Functor.CorepresentableBy.homEquiv_symm_comp, CommAlgCat.hom_comp, AlgHom.comp_apply,
    ← hP]
  change evalSL h (Ideal.Quotient.mk _ P) = _
  rw [evalSL, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  rfl

/-- `-1 ∈ SL₂(ℚ)`. -/
def negOneQ : slTwo.obj (.of ℚ ℚ) := (⟨-1, by simp [Matrix.det_fin_two]⟩ : SL(2, ℚ))

/-- `-1 ∈ SL₂(Q̄)`, the image of `-1 ∈ SL₂(ℚ)`. -/
def negOneC : SL(2, Qbar) := (slTwo.map (CommAlgCat.ofHom (Algebra.ofId ℚ Qbar))).hom negOneQ

/-- The matrix of `negOneC` is `-1`. -/
theorem coe_negOneC : (negOneC : Matrix (Fin 2) (Fin 2) Qbar) = -1 := by
  change (-1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ Qbar) = -1
  ext i j
  simp only [Matrix.map_apply, Matrix.neg_apply, map_neg, Matrix.one_apply]
  split_ifs <;> simp

/-- The powers of `negOneC` are images of `ℚ`-points. -/
theorem negOneC_zpow (k : ℤ) : negOneC ^ k =
    (slTwo.map (CommAlgCat.ofHom (Algebra.ofId ℚ Qbar))).hom (negOneQ ^ k) :=
  (map_zpow _ _ _).symm

/-- `-1` is central in `SL₂(Q̄)`. -/
theorem negOneC_mem_center : negOneC ∈ Subgroup.center SL(2, Qbar) :=
  Subgroup.mem_center_iff.2 fun g => Subtype.ext (by simp [coe_negOneC])

/-- `(-1)² = 1` in `SL₂(Q̄)`. -/
theorem negOneC_sq : negOneC ^ 2 = 1 := Subtype.ext (by simp [coe_negOneC])

/-- `-1 ≠ 1` in `SL₂(Q̄)`. -/
theorem negOneC_ne_one : negOneC ≠ 1 := fun h => by
  have h00 := congrArg (fun g : SL(2, Qbar) => (g : Matrix (Fin 2) (Fin 2) Qbar) 0 0) h
  norm_num [coe_negOneC] at h00

/-- The toy Galois group `ℤ × ℤ`: degree and tame inertia. -/
abbrev GammaZ2 : Type := Multiplicative ℤ × Multiplicative ℤ

/-- `ᴸ(PGL₂)(Q̄) = SL₂(Q̄) ⋊ 1`. -/
abbrev LSL : Type := SemidirectLGroup (1 : Unit →* Aut slTwo) (.of ℚ Qbar)

/-- `ψ(γ, h) = (-1)^{c(γ)} h` for a character `c : ℤ × ℤ → ℤ` (`-1` is central). -/
def psiOf (c : GammaZ2 →* Multiplicative ℤ) : GammaZ2 × SL(2, Qbar) →* LSL :=
  SemidirectProduct.inl.comp (MonoidHom.noncommCoprod ((zpowersHom _ negOneC).comp c)
    (MonoidHom.id SL(2, Qbar)) fun _ h =>
      ((Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ negOneC_mem_center _)) h).symm)

/-- The `Ĝ`-component of `psiOf c (γ, h)` is `(-1)^{c(γ)} h`. -/
theorem psiOf_left (c : GammaZ2 →* Multiplicative ℤ) (x : GammaZ2 × SL(2, Qbar)) :
    (psiOf c x).left = negOneC ^ Multiplicative.toAdd (c x.1) * x.2 := rfl

/-- The inertia group `I_v = 0 × ℤ` at every closed point `v ∈ ℕ`. -/
def inertiaZ2 : ℕ → Subgroup GammaZ2 := fun _ => (MonoidHom.inr _ _).range

/-- Frobenius `(1, 0)` at every closed point. -/
def frobZ2 : ℕ → GammaZ2 := fun _ => (Multiplicative.ofAdd 1, 1)

/-- The Arthur parameter of the one-dimensional
representation `χ ∘ det` of `PGL₂` (`Ĝ = SL₂`, split) for the unramified quadratic character
`χ`: `ψ(γ, h) = χ(γ) h` with `χ(m, n) = (-1)^m` on the toy `Gal(F̄/F) = ℤ × ℤ` (degree, inertia),
`I_v = 0 × ℤ`, `Frob_v = (1, 0)`, over `E = ℚ`, `Ω = Q̄`. It is algebraic and non-constant on
`SL₂` (`ψ(1, h) = h`), takes the values `±1 ∈ SL₂(ℚ)` on `Gal(F̄/F)`, kills the non-trivial
inertia at every `v`, and its Frobenius eigenvalues `±1` are pure of weight `0`.
Catalogue: nt-def-arthur-parameter-4. -/
theorem isArthurParameter_sl2Sign :
    IsArthurParameter (E := ℚ) (Ω := Qbar) (1 : Unit →* Aut slTwo) 1 inertiaZ2 frobZ2
      (psiOf (MonoidHom.fst _ _)) where
  algebraic f := by
    obtain ⟨P, hP⟩ := pointCoord_slTwo f
    refine ⟨MvPolynomial.map (algebraMap ℚ Qbar) P, fun h => ?_⟩
    rw [MvPolynomial.eval_map, ← hP, psiOf_left]
    simp
  finite_extension := ⟨⊥, finiteDimensional_bot ℚ Qbar, fun γ f => by
    rw [psiOf_left, mul_one, negOneC_zpow]
    exact pointCoord_map_mem_bot _ f⟩
  continuous_coord f := continuous_of_discreteTopology
  isLocallyConstant_right := IsLocallyConstant.of_discrete _
  unramified := ⟨∅, Set.finite_empty, fun v _ γ hγ => by
    obtain ⟨n, rfl⟩ := hγ
    refine MonoidHom.mem_ker.2 (SemidirectProduct.ext ?_ (Subsingleton.elim _ _))
    rw [MonoidHom.comp_apply, psiOf_left]
    show negOneC ^ Multiplicative.toAdd (1 : Multiplicative ℤ) * 1 = (1 : SL(2, Qbar))
    rw [toAdd_one, zpow_zero, mul_one]⟩
  rightHom_comp := MonoidHom.ext fun _ => Subsingleton.elim _ _
  pure := ⟨∅, Set.finite_empty, fun v _ W _ _ _ r n x _ _ hx => by
    have h : ((psiOf (MonoidHom.fst _ _)) (frobZ2 v, 1) ^ n).left ^ 2 = 1 := by
      rw [← map_pow, psiOf_left, Prod.pow_snd, one_pow, mul_one]
      exact zpow_sq_eq_one negOneC_sq _
    exact pure_of_pow_eq_one two_pos
      (pow_eq_one_of_hasEigenvalue (val_pow_of (r.app (.of ℚ Qbar)).hom _ 2 h) hx)⟩

/-- Non-instance of `IsArthurParameter`: `ψ(γ, h) = (-1)^n h` for `γ = (m, n)` is
non-trivial on the inertia group `I_v = 0 × ℤ` at every closed point `v`, so it is not an
Arthur parameter.
Catalogue: nt-def-arthur-parameter-4. -/
theorem not_isArthurParameter_sl2Ramified :
    ¬ IsArthurParameter (E := ℚ) (Ω := Qbar) (1 : Unit →* Aut slTwo) 1 inertiaZ2 frobZ2
      (psiOf (MonoidHom.snd _ _)) := by
  rintro ⟨-, -, -, -, ⟨S, hS, h⟩, -, -⟩
  obtain ⟨v, hv⟩ := hS.exists_notMem
  have hmem : MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative.ofAdd 1) ∈
      inertiaZ2 v := ⟨_, rfl⟩
  have h1 := MonoidHom.mem_ker.1 (h v hv hmem)
  have h2 := congrArg SemidirectProduct.left h1
  rw [MonoidHom.comp_apply, psiOf_left] at h2
  simp at h2
  exact negOneC_ne_one h2

section General

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] [CharZero Ω] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic E Ω] [TopologicalSpace Ω] [IsTopologicalRing Ω]
  {N : CommAlgCat.{0} E ⥤ GrpCat.{0}}
  [(N ⋙ forget GrpCat).IsCorepresentable] {Γf : Type} [Group Γf] [Finite Γf] (act : Γf →* Aut N)
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] {V : Type} (inertia : V → Subgroup Γ) (frob : V → Γ)

/-- Characterisation 1: `Ĝ(Ω)`-conjugation `ψ' = inl n · ψ · (inl n)⁻¹` preserves
`IsArthurParameter`, so `ArthurParameter` is the set of `Ĝ(Ω)`-conjugacy classes of Arthur
parameters. As in the source, `Ĝ` is of finite type (its coordinate ring is a finitely generated
`E`-algebra); without it, conjugation can leave the finite extension `E'/E`. The local constancy
of `π : Gal(F̄/F) → Gal(F̃/F)` that continuity needs follows from `isLocallyConstant_right` and
`rightHom_comp`.
Catalogue: nt-def-arthur-parameter-4. -/
theorem isArthurParameter_conj (π : Γ →* Γf)
    [Algebra.FiniteType E (ringOfFunctions (C := CommAlgCat.{0} E) (N ⋙ forget GrpCat))]
    (ψ ψ' : Γ × SL(2, Ω) →* SemidirectLGroup act (.of E Ω))
    (n : N.obj (.of E Ω)) (hψ' : ∀ x, ψ' x = .inl n * ψ x * (.inl n)⁻¹)
    (h : IsArthurParameter act π inertia frob ψ) : IsArthurParameter act π inertia frob ψ' := by
  obtain ⟨halg, ⟨E', hE', hfin⟩, hcont, hlc, ⟨S, hS, hunr⟩, hright, ⟨S', hS', hpure⟩⟩ := h
  let c : Γf → N.obj (.of E Ω) := fun y =>
    (SemidirectProduct.inr y * SemidirectProduct.inl n⁻¹ * (SemidirectProduct.inr y)⁻¹ :
      SemidirectLGroup act (.of E Ω)).left
  have hr : ∀ x, (ψ x).right = π x.1 := fun x => DFunLike.congr_fun hright x
  have hπ : IsLocallyConstant π := by
    convert hlc using 1
    exact funext fun γ => (hr (γ, 1)).symm
  have hr' : ∀ x, (ψ' x).right = π x.1 := fun x => by
    rw [hψ', SemidirectProduct.mul_right, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right, SemidirectProduct.right_inl, inv_one, one_mul, mul_one, hr]
  have hl : ∀ x, (ψ' x).left = n * (ψ x).left * c (π x.1) := fun x => by
    rw [hψ', conj_left, hr]
  have hc1 : c 1 = n⁻¹ := by
    simp only [c, map_one, one_mul, inv_one, mul_one, SemidirectProduct.left_inl]
  refine ⟨fun f => ?_, ?_, fun f => ?_, ?_, ⟨S, hS, fun v hv γ hγ => ?_⟩, ?_,
    ⟨S', hS', fun v hv W _ _ _ r k x hk h1 hx => ?_⟩⟩
  ·
    obtain ⟨T, hT⟩ := exists_coord_mul_mul n (c 1) f
    have key : ∀ T : Ω ⊗[E] ringOfFunctions (C := CommAlgCat.{0} E) (N ⋙ forget GrpCat),
        ∃ P : MvPolynomial (Fin 2 × Fin 2) Ω, ∀ h : SL(2, Ω),
          evAt (ψ (1, h)).left T = MvPolynomial.eval (fun ij => h ij.1 ij.2) P := by
      intro T
      induction T using TensorProduct.induction_on with
      | zero => exact ⟨0, fun h => by simp⟩
      | tmul w a =>
        obtain ⟨P, hP⟩ := halg a
        exact ⟨MvPolynomial.C w * P, fun h => by rw [evAt_tmul, hP, map_mul, MvPolynomial.eval_C]⟩
      | add x y hx hy =>
        obtain ⟨P, hP⟩ := hx
        obtain ⟨Q, hQ⟩ := hy
        exact ⟨P + Q, fun h => by rw [map_add, hP, hQ, map_add]⟩
    obtain ⟨P, hP⟩ := key T
    exact ⟨P, fun h => by rw [hl, ← hP, ← hT, map_one]⟩
  ·
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := E)
      (A := ringOfFunctions (C := CommAlgCat.{0} E) (N ⋙ forget GrpCat))
    let pts : Option Γf → N.obj (.of E Ω) := fun o => o.elim n c
    let K0 : IntermediateField E Ω := IntermediateField.adjoin E
      (Set.range fun z : Option Γf × s => pointCoord (pts z.1) z.2)
    have : Finite (Set.range fun z : Option Γf × s => pointCoord (pts z.1) z.2) :=
      (Set.finite_range _).to_subtype
    have : FiniteDimensional E K0 := IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hK0 : ∀ o f, pointCoord (pts o) f ∈ K0 := fun o f => by
      have hle : Algebra.adjoin E (s : Set _) ≤ K0.toSubalgebra.comap (pointCoord (pts o)) :=
        Algebra.adjoin_le fun a ha => IntermediateField.subset_adjoin _ _ ⟨(o, ⟨a, ha⟩), rfl⟩
      exact hle (hs.symm ▸ Algebra.mem_top)
    refine ⟨E' ⊔ K0, inferInstance, fun γ f => ?_⟩
    have hmem : ∀ a : N.obj (.of E Ω), (∀ f, pointCoord a f ∈ K0) →
        a ∈ (N.map (CommAlgCat.ofHom (E' ⊔ K0).val)).hom.range := fun a ha =>
      (mem_range_map_iff _ a).2 fun f => le_sup_right (a := E') (ha f)
    have := mul_mem (mul_mem (hmem n (hK0 none)) ((mem_range_map_iff _ _).2 fun f =>
      le_sup_left (b := K0) (hfin γ f))) (hmem (c (π γ)) (hK0 (some (π γ))))
    rw [hl]
    exact (mem_range_map_iff _ _).1 this f
  ·
    choose T hT using fun y => exists_coord_mul_mul n (c y) f
    have key : ∀ T : Ω ⊗[E] ringOfFunctions (C := CommAlgCat.{0} E) (N ⋙ forget GrpCat),
        Continuous fun γ => evAt (ψ (γ, 1)).left T := by
      intro T
      induction T using TensorProduct.induction_on with
      | zero => simpa only [map_zero] using continuous_const
      | tmul w a =>
        simp only [evAt_tmul]
        exact continuous_const.mul (hcont a)
      | add x y hx hy =>
        simp only [map_add]
        exact hx.add hy
    refine continuous_iff_continuousAt.2 fun γ0 => (key (T (π γ0))).continuousAt.congr ?_
    filter_upwards [(hπ.isOpen_fiber (π γ0)).mem_nhds rfl] with γ hγ
    change π γ = π γ0 at hγ
    rw [hl, hT, ← hγ]
  ·
    convert hπ using 1
    exact funext fun γ => hr' (γ, 1)
  ·
    have h1 : ψ (γ, 1) = 1 := MonoidHom.mem_ker.1 (hunr v hv hγ)
    exact MonoidHom.mem_ker.2 (by rw [MonoidHom.comp_apply, MonoidHom.inl_apply, hψ', h1, mul_one,
      mul_inv_cancel])
  ·
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.comp_apply, hψ', map_mul, map_mul, map_inv, SemidirectProduct.rightHom_inl,
      one_mul, inv_one, mul_one]
    exact DFunLike.congr_fun hright x
  ·
    have hp : ψ' (frob v, 1) ^ k =
        .inl n * ψ (frob v, 1) ^ k * (.inl n)⁻¹ := by rw [hψ', conj_pow]
    have hk1 : (ψ (frob v, 1) ^ k).right = 1 := by
      rw [hp, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
        SemidirectProduct.inv_right, SemidirectProduct.right_inl, inv_one, one_mul, mul_one] at h1
      exact h1
    refine hpure v hv W r k x hk hk1 ?_
    have hleft : (ψ' (frob v, 1) ^ k).left = n * (ψ (frob v, 1) ^ k).left * n⁻¹ := by
      rw [hp, conj_left, hk1]
      exact congrArg (n * (ψ (frob v, 1) ^ k).left * ·) hc1
    rw [hleft, map_mul, map_mul, map_inv] at hx
    exact hasEigenvalue_of_conj _ _ hx

/-- For `π` trivial, the trivial homomorphism is an Arthur parameter.
Catalogue: nt-def-arthur-parameter-4. -/
theorem isArthurParameter_one : IsArthurParameter (Ω := Ω) act 1 inertia frob 1 where
  algebraic f := ⟨MvPolynomial.C (pointCoord (1 : SemidirectLGroup act (.of E Ω)).left f),
    fun h => by simp⟩
  finite_extension := ⟨⊥, finiteDimensional_bot E Ω, fun γ f => by
    rw [MonoidHom.one_apply, SemidirectProduct.one_left,
      ← map_one (N.map (CommAlgCat.ofHom (Algebra.ofId E Ω))).hom]
    exact pointCoord_map_mem_bot _ f⟩
  continuous_coord f := by simp only [MonoidHom.one_apply]; exact continuous_const
  isLocallyConstant_right := IsLocallyConstant.const 1
  unramified := ⟨∅, Set.finite_empty, fun v _ γ _ => rfl⟩
  rightHom_comp := by rw [MonoidHom.comp_one, MonoidHom.one_comp]
  pure := ⟨∅, Set.finite_empty, fun v _ W _ _ _ r n x _ _ hx =>
    pure_of_pow_eq_one one_pos
      (pow_eq_one_of_hasEigenvalue (val_pow_of (r.app (.of E Ω)).hom _ 1 (by simp)) hx)⟩

end General

/-- The sign character `n ↦ (-1)ⁿ` into the split `𝔾_m` (Frobenius eigenvalue `-1`, pure of
weight `0`, not `1`) is an Arthur parameter.
Catalogue: nt-def-arthur-parameter-4. -/
theorem isArthurParameter_sign :
    IsArthurParameter (E := ℚ) (Ω := Qbar) (1 : Unit →* Aut Gm) 1 inertiaN frobN
      (charParam (-1)) where
  algebraic f := ⟨MvPolynomial.C (pointCoord (1 : LGm).left f), fun h => by
    rw [MvPolynomial.eval_C, charParam_left, toAdd_one, zpow_zero]
    rfl⟩
  finite_extension := ⟨⊥, finiteDimensional_bot ℚ Qbar, fun γ f => by
    rw [charParam_left, gmPt_neg_one, ← map_zpow]
    exact pointCoord_map_mem_bot _ f⟩
  continuous_coord f := continuous_of_discreteTopology
  isLocallyConstant_right := IsLocallyConstant.of_discrete _
  unramified := ⟨∅, Set.finite_empty, fun v _ γ hγ => by
    rw [show γ = 1 from Subgroup.mem_bot.1 hγ]; exact one_mem _⟩
  rightHom_comp := MonoidHom.ext fun _ => Subsingleton.elim _ _
  pure := ⟨∅, Set.finite_empty, fun v _ W _ _ _ r n x _ _ hx => by
    have h : ((charParam (-1)) (frobN v, 1) ^ n).left ^ 2 = 1 := by
      rw [← map_pow, charParam_left]
      exact zpow_sq_eq_one (neg_one_sq : ((-1 : Qbarˣ)) ^ 2 = 1) _
    exact pure_of_pow_eq_one two_pos
      (pow_eq_one_of_hasEigenvalue (val_pow_of (r.app (.of ℚ Qbar)).hom _ 2 h) hx)⟩

/-- Non-instance for (A1): `n ↦ 2ⁿ` into `𝔾_m` is unramified, continuous and rational, but its
Frobenius eigenvalue `2` on the standard representation is not pure of weight `0`.
Catalogue: nt-def-arthur-parameter-4. -/
theorem not_isArthurParameter_two :
    ¬ IsArthurParameter (E := ℚ) (Ω := Qbar) (1 : Unit →* Aut Gm) 1 inertiaN frobN
      (charParam two) := by
  rintro ⟨-, -, -, -, -, -, S, hS, h⟩
  obtain ⟨v, hv⟩ := hS.exists_notMem
  have hx : Module.End.HasEigenvalue
      ((scalarRep.app (.of ℚ Qbar)).hom ((charParam two) (frobN v, 1) ^ 1).left).val
      (Units.val (α := Qbar) ((charParam two) (frobN v, 1) ^ 1).left) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : Qbar) ⊗ₜ[ℚ] (1 : ℚ))
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 => ?_⟩)
    · rfl
    · have h1 := congrArg (TensorProduct.rid ℚ Qbar) h0
      simp at h1
  have hx2 : Units.val (α := Qbar) ((charParam two) (frobN v, 1) ^ 1).left = 2 := by
    rw [pow_one, charParam_left]
    change Units.val (two ^ (1 : ℤ)) = 2
    rw [zpow_one]
    rfl
  have hp := h v hv ℚ scalarRep 1 _ one_pos rfl hx
  rw [hx2] at hp
  have hmin : minpoly ℚ (2 : Qbar) = X - C 2 := by
    have := minpoly.eq_X_sub_C Qbar (2 : ℚ)
    rwa [map_ofNat] at this
  have h2 := hp.2 2 (by rw [hmin]; simp)
  norm_num at h2

/-- Non-instance for the compatibility with `ᴸG → Gal(F̃/F)`: for `Γf = ℤ/2` and `π` the
reduction `ℤ → ℤ/2`, the trivial homomorphism is not an Arthur parameter.
Catalogue: nt-def-arthur-parameter-4. -/
theorem not_isArthurParameter_one_nonsplit :
    ¬ IsArthurParameter (E := ℚ) (Ω := Qbar) (1 : Multiplicative (ZMod 2) →* Aut Gm)
      (Int.castAddHom (ZMod 2)).toMultiplicative inertiaN frobN 1 := by
  intro h
  have h0 := h.rightHom_comp
  rw [MonoidHom.comp_one] at h0
  have h1 := DFunLike.congr_fun h0 (Multiplicative.ofAdd 1, 1)
  have h2 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := by
    simpa using h1
  exact absurd h2 (by decide)

/-- Non-instance for the continuity of the `Gal(F̃/F)`-component: on `Γ = ℤ` with the indiscrete
topology, `ℤˣ` acting on `𝔾_m` by inversion and `π(m) = (-1)^m`, `ψ = inr ∘ π ∘ pr₁` satisfies
every other clause (its `Ĝ`-component is `1`, `rightHom ∘ ψ = π ∘ pr₁`), but `γ ↦ ψ(γ, 1).right`
takes both values `±1` on a space whose only open sets are `∅` and `ℤ`. Without this clause `ψ`
would be an Arthur parameter whose `Ĝ(Q̄)`-conjugate by `2` is not.
Catalogue: nt-def-arthur-parameter-4. -/
theorem not_isArthurParameter_indiscrete :
    ¬ IsArthurParameter (E := ℚ) (Ω := Qbar) invAct piInd inertiaInd frobInd psiInd := by
  rintro ⟨-, -, -, hlc, -, -, -⟩
  have ho := hlc.isOpen_fiber 1
  have h1 : (1 : IndZ) ∈ {γ : IndZ | (psiInd (γ, 1)).right = 1} := by
    change piInd 1 = 1
    exact map_one _
  have hg : Multiplicative.ofAdd (1 : ℤ) ∉ {γ : IndZ | (psiInd (γ, 1)).right = 1} := by
    change zpowersHom ℤˣ (-1) (Multiplicative.ofAdd (1 : ℤ)) ≠ 1
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
    decide
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h0
  · rw [h0] at h1
    exact h1
  · exact hg (h0 ▸ Set.mem_univ _)

/-- The classes of the sign and trivial parameters into the split `𝔾_m` differ
(conjugation by `Ĝ(Q̄)` is trivial there).
Catalogue: nt-def-arthur-parameter-4. -/
theorem arthurParameter_sign_ne_one :
    (Quot.mk _ ⟨charParam (-1), isArthurParameter_sign⟩ :
        ArthurParameter (E := ℚ) Qbar (1 : Unit →* Aut Gm) 1 inertiaN frobN) ≠
      Quot.mk _ ⟨1, isArthurParameter_one _ _ _⟩ := by
  intro h
  have h1 := congrArg (Quot.lift (fun ψ : {ψ : Multiplicative ℤ × SL(2, Qbar) →* LGm //
    IsArthurParameter (E := ℚ) (Ω := Qbar) (1 : Unit →* Aut Gm) 1 inertiaN frobN ψ} => ψ.1) ?_) h
  · have h2 := congrArg SemidirectProduct.left (DFunLike.congr_fun h1 (Multiplicative.ofAdd 1, 1))
    rw [charParam_left] at h2
    have h3 : ((-1 : Qbarˣ) ^ (1 : ℤ) : Qbarˣ) = 1 := h2
    rw [zpow_one] at h3
    have h4 := congrArg Units.val h3
    norm_num at h4
  · rintro a b ⟨n, hn⟩
    exact MonoidHom.ext fun x => by rw [hn x, inl_conj]

/-- Test for (A2): over the split torus, the trivial parameter is elliptic (its centraliser
`Q̄ˣ` is infinite, but equal to `Z(Ĝ)^{Γf}`).
Catalogue: nt-def-arthur-parameter-4. -/
theorem isEllipticArthurParameter_split :
    IsEllipticArthurParameter (E := ℚ) (Ω := Qbar) (1 : Unit →* Aut Gm) 1 inertiaN frobN 1 := by
  refine ⟨isArthurParameter_one _ _ _, @Finite.of_subsingleton _ ⟨fun a b => ?_⟩⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Subgroup.mem_comap.2
    (Subgroup.mem_center_iff.2 fun g => (mul_inv_eq_iff_eq_mul.1 (inl_conj _ g)).symm)))

/-- Non-instance for (A2): for `ℤˣ` acting on `𝔾_m` by inversion and `π = 1`, the trivial
parameter has centraliser `Q̄ˣ` but `Z(Ĝ)^{Γf} = {±1}`, of infinite index, so it is not elliptic.
Catalogue: nt-def-arthur-parameter-4. -/
theorem not_isEllipticArthurParameter_inversion :
    ¬ IsEllipticArthurParameter (E := ℚ) (Ω := Qbar) invAct (1 : Multiplicative ℤ →* ℤˣ) inertiaN
      frobN 1 := by
  rintro ⟨-, hfin⟩
  refine not_finite_quotient (Subgroup.Normal.comap inferInstance _) (gmPt two)
    (Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 ?_)) (fun i hi hz => ?_) hfin
  · rintro _ ⟨x, rfl⟩
    exact (one_mul _).trans (mul_one _).symm
  · have hl := congrArg SemidirectProduct.left
      (Subgroup.mem_center_iff.1 (Subgroup.mem_comap.1 hz) (SemidirectProduct.inr (-1 : ℤˣ)))
    change 1 * (gmPt two ^ i) ^ ((-1 : ℤˣ) : ℤ) = gmPt two ^ i * 1 ^ ((1 : ℤˣ) : ℤ) at hl
    change (1 : Qbarˣ) * ((two : Qbarˣ) ^ i) ^ ((-1 : ℤˣ) : ℤ) =
      (two : Qbarˣ) ^ i * (1 : Qbarˣ) ^ ((1 : ℤˣ) : ℤ) at hl
    have hq : ((2 : Qbar) ^ i)⁻¹ = (2 : Qbar) ^ i := by
      simpa [two] using congrArg Units.val hl
    have h2 : ((2 ^ (2 * i) : ℕ) : Qbar) = ((1 : ℕ) : Qbar) := by
      push_cast
      rw [pow_mul', sq]
      nth_rewrite 1 [← hq]
      exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    exact (Nat.one_lt_pow (by omega) (by norm_num)).ne' (Nat.cast_injective h2)

/-- For `q = 2`, `s = √2` and `ψ(γ, h) = h`, `σψ(F) = diag(|F|^{1/2}, |F|^{-1/2}) =
diag(2^{-1/2}, 2^{1/2})` at the geometric Frobenius `F` (`|F| = q^{-1}`).
Catalogue: nt-con-langlands-parameter-associated-to-an-arthur-parameter. -/
theorem arthurLanglandsParameter_frob :
    Subtype.val (α := Matrix (Fin 2) (Fin 2) ℝ) (arthurLanglandsParameter (1 : Unit →* Aut slTwo)
      (MonoidHom.id _) psiSL sqrtTwo sqrtTwo_sq frobW).left =
      !![(Real.sqrt 2)⁻¹, 0; 0, Real.sqrt 2] := by
  rw [arthurLanglandsParameter_psiSL_left, weilDegree_frobW]
  simp [sqrtTwo]

/-- `σψ(F²) = diag(q^{-1}, q) = diag(1/2, 2)`: the half-norm is a character and `s² = q`.
Catalogue: nt-con-langlands-parameter-associated-to-an-arthur-parameter. -/
theorem arthurLanglandsParameter_frob_sq :
    Subtype.val (α := Matrix (Fin 2) (Fin 2) ℝ) (arthurLanglandsParameter (1 : Unit →* Aut slTwo)
      (MonoidHom.id _) psiSL sqrtTwo sqrtTwo_sq frobW2).left = !![1 / 2, 0; 0, 2] := by
  rw [arthurLanglandsParameter_psiSL_left, weilDegree_frobW2]
  have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp [sqrtTwo, h]

/-- Degenerate case: for `ψ = φ ∘ pr₁` trivial on `SL₂`, `σψ` is `φ` restricted to the Weil
group `ρ⁻¹⟨F⟩` (the `SL₂` twist by `diag(|γ|^{1/2}, |γ|^{-1/2})` is invisible).
Catalogue: nt-con-langlands-parameter-associated-to-an-arthur-parameter. -/
theorem arthurLanglandsParameter_comp_fst {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {N : CommAlgCat.{0} E ⥤ GrpCat.{0}} {Γf : Type} [Group Γf] (act : Γf →* Aut N) {Γ : Type}
    [Group Γ] {k kbar : Type} [Field k] [Fintype k] [Field kbar] [Algebra k kbar]
    [Algebra.IsAlgebraic k kbar] [IsAlgClosed kbar] (ρ : Γ →* Gal(kbar/k))
    (φ : Γ →* SemidirectLGroup act (.of E Ω)) (s : Ωˣ) (hs : (s : Ω) ^ 2 = Fintype.card k) :
    arthurLanglandsParameter act ρ (φ.comp (MonoidHom.fst Γ SL(2, Ω))) s hs =
      φ.comp ρ.weilGroup.subtype :=
  MonoidHom.ext fun _ => rfl

end LanglandsDual.ArthurParameterSanity
