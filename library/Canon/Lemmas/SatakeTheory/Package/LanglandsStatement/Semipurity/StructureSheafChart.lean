import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Canon.Lemmas.LanglandsStatement.Semipurity.CoordinateRegular
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenBase

/-!
# Local cohomology of the structure sheaf along a coordinate subspace

Let `U` be an affine open with coordinates of a scheme over a field of characteristic zero and `Y`
the zero locus in `U` of `m` of them. The extensions by `O` with supports in `Y`, as D-modules, are
concentrated in degree `m`, and there the classes killed by the `m` coordinates are the multiples
of one class with annihilator their ideal, killed by the remaining coordinate derivatives.

## Main definitions

* `Semipurity.localModule`: the extensions of the free sheaf on an open with supports in a subset,
  as a module over the sections of the sheaf of rings.
* `Semipurity.functionOperators`, `Semipurity.coordinateFrame`: functions and coordinate
  derivatives as sections of the sheaf of differential operators.

## Main results

* `Semipurity.hasSocle_structureModule`, `Semipurity.exists_coordinateSocle_structureModule`.
* `Semipurity.ext_structureModule`: extensions with supports in `Y` are extensions of the sections
  over `U` by `localModule`.
-/

universe s t v w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry
  LanglandsStatement

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

section Ring

variable {D : Type v}

/-- A ring homomorphism, read with an equal structure on its target. -/
def homOfEq {A : Type t} [NonAssocSemiring A] {r' r : Semiring D} (h : r' = r)
    (f : @RingHom A D _ r'.toNonAssocSemiring) : A →+* D where
  toFun := @DFunLike.coe _ _ _ (@RingHom.instFunLike A D _ r'.toNonAssocSemiring) f
  map_one' := by subst h; exact map_one f
  map_mul' := by subst h; exact map_mul f
  map_zero' := by subst h; exact map_zero f
  map_add' := by subst h; exact map_add f

theorem homOfEq_bijective {A : Type t} [NonAssocSemiring A] {r' r : Semiring D} (h : r' = r)
    {f : @RingHom A D _ r'.toNonAssocSemiring} (hf : Function.Bijective
      (@DFunLike.coe _ _ _ (@RingHom.instFunLike A D _ r'.toNonAssocSemiring) f)) :
    Function.Bijective (homOfEq h f) :=
  hf

/-- A frame of operators, read with an equal structure on the operators. -/
def frameOfEq {A : Type t} [CommRing A] {n : ℕ} {r' r : Ring D} (h : r' = r)
    (Φ : @DifferentialFrame A D _ r' n) : DifferentialFrame A D n where
  coeff := homOfEq (congrArg (@Ring.toSemiring D) h) (@DifferentialFrame.coeff A D _ r' n Φ)
  der := @DifferentialFrame.der A D _ r' n Φ
  op := @DifferentialFrame.op A D _ r' n Φ
  op_commute := by subst h; exact Φ.op_commute
  op_coeff := by subst h; exact Φ.op_coeff
  normalForm_bijective := by subst h; exact Φ.normalForm_bijective

theorem mem_orderLT_frameOfEq {A : Type t} [CommRing A] {n : ℕ} {r' r : Ring D} (h : r' = r)
    {Φ : @DifferentialFrame A D _ r' n} {d : ℕ} {P : D}
    (hP : P ∈ @DifferentialFrame.orderLT A D _ r' n Φ d) : P ∈ (frameOfEq h Φ).orderLT d := by
  subst h
  exact hP

theorem isNoetherianRing_of_eq {r' r : Semiring D} (h : r' = r) (hD : @IsNoetherianRing D r') :
    IsNoetherianRing D :=
  h ▸ hD

theorem finite_of_eq {r' r : Semiring D} (h : r' = r) {N : Type t} [AddCommMonoid N]
    {m' : @Module D N r' _} {m : @Module D N r _}
    (hm : ∀ P x, @HSMul.hSMul D N N (@instHSMul D N m'.toSMul) P x =
      @HSMul.hSMul D N N (@instHSMul D N m.toSMul) P x)
    (hN : @Module.Finite D N r' _ m') : Module.Finite D N := by
  subst h
  obtain rfl : m' = m := Module.ext' _ _ hm
  exact hN

/-- The module `L` over `D` has an element killed by the operators in `Z` which generates the socle
of elements `x` of `A`, acting through `ψ`: they act locally nilpotently, the elements they kill are
the multiples of the generator, and its annihilator is the ideal of the `x`. -/
def HasSocle {A : Type t} [CommRing A] [Ring D] (ψ : A →+* D) {m : ℕ} (x : Fin m → A) (Z : Set D)
    (L : ModuleCat.{w} D) : Prop :=
  ∃ ε : L, (∀ y ∈ Set.range x, ∀ ℓ : L, ∃ a : ℕ, ψ (y ^ a) • ℓ = 0) ∧
    (∀ a, ψ a • ε = 0 ↔ a ∈ Ideal.span (Set.range x)) ∧
    (∀ ℓ : L, (∀ y ∈ Set.range x, ψ y • ℓ = 0) → ∃ a, ψ a • ε = ℓ) ∧ ∀ P ∈ Z, P • ε = 0

/-- The two ways to the semiring structure of a subalgebra of a product of endomorphism rings. -/
theorem toSemiring_eq {k : Type u} [CommRing k] {ι : Type u} {N : ι → Type u}
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] (S : Subalgebra k (∀ i, Module.End k (N i))) :
    Subalgebra.toSemiring S = (Subalgebra.toRing S).toSemiring :=
  rfl

theorem heq_ring_of_eq {R : RingCat.{u}} {D : Type u} [r : Ring D] (h : R = RingCat.of D) :
    HEq r (inferInstance : Ring R) := by
  subst h
  rfl

end Ring

section Chart

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{w} (SheafOfModules.{u} R)] {A : Type t} [CommRing A] {W : Opens X}
  {ψ : A →+* R.obj.obj (op W)} {Y : Set X} {hY : IsLocallyClosed Y} {O : SheafOfModules.{u} R}
  {m : ℕ}

theorem map_smul_chartExt (P : R.obj.obj (op W)) (ℓ : ChartExt ψ le_rfl hY O m) :
    R.obj.map (homOfLE (le_refl W)).op P • ℓ =
      (show localExtModule W hY O m from P • (show localExtModule W hY O m from ℓ)) :=
  congrArg (fun s : R.obj.obj (op W) => s • (show localExtModule W hY O m from ℓ))
    (map_homOfLE_rfl P)

theorem smul_chartExt (a : A) (ℓ : ChartExt ψ le_rfl hY O m) :
    a • ℓ = (show localExtModule W hY O m from ψ a • (show localExtModule W hY O m from ℓ)) :=
  (chartExt_smul a ℓ).trans (map_smul_chartExt (ψ a) ℓ)

variable {B : A → Opens X} {hB : ∀ f, B f ≤ W}
  (hext : ∀ p, Subsingleton (Ext.{w} (SheafOfModules.freeOn R W) O (p + 1)))
  (hextB : ∀ f p, Subsingleton (Ext.{w} (SheafOfModules.freeOn R (B f)) O (p + 1)))
  (hunit : ∀ f, Function.Bijective fun s : O.val.obj (op (B f)) =>
    R.obj.map (homOfLE (hB f)).op (ψ f) • s)
  (hsurj : ∀ f (s : O.val.obj (op (B f))), ∃ (a : ℕ) (t : O.val.obj (op W)),
    R.obj.map (homOfLE (hB f)).op (ψ (f ^ a)) • s = O.val.map (homOfLE (hB f)).op t)
  (hzero : ∀ f (s : O.val.obj (op W)), O.val.map (homOfLE (hB f)).op s = 0 →
    ∃ a : ℕ, ψ (f ^ a) • s = 0)
  {ε₀ : O.val.obj (op W)} (hε₀ : Function.Bijective fun a : A => ψ a • ε₀)
  {k : Type s} [Field k] [CharZero k] [Algebra k A] [IsNoetherianRing A]

include hext hextB hunit hsurj hzero hε₀ in
/-- Extensions with supports in the locus of some coordinates are concentrated in their number,
where the socle of the coordinates has one generator, killed by the operators which kill `ε₀` and
act on the functions by derivations killing the coordinates. -/
theorem hasSocle_localExtModule (hBmul : ∀ f g, B (f * g) = B f ⊓ B g)
    (x : Fin m → A) (D : Fin m → R.obj.obj (op W)) (δ : Fin m → Derivation k A A)
    (hD : ∀ i a, D i * ψ a = ψ a * D i + ψ (δ i a)) (hDD : ∀ i j, Commute (D i) (D j))
    (hdual : ∀ i, δ i (x i) = 1) (hortho : Pairwise fun i j => δ i (x j) = 0)
    (hYeq : Y = (W : Set X) \ ⋃ j, ↑(B (x j))) :
    (∀ p, p ≠ m → Subsingleton (LocalExt W hY O p)) ∧
      HasSocle ψ x {P | P • ε₀ = 0 ∧ ∃ δ₀ : Derivation k A A,
        (∀ a, P * ψ a = ψ a * P + ψ (δ₀ a)) ∧ ∀ j, δ₀ (x j) = 0} (localExtModule W hY O m) := by
  obtain ⟨H₀, ε₁, hε₁, hor₁⟩ := exists_coordinateSocle_zero (hW := W.isOpen.isLocallyClosed)
    hext hextB hunit hsurj hzero hε₀
  obtain ⟨H, ε, hε, hor⟩ := exists_coordinateSocle hBmul H₀ hε₁ x D δ hD hDD
    hdual hortho (isSMulRegular_quotient_span δ hdual hortho) Y hY hYeq
  refine ⟨H.subsingleton, ε, ?_, fun a => ?_, fun ℓ hℓ => ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩ ℓ
    obtain ⟨a, ha⟩ := hε.nilpotent j ℓ
    exact ⟨a, (smul_chartExt _ _).symm.trans ha⟩
  · exact (Eq.congr_left (smul_chartExt a ε)).symm.trans (hε.smul_eq_zero_iff a)
  · obtain ⟨a, ha⟩ := hε.exists_eq_smul ℓ fun j => (smul_chartExt _ _).trans (hℓ _ ⟨j, rfl⟩)
    exact ⟨a, (smul_chartExt a ε).symm.trans ha.symm⟩
  · rintro P ⟨h₀, δ₀, h, h'⟩
    exact (map_smul_chartExt P ε).symm.trans (hor P δ₀ h h' (hor₁ P h₀))

end Chart

section Space

variable {X : Type u} [TopologicalSpace X] {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{w} (SheafOfModules.{u} R)] {A : Type t} [CommRing A] {W : Opens X}
  {ψ : A →+* R.obj.obj (op W)} {Y : Set X} {hY : IsLocallyClosed Y} {O : SheafOfModules.{u} R}
  {m : ℕ}

/-- The extensions of the free sheaf on an open with supports in a locally closed subset, as a
module over the sections of the sheaf of rings. -/
def localModule (W : Opens X) {Y : Set X} (hY : IsLocallyClosed Y) (O : SheafOfModules.{u} R)
    (m : ℕ) : ModuleCat.{w} (R.obj.obj (op W)) :=
  localExtModule (X := TopCat.of X) W hY O m

variable {B : A → Opens X} {hB : ∀ f, B f ≤ W}
  (hext : ∀ p, Subsingleton (Ext.{w} (SheafOfModules.freeOn (X := TopCat.of X) R W) O (p + 1)))
  (hextB : ∀ f p, Subsingleton
    (Ext.{w} (SheafOfModules.freeOn (X := TopCat.of X) R (B f)) O (p + 1)))
  (hunit : ∀ f, Function.Bijective fun s : O.val.obj (op (B f)) =>
    R.obj.map (homOfLE (hB f)).op (ψ f) • s)
  (hsurj : ∀ f (s : O.val.obj (op (B f))), ∃ (a : ℕ) (t : O.val.obj (op W)),
    R.obj.map (homOfLE (hB f)).op (ψ (f ^ a)) • s = O.val.map (homOfLE (hB f)).op t)
  (hzero : ∀ f (s : O.val.obj (op W)), O.val.map (homOfLE (hB f)).op s = 0 →
    ∃ a : ℕ, ψ (f ^ a) • s = 0)
  {ε₀ : O.val.obj (op W)} (hε₀ : Function.Bijective fun a : A => ψ a • ε₀)
  {k : Type s} [Field k] [CharZero k] [Algebra k A] [IsNoetherianRing A]

include hext hextB hunit hsurj hzero hε₀ in
/-- The same for a topological space. -/
theorem hasSocle_localModule (hBmul : ∀ f g, B (f * g) = B f ⊓ B g)
    (x : Fin m → A) (D : Fin m → R.obj.obj (op W)) (δ : Fin m → Derivation k A A)
    (hD : ∀ i a, D i * ψ a = ψ a * D i + ψ (δ i a)) (hDD : ∀ i j, Commute (D i) (D j))
    (hdual : ∀ i, δ i (x i) = 1) (hortho : Pairwise fun i j => δ i (x j) = 0)
    (hYeq : Y = (W : Set X) \ ⋃ j, ↑(B (x j))) :
    (∀ p, p ≠ m → Subsingleton (localModule W hY O p)) ∧
      HasSocle ψ x {P | P • ε₀ = 0 ∧ ∃ δ₀ : Derivation k A A,
        (∀ a, P * ψ a = ψ a * P + ψ (δ₀ a)) ∧ ∀ j, δ₀ (x j) = 0} (localModule W hY O m) :=
  hasSocle_localExtModule (X := TopCat.of X) hext hextB hunit hsurj hzero hε₀ hBmul x D δ hD hDD
    hdual hortho hYeq

end Space

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The ring of sections of the sheaf of operators is the ring of operators on the open. -/
theorem sections_ring_eq (U : X.left.Opens) : Subalgebra.toRing (differentialOperatorsOn X U) =
    (inferInstance : Ring ((differentialOperatorSheaf X).obj.obj (op U))) :=
  eq_of_heq (heq_ring_of_eq (show (differentialOperatorSheaf X).obj.obj (op U) =
    RingCat.of (differentialOperatorsOn X U) from rfl))

theorem sections_semiring_eq (U : X.left.Opens) :
    Subalgebra.toSemiring (differentialOperatorsOn X U) =
      Ring.toSemiring (R := (differentialOperatorSheaf X).obj.obj (op U)) :=
  (toSemiring_eq (differentialOperatorsOn X U)).trans
    (congrArg (@Ring.toSemiring (differentialOperatorsOn X U)) (sections_ring_eq X U))

variable {X} in
/-- The sections of a chart module are finitely generated over the sections of the sheaf. -/
theorem finite_sheafSections {U : X.left.Opens}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : IsChartModule U N) :
    Module.Finite ((differentialOperatorSheaf X).obj.obj (op U)) ((sectionsAt U).obj N) :=
  finite_of_eq (m' := instModuleSectionsModule X N U) (m := ((sectionsAt U).obj N).isModule)
    (sections_semiring_eq X U) (fun _ _ => rfl) hN.2

/-- Functions on an open as sections of its differential operators. -/
def functionOperators (U : X.left.Opens) :
    Γ(X.left, U) →+* (differentialOperatorSheaf X).obj.obj (op U) :=
  homOfEq (sections_semiring_eq X U) (mulOn X U)

variable {U : X.left.Opens}

theorem functionOperators_smul_self (a s : Γ(X.left, U)) :
    functionOperators X U a • (show (structureModule X).val.obj (op U) from s) = a * s :=
  congrArg (fun b : Γ(X.left, U) => b * s) (restrictSections_self X U a)

variable [CharZero k] (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The frame of the coordinate derivatives in the sections of the sheaf of operators. -/
def coordinateFrame :
    DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
  frameOfEq (sections_ring_eq X U) (differentialFrameOn X hU c)

theorem coordinateFrame_coeff : (coordinateFrame X hU c).coeff = functionOperators X U :=
  RingHom.ext (coe_differentialFrameOn_coeff X hU c)

/-- A coordinate derivative as an operator on the open. -/
def coordinateOperator (i : Fin n) : (differentialOperatorSheaf X).obj.obj (op U) :=
  (coordinateFrame X hU c).op i

include hU c in
variable {X} in
/-- The sections of the sheaf of operators over a chart form a Noetherian ring. -/
theorem isNoetherianRing_sheafSections [IsNoetherianRing Γ(X.left, U)] :
    IsNoetherianRing ((differentialOperatorSheaf X).obj.obj (op U)) :=
  isNoetherianRing_of_eq (sections_semiring_eq X U)
      (isNoetherianRing_differentialOperatorsOn U hU c)

/-- The commutation relation of a coordinate derivative with functions. -/
theorem coordinateOperator_mul (i : Fin n) (a : Γ(X.left, U)) :
    coordinateOperator X hU c i * functionOperators X U a =
      functionOperators X U a * coordinateOperator X hU c i +
        functionOperators X U (c.deriv i a) :=
  coordinateFrame_coeff X hU c ▸ (coordinateFrame X hU c).op_coeff i a

/-- The coordinate derivatives kill the constant function. -/
theorem coordinateOperator_one (i : Fin n) :
    coordinateOperator X hU c i •
      (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U))) = 0 := by
  have h := congrArg (fun P : differentialOperators k Γ(X.left, U) => P.1 (1 : Γ(X.left, U)))
    ((AlgEquiv.ofBijective _ (evalOperators_bijective X hU c)).apply_symm_apply
      (c.derivOperator i))
  exact h.trans (c.deriv i).map_one_eq_zero

section

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [IsNoetherianRing Γ(X.left, U)] {m : ℕ} (e : Fin m ↪ Fin n)

/-- Extensions by `O` with supports in the zero locus of some coordinates are concentrated in
their number, where the socle has one horizontal generator. -/
theorem hasSocle_structureModule {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) :
    (∀ p, p ≠ m → Subsingleton (localModule U hY (structureModule X) p)) ∧
      HasSocle (functionOperators X U) (fun j => c.coord (e j))
        (coordinateOperator X hU c '' (Set.range e)ᶜ) (localModule U hY (structureModule X) m) := by
  have hqc := (DModule.structureSheaf X).property
  have hdual : ∀ j, c.deriv (e j) (c.coord (e j)) = 1 := fun j => by simp
  have hortho : Pairwise fun i j => c.deriv (e i) (c.coord (e j)) = 0 := fun i j h => by
    simp [e.injective.ne h]
  obtain ⟨H, ε, hnil, hann, hker, hor⟩ := hasSocle_localModule
    (ψ := functionOperators X U) (B := fun f => X.left.basicOpen f)
    (hB := fun f => X.left.basicOpen_le f)
    (O := structureModule X) (ε₀ := (1 : Γ(X.left, U)))
    (fun p => subsingleton_ext_freeOn_of_isAffineOpen _ hU _ hqc p)
    (fun f p => subsingleton_ext_freeOn_of_isAffineOpen _ (hU.basicOpen f) _ hqc p)
    (fun f => by
      show Function.Bijective fun s : Γ(X.left, X.left.basicOpen f) =>
        restrictSections X (X.left.basicOpen_le f) f * s
      have hunit : IsUnit (restrictSections X (X.left.basicOpen_le f) f) := by
        have := hU.isLocalization_basicOpen f
        exact IsLocalization.Away.algebraMap_isUnit (S := Γ(X.left, X.left.basicOpen f)) f
      obtain ⟨u, hu⟩ := hunit
      rw [← hu]
      exact u.mulLeft_bijective)
    (fun f s => by
      have := hU.isLocalization_basicOpen f
      obtain ⟨⟨a, ⟨_, i, rfl⟩⟩, h⟩ := IsLocalization.surj
        (S := Γ(X.left, X.left.basicOpen f)) (Submonoid.powers f) s
      exact ⟨i, a, (mul_comm _ _).trans h⟩)
    (fun f a h => by
      have := hU.isLocalization_basicOpen f
      obtain ⟨⟨_, i, rfl⟩, hi⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
        Γ(X.left, X.left.basicOpen f) a).1 h
      exact ⟨i, (functionOperators_smul_self X _ a).trans hi⟩)
    (by
      refine ⟨fun a b h => ?_, fun s => ⟨show Γ(X.left, U) from s,
        (functionOperators_smul_self X s 1).trans (mul_one (show Γ(X.left, U) from s))⟩⟩
      exact (mul_one a).symm.trans ((functionOperators_smul_self X a 1).symm.trans
        (h.trans ((functionOperators_smul_self X b 1).trans (mul_one b)))))
    (fun f g => X.left.basicOpen_mul f g)
    (fun j => c.coord (e j)) (fun j => coordinateOperator X hU c (e j))
    (fun j => c.deriv (e j)) (fun j => coordinateOperator_mul X hU c (e j))
    (fun i j => (coordinateFrame X hU c).op_commute (e i) (e j)) hdual hortho hYeq
  refine ⟨H, ε, hnil, hann, hker, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  refine hor _ ⟨coordinateOperator_one X hU c i, c.deriv i, coordinateOperator_mul X hU c i,
    fun j => ?_⟩
  rw [CoordinateSystem.deriv_coord, if_neg fun h => hi ⟨j, h.symm⟩]

/-- Extensions by `O` with supports in the zero locus of some coordinates are concentrated in
their number, where the socle has one horizontal generator. -/
theorem exists_coordinateSocle_structureModule {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) :
    IsChartConcentrated (functionOperators X U) (fun f => X.left.basicOpen f)
        (fun f => X.left.basicOpen_le f) hY (structureModule X) m ∧
      ∃ ε : ChartExt (functionOperators X U) le_rfl hY (structureModule X) m,
        CoordinateSocle (fun j => c.coord (e j)) ε ∧ ∀ i, i ∉ Set.range e →
          (differentialOperatorSheaf X).obj.map (homOfLE (le_refl U)).op
            (coordinateOperator X hU c i) • ε = 0 := by
  classical
  have hqc := (DModule.structureSheaf X).property
  obtain ⟨H₀, ε₀, hε₀, hor₀⟩ := exists_coordinateSocle_zero
    (ψ := functionOperators X U) (B := fun f => X.left.basicOpen f)
    (hB := fun f => X.left.basicOpen_le f) (hW := U.isOpen.isLocallyClosed)
    (O := structureModule X) (ε₀ := (1 : Γ(X.left, U)))
    (fun p => subsingleton_ext_freeOn_of_isAffineOpen _ hU _ hqc p)
    (fun f p => subsingleton_ext_freeOn_of_isAffineOpen _ (hU.basicOpen f) _ hqc p)
    (fun f => by
      show Function.Bijective fun s : Γ(X.left, X.left.basicOpen f) =>
        restrictSections X (X.left.basicOpen_le f) f * s
      have hunit : IsUnit (restrictSections X (X.left.basicOpen_le f) f) := by
        have := hU.isLocalization_basicOpen f
        exact IsLocalization.Away.algebraMap_isUnit (S := Γ(X.left, X.left.basicOpen f)) f
      obtain ⟨u, hu⟩ := hunit
      rw [← hu]
      exact u.mulLeft_bijective)
    (fun f s => by
      have := hU.isLocalization_basicOpen f
      obtain ⟨⟨a, ⟨_, i, rfl⟩⟩, h⟩ := IsLocalization.surj
        (S := Γ(X.left, X.left.basicOpen f)) (Submonoid.powers f) s
      exact ⟨i, a, (mul_comm _ _).trans h⟩)
    (fun f a h => by
      have := hU.isLocalization_basicOpen f
      obtain ⟨⟨_, i, rfl⟩, hi⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
        Γ(X.left, X.left.basicOpen f) a).1 h
      exact ⟨i, (functionOperators_smul_self X _ a).trans hi⟩)
    (by
      refine ⟨fun a b h => ?_, fun s => ⟨show Γ(X.left, U) from s,
        (functionOperators_smul_self X s 1).trans (mul_one (show Γ(X.left, U) from s))⟩⟩
      exact (mul_one a).symm.trans ((functionOperators_smul_self X a 1).symm.trans
        (h.trans ((functionOperators_smul_self X b 1).trans (mul_one b)))))
  have hdual : ∀ j, c.deriv (e j) (c.coord (e j)) = 1 := fun j => by simp
  have hortho : Pairwise fun i j => c.deriv (e i) (c.coord (e j)) = 0 := fun i j h => by
    simp [e.injective.ne h]
  obtain ⟨H, ε, hε, hor⟩ := exists_coordinateSocle (fun f g => X.left.basicOpen_mul f g) H₀ hε₀
    (fun j => c.coord (e j)) (fun j => coordinateOperator X hU c (e j))
    (fun j => c.deriv (e j)) (fun j => coordinateOperator_mul X hU c (e j))
    (fun i j => (differentialFrameOn X hU c).op_commute (e i) (e j)) hdual hortho
    (isSMulRegular_quotient_span _ hdual hortho) Y hY hYeq
  refine ⟨H, ε, hε, fun i hi => hor _ (c.deriv i) (coordinateOperator_mul X hU c i) (fun j => ?_)
    (hor₀ _ (coordinateOperator_one X hU c i))⟩
  rw [CoordinateSystem.deriv_coord, if_neg fun h => hi ⟨j, h.symm⟩]

end

section

variable {X}

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)] [Smooth X.hom] {m : ℕ} (e : Fin m ↪ Fin n)
  {Y : Set X.left} (hY : IsLocallyClosed Y)
  (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M)

include hU hYeq hM in
/-- Extensions by `O` with supports in the zero locus of `m` coordinates vanish below degree `m` and
are, from there on, extensions of the sections. -/
theorem ext_structureModule :
    (∀ q, q < m → Subsingleton (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q)) ∧
      ∀ i, Nonempty (Ext.{u} ((extendByZero hY).obj M) (structureModule X) (m + i) ≃ₗ[k]
        Ext.{u} ((sectionsAt U).obj M) (localModule U hY (structureModule X) m) i) :=
  have := isNoetherianRing_differentialOperatorsOn U hU c
  let E := chartConcentration U hY (structureModule X) m hU (hYeq ▸ Set.sdiff_subset)
    (hasSocle_structureModule X hU c e hY hYeq).1
  ⟨fun q hq => E.subsingleton_lt q hq M hM, fun i => E.nonempty_linearEquiv i M hM⟩

end

end SatakePackage.Semipurity
