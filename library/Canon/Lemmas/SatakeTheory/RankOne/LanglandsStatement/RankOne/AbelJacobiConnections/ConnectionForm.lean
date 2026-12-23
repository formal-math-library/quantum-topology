import Canon.Lemmas.ClassicalLanglands.Connection.UnitConnection
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Order
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Canon.Lemmas.SatakeTheory.RankOne.SatakeCategory.CoordinateVectorFields

/-!
# The form of a connection on a line bundle at the generic point

Let `Y = X × Spec K` be integral for a field `K` and let a connection along `X` act on a line
bundle. In coordinates `xₗ` of `X` and a frame `t` with `∇ₗ t = gₗ t` the differential of the
function field `∑ gₗ dxₗ + da / a` depends only on the rational section `s = a t`, neither on the
coordinates nor on the frame.

## Main results

* `ClassicalLanglands.differential_eq_sum`: differentials of functions in coordinates of `X`.
* `ClassicalLanglands.sum_coordDifferential_eq`: the form does not depend on the coordinates.
* `ClassicalLanglands.sum_add_logDifferential_eq`: it does not depend on the frame.
* `ClassicalLanglands.exists_connectionForm`: the form of a rational section.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry SatakeTheory.RankOne.DerivedGeometry AlgebraicSet
open ClassicalLanglands.Picard (specOver)

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
  (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The vector field dual to a coordinate, on a smaller open. -/
def coordField {V : X.left.Opens} (hV : V ≤ U) (l : Fin n) : vectorFields X V :=
  ⟨restrictOperators X hV ((differentialFrameOn X hU c).op l),
    isVectorField_restrictOperators_op hU c hV l⟩

/-- A vector field is the combination of the coordinate fields with its values on the coordinates
as coefficients. -/
theorem vectorField_eq_sum_coordField {V : X.left.Opens} (hV : V ≤ U) (P : vectorFields X V) :
    P = ∑ l, P.1.1 ⟨V, le_rfl⟩ (restrictSections X hV (c.coord l)) • coordField hU c hV l := by
  refine Subtype.ext ((vectorField_eq_sum hU c hV P.2).trans ?_)
  exact (map_sum (vectorFields X V).subtype
    (fun l => P.1.1 ⟨V, le_rfl⟩ (restrictSections X hV (c.coord l)) • coordField hU c hV l)
    Finset.univ).symm

variable (K : Type u) [Field K] [Algebra k K] [AlgebraicGeometry.IsIntegral (X ⊗ specOver k K).left]

/-- The projection to the spectrum of the field. -/
abbrev toFieldSpec : (X ⊗ specOver k K).left ⟶ Spec (CommRingCat.of K) :=
  (snd X (specOver k K)).left

local instance : Algebra K (X ⊗ specOver k K).left.functionField :=
  functionFieldAlgebra (toFieldSpec K)

omit [CharZero k] in
/-- The constants are the functions pulled back from the field. -/
theorem germ_constants (W : (X ⊗ specOver k K).left.Opens) [Nonempty W] (r : K) :
    (X ⊗ specOver k K).left.germToFunctionField W (CurveBridge.constants (toFieldSpec K) W r) =
      algebraMap K (X ⊗ specOver k K).left.functionField r :=
  CurveBridge.germToFunctionField_constants (toFieldSpec K) W r

variable [Nonempty ((fst X (specOver k K)).left ⁻¹ᵁ U : (X ⊗ specOver k K).left.Opens)]

/-- The differential of a coordinate in the differentials of the function field. -/
def coordDifferential (l : Fin n) : Ω[(X ⊗ specOver k K).left.functionField⁄K] :=
  KaehlerDifferential.D K _ ((X ⊗ specOver k K).left.germToFunctionField
    ((fst X (specOver k K)).left ⁻¹ᵁ U) (pullSection (fst X (specOver k K)) le_rfl (c.coord l)))

omit [CharZero k] in
/-- The differential of a coordinate, read on a smaller open. -/
theorem coordDifferential_eq {V : X.left.Opens} (hV : V ≤ U)
    {W : (X ⊗ specOver k K).left.Opens} [Nonempty W]
    (hW : W ≤ (fst X (specOver k K)).left ⁻¹ᵁ V) (l : Fin n) :
    coordDifferential c K l = KaehlerDifferential.D K _
      ((X ⊗ specOver k K).left.germToFunctionField W
        (pullSection (fst X (specOver k K)) hW (restrictSections X hV (c.coord l)))) := by
  refine congrArg (KaehlerDifferential.D K _) ?_
  rw [← Scheme.Modules.germToFunctionField_map
    (hW.trans ((fst X (specOver k K)).left.preimage_mono hV))]
  refine congrArg ((X ⊗ specOver k K).left.germToFunctionField W) ?_
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) _).trans
    (ConcreteCategory.congr_hom
      (Scheme.Hom.map_appLE _ hW (homOfLE hV).op) _).symm

/-- A function on a non-empty open, in the function field. -/
abbrev germFF (W : (X ⊗ specOver k K).left.Opens) [Nonempty W] :
    Γ((X ⊗ specOver k K).left, W) →+* (X ⊗ specOver k K).left.functionField :=
  ((X ⊗ specOver k K).left.germToFunctionField W).hom

variable {D : Fin n → ∀ W : (X ⊗ specOver k K).left.Opens,
    W ≤ (fst X (specOver k K)).left ⁻¹ᵁ U →
      Γ((X ⊗ specOver k K).left, W) →+ Γ((X ⊗ specOver k K).left, W)}
  (hD : ∀ l, IsLiftedAlong (coordField hU c le_rfl l) (D l))

include hD in
/-- The derivatives of a function pulled back from the chart. -/
theorem differential_pullSection_eq_sum (a : Γ(X.left, U)) :
    KaehlerDifferential.D K _ (germFF K ((fst X (specOver k K)).left ⁻¹ᵁ U)
        (pullSection (fst X (specOver k K)) le_rfl a)) =
      ∑ l, germFF K ((fst X (specOver k K)).left ⁻¹ᵁ U)
        (D l _ le_rfl (pullSection (fst X (specOver k K)) le_rfl a)) •
          coordDifferential c K l := by
  let ψ : Γ(X.left, U) →+* (X ⊗ specOver k K).left.functionField :=
    (germFF K ((fst X (specOver k K)).left ⁻¹ᵁ U)).comp
      (pullSection (fst X (specOver k K)) le_rfl)
  let _ : Algebra Γ(X.left, U) (X ⊗ specOver k K).left.functionField := ψ.toAlgebra
  let _ : Algebra k (X ⊗ specOver k K).left.functionField :=
    ((algebraMap K (X ⊗ specOver k K).left.functionField).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K (X ⊗ specOver k K).left.functionField := .of_algebraMap_eq' rfl
  have : IsScalarTower k Γ(X.left, U) (X ⊗ specOver k K).left.functionField :=
    .of_algebraMap_eq fun x => by
      change algebraMap K _ (algebraMap k K x) = ψ (algebraMap k Γ(X.left, U) x)
      rw [← germ_constants K ((fst X (specOver k K)).left ⁻¹ᵁ U)]
      refine congrArg (germFF K _) ?_
      rw [pullSection_algebraMap (fst X (specOver k K)) le_rfl x,
        ← pullSection_algebraMap (snd X (specOver k K)) (U := ⊤) le_top x]
      change pullSection (snd X (specOver k K)) (U := ⊤) le_top
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (algebraMap k K x)) = _
      refine congrArg (pullSection (snd X (specOver k K)) (U := ⊤) le_top) ?_
      have h := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K))) x
      refine h.trans ?_
      rw [RingHom.algebraMap_toAlgebra]
      simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
      rfl
  let d₁ : Derivation k Γ(X.left, U) Ω[(X ⊗ specOver k K).left.functionField⁄K] :=
    ((KaehlerDifferential.D K _).restrictScalars k).compAlgebraMap Γ(X.left, U)
  let d₂ : Derivation k Γ(X.left, U) Ω[(X ⊗ specOver k K).left.functionField⁄K] :=
    ∑ l, (LinearMap.toSpanSingleton Γ(X.left, U) _ (coordDifferential c K l)).compDer (c.deriv l)
  have hval : ∀ b, d₂ b = ∑ l, ψ (c.deriv l b) • coordDifferential c K l := fun b => by
    change Derivation.coeFnAddMonoidHom (∑ l, _) b = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have h : d₁ = d₂ := by
    classical
    refine c.derivation_ext fun j => ?_
    rw [hval, Finset.sum_eq_single j]
    · rw [c.deriv_coord, if_pos rfl, map_one, one_smul]
      rfl
    · intro l _ hl
      rw [c.deriv_coord, if_neg hl, map_zero, zero_smul]
    · simp
  refine ((DFunLike.congr_fun h a).trans (hval a)).trans (Finset.sum_congr rfl fun l _ => ?_)
  refine congrArg (· • coordDifferential c K l) (congrArg (germFF K _) ?_)
  rw [(hD l).apply_fst le_rfl le_rfl a]
  exact congrArg _ (differentialFrameOn_op_apply X hU c l a).symm

include hD in
/-- **The differential of a function is the combination of the differentials of the coordinates
with its derivatives as coefficients.** -/
theorem differential_eq_sum {W : (X ⊗ specOver k K).left.Opens} [Nonempty W]
    (hW : W ≤ (fst X (specOver k K)).left ⁻¹ᵁ U) (r : Γ((X ⊗ specOver k K).left, W)) :
    KaehlerDifferential.D K _ (germFF K W r) =
      ∑ l, germFF K W (D l W hW r) • coordDifferential c K l := by
  have hsum : ∀ (W : (X ⊗ specOver k K).left.Opens) [Nonempty W]
      (hW : W ≤ (fst X (specOver k K)).left ⁻¹ᵁ U) (a b : Γ((X ⊗ specOver k K).left, W)),
      ∑ l, germFF K W (D l W hW (a * b)) • coordDifferential c K l =
        germFF K W a • ∑ l, germFF K W (D l W hW b) • coordDifferential c K l +
          germFF K W b • ∑ l, germFF K W (D l W hW a) • coordDifferential c K l := by
    intro W _ hW a b
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hD l).leibniz, _root_.map_add, map_mul, map_mul, add_smul, mul_smul, mul_smul]
  -- on the preimage of the chart
  let S : Subring Γ((X ⊗ specOver k K).left, (fst X (specOver k K)).left ⁻¹ᵁ U) :=
    { carrier := {a | KaehlerDifferential.D K _ (germFF K _ a) =
        ∑ l, germFF K _ (D l _ le_rfl a) • coordDifferential c K l}
      one_mem' := by
        refine Eq.trans ?_ (Finset.sum_eq_zero fun l _ => ?_).symm
        · rw [map_one, Derivation.map_one_eq_zero]
        · rw [(hD l).map_one, map_zero, zero_smul]
      zero_mem' := by
        refine Eq.trans ?_ (Finset.sum_eq_zero fun l _ => ?_).symm
        · rw [map_zero, map_zero]
        · rw [map_zero, map_zero, zero_smul]
      add_mem' := fun {a b} (ha : KaehlerDifferential.D K _ (germFF K _ a) = _)
          (hb : KaehlerDifferential.D K _ (germFF K _ b) = _) => by
        refine (congrArg (KaehlerDifferential.D K _) (_root_.map_add (germFF K _) a b)).trans ?_
        rw [_root_.map_add, ha, hb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [_root_.map_add, _root_.map_add, add_smul]
      neg_mem' := fun {a} (ha : KaehlerDifferential.D K _ (germFF K _ a) = _) => by
        refine (congrArg (KaehlerDifferential.D K _) (map_neg (germFF K _) a)).trans ?_
        rw [map_neg, ha, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_neg, map_neg, neg_smul]
      mul_mem' := fun {a b} (ha : KaehlerDifferential.D K _ (germFF K _ a) = _)
          (hb : KaehlerDifferential.D K _ (germFF K _ b) = _) => by
        refine (congrArg (KaehlerDifferential.D K _) (map_mul (germFF K _) a b)).trans ?_
        rw [Derivation.leibniz, ha, hb]
        exact (hsum _ le_rfl a b).symm }
  have hgen := closure_range_appLE_union_range_appLE hU
    (isAffineOpen_top (Spec (CommRingCat.of K)))
    (show IsPullback (fst X (specOver k K)).left (toFieldSpec K) X.hom (specOver k K).hom from
      IsPullback.of_hasPullback _ _) (T := (fst X (specOver k K)).left ⁻¹ᵁ U)
    (inf_eq_left.2 le_top).symm
  have h0 : ∀ a, a ∈ S := fun a => by
    refine (Subring.closure_le (t := S)).2 ?_ (hgen.2.ge (Subring.mem_top a))
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact differential_pullSection_eq_sum hU c K hD x
    · obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv).2 x
      refine Eq.trans ?_ (Finset.sum_eq_zero fun l _ => ?_).symm
      · refine Eq.trans (congrArg (KaehlerDifferential.D K _) ?_)
          ((KaehlerDifferential.D K _).map_algebraMap r)
        exact germ_constants K _ r
      · exact (congrArg (· • coordDifferential c K l)
          ((congrArg (germFF K _) ((hD l).apply_snd le_rfl le_top _)).trans (map_zero _))).trans
            (zero_smul _ _)
  -- and so on their fractions
  have := functionField_isFractionRing_of_isAffineOpen (X ⊗ specOver k K).left _ hgen.1
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective
    Γ((X ⊗ specOver k K).left, (fst X (specOver k K)).left ⁻¹ᵁ U) (germFF K W r)
  have hy0 : germFF K _ y ≠ 0 := (map_ne_zero_iff _
    (Scheme.germToFunctionField_injective _ _)).2 (nonZeroDivisors.ne_zero hy)
  have hres : ∀ z, germFF K W ((X ⊗ specOver k K).left.presheaf.map (homOfLE hW).op z) =
      germFF K _ z := fun z => Scheme.Modules.germToFunctionField_map hW z
  have hry : r * (X ⊗ specOver k K).left.presheaf.map (homOfLE hW).op y =
      (X ⊗ specOver k K).left.presheaf.map (homOfLE hW).op x := by
    refine Scheme.germToFunctionField_injective _ W ?_
    change germFF K W _ = germFF K W _
    rw [map_mul, hres, hres]
    exact ((div_eq_iff hy0).1 hxy).symm
  have hres₀ : ∀ z, ∑ l, germFF K W (D l W hW
      ((X ⊗ specOver k K).left.presheaf.map (homOfLE hW).op z)) • coordDifferential c K l =
      KaehlerDifferential.D K _ (germFF K _ z) := fun z => by
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (h0 z).symm
    rw [← (hD l).res le_rfl hW z, hres]
  have key := congrArg (KaehlerDifferential.D K _) (congrArg (germFF K W) hry)
  rw [map_mul, Derivation.leibniz, hres, hres, ← hres₀ x, ← hry, hsum, hres₀, hres] at key
  exact smul_right_injective _ hy0 (add_left_cancel key)

section Forms

variable {N : (X ⊗ specOver k K).left.Modules}
  (C : ConnectionAlong (fst X (specOver k K)) (snd X (specOver k K)) N)

/-- The coordinate fields restrict to themselves. -/
theorem restrictVectorField_coordField {V V' : X.left.Opens} (hV : V ≤ U) (h : V' ≤ V)
    (l : Fin n) :
    restrictVectorField h (coordField hU c hV l) = coordField hU c (h.trans hV) l :=
  rfl

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- **The form does not depend on the coordinates**: in two systems of coordinates on opens below
which `t` lies, the combinations of the differentials of the coordinates with the coefficients of
the connection at `t` agree. -/
theorem sum_coordDifferential_eq {U' : X.left.Opens} (hU' : IsAffineOpen U') {n' : ℕ}
    (c' : CoordinateSystem k Γ(X.left, U') (Fin n'))
    [Nonempty ((fst X (specOver k K)).left ⁻¹ᵁ U' : (X ⊗ specOver k K).left.Opens)]
    {W : (X ⊗ specOver k K).left.Opens} [Nonempty W]
    (hW : W ≤ (fst X (specOver k K)).left ⁻¹ᵁ U) (hW' : W ≤ (fst X (specOver k K)).left ⁻¹ᵁ U')
    {t : Γ(N, W)} (ht : Function.Injective fun a : Γ((X ⊗ specOver k K).left, W) => a • t)
    {g : Fin n → Γ((X ⊗ specOver k K).left, W)}
    (hg : ∀ l, C.act hW (coordField hU c le_rfl l) t = g l • t)
    {g' : Fin n' → Γ((X ⊗ specOver k K).left, W)}
    (hg' : ∀ m, C.act hW' (coordField hU' c' le_rfl m) t = g' m • t) :
    ∑ l, germFF K W (g l) • coordDifferential c K l =
      ∑ m, germFF K W (g' m) • coordDifferential c' K m := by
  have hWV : W ≤ (fst X (specOver k K)).left ⁻¹ᵁ (U ⊓ U') := fun z hz => ⟨hW hz, hW' hz⟩
  choose D hD using fun l => exists_isLiftedAlong (T := specOver k K) (coordField hU c le_rfl l)
  let a : Fin n → Fin n' → Γ(X.left, U ⊓ U') := fun l m =>
    (coordField hU c inf_le_left l).1.1 ⟨U ⊓ U', le_rfl⟩
      (restrictSections X inf_le_right (c'.coord m))
  have hgg : ∀ l, g l = ∑ m, pullSection (fst X (specOver k K)) hWV (a l m) * g' m := fun l => by
    refine ht ?_
    dsimp only
    rw [← hg l, Finset.sum_smul]
    refine (C.act_restrict inf_le_left hWV (coordField hU c le_rfl l) t).symm.trans ?_
    rw [restrictVectorField_coordField hU c le_rfl inf_le_left l,
      vectorField_eq_sum_coordField hU' c' inf_le_right
        (coordField hU c (inf_le_left.trans le_rfl) l),
      map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C.act_smul, mul_smul]
    refine congrArg (_ • ·) ?_
    exact (C.act_restrict inf_le_right hWV (coordField hU' c' le_rfl m) t).trans (hg' m)
  have hdu : ∀ m, coordDifferential c' K m =
      ∑ l, germFF K W (pullSection (fst X (specOver k K)) hWV (a l m)) •
        coordDifferential c K l := fun m => by
    refine (coordDifferential_eq c' K inf_le_right hWV m).trans
      ((differential_eq_sum hU c K hD hW _).trans (Finset.sum_congr rfl fun l _ => ?_))
    exact congrArg (fun x => germFF K W x • coordDifferential c K l)
      ((hD l).apply_fst inf_le_left hWV _)
  simp_rw [hdu, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hgg l, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun m _ => by rw [map_mul, mul_comm]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hU in
/-- **The form of a rational section does not depend on the frame.** -/
theorem sum_add_logDifferential_eq {W : (X ⊗ specOver k K).left.Opens} [Nonempty W]
    (hW : W ≤ (fst X (specOver k K)).left ⁻¹ᵁ U) {t₁ t₂ : Γ(N, W)}
    (ht₂ : Function.Injective fun a : Γ((X ⊗ specOver k K).left, W) => a • t₂)
    {g₁ g₂ : Fin n → Γ((X ⊗ specOver k K).left, W)}
    (hg₁ : ∀ l, C.act hW (coordField hU c le_rfl l) t₁ = g₁ l • t₁)
    (hg₂ : ∀ l, C.act hW (coordField hU c le_rfl l) t₂ = g₂ l • t₂)
    {a₁ a₂ : Γ((X ⊗ specOver k K).left, W)} (h : a₁ • t₁ = a₂ • t₂) (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) :
    ∑ l, germFF K W (g₁ l) • coordDifferential c K l +
        (germFF K W a₁)⁻¹ • KaehlerDifferential.D K _ (germFF K W a₁) =
      ∑ l, germFF K W (g₂ l) • coordDifferential c K l +
        (germFF K W a₂)⁻¹ • KaehlerDifferential.D K _ (germFF K W a₂) := by
  choose D hD using fun l => exists_isLiftedAlong (T := specOver k K) (coordField hU c le_rfl l)
  rw [differential_eq_sum hU c K hD hW, differential_eq_sum hU c K hD hW, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
  refine congrArg (· • coordDifferential c K l) ?_
  have h₁ : (D l W hW a₁ + a₁ * g₁ l) • t₁ = (D l W hW a₂ + a₂ * g₂ l) • t₂ := by
    have e := congrArg (C.act hW (coordField hU c le_rfl l)) h
    rw [(hD l).act_smul C hW, (hD l).act_smul C hW, hg₁, hg₂, smul_smul, smul_smul,
      ← add_smul, ← add_smul] at e
    exact e
  have h₂ : (D l W hW a₁ + a₁ * g₁ l) * a₂ = a₁ * (D l W hW a₂ + a₂ * g₂ l) := ht₂ (by
    dsimp only
    rw [mul_smul, ← h, smul_comm, h₁, ← mul_smul])
  have h₃ := congrArg (germFF K W) h₂
  simp only [map_mul, _root_.map_add] at h₃
  have hne : ∀ x : Γ((X ⊗ specOver k K).left, W), x ≠ 0 → germFF K W x ≠ 0 := fun x hx =>
    (map_ne_zero_iff _ (Scheme.germToFunctionField_injective _ W)).2 hx
  have := hne a₁ ha₁
  have := hne a₂ ha₂
  field_simp
  linear_combination h₃

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
omit [Nonempty ((fst X (specOver k K)).left ⁻¹ᵁ U : (X ⊗ specOver k K).left.Opens)] in
/-- **The form of a rational section.** A non-zero section `s` has a differential of the function
field which, wherever `s = a t` for a frame `t` below coordinates `xₗ` with `∇ₗ t = gₗ t`, is
`∑ gₗ dxₗ + da / a`. -/
theorem exists_connectionForm [Smooth X.hom] (hN : N.IsInvertible)
    {U₀ : (X ⊗ specOver k K).left.Opens} {s : Γ(N, U₀)} (hs : s ≠ 0) :
    ∃ Θ : Ω[(X ⊗ specOver k K).left.functionField⁄K],
      ∀ {V : X.left.Opens} (hV : IsAffineOpen V) {m : ℕ}
        (b : CoordinateSystem k Γ(X.left, V) (Fin m))
        [Nonempty ((fst X (specOver k K)).left ⁻¹ᵁ V : (X ⊗ specOver k K).left.Opens)]
        {W : (X ⊗ specOver k K).left.Opens} [Nonempty W]
        (hW : W ≤ (fst X (specOver k K)).left ⁻¹ᵁ V) (hW₀ : W ≤ U₀) (t : Γ(N, W)),
        N.IsTrivializingSection t → ∀ g : Fin m → Γ((X ⊗ specOver k K).left, W),
        (∀ l, C.act hW (coordField hV b le_rfl l) t = g l • t) →
        ∀ a : Γ((X ⊗ specOver k K).left, W),
        N.presheaf.map (homOfLE hW₀).op s = a • t →
        Θ = ∑ l, germFF K W (g l) • coordDifferential b K l +
          (germFF K W a)⁻¹ • KaehlerDifferential.D K _ (germFF K W a) := by
  obtain ⟨z, hz⟩ := nonempty_of_ne_zero hs
  obtain ⟨V₁, hzV₁, hV₁, n₁, ⟨c₁⟩⟩ :=
    exists_isAffineOpen_coordinateSystem X ((fst X (specOver k K)).left z)
  have : Nonempty ((fst X (specOver k K)).left ⁻¹ᵁ V₁ : (X ⊗ specOver k K).left.Opens) :=
    ⟨⟨z, hzV₁⟩⟩
  obtain ⟨W₁, hW₁, hzW₁, t₁, ht₁⟩ := hN.exists_isTrivializingSection
    (U := U₀ ⊓ (fst X (specOver k K)).left ⁻¹ᵁ V₁) (x := z) ⟨hz, hzV₁⟩
  have : Nonempty W₁ := ⟨⟨z, hzW₁⟩⟩
  have hself : ∀ {W : (X ⊗ specOver k K).left.Opens} (v : Γ(N, W)),
      N.presheaf.map (homOfLE (le_refl W)).op v = v := fun {W} v =>
    ConcreteCategory.congr_hom (N.presheaf.map_id (op W)) v
  have hcoef : ∀ {W : (X ⊗ specOver k K).left.Opens} {t : Γ(N, W)},
      N.IsTrivializingSection t → ∀ v : Γ(N, W), ∃ a, v = a • t := fun {W t} ht v => by
    obtain ⟨a, ha⟩ := (ht W le_rfl).2 v
    refine ⟨a, ha.symm.trans ?_⟩
    dsimp only
    rw [hself]
  choose g₁ hg₁ using fun l => hcoef ht₁
    (C.act (hW₁.trans inf_le_right) (coordField hV₁ c₁ le_rfl l) t₁)
  obtain ⟨a₁, ha₁⟩ := hcoef ht₁ (N.presheaf.map (homOfLE (hW₁.trans inf_le_left)).op s)
  refine ⟨∑ l, germFF K W₁ (g₁ l) • coordDifferential c₁ K l +
    (germFF K W₁ a₁)⁻¹ • KaehlerDifferential.D K _ (germFF K W₁ a₁),
    fun {V} hV {m} b _ {W} _ hW hW₀ t ht g hg a ha => ?_⟩
  -- compare on the intersection
  have : Nonempty (W₁ ⊓ W : (X ⊗ specOver k K).left.Opens) := by
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter W₁.2 W.2 ⟨z, hzW₁⟩
      (Set.nonempty_coe_sort.1 ‹Nonempty W›)
    exact ⟨⟨y, hy⟩⟩
  let O := W₁ ⊓ W
  let r₁ : Γ((X ⊗ specOver k K).left, W₁) →+* Γ((X ⊗ specOver k K).left, O) :=
    ((X ⊗ specOver k K).left.presheaf.map (homOfLE inf_le_left).op).hom
  let r : Γ((X ⊗ specOver k K).left, W) →+* Γ((X ⊗ specOver k K).left, O) :=
    ((X ⊗ specOver k K).left.presheaf.map (homOfLE inf_le_right).op).hom
  let u₁ : Γ(N, O) := restrictModuleSection N inf_le_left t₁
  let u : Γ(N, O) := restrictModuleSection N inf_le_right t
  have hu : N.IsTrivializingSection u := fun W' h' => by
    change Function.Bijective fun a : Γ((X ⊗ specOver k K).left, W') =>
      a • N.presheaf.map (homOfLE h').op (N.presheaf.map (homOfLE inf_le_right).op t)
    rw [map_map_apply]
    exact ht W' _
  have inj : ∀ {v : Γ(N, O)}, N.IsTrivializingSection v →
      Function.Injective fun a : Γ((X ⊗ specOver k K).left, O) => a • v := fun {v} hv a b e => by
    refine (hv O le_rfl).1 ?_
    dsimp only
    rw [hself]
    exact e
  have hO₁ : O ≤ (fst X (specOver k K)).left ⁻¹ᵁ V₁ := (inf_le_left.trans hW₁).trans inf_le_right
  have hO : O ≤ (fst X (specOver k K)).left ⁻¹ᵁ V := inf_le_right.trans hW
  choose h hh using fun l => hcoef hu (C.act hO₁ (coordField hV₁ c₁ le_rfl l) u)
  have hu₁g : ∀ l, C.act hO₁ (coordField hV₁ c₁ le_rfl l) u₁ = r₁ (g₁ l) • u₁ := fun l => by
    refine (C.act_map (hW₁.trans inf_le_right) inf_le_left _ t₁).symm.trans ?_
    rw [hg₁]
    exact Scheme.Modules.map_smul N _ _ _
  have hug : ∀ l, C.act hO (coordField hV b le_rfl l) u = r (g l) • u := fun l => by
    refine (C.act_map hW inf_le_right _ t).symm.trans ?_
    rw [hg]
    exact Scheme.Modules.map_smul N _ _ _
  have hO₀ : O ≤ U₀ := inf_le_right.trans hW₀
  have hs₁ : N.presheaf.map (homOfLE hO₀).op s = r₁ a₁ • u₁ := by
    have e := congrArg (N.presheaf.map (homOfLE (inf_le_left : O ≤ W₁)).op) ha₁
    rw [map_map_apply, Scheme.Modules.map_smul] at e
    exact e
  have hs₂ : N.presheaf.map (homOfLE hO₀).op s = r a • u := by
    have e := congrArg (N.presheaf.map (homOfLE (inf_le_right : O ≤ W)).op) ha
    rw [map_map_apply, Scheme.Modules.map_smul] at e
    exact e
  have hne : N.presheaf.map (homOfLE hO₀).op s ≠ 0 := hN.map_ne_zero hO₀ hs
  have hr₁ : ∀ x, germFF K O (r₁ x) = germFF K W₁ x := fun x =>
    Scheme.Modules.germToFunctionField_map _ x
  have hr : ∀ x, germFF K O (r x) = germFF K W x := fun x =>
    Scheme.Modules.germToFunctionField_map _ x
  have e₁ := sum_add_logDifferential_eq hV₁ c₁ K C hO₁ (inj hu) hu₁g hh (hs₁.symm.trans hs₂)
    (fun e => hne (by rw [hs₁, e, zero_smul])) (fun e => hne (by rw [hs₂, e, zero_smul]))
  rw [sum_coordDifferential_eq hV₁ c₁ K C hV b hO₁ hO (inj hu) hh hug] at e₁
  simpa only [hr₁, hr] using e₁

end Forms

end SatakeTheory.RankOne.ClassicalLanglands

end
