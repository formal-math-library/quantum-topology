import Canon.Lemmas.LanglandsSatake.InvariantAlong.ProjectionChart
import Canon.Lemmas.LanglandsSatake.Kunneth.ProductChart
import Canon.Lemmas.SatakeTheory.DModuleFoundations.Generation
import Canon.Lemmas.SatakeTheory.DModuleFoundations.VectorFields

/-!
# The differential operators of a factor act on a product

Let `Z = X × Y` over a field of characteristic zero and let `Y` be smooth. A differential operator
on an open `V` of `Y` extends in one way to the preimage of `V`, linearly over the functions from
`X`. So every D-module on `Z` is one on `Y`, with the sections over the preimages.

## Main definitions

* `SatakeTheory.IsFactorOperator`: the operators on `Z` that extend one on `Y`.
* `SatakeTheory.factorOperators`: the map of sheaves of rings.
* `SatakeTheory.factorModule`: D-modules on `Z` as D-modules on `Y`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Limits Opposite
  TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra
attribute [local instance 0] Pi.nonAssocSemiring Pi.addMonoidWithOne DivisionSemiring.toSemiring
  Semifield.toCommSemiring AddGroupWithOne.toAddMonoidWithOne
  NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- The operator `Q` on an open of `Z` is linear over the functions from `X` and acts on those from
`Y` as `P`. -/
structure IsFactorOperator (p : Z ⟶ X) (q : Z ⟶ Y) {V : Y.left.Opens}
    (P : differentialOperatorsOn Y V) {W : Z.left.Opens} (Q : differentialOperatorsOn Z W) :
    Prop where
  apply_pullback {B : Y.left.Opens} (hB : B ≤ V) {T : Z.left.Opens} (hT : T ≤ W)
    (hTB : T ≤ q.left ⁻¹ᵁ B) (b : Γ(Y.left, B)) :
    Q.1 ⟨T, hT⟩ (pullbackSections q hTB b) = pullbackSections q hTB (P.1 ⟨B, hB⟩ b)
  apply_mul {A : X.left.Opens} {T : Z.left.Opens} (hT : T ≤ W) (hTA : T ≤ p.left ⁻¹ᵁ A)
    (a : Γ(X.left, A)) (c : Γ(Z.left, T)) :
    Q.1 ⟨T, hT⟩ (pullbackSections p hTA a * c) = pullbackSections p hTA a * Q.1 ⟨T, hT⟩ c

namespace IsFactorOperator

variable {p : Z ⟶ X} {q : Z ⟶ Y} {V V' : Y.left.Opens} {W W' : Z.left.Opens}
  {P P' : differentialOperatorsOn Y V} {Q Q' : differentialOperatorsOn Z W}

theorem restrict (h : IsFactorOperator p q P Q) (hV : V' ≤ V) (hW : W' ≤ W) :
    IsFactorOperator p q (restrictOperators Y hV P) (restrictOperators Z hW Q) where
  apply_pullback hB _ hT hTB b := h.apply_pullback (hB.trans hV) (hT.trans hW) hTB b
  apply_mul hT hTA a c := h.apply_mul (hT.trans hW) hTA a c

theorem one : IsFactorOperator p q (1 : differentialOperatorsOn Y V)
    (1 : differentialOperatorsOn Z W) where
  apply_pullback _ _ _ _ _ := rfl
  apply_mul _ _ _ _ := rfl

theorem algebraMap (r : k) : IsFactorOperator p q (algebraMap k (differentialOperatorsOn Y V) r)
    (algebraMap k (differentialOperatorsOn Z W) r) where
  apply_pullback _ _ _ hTB b := (map_smul (pullbackSections q hTB) r b).symm
  apply_mul _ _ _ c := (mul_smul_comm r _ c).symm

theorem add (h : IsFactorOperator p q P Q) (h' : IsFactorOperator p q P' Q') :
    IsFactorOperator p q (P + P') (Q + Q') where
  apply_pullback hB _ hT hTB b := (congrArg₂ (· + ·) (h.apply_pullback hB hT hTB b)
    (h'.apply_pullback hB hT hTB b)).trans (map_add (pullbackSections q hTB) _ _).symm
  apply_mul hT hTA a c := (congrArg₂ (· + ·) (h.apply_mul hT hTA a c)
    (h'.apply_mul hT hTA a c)).trans (mul_add _ _ _).symm

theorem mul (h : IsFactorOperator p q P Q) (h' : IsFactorOperator p q P' Q') :
    IsFactorOperator p q (P * P') (Q * Q') where
  apply_pullback hB _ hT hTB b := (congrArg (Q.1 ⟨_, hT⟩) (h'.apply_pullback hB hT hTB b)).trans
    (h.apply_pullback hB hT hTB _)
  apply_mul hT hTA a c := (congrArg (Q.1 ⟨_, hT⟩) (h'.apply_mul hT hTA a c)).trans
    (h.apply_mul hT hTA a _)

theorem mulOn (h : W ≤ q.left ⁻¹ᵁ V) (b : Γ(Y.left, V)) :
    IsFactorOperator p q (DerivedGeometry.mulOn Y V b)
      (DerivedGeometry.mulOn Z W (pullbackSections q h b)) where
  apply_pullback {B} hB T hT hTB s := by
    change restrictSections Z hT (pullbackSections q h b) * pullbackSections q hTB s =
      pullbackSections q hTB (restrictSections Y hB b * s)
    rw [map_mul, restrict_pullbackSections, ← pullbackSections_restrict]
  apply_mul _ _ _ _ := mul_left_comm _ _ _

end IsFactorOperator

/-- A vector field on `Z` that goes to one of an affine open `B` of `Y` on the functions of `B` does
so on the functions of every smaller open. -/
theorem apply_pullbackSections_of_affine (f : Z ⟶ Y) {B : Y.left.Opens} (hB : IsAffineOpen B)
    {C : Z.left.Opens} (hC : C ≤ f.left ⁻¹ᵁ B) {v : differentialOperatorsOn Z C}
    (hv : IsVectorField v) {E : differentialOperatorsOn Y B} (hE : IsVectorField E)
    (h : ∀ b, v.1 ⟨C, le_rfl⟩ (pullbackSections f hC b) = pullbackSections f hC (E.1 ⟨B, le_rfl⟩ b))
    {B' : Y.left.Opens} (hB' : B' ≤ B) {T : Z.left.Opens} (hT : T ≤ C) (hTB : T ≤ f.left ⁻¹ᵁ B')
    (b : Γ(Y.left, B')) :
    v.1 ⟨T, hT⟩ (pullbackSections f hTB b) = pullbackSections f hTB (E.1 ⟨B', hB'⟩ b) := by
  refine sections_ext_nhds Z fun z hz => ?_
  obtain ⟨g, hg, hzg⟩ := hB.exists_basicOpen_le ⟨f.left z, hTB hz⟩ (hB' (hTB hz))
  obtain ⟨a, N, ha⟩ := exists_mul_pow_eq hB g (restrictSections Y hg b)
  let T' : Z.left.Opens := T ⊓ f.left ⁻¹ᵁ Y.left.basicOpen g
  have hT' : T' ≤ f.left ⁻¹ᵁ Y.left.basicOpen g := inf_le_right
  refine ⟨T', inf_le_left, ⟨hz, hzg⟩, ?_⟩
  rw [v.2.1 ⟨T, hT⟩ ⟨T', inf_le_left.trans hT⟩ inf_le_left, restrict_pullbackSections,
    restrict_pullbackSections, pullbackSections_restrict f hT' hg,
    pullbackSections_restrict f hT' hg, E.2.1 ⟨B', hB'⟩ ⟨_, Y.left.basicOpen_le g⟩ hg]
  have key (r : Γ(Y.left, B)) : v.1 ⟨T', inf_le_left.trans hT⟩
        (pullbackSections f hT' (restrictSections Y (Y.left.basicOpen_le g) r)) =
      pullbackSections f hT' (E.1 ⟨_, Y.left.basicOpen_le g⟩
        (restrictSections Y (Y.left.basicOpen_le g) r)) := by
    have := congrArg (restrictSections Z (inf_le_left.trans hT : T' ≤ C)) (h r)
    rw [v.2.1 ⟨C, le_rfl⟩ ⟨T', inf_le_left.trans hT⟩ (inf_le_left.trans hT),
      restrict_pullbackSections, restrict_pullbackSections,
      pullbackSections_restrict f hT' (Y.left.basicOpen_le g),
      pullbackSections_restrict f hT' (Y.left.basicOpen_le g),
      E.2.1 ⟨B, le_rfl⟩ ⟨_, Y.left.basicOpen_le g⟩ (Y.left.basicOpen_le g)] at this
    exact this
  have hu : IsUnit (pullbackSections f hT'
      (restrictSections Y (Y.left.basicOpen_le g) g ^ N)) :=
    ((isUnit_restrict_self hB g).pow N).map _
  have h₁ := key a
  have h₂ := key (g ^ N)
  rw [← ha, map_mul, hv, hE, map_add, map_mul, map_mul] at h₁
  rw [map_pow] at h₂
  refine hu.mul_left_cancel ?_
  linear_combination h₁ - pullbackSections f hT' (restrictSections Y hg b) * h₂

variable {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p.left q.left X.hom Y.hom)

section Chart

variable {A : X.left.Opens} {B : Y.left.Opens} (hA : IsAffineOpen A) (hB : IsAffineOpen B)
include H hA hB

/-- A vector field on an affine open of a factor extends to its products with affine opens. -/
theorem exists_isFactorOperator_vectorField (v : vectorFields Y B) :
    ∃ Q : differentialOperatorsOn Z (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B),
      IsVectorField Q ∧ IsFactorOperator p q v.1 Q := by
  let C : Z.left.Opens := p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B
  have hC : IsAffineOpen C := LanglandsSatake.isAffineOpen_prodOpen H hA hB
  let := pullAlgebra p (inf_le_left : C ≤ p.left ⁻¹ᵁ A)
  let := pullAlgebra q (inf_le_right : C ≤ q.left ⁻¹ᵁ B)
  have := pullAlgebra_isScalarTower p (inf_le_left : C ≤ p.left ⁻¹ᵁ A)
  have := pullAlgebra_isScalarTower q (inf_le_right : C ≤ q.left ⁻¹ᵁ B)
  have := (LanglandsSatake.isPushout_prod_sections H hA hB).symm
  obtain ⟨D, hDB, hDA⟩ := LanglandsSatake.exists_derivation_of_isPushout (R := Γ(X.left, A))
    (B := Γ(Z.left, C)) (toDerivation B v)
  obtain ⟨θ, hθ⟩ := (bijective_toDerivation hC).2 D
  have hθ' (c : Γ(Z.left, C)) : θ.1.1 ⟨C, le_rfl⟩ c = D c := DFunLike.congr_fun hθ c
  refine ⟨θ.1, θ.2, fun hB' T hT hTB b => ?_, fun {A' T} hT hTA a c => ?_⟩
  · exact apply_pullbackSections_of_affine q hB inf_le_right θ.2 v.2
      (fun b => (hθ' _).trans (hDB b)) hB' hT hTB b
  · have hTA' : T ≤ p.left ⁻¹ᵁ (A' ⊓ A) := le_inf hTA (hT.trans inf_le_left)
    have h0 : θ.1.1 ⟨T, hT⟩ (pullbackSections p hTA a) = 0 := by
      have := apply_pullbackSections_of_affine p hA inf_le_left θ.2 (zero_mem (vectorFields X A))
        (fun b => (hθ' _).trans ((hDA b).trans (map_zero (pullbackSections p _)).symm))
        (inf_le_right : A' ⊓ A ≤ A) hT hTA' (restrictSections X inf_le_left a)
      rw [← pullbackSections_restrict] at this
      exact this.trans (map_zero (pullbackSections p _))
    rw [θ.2, h0, mul_zero, add_zero]

end Chart

include H in
/-- An operator on a factor extends to a union of products of opens in at most one way. -/
theorem IsFactorOperator.unique {V : Y.left.Opens} {W : Z.left.Opens} (hWV : W ≤ q.left ⁻¹ᵁ V)
    (hW : ∀ z ∈ W, ∃ (A : X.left.Opens) (B : Y.left.Opens), z ∈ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ∧
      p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ W) {P : differentialOperatorsOn Y V}
    {Q Q' : differentialOperatorsOn Z W} (hQ : IsFactorOperator p q P Q)
    (hQ' : IsFactorOperator p q P Q') : Q = Q' := by
  have hloc (z : W) : ∃ (A : X.left.Opens) (B : Y.left.Opens), IsAffineOpen A ∧ IsAffineOpen B ∧
      B ≤ V ∧ z.1 ∈ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ∧ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ W := by
    obtain ⟨A, B, hz, hAB⟩ := hW z z.2
    obtain ⟨A', hA', hzA, hA'A⟩ := exists_isAffineOpen_mem_and_subset (x := p.left z.1) hz.1
    obtain ⟨B', hB', hzB, hB'B⟩ := exists_isAffineOpen_mem_and_subset
      (show q.left z.1 ∈ B ⊓ V from ⟨hz.2, hWV z.2⟩)
    exact ⟨A', B', hA', hB', fun _ h => (hB'B h).2, ⟨hzA, hzB⟩, le_trans (inf_le_inf
      (p.left.preimage_mono hA'A) (q.left.preimage_mono fun _ h => (hB'B h).1)) hAB⟩
  choose A B hA hB hBV hz hCW using hloc
  refine operators_ext_of_cover hCW (fun z hz' => Opens.mem_iSup.2 ⟨⟨z, hz'⟩, hz _⟩) fun z => ?_
  refine differentialOperatorsOn_ext (LanglandsSatake.isAffineOpen_prodOpen H (hA z) (hB z)) ?_
  refine LinearMap.ext fun c => ?_
  let C : Z.left.Opens := p.left ⁻¹ᵁ A z ⊓ q.left ⁻¹ᵁ B z
  let := pullAlgebra p (inf_le_left : C ≤ p.left ⁻¹ᵁ A z)
  let := pullAlgebra q (inf_le_right : C ≤ q.left ⁻¹ᵁ B z)
  have := pullAlgebra_isScalarTower p (inf_le_left : C ≤ p.left ⁻¹ᵁ A z)
  have := pullAlgebra_isScalarTower q (inf_le_right : C ≤ q.left ⁻¹ᵁ B z)
  have hpush := LanglandsSatake.isPushout_prod_sections H (hA z) (hB z)
  change Q.1 ⟨C, hCW z⟩ c = Q'.1 ⟨C, hCW z⟩ c
  refine hpush.out.inductionOn c _ ?_ (fun b => ?_) (fun a c hc => ?_) fun c c' h h' => ?_
  · rw [map_zero, map_zero]
  · exact (hQ.apply_pullback (hBV z) (hCW z) inf_le_right b).trans
      (hQ'.apply_pullback (hBV z) (hCW z) inf_le_right b).symm
  · rw [Algebra.smul_def]
    exact (hQ.apply_mul (hCW z) inf_le_left a c).trans ((congrArg _ hc).trans
      (hQ'.apply_mul (hCW z) inf_le_left a c).symm)
  · rw [map_add, map_add, h, h']

include H in
/-- The extension of an operator on `V` to the preimage of `V` is unique. -/
theorem IsFactorOperator.unique_preimage {V : Y.left.Opens} {P : differentialOperatorsOn Y V}
    {Q Q' : differentialOperatorsOn Z (q.left ⁻¹ᵁ V)} (hQ : IsFactorOperator p q P Q)
    (hQ' : IsFactorOperator p q P Q') : Q = Q' :=
  hQ.unique H le_rfl (fun _ hz => ⟨⊤, V, ⟨trivial, hz⟩, inf_le_right⟩) hQ'

variable [CharZero k] [Smooth Y.hom]

include H in
/-- **An operator on an open of a factor extends to its preimage.** -/
theorem exists_isFactorOperator {V : Y.left.Opens} (P : differentialOperatorsOn Y V) :
    ∃ Q : differentialOperatorsOn Z (q.left ⁻¹ᵁ V), IsFactorOperator p q P Q := by
  have hloc (z : (q.left ⁻¹ᵁ V : Z.left.Opens)) : ∃ (A : X.left.Opens) (B : Y.left.Opens),
      B ≤ V ∧ z.1 ∈ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ∧
        ∃ Q : differentialOperatorsOn Z (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B),
          ∀ hB : B ≤ V, IsFactorOperator p q (restrictOperators Y hB P) Q := by
    obtain ⟨B₀, hB₀, hzB₀, hP⟩ := exists_restrictOperators_mem_adjoin P (x := q.left z.1) z.2
    obtain ⟨A, hA, hzA, -⟩ := exists_isAffineOpen_mem_and_subset
      (show p.left z.1 ∈ (⊤ : X.left.Opens) from trivial)
    obtain ⟨B, hB, hzB, hBB₀⟩ := exists_isAffineOpen_mem_and_subset hzB₀
    refine ⟨A, B, le_trans hBB₀ hB₀, ⟨hzA, hzB⟩, ?_⟩
    suffices h : ∃ Q : differentialOperatorsOn Z (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B),
        IsFactorOperator p q (restrictOperators Y hBB₀ (restrictOperators Y hB₀ P)) Q from
      h.imp fun _ h _ => h
    have hC : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ q.left ⁻¹ᵁ B₀ :=
      inf_le_right.trans (q.left.preimage_mono hBB₀)
    generalize restrictOperators Y hB₀ P = P' at hP
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      obtain ⟨b, rfl⟩ | hv := hP
      · exact ⟨_, (IsFactorOperator.mulOn hC b).restrict hBB₀ le_rfl⟩
      · exact (exists_isFactorOperator_vectorField H hA hB
          (restrictVectorField hBB₀ ⟨P, hv⟩)).imp fun _ h => h.2
    | algebraMap r =>
      exact ⟨algebraMap k _ r, by rw [AlgHom.commutes]; exact IsFactorOperator.algebraMap r⟩
    | add P P' _ _ h h' =>
      obtain ⟨Q, hQ⟩ := h
      obtain ⟨Q', hQ'⟩ := h'
      exact ⟨Q + Q', by rw [map_add]; exact hQ.add hQ'⟩
    | mul P P' _ _ h h' =>
      obtain ⟨Q, hQ⟩ := h
      obtain ⟨Q', hQ'⟩ := h'
      exact ⟨Q * Q', by rw [map_mul]; exact hQ.mul hQ'⟩
  choose A B hBV hz Q hQ using hloc
  let C (z : (q.left ⁻¹ᵁ V : Z.left.Opens)) : Z.left.Opens := p.left ⁻¹ᵁ A z ⊓ q.left ⁻¹ᵁ B z
  have hC (z) : C z ≤ q.left ⁻¹ᵁ V := inf_le_right.trans (q.left.preimage_mono (hBV z))
  obtain ⟨R, hR⟩ := exists_restrictOperators_eq hC
    (fun z hz' => Opens.mem_iSup.2 ⟨⟨z, hz'⟩, hz _⟩) Q fun z z' => by
      have hW : ∀ t ∈ C z ⊓ C z', ∃ (A₀ : X.left.Opens) (B₀ : Y.left.Opens),
          t ∈ p.left ⁻¹ᵁ A₀ ⊓ q.left ⁻¹ᵁ B₀ ∧ p.left ⁻¹ᵁ A₀ ⊓ q.left ⁻¹ᵁ B₀ ≤ C z ⊓ C z' :=
        fun t ht => ⟨A z ⊓ A z', B z ⊓ B z', ⟨⟨ht.1.1, ht.2.1⟩, ht.1.2, ht.2.2⟩, fun s hs =>
          ⟨⟨hs.1.1, hs.2.1⟩, hs.1.2, hs.2.2⟩⟩
      exact IsFactorOperator.unique H (V := B z ⊓ B z')
        (P := restrictOperators Y (inf_le_left.trans (hBV z)) P)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) hW
        ((hQ z (hBV z)).restrict inf_le_left inf_le_left)
        ((hQ z' (hBV z')).restrict inf_le_right inf_le_right)
  have hR' (z) {T : Z.left.Opens} (hT : T ≤ C z) (c : Γ(Z.left, T)) :
      R.1 ⟨T, hT.trans (hC z)⟩ c = (Q z).1 ⟨T, hT⟩ c :=
    congrArg (fun S : differentialOperatorsOn Z (C z) => S.1 ⟨T, hT⟩ c) (hR z)
  refine ⟨R, fun {B'} hB' T hT hTB b => sections_ext_nhds Z fun t ht => ?_,
    fun {A' T} hT hTA a c => sections_ext_nhds Z fun t ht => ?_⟩
  · let z : (q.left ⁻¹ᵁ V : Z.left.Opens) := ⟨t, hT ht⟩
    refine ⟨T ⊓ C z, inf_le_left, ⟨ht, hz z⟩, ?_⟩
    have hq : T ⊓ C z ≤ q.left ⁻¹ᵁ (B' ⊓ B z) := inf_le_inf hTB inf_le_right
    rw [R.2.1 ⟨T, hT⟩ ⟨T ⊓ C z, inf_le_left.trans hT⟩ inf_le_left, restrict_pullbackSections,
      restrict_pullbackSections, pullbackSections_restrict q hq inf_le_left,
      pullbackSections_restrict q hq inf_le_left,
      P.2.1 ⟨B', hB'⟩ ⟨_, inf_le_left.trans hB'⟩ inf_le_left]
    exact (hR' z inf_le_right _).trans
      ((hQ z (hBV z)).apply_pullback inf_le_right inf_le_right hq _)
  · let z : (q.left ⁻¹ᵁ V : Z.left.Opens) := ⟨t, hT ht⟩
    refine ⟨T ⊓ C z, inf_le_left, ⟨ht, hz z⟩, ?_⟩
    refine (R.2.1 ⟨T, hT⟩ ⟨T ⊓ C z, inf_le_left.trans hT⟩ inf_le_left _).trans ?_
    rw [map_mul (restrictSections Z _), map_mul (restrictSections Z _), restrict_pullbackSections,
      R.2.1 ⟨T, hT⟩ ⟨T ⊓ C z, inf_le_left.trans hT⟩ inf_le_left]
    exact (hR' z inf_le_right _).trans (((hQ z (hBV z)).apply_mul inf_le_right
      (inf_le_left.trans hTA) a _).trans (congrArg _ (hR' z inf_le_right _).symm))

/-- An operator on an open `V` of `Y` as one on the preimage of `V`, linear over the functions from
`X`. -/
def factorOperatorsOn (V : Y.left.Opens) :
    differentialOperatorsOn Y V →+* differentialOperatorsOn Z (q.left ⁻¹ᵁ V) where
  toFun P := (exists_isFactorOperator H P).choose
  map_one' := (exists_isFactorOperator H 1).choose_spec.unique_preimage H .one
  map_zero' := (exists_isFactorOperator H 0).choose_spec.unique_preimage H <| by
    simpa using IsFactorOperator.algebraMap (p := p) (q := q) (V := V) (W := q.left ⁻¹ᵁ V) (0 : k)
  map_add' P P' := (exists_isFactorOperator H (P + P')).choose_spec.unique_preimage H
    ((exists_isFactorOperator H P).choose_spec.add (exists_isFactorOperator H P').choose_spec)
  map_mul' P P' := (exists_isFactorOperator H (P * P')).choose_spec.unique_preimage H
    ((exists_isFactorOperator H P).choose_spec.mul (exists_isFactorOperator H P').choose_spec)

theorem isFactorOperator_factorOperatorsOn {V : Y.left.Opens} (P : differentialOperatorsOn Y V) :
    IsFactorOperator p q P (factorOperatorsOn H V P) :=
  (exists_isFactorOperator H P).choose_spec

/-- The extension of a vector field is a vector field. -/
theorem isVectorField_factorOperatorsOn {V : Y.left.Opens} {P : differentialOperatorsOn Y V}
    (hP : IsVectorField P) : IsVectorField (factorOperatorsOn H V P) := by
  refine fun T a b => sections_ext_nhds Z fun t ht => ?_
  obtain ⟨A, hA, htA, -⟩ := exists_isAffineOpen_mem_and_subset
    (show p.left t ∈ (⊤ : X.left.Opens) from trivial)
  obtain ⟨B, hB, htB, hBV⟩ := exists_isAffineOpen_mem_and_subset (show q.left t ∈ V from T.2 ht)
  let C : Z.left.Opens := p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B
  have hC : C ≤ q.left ⁻¹ᵁ V := inf_le_right.trans (q.left.preimage_mono hBV)
  obtain ⟨Q, hv, hQ⟩ := exists_isFactorOperator_vectorField H hA hB
    (restrictVectorField hBV ⟨P, hP⟩)
  have h := ((isFactorOperator_factorOperatorsOn H P).restrict hBV hC).unique H inf_le_right
    (fun _ hz => ⟨A, B, hz, le_rfl⟩) hQ
  generalize factorOperatorsOn H V P = R at h ⊢
  have hR (c : Γ(Z.left, T.1)) : restrictSections Z (inf_le_left : T.1 ⊓ C ≤ T.1)
      (R.1 T c) =
        Q.1 ⟨T.1 ⊓ C, inf_le_right⟩ (restrictSections Z inf_le_left c) :=
    (R.2.1 T ⟨T.1 ⊓ C, inf_le_left.trans T.2⟩ inf_le_left c).trans
      (congrArg (fun S : differentialOperatorsOn Z C => S.1 ⟨T.1 ⊓ C, inf_le_right⟩
        (restrictSections Z inf_le_left c)) h)
  refine ⟨T.1 ⊓ C, inf_le_left, ⟨ht, htA, htB⟩, ?_⟩
  rw [hR, map_mul, hv, map_add, map_mul, map_mul, hR, hR]

/-- The extension of operators commutes with restriction. -/
theorem factorOperatorsOn_restrict {V W : Y.left.Opens} (h : W ≤ V)
    (P : differentialOperatorsOn Y V) :
    factorOperatorsOn H W (restrictOperators Y h P) =
      restrictOperators Z (q.left.preimage_mono h) (factorOperatorsOn H V P) :=
  (isFactorOperator_factorOperatorsOn H (restrictOperators Y h P)).unique_preimage H
    ((isFactorOperator_factorOperatorsOn H P).restrict h (q.left.preimage_mono h))

/-- A map of subalgebras as a map of rings. -/
private def ringCatHom {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (D : Subalgebra k A) (E : Subalgebra k B) (f : D →+* E) : RingCat.of D ⟶ RingCat.of E :=
  RingCat.ofHom f

/-- The extension of operators as a map of rings. -/
def factorHom (V : Y.left.Opensᵒᵖ) : (differentialOperatorSheaf Y).obj.obj V ⟶
    (differentialOperatorSheaf Z).obj.obj (op (q.left ⁻¹ᵁ V.unop)) :=
  ringCatHom (differentialOperatorsOn Y V.unop) (differentialOperatorsOn Z (q.left ⁻¹ᵁ V.unop))
    (factorOperatorsOn H V.unop)

/-- The differential operators of a factor in those of the product. -/
def factorOperators : differentialOperatorSheaf Y ⟶
    ((Opens.map q.left.base).sheafPushforwardContinuous RingCat.{u} _ _).obj
      (differentialOperatorSheaf Z) :=
  ⟨{ app := factorHom H
     naturality := fun _ _ i => RingCat.hom_ext (RingHom.ext fun P =>
      factorOperatorsOn_restrict H i.unop.le P) }⟩

/-- A D-module on `Z = X × Y` as one on `Y`: its sections on `V` are those on the preimage. -/
def factorModule :
    SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  SheafOfModules.pushforward (factorOperators H)

theorem operatorSMul_factorModule (M : SheafOfModules.{u} (differentialOperatorSheaf Z))
    {V : Y.left.Opens} (P : differentialOperatorsOn Y V) (m : DSections M (q.left ⁻¹ᵁ V)) :
    operatorSMul ((factorModule H).obj M) P m = operatorSMul M (factorOperatorsOn H V P) m :=
  rfl

theorem functionSMul_factorModule (M : SheafOfModules.{u} (differentialOperatorSheaf Z))
    {V : Y.left.Opens} (b : Γ(Y.left, V)) (m : DSections M (q.left ⁻¹ᵁ V)) :
    functionSMul ((factorModule H).obj M) b m = functionSMul M (pullbackSections q le_rfl b) m :=
  congrArg (fun Q => operatorSMul M Q m)
    ((isFactorOperator_factorOperatorsOn H _).unique_preimage H (.mulOn le_rfl b))

end SatakeTheory

end
