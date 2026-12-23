import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LinePullback
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.ChartForm

/-!
# The transport of a connection on the line of a torsor

A connection `∇` along `X` on the line of a torsor on `X × S` moves a section `s` over a chart
with coordinate `t` to `p₁ s + g p₁(∇_∂ s)` on the neighbourhood, `g` the form of the chart and
`∂ = ∂/∂t`. This does not depend on the chart and is semilinear along the second projection.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.connectionSection`: the moved section.
* `AlgebraicGeometry.SchemeTorsor.IsTransportConnection`: a map of torsors over the second
  projection is the transport of a connection on the line.

## Main results

* `AlgebraicGeometry.SchemeTorsor.connectionSection_eq`: independence of the chart.
* `AlgebraicGeometry.SchemeTorsor.isTransportConnection_of_cover`: it suffices to compare
  generators of a cover by charts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  DerivedGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open _root_.AlgebraicGeometry.Scheme.Modules (IsGenerator)

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}

/-- The inverse image of a section of the line along the first projection. -/
abbrev plainSection {W : (X ⊗ S).left.Opens} :
    Γ(P.characterLine, W) →+
      Γ((P.pullback (firstFst X ▷ S)).characterLine, (firstFst X ▷ S).left ⁻¹ᵁ W) :=
  pullLine (MapOver.ofPullback P (firstFst X ▷ S)) le_rfl

/-- The inverse image of a section of the line along a map over the second projection. -/
abbrev movedSection (τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P)
    {W : (X ⊗ S).left.Opens} : Γ(P.characterLine, W) →+
      Γ((P.pullback (firstFst X ▷ S)).characterLine, (firstFst X ▷ S).left ⁻¹ᵁ W) :=
  pullLine τ (preimage_firstSnd_whisker W)

omit [IsSeparated X.hom] in
/-- The plain inverse image restricts. -/
theorem res_plainSection {W W' : (X ⊗ S).left.Opens} (i : W' ≤ W) (s : Γ(P.characterLine, W)) :
    (P.pullback (firstFst X ▷ S)).characterLine.res ((firstFst X ▷ S).left.preimage_mono i)
      (plainSection s) = plainSection (P.characterLine.res i s) :=
  (map_pullLine _ _ _ s).trans (pullLine_map _ _ i s).symm

/-- The moved section restricts. -/
theorem res_movedSection (τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P)
    {W W' : (X ⊗ S).left.Opens} (i : W' ≤ W) (s : Γ(P.characterLine, W)) :
    (P.pullback (firstFst X ▷ S)).characterLine.res ((firstFst X ▷ S).left.preimage_mono i)
      (movedSection τ s) = movedSection τ (P.characterLine.res i s) :=
  (map_pullLine _ _ _ s).trans (pullLine_map _ _ i s).symm

variable [CharZero k]
  (C : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
    (SemiCartesianMonoidalCategory.snd X S) P.characterLine)

/-- **The section moved by a connection** in a chart. -/
def connectionSection {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) (s : Γ(P.characterLine, W)) :
    Γ((P.pullback (firstFst X ▷ S)).characterLine, (firstFst X ▷ S).left ⁻¹ᵁ W) :=
  plainSection s + chartForm c hW • plainSection (C.act hW (coordinateField hU c le_rfl 0) s)

/-- A map over the second projection is the transport of a connection on the line: in every
chart it moves sections as the connection does. -/
def IsTransportConnection (τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P) : Prop :=
  ∀ (U : X.left.Opens) (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin 1))
    (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (s : Γ(P.characterLine, W)),
    movedSection τ s = connectionSection C hU c hW s

variable {U : X.left.Opens} (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin 1))

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
/-- The moved sections restrict. -/
theorem res_connectionSection {W W' : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (i : W' ≤ W) (s : Γ(P.characterLine, W)) :
    (P.pullback (firstFst X ▷ S)).characterLine.res ((firstFst X ▷ S).left.preimage_mono i)
        (connectionSection C hU c hW s) =
      connectionSection C hU c (i.trans hW) (P.characterLine.res i s) := by
  rw [connectionSection, connectionSection, Scheme.Modules.res_add, Scheme.Modules.res_smul,
    map_chartForm c hW i, res_plainSection, res_plainSection]
  exact congrArg (fun t => _ + _ • plainSection t) (C.act_map hW i _ s)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
/-- **The moved sections are semilinear along the second projection.** -/
theorem connectionSection_smul {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (r : Γ((X ⊗ S).left, W)) (s : Γ(P.characterLine, W)) :
    connectionSection C hU c hW (r • s) =
      ClassicalLanglands.pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W) r •
        connectionSection C hU c hW s := by
  obtain ⟨D, hD, hprop⟩ := exists_chartDerivative S hU c
  obtain ⟨hsq, -, -, hsub⟩ := hprop W hW
  rw [connectionSection, connectionSection, sub_eq_iff_eq_add'.1 (hsub r), hD.act_smul C hW r s,
    map_add, pullLine_smul, pullLine_smul, pullLine_smul]
  have h0 : ∀ a, a * chartForm c hW * chartForm c hW = 0 := fun a => by
    rw [mul_assoc, hsq, mul_zero]
  simp only [smul_add, add_smul, smul_smul, add_mul, h0, add_zero,
    mul_comm (chartForm c hW)]
  abel

-- the vector fields of an open are slow to unify

omit [IsSeparated X.hom] in
set_option synthInstance.maxHeartbeats 100000 in
-- the vector fields of an open are slow to unify
/-- The coordinate derivations of two charts on their common part. -/
theorem exists_coordinateField_eq_smul {U' : X.left.Opens} (hU' : IsAffineOpen U')
    (c' : CoordinateSystem k Γ(X.left, U') (Fin 1)) :
    ∃ a : Γ(X.left, U ⊓ U'), coordinateField hU' c' inf_le_right 0 =
        a • coordinateField hU c inf_le_left 0 ∧
      a * vectorFieldApply (coordinateField hU c inf_le_left 0)
        (coordinateOn c' (inf_le_right : U ⊓ U' ≤ U') 0) = 1 := by
  refine ⟨vectorFieldApply (coordinateField hU' c' inf_le_right 0)
    (coordinateOn c (inf_le_left : U ⊓ U' ≤ U) 0),
    (eq_sum_coordinateField hU c inf_le_left _).trans (Fin.sum_univ_one _), ?_⟩
  have e := congrArg (fun v => vectorFieldApply v (coordinateOn c' (inf_le_right : U ⊓ U' ≤ U') 0))
    ((eq_sum_coordinateField hU c (inf_le_left : U ⊓ U' ≤ U)
      (coordinateField hU' c' inf_le_right 0)).trans (Fin.sum_univ_one _))
  rw [vectorFieldApply_coordinateField_coordinateOn, if_pos rfl, vectorFieldApply_smul] at e
  exact e.symm

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
omit [IsSeparated X.hom] in
/-- The actions of the coordinate derivations of two charts. -/
theorem act_coordinateField_eq {U' : X.left.Opens} (hU' : IsAffineOpen U')
    (c' : CoordinateSystem k Γ(X.left, U') (Fin 1)) {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ (U ⊓ U')) (a : Γ(X.left, U ⊓ U'))
    (ha : coordinateField hU' c' inf_le_right 0 = a • coordinateField hU c inf_le_left 0)
    (s : Γ(P.characterLine, W)) :
    C.act (hW.trans ((SemiCartesianMonoidalCategory.fst X S).left.preimage_mono inf_le_right))
      (coordinateField hU' c' le_rfl 0) s = ClassicalLanglands.pullSection
      (SemiCartesianMonoidalCategory.fst X S) hW a •
        C.act (hW.trans ((SemiCartesianMonoidalCategory.fst X S).left.preimage_mono inf_le_left))
          (coordinateField hU c le_rfl 0) s := by
  refine (C.act_restrict inf_le_right hW (coordinateField hU' c' le_rfl 0) s).symm.trans ?_
  refine Eq.trans ?_ (congrArg (_ • ·)
    (C.act_restrict inf_le_left hW (coordinateField hU c le_rfl 0) s))
  rw [restrictVectorField_coordinateField, restrictVectorField_coordinateField, ha]
  exact C.act_smul hW a _ s

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Two charts give the same moved sections over their common part. -/
theorem connectionSection_eq_inf {U' : X.left.Opens} (hU' : IsAffineOpen U')
    (c' : CoordinateSystem k Γ(X.left, U') (Fin 1)) {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ (U ⊓ U')) (s : Γ(P.characterLine, W))
    :
    connectionSection C hU' c' (hW.trans ((SemiCartesianMonoidalCategory.fst X S).left.preimage_mono
      inf_le_right)) s =
      connectionSection C hU c (hW.trans ((SemiCartesianMonoidalCategory.fst X S).left.preimage_mono
        inf_le_left)) s := by
  obtain ⟨a, ha, hab⟩ := exists_coordinateField_eq_smul hU c hU' c'
  rw [connectionSection, connectionSection, act_coordinateField_eq C hU c hU' c' hW a ha,
    chartForm_eq_mul hU c c' inf_le_left inf_le_right hW, pullLine_smul, smul_smul]
  refine congrArg (_ + ·) (congrArg (· • _) ?_)
  rw [mul_right_comm, ← map_mul, ← map_mul, mul_comm _ a, hab, map_one, map_one, one_mul]

/-- **Independence of the chart.** -/
theorem connectionSection_eq {U' : X.left.Opens} (hU' : IsAffineOpen U')
    (c' : CoordinateSystem k Γ(X.left, U') (Fin 1)) {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (hW' : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U')
    (s : Γ(P.characterLine, W)) :
    connectionSection C hU' c' hW' s = connectionSection C hU c hW s :=
  connectionSection_eq_inf C hU c hU' c' (W := W) (fun _ hz => ⟨hW hz, hW' hz⟩) s

/-- **It suffices to compare generators on a cover by charts.** -/
theorem isTransportConnection_of_cover
    (τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P) {I : Type u}
    (O : I → (X ⊗ S).left.Opens) (hO : ∀ z, ∃ i, z ∈ O i) (V : I → X.left.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (b : ∀ i, CoordinateSystem k Γ(X.left, V i) (Fin 1))
    (hOV : ∀ i, O i ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V i) (e : ∀ i,
      Γ(P.characterLine, O i))
    (he : ∀ i, IsGenerator P.characterLine (e i))
    (h : ∀ i, movedSection τ (e i) = connectionSection C (hV i) (b i) (hOV i) (e i)) :
    IsTransportConnection C τ := by
  intro U hU c W hW s
  refine eq_of_res_eq_cover (M := (P.pullback (firstFst X ▷ S)).characterLine)
    (fun i : I => (firstFst X ▷ S).left ⁻¹ᵁ O i) (fun z => hO ((firstFst X ▷ S).left z))
    fun i W' l hi => ?_
  have hle : W' ≤ (firstFst X ▷ S).left ⁻¹ᵁ (W ⊓ O i) := fun z hz => ⟨l hz, hi hz⟩
  have key : movedSection τ (P.characterLine.res (inf_le_left : W ⊓ O i ≤ W) s) =
      connectionSection C hU c ((inf_le_left : W ⊓ O i ≤ W).trans hW)
        (P.characterLine.res inf_le_left s) := by
    obtain ⟨r, hr⟩ := (he i (W ⊓ O i) inf_le_right).2 (P.characterLine.res inf_le_left s)
    rw [← hr, connectionSection_smul,
      connectionSection_eq C (hV i) (b i) hU c ((inf_le_right : W ⊓ O i ≤ O i).trans (hOV i)),
      ← res_connectionSection C (hV i) (b i) (hOV i) inf_le_right, ← h i, res_movedSection,
      pullLine_smul]
  rw [← res_movedSection, ← res_connectionSection C hU c hW] at key
  exact ((Scheme.Modules.res_res _ _ _).symm.trans
    (congrArg ((P.pullback (firstFst X ▷ S)).characterLine.res hle) key)).trans
      (Scheme.Modules.res_res _ _ _)

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
