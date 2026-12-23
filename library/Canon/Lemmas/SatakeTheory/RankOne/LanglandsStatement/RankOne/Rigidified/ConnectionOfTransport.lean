import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.CoordinateValue
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.TransportOfConnection

/-!
# The connection on the line given by a connection on a torsor

A connection along `X` on a torsor of the multiplicative group on `X × S` moves a generator `e`
over a chart with coordinate `t` to `(1 + γ g) e`, and the connection on the line with
`∇_∂ e = γ e` is the one connection with this transport.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_movedSection_eq`: the coefficient `γ`.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_connectionAlong`: the connection on the line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  DerivedGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (onDiagonal onDiagonal_ofPullback)
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (le_firstDiag_preimage)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open _root_.AlgebraicGeometry.Scheme.Modules (IsGenerator)

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}

/-- The plain inverse image restricts on the diagonal to the section. -/
theorem pullLine_onDiagonal_plainSection {W : (X ⊗ S).left.Opens} (s : Γ(P.characterLine, W)) :
    pullLine (onDiagonal P) (le_firstDiag_preimage W) (plainSection s) = s := by
  have hid : W ≤ (𝟙 (X ⊗ S) : X ⊗ S ⟶ X ⊗ S).left ⁻¹ᵁ W := fun _ hz => hz
  rw [← pullLine_compOver (onDiagonal P) (MapOver.ofPullback P (firstFst X ▷ S))
    firstDiag_whisker_fst le_rfl (le_firstDiag_preimage W) hid]
  exact ((pullLine_congr (m' := MapOver.idMap P rfl) (onDiagonal_ofPullback P) hid hid s).trans
    (pullLine_idMap rfl hid le_rfl s)).trans (Scheme.Modules.res_self s)

/-- The moved section restricts on the diagonal to the section. -/
theorem pullLine_onDiagonal_movedSection (c : P.ConnectionAlongFst) {W : (X ⊗ S).left.Opens}
    (s : Γ(P.characterLine, W)) :
    pullLine (onDiagonal P) (le_firstDiag_preimage W) (movedSection c.transport s) = s := by
  have hid : W ≤ (𝟙 (X ⊗ S) : X ⊗ S ⟶ X ⊗ S).left ⁻¹ᵁ W := fun _ hz => hz
  rw [← pullLine_compOver (onDiagonal P) c.transport
    firstDiag_whisker_snd (preimage_firstSnd_whisker W) (le_firstDiag_preimage W) hid]
  exact ((pullLine_congr (m' := MapOver.idMap P rfl) c.onDiagonal_transport hid hid s).trans
    (pullLine_idMap rfl hid le_rfl s)).trans (Scheme.Modules.res_self s)

variable [CharZero k]

/-- **A connection moves a generator to `1 + γ g` times it.** -/
theorem exists_movedSection_eq (c : P.ConnectionAlongFst) {U : X.left.Opens}
    (hU : IsAffineOpen U) (b : CoordinateSystem k Γ(X.left, U) (Fin 1))
    {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    {e : Γ(P.characterLine, W)}
    (he : IsGenerator P.characterLine e) :
    ∃ a : Γ((X ⊗ S).left, W), movedSection c.transport e =
      (1 + ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl a * chartForm b hW) •
        plainSection e := by
  obtain ⟨D, -, hprop⟩ := exists_chartDerivative S hU b
  obtain ⟨-, hd, hbij, -⟩ := hprop W hW
  obtain ⟨α, hα⟩ := (isGenerator_pullLine (MapOver.ofPullback P (firstFst X ▷ S)) le_rfl he
    _ le_rfl).2 (movedSection c.transport e)
  dsimp only at hα
  rw [Scheme.Modules.res_self] at hα
  obtain ⟨⟨z₁, z₂⟩, hz⟩ := hbij.2 α
  dsimp only at hz
  refine ⟨z₂, hα.symm.trans (congrArg (· • plainSection e) ?_)⟩
  have h₁ := congrArg (pullLine (onDiagonal P) (le_firstDiag_preimage W)) hα
  rw [pullLine_smul, pullLine_onDiagonal_plainSection, pullLine_onDiagonal_movedSection,
    ← hz, map_add, map_mul, hd, mul_zero, add_zero,
    pullSection_section firstDiag_whisker_fst] at h₁
  have h₂ : z₁ = 1 := (he W le_rfl).1 (by
    dsimp only
    rw [Scheme.Modules.res_self, h₁, one_smul])
  rw [← hz, h₂, map_one]

/-- A multiple of the form of a chart determines a section. -/
theorem eq_of_chartForm_smul_plainSection_eq {U : X.left.Opens}
    (hU : IsAffineOpen U) (b : CoordinateSystem k Γ(X.left, U) (Fin 1))
    {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    {s t : Γ(P.characterLine, W)}
    (h : chartForm b hW • plainSection s = chartForm b hW • plainSection t) : s = t := by
  obtain ⟨O, e, -, hO, he⟩ := exists_generators P
  refine eq_of_res_eq_cover (M := P.characterLine) O (fun z => ⟨z, hO z⟩) fun i W' l hi => ?_
  have h' := congrArg ((P.pullback (firstFst X ▷ S)).characterLine.res
    ((firstFst X ▷ S).left.preimage_mono l)) h
  rw [Scheme.Modules.res_smul, Scheme.Modules.res_smul, res_plainSection l, res_plainSection l,
    map_chartForm b hW l] at h'
  obtain ⟨α, hα⟩ := (he i W' hi).2 (P.characterLine.res l s)
  obtain ⟨β, hβ⟩ := (he i W' hi).2 (P.characterLine.res l t)
  dsimp only at hα hβ
  rw [← hα, ← hβ, pullLine_smul, pullLine_smul, smul_smul, smul_smul] at h'
  have h'' : chartForm b (l.trans hW) * ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl α =
      chartForm b (l.trans hW) * ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl β :=
    (isGenerator_pullLine (MapOver.ofPullback P (firstFst X ▷ S)) le_rfl ((he i).res hi)
      _ le_rfl).1 (by dsimp only; rwa [Scheme.Modules.res_self])
  rw [mul_comm, mul_comm (chartForm b (l.trans hW))] at h''
  rw [← hα, ← hβ, pullSection_mul_chartForm_injective hU b (l.trans hW) h'']

variable [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom]

omit [IsSeparated X.hom] [CharZero k] [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
/-- Connections with the same action are equal. -/
theorem connectionAlong_eq_of_act {M : (X ⊗ S).left.Modules}
    {C C' : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
       (SemiCartesianMonoidalCategory.snd X S) M}
    (h : ∀ {U : X.left.Opens} {W : (X ⊗ S).left.Opens}
      (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
      (θ : vectorFields X U) (s : Γ(M, W)), C.act hW θ s = C'.act hW θ s) : C = C' := by
  obtain ⟨_, act, h₁, h₂, h₃, h₄, h₅, h₆⟩ := C
  obtain ⟨_, act', h₁', h₂', h₃', h₄', h₅', h₆'⟩ := C'
  obtain rfl : @act = @act' := by
    funext U W hW
    exact AddMonoidHom.ext fun θ => AddMonoidHom.ext fun s => h hW θ s
  rfl

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Two connections on the line with one transport act alike. -/
theorem act_eq_of_isTransportConnection
    {τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P}
    {C C' : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
       (SemiCartesianMonoidalCategory.snd X S) P.characterLine}
    (h : IsTransportConnection C τ) (h' : IsTransportConnection C' τ) {U : X.left.Opens}
    {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (θ : vectorFields X U)
    (s : Γ(P.characterLine, W)) : C.act hW θ s = C'.act hW θ s := by
  obtain ⟨O, V, hV, b, hOV, -, hO, -⟩ := exists_chartCover P
  refine eq_of_res_eq_cover (M := P.characterLine) O (fun z => ⟨z, hO z⟩) fun i W' l hi => ?_
  refine (C.act_map hW l θ s).trans (Eq.trans ?_ (C'.act_map hW l θ s).symm)
  rw [act_eq_coordinateValue_smul (b i) (hV i) C (l.trans hW) (hi.trans (hOV i)),
    act_eq_coordinateValue_smul (b i) (hV i) C' (l.trans hW) (hi.trans (hOV i))]
  refine congrArg (_ • ·) (eq_of_chartForm_smul_plainSection_eq (hV i) (b i)
    (hi.trans (hOV i)) (add_left_cancel (a := plainSection (restrictModuleSection _ l s)) ?_))
  exact (h (V i) (hV i) (b i) W' (hi.trans (hOV i)) _).symm.trans
    (h' (V i) (hV i) (b i) W' (hi.trans (hOV i)) _)

omit [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
/-- The coefficients change with the generators as the connection forms do. -/
theorem coefficient_change {τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P}
    {V V' : X.left.Opens} (hV : IsAffineOpen V) (b : CoordinateSystem k Γ(X.left, V) (Fin 1))
    (b' : CoordinateSystem k Γ(X.left, V') (Fin 1))
    {D : ∀ W : (X ⊗ S).left.Opens, W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V →
      Γ((X ⊗ S).left, W) →+ Γ((X ⊗ S).left, W)}
    {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V)
    (hW' : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V')
    (hD : chartForm b hW * chartForm b hW = 0 ∧
      ∀ r, ClassicalLanglands.pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W) r -
          ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl r =
        ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl (D W hW r) * chartForm b hW)
    {μ a a' r : Γ((X ⊗ S).left, W)}
    (hμ : chartForm b' hW' =
      ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl μ * chartForm b hW)
    {e e' : Γ(P.characterLine, W)} (he : IsGenerator P.characterLine e) (hee' : e' = r • e)
    (ha : movedSection τ e = (1 + ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl a *
      chartForm b hW) • plainSection e)
    (ha' : movedSection τ e' = (1 + ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl a' *
      chartForm b' hW') • plainSection e') :
    a' * μ * r = D W hW r + r * a := by
  obtain ⟨hsq, hsub⟩ := hD
  refine pullSection_mul_chartForm_injective hV b hW ?_
  subst hee'
  rw [pullLine_smul, pullLine_smul, ha, hμ, sub_eq_iff_eq_add'.1 (hsub r), smul_smul, smul_smul]
    at ha'
  let p₁ := ClassicalLanglands.pullSection (firstFst X ▷ S) (le_refl ((firstFst X ▷ S).left ⁻¹ᵁ W))
  have h : (p₁ r + p₁ (D W hW r) * chartForm b hW) * (1 + p₁ a * chartForm b hW) =
      (1 + p₁ a' * (p₁ μ * chartForm b hW)) * p₁ r :=
    (isGenerator_pullLine (MapOver.ofPullback P (firstFst X ▷ S)) le_rfl he _ le_rfl).1 (by
      dsimp only [p₁]
      rw [Scheme.Modules.res_self]
      exact ha')
  simp only [map_add, map_mul, p₁] at h ⊢
  linear_combination (ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl (D W hW r) *
    ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl a) * hsq - h

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
omit [IsSeparated X.hom] [CharZero k] [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
/-- The connection on functions in a chart is the lift of the coordinate derivation. -/
theorem functionAct_eq_of_isLiftedAlong
    {C₀ : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
       (SemiCartesianMonoidalCategory.snd X S) (Scheme.Modules.structureModule (X ⊗ S).left)}
    (hone : ∀ (U : X.left.Opens) (V : (X ⊗ S).left.Opens)
      (h : V ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
      (θ : vectorFields X U), functionAct C₀ h θ 1 = 0)
    {U : X.left.Opens} {θ : vectorFields X U}
    {D : ∀ W : (X ⊗ S).left.Opens, W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U →
      Γ((X ⊗ S).left, W) →+ Γ((X ⊗ S).left, W)} (hD : IsLiftedAlong θ D)
    {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (r : Γ((X ⊗ S).left, W)) :
    functionAct C₀ hW θ r = D W hW r := by
  have e := hD.act_smul C₀ hW r (1 : Γ((X ⊗ S).left, W))
  change functionAct C₀ hW θ (r * 1) = D W hW r * 1 + r * functionAct C₀ hW θ 1 at e
  rw [hone, mul_zero, add_zero, mul_one, mul_one] at e
  exact e

-- morphisms into a product are slow to unify

omit [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
/-- The forms of a connection on generators over two charts. -/
theorem coordinateValue_mul_coefficient
    {τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P}
    {C₀ : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
       (SemiCartesianMonoidalCategory.snd X S) (Scheme.Modules.structureModule (X ⊗ S).left)}
    (hone : ∀ (U : X.left.Opens) (V : (X ⊗ S).left.Opens)
      (h : V ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
      (θ : vectorFields X U), functionAct C₀ h θ 1 = 0)
    {V V' : X.left.Opens} (hV : IsAffineOpen V) (b : CoordinateSystem k Γ(X.left, V) (Fin 1))
    (b' : CoordinateSystem k Γ(X.left, V') (Fin 1)) {U : X.left.Opens}
    {W : (X ⊗ S).left.Opens} (h : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V)
    (hW' : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V') {a a' r : Γ((X ⊗ S).left, W)}
    {e e' : Γ(P.characterLine, W)} (he : IsGenerator P.characterLine e) (hee' : e' = r • e)
    (ha : movedSection τ e = (1 + ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl a *
      chartForm b hW) • plainSection e)
    (ha' : movedSection τ e' = (1 + ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl a' *
      chartForm b' hW') • plainSection e') (θ : vectorFields X U) :
    a' * coordinateValue b' h hW' θ * r =
      functionAct C₀ h θ r + r * (a * coordinateValue b h hW θ) := by
  obtain ⟨D, hD, hprop⟩ := exists_chartDerivative S hV b
  have hWij : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ (V ⊓ V') := fun _ hz =>
    ⟨hW hz, hW' hz⟩
  have hμ : coordinateValue b' hW hW' (coordinateField hV b le_rfl 0) =
      ClassicalLanglands.pullSection (SemiCartesianMonoidalCategory.fst X S) hWij
        (vectorFieldApply (coordinateField hV b (inf_le_left : V ⊓ V' ≤ V) 0)
          (coordinateOn b' (inf_le_right : V ⊓ V' ≤ V') 0)) := by
    rw [coordinateValue_eq b' inf_le_left inf_le_right hWij, restrictVectorField_coordinateField]
  have key := coefficient_change (τ := τ) hV b b' hW hW'
    ⟨(hprop W hW).1, (hprop W hW).2.2.2⟩
    (chartForm_eq_mul hV b b' inf_le_left inf_le_right hWij) he hee' ha ha'
  rw [← functionAct_eq_of_isLiftedAlong hone hD hW r, ← hμ] at key
  have hf : functionAct C₀ h θ r = coordinateValue b h hW θ *
      functionAct C₀ hW (coordinateField hV b le_rfl 0) r :=
    act_eq_coordinateValue_smul b hV C₀ h hW θ r
  rw [hf, coordinateValue_change b hV b' h hW hW' θ]
  linear_combination (coordinateValue b h hW θ) * key

-- morphisms into a product are slow to unify

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
/-- The form of a connection on a generator is closed. -/
theorem coordinateValue_mul_lie
    {C₀ : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
       (SemiCartesianMonoidalCategory.snd X S) (Scheme.Modules.structureModule (X ⊗ S).left)}
    (hone : ∀ (U : X.left.Opens) (V : (X ⊗ S).left.Opens)
      (h : V ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
      (θ : vectorFields X U), functionAct C₀ h θ 1 = 0)
    (hleibniz : ∀ (U : X.left.Opens) (W : (X ⊗ S).left.Opens)
      (h : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) (θ : vectorFields X U)
      (r r' : Γ((X ⊗ S).left, W)),
      functionAct C₀ h θ (r * r') = functionAct C₀ h θ r * r' + r * functionAct C₀ h θ r')
    {V : X.left.Opens} (hV : IsAffineOpen V) (b : CoordinateSystem k Γ(X.left, V) (Fin 1))
    {U : X.left.Opens} {W : (X ⊗ S).left.Opens}
    (h : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V) (a : Γ((X ⊗ S).left, W))
    (θ η : vectorFields X U) :
    a * coordinateValue b h hW ⁅θ, η⁆ = functionAct C₀ h θ (a * coordinateValue b h hW η) -
      functionAct C₀ h η (a * coordinateValue b h hW θ) := by
  have h₁ : functionAct C₀ h θ a = coordinateValue b h hW θ *
      functionAct C₀ hW (coordinateField hV b le_rfl 0) a :=
    act_eq_coordinateValue_smul b hV C₀ h hW θ a
  have h₂ : functionAct C₀ h η a = coordinateValue b h hW η *
      functionAct C₀ hW (coordinateField hV b le_rfl 0) a :=
    act_eq_coordinateValue_smul b hV C₀ h hW η a
  rw [coordinateValue_lie b hone h hW, hleibniz, hleibniz, h₁, h₂]
  ring

omit [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] [CharZero k] in
/-- The coefficient of a moved generator restricts. -/
theorem movedSection_res_eq {τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P}
    {V : X.left.Opens} (b : CoordinateSystem k Γ(X.left, V) (Fin 1))
    {O W : (X ⊗ S).left.Opens} (hO : O ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V)
    (hi : W ≤ O)
    {e : Γ(P.characterLine, O)} {a : Γ((X ⊗ S).left, O)}
    (ha : movedSection τ e = (1 + ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl a *
      chartForm b hO) • plainSection e) :
    movedSection τ (P.characterLine.res hi e) =
      (1 + ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl
          ((X ⊗ S).left.presheaf.map (homOfLE hi).op a) *
        chartForm b (hi.trans hO)) • plainSection (P.characterLine.res hi e) := by
  rw [← res_movedSection τ hi, ha, Scheme.Modules.res_smul, res_plainSection hi, map_add, map_one,
    map_mul, map_chartForm b hO hi, InvariantFrame.map_pullSection]
  exact congrArg (fun z => (1 + z * _) • _) (ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE (firstFst X ▷ S).left le_rfl (homOfLE hi).op) a).symm

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
/-- The coefficient of a generator over the whole of its domain. -/
theorem map_mul_coordinateValue_self {V : X.left.Opens} (hV : IsAffineOpen V)
    (b : CoordinateSystem k Γ(X.left, V) (Fin 1)) {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V)
    (hW' : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V) (a : Γ((X ⊗ S).left, W)) :
    (X ⊗ S).left.presheaf.map (homOfLE (le_refl W)).op a *
      coordinateValue b hW hW' (coordinateField hV b le_rfl 0) = a := by
  rw [coordinateValue_coordinateField b hV hW]
  exact (mul_one _).trans (ConcreteCategory.congr_hom ((X ⊗ S).left.presheaf.map_id _) a)

omit [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
/-- The moved generator of a connection with the given coefficient. -/
theorem connectionSection_of_act_eq_smul
    (C : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
      (SemiCartesianMonoidalCategory.snd X S) P.characterLine) {V : X.left.Opens}
    (hV : IsAffineOpen V) (b : CoordinateSystem k Γ(X.left, V) (Fin 1))
    {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V)
    {e : Γ(P.characterLine, W)}
    {a : Γ((X ⊗ S).left, W)} (h : C.act hW (coordinateField hV b le_rfl 0) e = a • e) :
    connectionSection C hV b hW e = (1 + ClassicalLanglands.pullSection (firstFst X ▷ S) le_rfl a *
      chartForm b hW) • plainSection e := by
  rw [connectionSection, h, pullLine_smul, add_smul, one_smul, smul_smul, mul_comm]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
/-- **A connection on the torsor gives exactly one connection on the line.** -/
theorem exists_isTransportConnection_transport (c : P.ConnectionAlongFst) :
    ∃ C : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
      (SemiCartesianMonoidalCategory.snd X S) P.characterLine,
      IsTransportConnection C c.transport := by
  obtain ⟨O, V, hV, b, hOV, e, hO, he⟩ := exists_chartCover P
  choose a ha using fun i => exists_movedSection_eq c (hV i) (b i) (hOV i) (he i)
  obtain ⟨C₀, hone₀, hleib⟩ := exists_connectionAlong_unit X S
  have hone : ∀ (U : X.left.Opens) (W : (X ⊗ S).left.Opens)
    (h : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
      (θ : vectorFields X U), functionAct C₀ h θ 1 = 0 := hone₀
  have hleibniz : ∀ (U : X.left.Opens) (W : (X ⊗ S).left.Opens)
      (h : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) (θ : vectorFields X U)
      (r r' : Γ((X ⊗ S).left, W)),
      functionAct C₀ h θ (r * r') = functionAct C₀ h θ r * r' + r * functionAct C₀ h θ r' :=
    fun U W h θ r r' => hleib C₀ U W h θ r r'
  let γ : ∀ (i : (X ⊗ S).left) {U : X.left.Opens} {W : (X ⊗ S).left.Opens},
      W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U → W ≤ O i →
        vectorFields X U →+ Γ((X ⊗ S).left, W) :=
    fun i {U W} h hi => (AddMonoidHom.mulLeft
      ((X ⊗ S).left.presheaf.map (homOfLE hi).op (a i))).comp
        (coordinateValue (b i) h (hi.trans (hOV i)))
  have hγ : ∀ i {U : X.left.Opens} {W : (X ⊗ S).left.Opens}
    (h : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
      (hi : W ≤ O i) (θ : vectorFields X U), γ i h hi θ =
        (X ⊗ S).left.presheaf.map (homOfLE hi).op (a i) *
          coordinateValue (b i) h (hi.trans (hOV i)) θ := fun _ _ _ _ _ _ => rfl
  have hchange : ∀ (i j : (X ⊗ S).left) {U : X.left.Opens} {W : (X ⊗ S).left.Opens}
      (h : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) (hi : W ≤ O i) (hj : W ≤ O j)
      (r : Γ((X ⊗ S).left, W)),
      P.characterLine.res hj (e j) = r • P.characterLine.res hi (e i) →
        ∀ θ : vectorFields X U,
          γ j h hj θ * r = functionAct C₀ h θ r + r * γ i h hi θ := by
    intro i j U W h hi hj r hr θ
    rw [hγ, hγ]
    exact coordinateValue_mul_coefficient hone (hV i) (b i) (b j) h (hi.trans (hOV i))
      (hj.trans (hOV j)) ((he i).res hi) hr (movedSection_res_eq (b i) (hOV i) hi (ha i))
      (movedSection_res_eq (b j) (hOV j) hj (ha j)) θ
  obtain ⟨C, hC⟩ := exists_connectionAlong_of_generators C₀ O (fun z => ⟨z, hO z⟩) e he γ
    (fun i U W W' h hi l θ => by
      rw [hγ, hγ, map_mul, map_coordinateValue, ← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl)
    (fun i U U' W hU h hi θ => by rw [hγ, hγ, coordinateValue_restrict])
    (fun i U W h hi x θ => by rw [hγ, hγ, coordinateValue_smul, mul_left_comm])
    hchange
    (fun i U W h hi θ η => by
      rw [hγ, hγ, hγ]
      exact coordinateValue_mul_lie hone hleibniz (hV i) (b i) h (hi.trans (hOV i)) _ θ η)
    hleibniz
  refine ⟨C, isTransportConnection_of_cover C c.transport O (fun z => ⟨z, hO z⟩) V hV b hOV e he
    fun i => ?_⟩
  refine (ha i).trans (connectionSection_of_act_eq_smul C (hV i) (b i) (hOV i) ?_).symm
  have e₁ := hC i (hOV i) le_rfl (coordinateField (hV i) (b i) le_rfl 0) 1
  rw [Scheme.Modules.res_self, one_smul, hone, zero_add, one_mul, hγ] at e₁
  exact e₁.trans (congrArg (· • e i)
    (map_mul_coordinateValue_self (hV i) (b i) (hOV i) _ (a i)))

/-- **A connection on the torsor gives exactly one connection on the line.** -/
theorem existsUnique_connectionAlong (c : P.ConnectionAlongFst) :
    ∃! C : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
      (SemiCartesianMonoidalCategory.snd X S) P.characterLine,
      IsTransportConnection C c.transport := by
  obtain ⟨C, hC⟩ := exists_isTransportConnection_transport c
  refine ⟨C, hC, fun C' hC' => ?_⟩
  exact connectionAlong_eq_of_act fun hW θ s => act_eq_of_isTransportConnection hC' hC hW θ s

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
