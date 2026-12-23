import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Bounds
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantPurity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PureSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.SpectralObject
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Cones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightUniqueness
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ZeroWeights

/-!
# Uniqueness of weight filtrations

Let a complex on the stack of a closed braid have a weight filtration whose graded pieces are
constant on the strata. Then it has no other weight filtration.

## Main results

* `WebsterWilliamson.nonempty_iso_of_isFiltration`
-/

open CategoryTheory Limits Pretriangulated Triangulated WebsterWilliamson.SpectralObject

noncomputable section

namespace WebsterWilliamson

/-- Let all maps between the images of `X` and `X'` over that of `M` be isomorphisms. Then the maps
`X ⟶ X'` over `M` are isomorphisms. -/
theorem isIso_of_map_distTriang {T T' : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [Category* T']
    [HasZeroObject T'] [HasShift T' ℤ] [Preadditive T'] [∀ n : ℤ, (shiftFunctor T' n).Additive]
    [Pretriangulated T'] (Ψ : T ⥤ T') [Ψ.CommShift ℤ] [Ψ.IsTriangulated]
    [Ψ.ReflectsIsomorphisms] {X X' M A A' : T} {f : X ⟶ X'} {a : X ⟶ M} {b : M ⟶ A}
    {c : A ⟶ X⟦(1 : ℤ)⟧} (ha : Triangle.mk a b c ∈ distTriang T) {a' : X' ⟶ M} {b' : M ⟶ A'}
    {c' : A' ⟶ X'⟦(1 : ℤ)⟧} (ha' : Triangle.mk a' b' c' ∈ distTriang T) (h : f ≫ a' = a)
    (H : ∀ {f : Ψ.obj X ⟶ Ψ.obj X'} {a : _ ⟶ Ψ.obj M} {b : _ ⟶ Ψ.obj A} {c : _ ⟶ _}
      {a' : _ ⟶ Ψ.obj M} {b' : _ ⟶ Ψ.obj A'} {c' : _ ⟶ _}, Triangle.mk a b c ∈ distTriang T' →
        Triangle.mk a' b' c' ∈ distTriang T' → f ≫ a' = a → IsIso f) : IsIso f :=
  have := H (Ψ.map_distinguished _ ha) (Ψ.map_distinguished _ ha')
    ((Ψ.map_comp f a').symm.trans (congrArg _ h))
  isIso_of_reflects_iso f Ψ

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section

variable {K L : RationalComplex (braidStack w k) F E} {d : ℤ} (hK : IsPerverse (K⟦d⟧))
  (hL : IsPerverse (L⟦d⟧))

include hK hL

/-- There are no maps from a complex of weights at most `a` to a complex of larger weights that is
constant on the strata. -/
theorem eq_zero_of_hasConstantWeightGE {a b : ℤ} (ha : HasWeightLE a K)
    (hb : HasConstantWeightGE b L) (hab : a < b) (f : K ⟶ L) : f = 0 :=
  (shiftFunctor _ d).map_injective ((hK.eq_zero_of_hasStratumWeights hL (ha.shift d) (hb.shift d)
    (by lia) _).trans (Functor.map_zero _ _ _).symm)

theorem eq_zero_of_shift_one (f : K⟦(1 : ℤ)⟧ ⟶ L) : f = 0 := by
  have h : IsPerverse ((K⟦(1 : ℤ)⟧)⟦d - 1⟧) :=
    IsPerverse.prop_of_iso ((shiftFunctorAdd' _ 1 (d - 1) d (by lia)).app _) hK
  exact (cancel_mono ((shiftFunctorZero _ ℤ).inv.app _)).1
    ((h.eq_zero_of_shift hL (by lia) _).trans zero_comp.symm)

end

variable {K : RationalComplex (braidStack w k) F E}
  {W W' : SpectralObject (RationalComplex (braidStack w k) F E) EInt}

/-- Two weight filtrations have pieces that are perverse after the same shift. -/
theorem exists_shift (hW : IsFiltration IsPerverse IsDualPure K W)
    (hW' : IsFiltration IsPerverse IsConstantPure K W') : ∃ d : ℤ,
      (∀ i, IsPerverse ((W.graded i)⟦d⟧)) ∧ ∀ i, IsPerverse ((W'.graded i)⟦d⟧) := by
  have key {d d' : ℤ} (h : IsPerverse (K⟦d⟧)) (h' : IsPerverse (K⟦d'⟧)) (hK : ¬ IsZero K) :
      d' ≤ d := by
    by_contra! hd
    exact hK ((IsZero.iff_id_eq_zero _).2 ((cancel_mono ((shiftFunctorZero _ ℤ).inv.app _)).1
      ((h.eq_zero_of_shift h' (by lia) _).trans zero_comp.symm)))
  obtain ⟨-, -, ⟨d, hd, h⟩, -⟩ := hW
  obtain ⟨⟨e⟩, hb, ⟨d', hd', h'⟩, hP⟩ := hW'
  by_cases hK : IsZero K
  · have h₀ := isOrthogonal_of_graded hb hb (fun i j hij ↦ eq_zero_of_hasConstantWeightGE (h' i)
      (h' j) (hP i).isDualPure.1 (hP j).hasConstantWeightGE hij)
        fun i j _ ↦ eq_zero_of_shift_one (h' i) (h' j)
    exact ⟨d, h, fun i ↦ isPerverse_of_isZero ((shiftFunctor
      (RationalComplex (braidStack w k) F E) d).map_isZero (h₀.isZero_quotient (hK.of_iso e) _))⟩
  · obtain rfl := (key hd hd' hK).antisymm (key hd' hd hK)
    exact ⟨_, h, h'⟩

/-- **Uniqueness of weight filtrations**: let a complex have a weight filtration whose graded pieces
are constant on the strata. Then it has no other weight filtration. -/
theorem nonempty_iso_of_isFiltration (hW : IsFiltration IsPerverse IsDualPure K W)
    (hW' : IsFiltration IsPerverse IsConstantPure K W') : Nonempty (W ≅ W') := by
  obtain ⟨d, hd, hd'⟩ := exists_shift hW hW'
  obtain ⟨⟨e⟩, hb, -, hP⟩ := hW
  obtain ⟨⟨e'⟩, hb', -, hP'⟩ := hW'
  obtain ⟨Ψ, _, _, _, -, i⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  have hΨ {X} (hX : IsPerverse (X⟦d⟧)) : Weil.IsPerverse ((Ψ.obj X)⟦d⟧) :=
    Weil.IsPerverse.prop_of_iso ((Ψ.commShiftIso d).app X) ((isPerverse_obj_iff i _).2 hX)
  have hJ (P : GeometricPoint (braidStack w k) F) : ∃ (J : Finset (Fin w.length)) (m : ℕ),
      stratumDim k J = m ∧ ∀ a, P.point ∈ (braidStack.openCell w k a).1 F ↔ a ∉ J := by
    classical exact ⟨Finset.univ.filter fun a ↦ P.point ∉ (braidStack.openCell w k a).1 F, _,
      stratumDim_eq _, by simp⟩
  choose J m hm hJ using hJ
  have key {W : SpectralObject (RationalComplex (braidStack w k) F E) EInt}
      (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
      (hd : ∀ l, IsPerverse ((W.graded l)⟦d⟧)) (hP : ∀ l, HasWeightLE l (W.graded l)) (l : ℤ) :
      ∀ P, HasStalkBounds P (d - m P) l (Ψ.obj (W.quotient (bot_le : ⊥ ≤ (l : EInt)))) := by
    obtain ⟨a, b, ha, hb⟩ := hW
    exact prop_quotient W ha hb (P := fun X ↦ ∀ P, HasStalkBounds P (d - m P) l (Ψ.obj X))
      (fun _ hX ↦ .of_isPerverse hm hJ
        (hΨ (isPerverse_of_isZero ((shiftFunctor _ d).map_isZero hX)))
        ((hasWeightLE_obj_iff i l _).2 (hasWeightLE_of_isZero hX l)) le_rfl)
      (fun T hT h₁ h₃ P ↦ .of_distTriang (Ψ.map_distinguished T hT) (h₁ P) (h₃ P)) _
      fun j _ hj ↦ .of_isPerverse hm hJ (hΨ (hd j)) ((hasWeightLE_obj_iff i j _).2 (hP j))
        (WithBotTop.coe_le_coe.1 hj)
  refine nonempty_iso_of_isIso hb hb'
    (fun i j hij ↦ eq_zero_of_hasConstantWeightGE (hd i) (hd' j) (hP i).1
      (hP' j).hasConstantWeightGE hij)
      (fun i j _ ↦ eq_zero_of_shift_one (hd i) (hd' j)) (fun l f X _ _ _ _ _ _ hg hg' h ↦
        isIso_of_map_distTriang Ψ hg hg' h fun hg hg' h ↦ ?_) (e ≪≫ e'.symm)
  exact isIso_of_distTriang hm hJ hg hg' h (key hb hd (fun l ↦ (hP l).1) _)
    (key hb' hd' (fun l ↦ (hP' l).isDualPure.1) _) (hΨ (hd l)) (hΨ (hd' l))
    (by simpa using (hasWeightGE_obj_iff i l _).2 (hP l).2)
    (by simpa using HasDualBounds.of_isConstantPure hJ i (hP' l) (hd' l))

end WebsterWilliamson
