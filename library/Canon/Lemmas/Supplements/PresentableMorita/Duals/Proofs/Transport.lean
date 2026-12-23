import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CartesianInvertibleBase
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Companion
import Canon.Lemmas.Supplements.PresentableMorita.Duals.LastEdge

/-!
# Restriction is composition with a companion

The restriction of an arrow along a morphism `v` of level `0`, at the first end, is the composite
of the companion of `v` and the arrow.

## Main results

* `Supplements.Companion.exists_isInvertibleEdge_of_isCartesianEdge`
* `Supplements.Companion.isConservative_composeAfter`: composition with a companion detects
  invertible 2-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S} {a b c : X _⦋0⦌}

/-- An edge is invertible if it has invertible composites with another one in both orders. -/
theorem isInvertibleEdge_of_comp_both [SSet.Quasicategory X] {f : SSet.Edge a b} {g : SSet.Edge b a}
    {r : SSet.Edge a a} {s : SSet.Edge b b} (hr : Nonempty (SSet.Edge.CompStruct f g r))
    (hs : Nonempty (SSet.Edge.CompStruct g f s)) (hri : IsInvertibleEdge r)
    (hsi : IsInvertibleEdge s) : IsInvertibleEdge f := by
  rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at hri hsi ⊢
  rw [TwoCells.nonempty_compStruct_iff] at hr hs
  rw [← hr] at hri
  rw [← hs] at hsi
  have : IsSplitMono (HomotopyCategory.homMk f.toTruncated) :=
    ⟨⟨⟨HomotopyCategory.homMk g.toTruncated ≫ inv (HomotopyCategory.homMk f.toTruncated ≫
      HomotopyCategory.homMk g.toTruncated), (Category.assoc _ _ _).symm.trans
        (IsIso.hom_inv_id _)⟩⟩⟩
  have : IsSplitEpi (HomotopyCategory.homMk f.toTruncated) :=
    ⟨⟨⟨inv (HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk f.toTruncated) ≫
      HomotopyCategory.homMk g.toTruncated, (Category.assoc _ _ _).trans (IsIso.inv_hom_id _)⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- A composite of invertible edges is invertible. -/
theorem isInvertibleEdge_of_compStruct' [SSet.Quasicategory X] {f : SSet.Edge a b}
    {g : SSet.Edge b c} {r : SSet.Edge a c} (hr : Nonempty (SSet.Edge.CompStruct f g r))
    (hf : IsInvertibleEdge f) (hg : IsInvertibleEdge g) : IsInvertibleEdge r := by
  rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at hf hg ⊢
  rw [TwoCells.nonempty_compStruct_iff] at hr
  rw [← hr]
  infer_instance

variable [SSet.Quasicategory S]

/-- A factorisation of another edge through a Cartesian edge is invertible if the Cartesian edge
factors through the other one in turn and one of the two composites is invertible. -/
theorem IsCartesianEdge.isInvertibleEdge_of_factor (hp : SSet.InnerFibration p)
    {χ : SSet.Edge b c} (hχ : SSet.IsCartesianEdge p χ.edge) {l : SSet.Edge a c} {θ : SSet.Edge a b}
    {ζ : SSet.Edge b a} {m : SSet.Edge a a} (s : Nonempty (SSet.Edge.CompStruct θ χ l))
    (t : Nonempty (SSet.Edge.CompStruct ζ l χ)) (r : Nonempty (SSet.Edge.CompStruct θ ζ m))
    (hm : IsInvertibleEdge m) (hθ : IsInvertibleEdge (θ.map p))
    (hζ : IsInvertibleEdge (ζ.map p)) : IsInvertibleEdge θ := by
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration p
  obtain ⟨x, hx⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk ζ.toTruncated ≫ HomotopyCategory.homMk θ.toTruncated)
  obtain ⟨w⟩ := (TwoCells.nonempty_compStruct_iff ζ θ x).2 hx.symm
  obtain ⟨v⟩ := (TwoCells.nonempty_compStruct_iff x χ χ).2 (by
    rw [hx, Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 s]
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 t)
  refine isInvertibleEdge_of_comp_both r ⟨w⟩ hm ((isInvertibleEdge_iff_edge x).2 ?_)
  exact IsCartesianEdge.isInvertibleEdge_of_base hp x
    (v.d₂ ▸ IsCartesianEdge.first_of_triangle hp v.simplex (v.d₀.symm ▸ hχ) (v.d₁.symm ▸ hχ))
    ((isInvertibleEdge_iff_edge (x.map p)).1 (isInvertibleEdge_of_compStruct' ⟨w.map p⟩ hζ hθ))

end InfinityCat

namespace Supplements

open MonoidalCategory InfinityCat

variable {Φ : SimplicialObject SSet.{u}}

/-- The simplices of one dimension of all levels. -/
abbrev row (Φ : SimplicialObject SSet.{u}) (m : ℕ) : SSet.{u} :=
  Φ ⋙ (evaluation _ _).obj (op ⦋m⦌)

variable {v : Φ _⦋0⦌ _⦋1⦌}

/-- The unit of a companion. -/
abbrev Companion.unit (K : Companion 1 v) : Φ _⦋1⦌ _⦋1⦌ := (Φ _⦋1⦌).δ 2 K.triangle

/-- The counit of a companion. -/
abbrev Companion.counit (K : Companion 1 v) : Φ _⦋1⦌ _⦋1⦌ := (Φ _⦋1⦌).δ 0 K.triangle

/-- The unit and the counit side by side. -/
theorem Companion.isBeside (K : Companion 1 v) :
    IsBeside ((Φ.σ 0).app _ K.arrow) ((Φ.σ 1).app _ K.arrow) K.unit K.counit
      ((Φ.δ 1).app _ K.square) :=
  ⟨K.square, K.square_source, K.square_target, K.square_first, K.square_last, rfl⟩

/-- The unit and then the counit. -/
theorem Companion.isFollowed (K : Companion 1 v) :
    IsFollowed ((Φ _⦋0⦌).σ 0 v) ((Φ _⦋0⦌).σ 1 v) K.unit K.counit ((Φ.σ 0).app _ v) :=
  ⟨K.triangle, K.end_triangle, K.end_rev_triangle, rfl, rfl, K.triangle_long⟩

/-- The unit and the counit side by side are homotopic to the identity. -/
theorem Companion.isFollowed_square (K : Companion 1 v) :
    IsFollowed ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ K.arrow)))
      ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ K.arrow))) ((Φ.δ 1).app _ K.square)
      ((Φ _⦋1⦌).σ 0 K.arrow) ((Φ _⦋1⦌).σ 0 K.arrow) :=
  ⟨K.homotopy, K.end_homotopy 1, K.end_homotopy 0, K.homotopy_first, K.homotopy_last,
    K.homotopy_long⟩

/-- Invertibility only depends on the homotopy class. -/
theorem isInvertibleEdge_of_comp_id {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    {e e' : SSet.Edge x y} (h : Nonempty (SSet.Edge.CompStruct e (SSet.Edge.id y) e'))
    (he : IsInvertibleEdge e') : IsInvertibleEdge e := by
  rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at he ⊢
  have h' : HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated :=
    (Category.comp_id _).symm.trans ((congrArg (HomotopyCategory.homMk e.toTruncated ≫ ·)
      (HomotopyCategory.homMk_id _).symm).trans ((TwoCells.nonempty_compStruct_iff _ _ _).1 h))
  rwa [h']

/-- A 2-morphism over identities is invertible at the ends. -/
theorem isInvertibleEdge_map_ends {x y : Φ _⦋1⦌ _⦋0⦌} (e : SSet.Edge x y) {a b : Φ _⦋0⦌ _⦋0⦌}
    (h₁ : (Φ.δ 1).app _ e.edge = (Φ _⦋0⦌).σ 0 a) (h₀ : (Φ.δ 0).app _ e.edge = (Φ _⦋0⦌).σ 0 b) :
    IsInvertibleEdge (e.map (segalFamilyEnds Φ)) := by
  have h : (segalFamilyEnds Φ).app _ e.edge =
      (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).σ 0 ((a, b) : (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋0⦌) :=
    Prod.ext h₁ h₀
  exact isInvertibleEdge_of_edge_eq (f := SSet.Edge.id _) h.symm (isInvertibleEdge_id _)

/-- The ends of the unit. -/
theorem Companion.ends_unit (K : Companion 1 v) :
    (Φ.δ 1).app _ K.unit = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 v) ∧ (Φ.δ 0).app _ K.unit = v :=
  ⟨K.isFollowed.ends.1.1.trans
      (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) v),
    K.isFollowed.ends.1.2.trans (SSet.δ_comp_σ_succ_apply (1 : Fin 2) v)⟩

/-- The ends of the counit. -/
theorem Companion.ends_counit (K : Companion 1 v) :
    (Φ.δ 1).app _ K.counit = v ∧ (Φ.δ 0).app _ K.counit = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 0 v) :=
  ⟨K.isFollowed.ends.2.1.trans (SSet.δ_comp_σ_self_apply (0 : Fin 2) v),
    K.isFollowed.ends.2.2.trans
      (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) v)⟩

/-- The unit is a 2-morphism to the arrow. -/
theorem Companion.δ_zero_unit (K : Companion 1 v) : (Φ _⦋1⦌).δ 0 K.unit = K.arrow :=
  K.isBeside.target.1.trans (SSet.δ_comp_σ_succ_apply (S := row Φ 0) (1 : Fin 2) K.arrow)

/-- The counit is a 2-morphism from the arrow. -/
theorem Companion.δ_one_counit (K : Companion 1 v) : (Φ _⦋1⦌).δ 1 K.counit = K.arrow :=
  K.isBeside.source.2.1.trans (SSet.δ_comp_σ_self_apply (S := row Φ 0) (0 : Fin 2) K.arrow)

/-- The counit is a 2-morphism to an identity. -/
theorem Companion.δ_zero_counit (K : Companion 1 v) :
    (Φ _⦋1⦌).δ 0 K.counit = (Φ.σ 0).app _ ((Φ.δ 0).app _ K.arrow) :=
  K.isBeside.target.2.1.trans (SSet.δ_comp_σ_of_le_apply (S := row Φ 0) (i := (0 : Fin 2)) (j := 0)
    (Fin.zero_le _) K.arrow)

/-- The unit is a 2-morphism from an identity. -/
theorem Companion.δ_one_unit (K : Companion 1 v) :
    (Φ _⦋1⦌).δ 1 K.unit = (Φ.σ 0).app _ ((Φ.δ 1).app _ K.arrow) :=
  K.isBeside.source.1.trans (SSet.δ_comp_σ_of_gt_apply (S := row Φ 0) (i := (1 : Fin 2)) (j := 0)
    (by decide) K.arrow)

/-- The arrow has the ends of `v`. -/
theorem Companion.ends_arrow (K : Companion 1 v) :
    (Φ.δ 1).app _ K.arrow = (Φ _⦋0⦌).δ 1 v ∧ (Φ.δ 0).app _ K.arrow = (Φ _⦋0⦌).δ 0 v :=
  ⟨(congrArg ((Φ.δ 1).app _) K.δ_one_counit).symm.trans ((SSet.δ_naturality_apply _ _ _).trans
      (congrArg ((Φ _⦋0⦌).δ 1) K.ends_counit.1)),
    (congrArg ((Φ.δ 0).app _) K.δ_zero_unit).symm.trans ((SSet.δ_naturality_apply _ _ _).trans
      (congrArg ((Φ _⦋0⦌).δ 0) K.ends_unit.2))⟩


/-- The restriction of an arrow `N` along `v` at the first end is the composite of the companion of
`v` and `N`, by the counit. -/
theorem Companion.exists_isInvertibleEdge_isFollowed (hΦ : IsSegalFamily Φ)
    (K : Companion 1 v) (ψ : Φ _⦋1⦌ _⦋1⦌) (hψ : SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ)
    (h₁ : (Φ.δ 1).app _ ψ = v)
    (h₀ : (Φ.δ 0).app _ ψ = (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ((Φ _⦋1⦌).δ 0 ψ)))
    (P : Φ _⦋2⦌ _⦋0⦌) (hP₂ : (Φ.δ 2).app _ P = K.arrow)
    (hP₀ : (Φ.δ 0).app _ P = (Φ _⦋1⦌).δ 0 ψ) {κ : Φ _⦋1⦌ _⦋1⦌}
    (hκ : IsBeside P ((Φ.σ 0).app _ ((Φ _⦋1⦌).δ 0 ψ)) K.counit
      ((Φ _⦋1⦌).σ 0 ((Φ _⦋1⦌).δ 0 ψ)) κ) :
    ∃ e : SSet.Edge ((Φ.δ 1).app _ P) ((Φ _⦋1⦌).δ 1 ψ), IsInvertibleEdge e ∧
      IsFollowed ((Φ _⦋0⦌).σ 0 v) ((Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ψ)) e.edge ψ κ := by
  -- the degenerate tetrahedra over `P`
  have e₀ : (Φ.δ 0).app _ ((Φ.σ 0).app _ P) = P :=
    SSet.δ_comp_σ_self_apply (S := row Φ 0) (0 : Fin 3) P
  have e₀' : (Φ.δ 0).app _ ((Φ.σ 1).app _ P) = (Φ.σ 0).app _ ((Φ _⦋1⦌).δ 0 ψ) :=
    (SSet.δ_comp_σ_of_le_apply (S := row Φ 0) (i := (0 : Fin 3)) (j := 0) (Fin.zero_le _) P).trans
      (congrArg ((Φ.σ 0).app _) hP₀)
  have e₁ : (Φ.δ 1).app _ ((Φ.σ 0).app _ P) = P :=
    SSet.δ_comp_σ_succ_apply (S := row Φ 0) (0 : Fin 3) P
  have e₁' : (Φ.δ 1).app _ ((Φ.σ 1).app _ P) = P :=
    SSet.δ_comp_σ_self_apply (S := row Φ 0) (1 : Fin 3) P
  have e₂ : (Φ.δ 2).app _ ((Φ.σ 0).app _ P) = (Φ.σ 0).app _ ((Φ.δ 1).app _ P) :=
    SSet.δ_comp_σ_of_gt_apply (S := row Φ 0) (i := (1 : Fin 3)) (j := 0) (by decide) P
  have e₂' : (Φ.δ 2).app _ ((Φ.σ 1).app _ P) = P :=
    SSet.δ_comp_σ_succ_apply (S := row Φ 0) (1 : Fin 3) P
  have e₃ : (Φ.δ 3).app _ ((Φ.σ 0).app _ P) = (Φ.σ 0).app _ K.arrow :=
    (SSet.δ_comp_σ_of_gt_apply (S := row Φ 0) (i := (2 : Fin 3)) (j := 0) (by decide) P).trans
      (congrArg ((Φ.σ 0).app _) hP₂)
  have e₃' : (Φ.δ 3).app _ ((Φ.σ 1).app _ P) = (Φ.σ 1).app _ K.arrow :=
    (SSet.δ_comp_σ_of_gt_apply (S := row Φ 0) (i := (2 : Fin 3)) (j := 1) (by decide) P).trans
      (congrArg ((Φ.σ 1).app _) hP₂)
  -- the three composites of the unit, the counit and the identity
  obtain ⟨h', m, H₁, H₂, H₃⟩ := IsBeside.exists_assoc hΦ (x := (Φ.σ 0).app _ P)
    (y := (Φ.σ 1).app _ P) (α := K.unit) (β := K.counit) (β' := (Φ _⦋1⦌).σ 0 ((Φ _⦋1⦌).δ 0 ψ))
    (γ := κ) (by rw [e₀, e₀']; exact hκ) (K.ends_unit.2.trans K.ends_counit.1.symm)
    (by rw [e₃]; exact K.isBeside.source.1) (by rw [e₃']; exact K.isBeside.target.1)
  rw [e₃, e₃'] at H₁
  rw [e₁, e₁'] at H₂
  rw [e₂, e₂'] at H₃
  have hψ₁ : (Φ.δ 1).app _ ((Φ _⦋1⦌).δ 1 ψ) = (Φ.δ 1).app _ K.arrow := by
    rw [SSet.δ_naturality_apply, h₁, K.ends_arrow.1]
  obtain ⟨ζ, H₄⟩ := hΦ.exists_isBeside (x := (Φ.σ 0).app _ ((Φ _⦋1⦌).δ 1 ψ)) (y := P) (α := K.unit)
    (β := ψ) (K.ends_unit.2.trans h₁.symm) (by
      rw [K.δ_one_unit, ← hψ₁]
      exact (SSet.δ_comp_σ_of_gt_apply (S := row Φ 0) (i := (1 : Fin 2)) (j := 0) (by decide)
        _).symm) (K.δ_zero_unit.trans hP₂.symm)
    (SSet.δ_comp_σ_self_apply (S := row Φ 0) (0 : Fin 2) _).symm hP₀.symm
  -- the factorisation
  obtain ⟨T, hT₀, hT₁, hT⟩ := IsCartesianEdge.exists_two_simplex hψ κ (by
      rw [hκ.target.2.2]
      exact SSet.δ_comp_σ_succ_apply (S := row Φ 0) (0 : Fin 2) _)
    (((Φ _⦋0⦌).σ 0 v, (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ψ)) :
      (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋2⦌)
    (Prod.ext ((SSet.δ_comp_σ_self_apply (0 : Fin 2) v).trans h₁.symm)
      (SSet.δ_comp_σ_self_apply (0 : Fin 2) _))
    (Prod.ext ((SSet.δ_comp_σ_succ_apply (0 : Fin 2) v).trans
        (hκ.ends.2.1.trans K.ends_counit.1).symm)
      ((SSet.δ_comp_σ_succ_apply (0 : Fin 2) _).trans (h₀.trans
        (hκ.ends.2.2.trans (SSet.σ_naturality_apply _ _ _)).symm)))
  set θ := (Φ _⦋1⦌).δ 2 T with hθ
  have H₅ : IsFollowed ((Φ _⦋0⦌).σ 0 v) ((Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ψ)) θ ψ κ :=
    ⟨T, congrArg Prod.fst hT, congrArg Prod.snd hT, rfl, hT₀, hT₁⟩
  have hθ₁ : (Φ _⦋1⦌).δ 1 θ = (Φ.δ 1).app _ P := by
    rw [hθ, ← hκ.source.2.2, ← hT₁]
    exact (SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) T).symm
  have hθ₀ : (Φ _⦋1⦌).δ 0 θ = (Φ _⦋1⦌).δ 1 ψ := by
    rw [hθ, ← hT₀]
    exact SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T
  have hθ' : (Φ.δ 1).app _ θ = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 v) := H₅.ends.1.1.trans
    (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) v)
  -- the composites
  have H₆ := isBeside_σ_zero θ
  rw [hθ₁, hθ₀, hθ', SSet.σ_naturality_apply, ← K.ends_arrow.1, ← K.δ_one_unit] at H₆
  have C₁ := H₄.interchange hΦ hκ (isBeside_σ_zero ψ) (by rw [h₁]; exact K.isFollowed)
    (h₁ ▸ isFollowed_σ_one ψ)
  have C₂ := H₆.interchange hΦ H₄ H₃ (K.ends_unit.2 ▸ isFollowed_σ_zero K.unit) H₅
  have hP : (Φ.δ 1).app _ ((Φ _⦋1⦌).δ 0 ψ) = (Φ.δ 0).app _ K.arrow := by
    rw [← hP₀, ← hP₂]
    exact (SSet.δ_comp_δ_apply (S := row Φ 0) (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) P).symm
  have J := isBeside_id ((Φ.σ 1).app _ K.arrow)
  rw [← K.isBeside.target.1, ← K.isBeside.target.2.1,
    show (Φ.δ 1).app _ ((Φ.σ 1).app _ K.arrow) = K.arrow from
      SSet.δ_comp_σ_self_apply (S := row Φ 0) (1 : Fin 2) K.arrow] at J
  have C₃ := H₁.interchange hΦ J K.isBeside (isFollowed_σ_one K.unit)
    (K.ends_unit.2.trans K.ends_counit.1.symm ▸ isFollowed_σ_one K.counit)
  obtain ⟨m', H₇⟩ := hΦ.exists_isBeside (x := P) (y := P) (α := (Φ.δ 1).app _ K.square)
    (β := (Φ _⦋1⦌).σ 0 ((Φ _⦋1⦌).δ 0 ψ))
    (K.isBeside.ends.2.2.trans (K.ends_counit.2.trans ((SSet.σ_naturality_apply _ _ _).trans
      (congrArg ((Φ _⦋0⦌).σ 0) (hP.trans K.ends_arrow.2))).symm))
    (K.isBeside.source.2.2.trans
      ((SSet.δ_comp_σ_succ_apply (S := row Φ 0) (0 : Fin 2) _).trans hP₂.symm))
    (K.isBeside.target.2.2.trans
      ((SSet.δ_comp_σ_self_apply (S := row Φ 0) (1 : Fin 2) _).trans hP₂.symm))
    ((SSet.δ_comp_σ_succ_apply (0 : Fin 1) _).trans hP₀.symm)
    ((SSet.δ_comp_σ_self_apply (0 : Fin 1) _).trans hP₀.symm)
  have I := isBeside_id P
  rw [hP₂, hP₀] at I
  have I' := isFollowed_id ((Φ _⦋1⦌).δ 0 ψ)
  rw [hP] at I'
  have C₄ := H₂.interchange hΦ I H₇ C₃ (by
    rw [K.ends_counit.2, ← K.ends_arrow.2]
    convert I' using 1
    exact (SSet.σ_comp_σ_apply (i := (0 : Fin 1)) (j := 0) le_rfl _).symm)
  have C₅ := H₇.interchange hΦ I I K.isFollowed_square I'
  -- the factorisation is invertible
  let l' : SSet.Edge ((Φ.δ 1).app _ P) ((Φ _⦋1⦌).δ 0 ψ) := SSet.Edge.mk κ hκ.source.2.2
    (by rw [hκ.target.2.2]; exact SSet.δ_comp_σ_succ_apply (S := row Φ 0) (0 : Fin 2) _)
  let θ' : SSet.Edge ((Φ.δ 1).app _ P) ((Φ _⦋1⦌).δ 1 ψ) := SSet.Edge.mk θ hθ₁ hθ₀
  let ζ' : SSet.Edge ((Φ _⦋1⦌).δ 1 ψ) ((Φ.δ 1).app _ P) := SSet.Edge.mk ζ
    (by rw [H₄.source.2.2]; exact SSet.δ_comp_σ_succ_apply (S := row Φ 0) (0 : Fin 2) _)
    H₄.target.2.2
  let m₁ : SSet.Edge ((Φ.δ 1).app _ P) ((Φ.δ 1).app _ P) := SSet.Edge.mk m H₂.source.2.2
    H₂.target.2.2
  let m₂ : SSet.Edge ((Φ.δ 1).app _ P) ((Φ.δ 1).app _ P) := SSet.Edge.mk m' H₇.source.2.2
    H₇.target.2.2
  obtain ⟨hX, hS, hi, -⟩ := hΦ.isIsofibration_ends
  refine ⟨θ', IsCartesianEdge.isInvertibleEdge_of_factor hi (χ := SSet.Edge.mk' ψ) hψ (l := l')
    (ζ := ζ') (m := m₁) H₅.nonempty_compStruct C₁.nonempty_compStruct C₂.nonempty_compStruct ?_ ?_
    ?_, H₅⟩
  · exact isInvertibleEdge_of_comp_id (C₄.nonempty_compStruct (α := m₁) (β := SSet.Edge.id _)
      (γ := m₂)) (isInvertibleEdge_of_comp_id (C₅.nonempty_compStruct (α := m₂)
        (β := SSet.Edge.id _) (γ := SSet.Edge.id _)) (isInvertibleEdge_id _))
  · exact isInvertibleEdge_map_ends θ' hθ' (H₅.ends.1.2.trans
      ((SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans
        (congrArg ((Φ _⦋0⦌).σ 0) (SSet.δ_naturality_apply _ _ _).symm)))
  · exact isInvertibleEdge_map_ends ζ' (H₄.ends.2.1.trans K.ends_unit.1) (H₄.ends.2.2.trans h₀)


/-- The counit beside an identity. -/
theorem Companion.exists_isBeside_counit (hΦ : IsSegalFamily Φ) (K : Companion 1 v)
    (P : Φ _⦋2⦌ _⦋0⦌) (hP : (Φ.δ 2).app _ P = K.arrow) :
    ∃ κ, IsBeside P ((Φ.σ 0).app _ ((Φ.δ 0).app _ P)) K.counit
      ((Φ _⦋1⦌).σ 0 ((Φ.δ 0).app _ P)) κ := by
  have hN : (Φ.δ 1).app _ ((Φ.δ 0).app _ P) = (Φ.δ 0).app _ K.arrow := by
    rw [← hP]
    exact app_map_map_eq (by decide) P
  refine hΦ.exists_isBeside ?_ (K.δ_one_counit.trans hP.symm) ?_
    (SSet.δ_comp_σ_succ_apply (0 : Fin 1) _)
    ((SSet.δ_comp_σ_self_apply (0 : Fin 1) _).trans (app_map_map_eq_self (by decide) _).symm)
  · rw [K.ends_counit.2, SSet.σ_naturality_apply, hN, K.ends_arrow.2]
  · rw [K.δ_zero_counit, ← hN]
    exact app_map_map_eq (by decide) _

/-- The restriction of an arrow `N` along `v` at the first end is the composite of the companion of
`v` and `N`. -/
theorem Companion.exists_isInvertibleEdge_of_isCartesianEdge (hΦ : IsSegalFamily Φ)
    (K : Companion 1 v) (ψ : Φ _⦋1⦌ _⦋1⦌) (hψ : SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ)
    (h₁ : (Φ.δ 1).app _ ψ = v)
    (h₀ : (Φ.δ 0).app _ ψ = (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ((Φ _⦋1⦌).δ 0 ψ)))
    (P : Φ _⦋2⦌ _⦋0⦌) (hP₂ : (Φ.δ 2).app _ P = K.arrow)
    (hP₀ : (Φ.δ 0).app _ P = (Φ _⦋1⦌).δ 0 ψ) :
    ∃ e : SSet.Edge ((Φ.δ 1).app _ P) ((Φ _⦋1⦌).δ 1 ψ), IsInvertibleEdge e := by
  obtain ⟨κ, hκ⟩ := K.exists_isBeside_counit hΦ P hP₂
  rw [hP₀] at hκ
  obtain ⟨e, he, -⟩ := K.exists_isInvertibleEdge_isFollowed hΦ ψ hψ h₁ h₀ P hP₂ hP₀ hκ
  exact ⟨e, he⟩

/-- The counit beside an identity does not change the underlying objects of arrows, given by `ev`,
if restriction does not. -/
theorem Companion.exists_isBeside_isInvertibleEdge (hΦ : IsSegalFamily Φ)
    (h : IsCartesianFibration (segalFamilyEnds Φ)) {U : SSet.{u}} [SSet.Quasicategory U]
    (ev : Φ _⦋1⦌ ⟶ U)
    (hev' : ∀ ψ : Φ _⦋1⦌ _⦋1⦌, SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ →
      IsInvertibleEdge (SSet.Edge.mk' (ev.app _ ψ)))
    (K : Companion 1 v) (P : Φ _⦋2⦌ _⦋0⦌) (hP : (Φ.δ 2).app _ P = K.arrow) :
    ∃ κ, IsBeside P ((Φ.σ 0).app _ ((Φ.δ 0).app _ P)) K.counit ((Φ _⦋1⦌).σ 0 ((Φ.δ 0).app _ P)) κ ∧
      IsInvertibleEdge (SSet.Edge.mk' (ev.app _ κ)) := by
  obtain ⟨κ, hκ⟩ := K.exists_isBeside_counit hΦ P hP
  refine ⟨κ, hκ, ?_⟩
  have hN : (Φ.δ 1).app _ ((Φ.δ 0).app _ P) = (Φ _⦋0⦌).δ 0 v := by
    rw [← K.ends_arrow.2, ← hP]
    exact app_map_map_eq (by decide) P
  obtain ⟨ψ, hψ, hψp, hψc⟩ := h.2 ((Φ.δ 0).app _ P)
    (v, (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ((Φ.δ 0).app _ P)))
    (Prod.ext hN.symm (SSet.δ_comp_σ_self_apply 0 _))
  rw [← isCartesianEdge_iff_isCoCartesianEdge_op] at hψc
  rw [← hψ] at hκ
  obtain ⟨e, he, hF⟩ := K.exists_isInvertibleEdge_isFollowed hΦ ψ hψc (congrArg Prod.fst hψp)
    ((congrArg Prod.snd hψp).trans (by rw [hψ])) P hP hψ.symm hκ
  let k : SSet.Edge ((Φ.δ 1).app _ P) ((Φ _⦋1⦌).δ 0 ψ) := SSet.Edge.mk κ hκ.source.2.2
    (hκ.target.2.2.trans (app_map_map_eq_self (by decide) _))
  obtain ⟨s⟩ := hF.nonempty_compStruct (α := e) (β := SSet.Edge.mk' ψ) (γ := k)
  exact isInvertibleEdge_of_edge_eq (f := k.map ev) rfl (isInvertibleEdge_of_compStruct'
    ⟨s.map ev⟩ (he.map ev) (isInvertibleEdge_of_edge_eq
      (f := SSet.Edge.mk' (ev.app _ ψ)) rfl (hev' ψ hψc)))

/-- **Composition with a companion detects invertible 2-morphisms** if the underlying objects of the
arrows, given by `ev`, do so and do not change under restriction. -/
theorem Companion.isConservative_composeAfter (hΦ : IsSegalFamily Φ)
    (h : IsCartesianFibration (segalFamilyEnds Φ)) {U : SSet.{u}} [SSet.Quasicategory U]
    (ev : Φ _⦋1⦌ ⟶ U)
    (hev : ∀ a b, IsConservative ((arrowsBetween Φ a b).ι ≫ ev))
    (hev' : ∀ ψ : Φ _⦋1⦌ _⦋1⦌, SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ →
      IsInvertibleEdge (SSet.Edge.mk' (ev.app _ ψ)))
    (K : Companion 1 v) (b : Φ _⦋0⦌ _⦋0⦌) : IsConservative (composeAfter Φ K.arrow b) := by
  intro t t' e he
  refine hΦ.isConservative_lastEdge K.arrow b e (hev _ _ _ ?_)
  have ht (t : (trianglesAfter Φ K.arrow b : SSet.{u}) _⦋0⦌) : (Φ.δ 2).app _ t.1 = K.arrow :=
    congrArg Prod.fst ((vertex_mem_fibre_iff _ _ _).1 t.2)
  have hE : (Φ.δ 2).app _ e.edge.1 = (Φ _⦋1⦌).σ 0 K.arrow := by
    obtain ⟨g, hg⟩ := e.edge.2
    refine (congrArg Prod.fst hg).symm.trans ?_
    exact congrArg (fun g => (Φ _⦋1⦌).map (Quiver.Hom.op g) K.arrow)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) g.unop (SimplexCategory.σ 0))
  obtain ⟨κ, hκ, iκ⟩ := K.exists_isBeside_isInvertibleEdge hΦ h ev hev' t.1 (ht t)
  obtain ⟨κ', hκ', iκ'⟩ := K.exists_isBeside_isInvertibleEdge hΦ h ev hev' t'.1 (ht t')
  obtain ⟨β, hβ⟩ : ∃ β, β = (Φ.δ 0).app _ e.edge.1 := ⟨_, rfl⟩
  have H₁ : IsBeside t.1 t'.1 ((Φ _⦋1⦌).σ 0 K.arrow) β ((Φ.δ 1).app _ e.edge.1) :=
    ⟨e.edge.1, congrArg Subtype.val e.src_eq, congrArg Subtype.val e.tgt_eq, hE, hβ.symm, rfl⟩
  have hr : (Φ.δ 1).app _ β = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 0 v) := by
    rw [← H₁.ends.1, SSet.σ_naturality_apply, K.ends_arrow.2]
  have hσ (r : Φ _⦋0⦌ _⦋0⦌) : (Φ _⦋0⦌).σ 1 ((Φ _⦋0⦌).σ 0 r) = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 r) :=
    (SSet.σ_comp_σ_apply (i := (0 : Fin 1)) (j := 0) le_rfl _).symm
  have hc : (Φ _⦋1⦌).δ 0 K.counit = (Φ.σ 0).app _ ((Φ _⦋0⦌).δ 0 v) := by
    rw [K.δ_zero_counit, K.ends_arrow.2]
  rw [← H₁.source.2.1] at hκ
  rw [← H₁.target.2.1] at hκ'
  obtain ⟨γ, H₂⟩ := hΦ.exists_isBeside (x := t.1) (y := (Φ.σ 0).app _ ((Φ _⦋1⦌).δ 0 β))
    (α := K.counit) (β := β) (K.ends_counit.2.trans hr.symm) (K.δ_one_counit.trans (ht t).symm) (by
      have hN : (Φ.δ 1).app _ ((Φ _⦋1⦌).δ 0 β) = (Φ _⦋0⦌).δ 0 v := by
        rw [SSet.δ_naturality_apply, hr]
        exact SSet.δ_comp_σ_self_apply 0 _
      rw [hc, ← hN]
      exact app_map_map_eq (by decide) _)
    H₁.source.2.1 (app_map_map_eq_self (by decide) _).symm
  have C₁ := H₁.interchange hΦ hκ' H₂
    (by have := isFollowed_σ_zero K.counit; rwa [K.δ_one_counit, K.ends_counit.2] at this)
    (by have := isFollowed_σ_one β; rwa [hr, hσ] at this)
  have hd : (Φ _⦋1⦌).σ 0 ((Φ _⦋1⦌).δ 0 K.counit) = (Φ.σ 0).app _ ((Φ.δ 1).app _ β) := by
    rw [hc, hr]
    exact (SSet.σ_naturality_apply (Φ.σ 0) 0 _).symm
  have C₂ := hκ.interchange hΦ (isBeside_σ_zero β) H₂
    (by
      have := isFollowed_σ_one K.counit
      rwa [hd, K.ends_counit.2, hσ] at this)
    (by have := isFollowed_σ_zero β; rwa [hr] at this)
  let g : SSet.Edge ((Φ.δ 1).app _ t.1) ((Φ.δ 1).app _ t'.1) :=
    SSet.Edge.mk ((Φ.δ 1).app _ e.edge.1) H₁.source.2.2 H₁.target.2.2
  let k : SSet.Edge ((Φ.δ 1).app _ t.1) ((Φ _⦋1⦌).δ 1 β) := SSet.Edge.mk κ hκ.source.2.2
    (hκ.target.2.2.trans (app_map_map_eq_self (by decide) _))
  let k' : SSet.Edge ((Φ.δ 1).app _ t'.1) ((Φ _⦋1⦌).δ 0 β) := SSet.Edge.mk κ' hκ'.source.2.2
    (hκ'.target.2.2.trans (app_map_map_eq_self (by decide) _))
  let c : SSet.Edge ((Φ.δ 1).app _ t.1) ((Φ _⦋1⦌).δ 0 β) := SSet.Edge.mk γ H₂.source.2.2
    (H₂.target.2.2.trans (app_map_map_eq_self (by decide) _))
  obtain ⟨s₁⟩ := C₁.nonempty_compStruct (α := g) (β := k') (γ := c)
  obtain ⟨s₂⟩ := C₂.nonempty_compStruct (α := k) (β := SSet.Edge.mk' β) (γ := c)
  have i₁ : IsInvertibleEdge (c.map ev) := isInvertibleEdge_of_compStruct' ⟨s₁.map ev⟩
    (isInvertibleEdge_of_edge_eq (f := (e.map (composeAfter Φ K.arrow b)).map
      ((arrowsBetween Φ _ b).ι ≫ ev)) rfl (he.map _))
    (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (ev.app _ κ')) rfl iκ')
  have i₂ : IsInvertibleEdge (k.map ev) := isInvertibleEdge_of_edge_eq
    (f := SSet.Edge.mk' (ev.app _ κ)) rfl iκ
  have i₃ : IsInvertibleEdge ((SSet.Edge.mk' β).map ev) := by
    rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at i₁ i₂ ⊢
    have h₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s₂.map ev⟩
    rw [← h₂] at i₁
    exact IsIso.of_isIso_comp_left (HomotopyCategory.homMk (k.map ev).toTruncated) _
  exact isInvertibleEdge_of_edge_eq (f := (SSet.Edge.mk' β).map ev) (congrArg (ev.app _) hβ) i₃

end Supplements
