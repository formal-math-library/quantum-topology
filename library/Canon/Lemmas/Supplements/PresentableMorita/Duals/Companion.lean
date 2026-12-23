import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Parts

/-!
# Companions in simplicial infinity-categories with the Segal condition

A morphism `v : p → r` of level `0` is represented by an arrow from `p` to `r`, its companion, and
by an arrow from `r` to `p`, its conjoint.  Each has a morphism from the identity of `p` and one to
the identity of `r`.  Their composite is the identity of `v`, and side by side they give the
identity of the arrow.

## Main definitions

* `Supplements.Companion i v`: a companion (`i = 1`) or a conjoint (`i = 0`) of `v`.

## Main results

* `Supplements.nonempty_companion`: they exist if arrows can be restricted.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- A *companion* of the morphism `v` of level `0`, for `i = 1`, is an arrow from the source to the
target of `v` with morphisms from the identity of the source and to the identity of the target.  The
two compose to the identity of `v`, and side by side to a morphism homotopic to the identity.  For
`i = 0` the arrow goes the other way: a *conjoint*. -/
structure Companion (i : Fin 2) (v : Φ _⦋0⦌ _⦋1⦌) where
  /-- The arrow. -/
  arrow : Φ _⦋1⦌ _⦋0⦌
  /-- The two morphisms and their composite. -/
  triangle : Φ _⦋1⦌ _⦋2⦌
  /-- The two morphisms side by side. -/
  square : Φ _⦋2⦌ _⦋1⦌
  /-- The homotopy from the two morphisms side by side to the identity. -/
  homotopy : Φ _⦋1⦌ _⦋2⦌
  end_triangle : (Φ.δ i).app _ triangle = (Φ _⦋0⦌).σ 0 v
  end_rev_triangle : (Φ.δ i.rev).app _ triangle = (Φ _⦋0⦌).σ 1 v
  triangle_long : (Φ _⦋1⦌).δ 1 triangle = (Φ.σ 0).app _ v
  square_first : (Φ.δ ((1 : Fin 3).succAbove i)).app _ square = (Φ _⦋1⦌).δ 2 triangle
  square_last : (Φ.δ ((1 : Fin 3).succAbove i.rev)).app _ square = (Φ _⦋1⦌).δ 0 triangle
  square_source : (Φ _⦋2⦌).δ 1 square = (Φ.σ i.rev).app _ arrow
  square_target : (Φ _⦋2⦌).δ 0 square = (Φ.σ i).app _ arrow
  homotopy_first : (Φ _⦋1⦌).δ 2 homotopy = (Φ.δ 1).app _ square
  homotopy_last : (Φ _⦋1⦌).δ 0 homotopy = (Φ _⦋1⦌).σ 0 arrow
  homotopy_long : (Φ _⦋1⦌).δ 1 homotopy = (Φ _⦋1⦌).σ 0 arrow
  end_homotopy (j : Fin 2) : (Φ.δ j).app _ homotopy =
    (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ.δ j).app _ arrow))

/-- A triangle of triangles with two given sides to its last vertex. -/
theorem IsSegalFamily.exists_triangle_of_target (hΦ : IsSegalFamily Φ) (x y : Φ _⦋2⦌ _⦋1⦌)
    (a b : Φ _⦋1⦌ _⦋2⦌) (h : (Φ.δ 0).app _ a = (Φ.δ 1).app _ b)
    (hxy : (Φ _⦋2⦌).δ 0 y = (Φ _⦋2⦌).δ 0 x)
    (hxa : (Φ.δ 2).app _ x = (Φ _⦋1⦌).δ 0 a) (hxb : (Φ.δ 0).app _ x = (Φ _⦋1⦌).δ 0 b)
    (hya : (Φ.δ 2).app _ y = (Φ _⦋1⦌).δ 1 a) (hyb : (Φ.δ 0).app _ y = (Φ _⦋1⦌).δ 1 b) :
    ∃ m : Φ _⦋2⦌ _⦋2⦌, (Φ _⦋2⦌).δ 0 m = x ∧ (Φ _⦋2⦌).δ 1 m = y ∧ (Φ.δ 2).app _ m = a ∧
      (Φ.δ 0).app _ m = b := by
  have e₂ : Φ.map (initialEdge 0).op = Φ.δ 2 :=
    congrArg (fun θ => Φ.map (Quiver.Hom.op θ)) (by decide : initialEdge 0 = SimplexCategory.δ 2)
  have e₁ : Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = Φ.δ 1 :=
    congrArg (fun θ => Φ.map (Quiver.Hom.op θ))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)
  let w : (Λ[2, 2] : SSet.{u}) ⟶ Φ _⦋2⦌ := horn₂₂.isPushout.desc (yonedaEquiv.symm y)
    (yonedaEquiv.symm x) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm, hxy])
  have w₁ : horn₂₂.ι₀₂ ≫ w = yonedaEquiv.symm y := horn₂₂.isPushout.inl_desc _ _ _
  have w₀ : horn₂₂.ι₁₂ ≫ w = yonedaEquiv.symm x := horn₂₂.isPushout.inr_desc _ _ _
  have ht : ∀ {k : ℕ} (j : Fin 3) (f : Φ _⦋2⦌ ⟶ Φ _⦋k⦌) (z : Φ _⦋2⦌ _⦋1⦌) (c : Φ _⦋k⦌ _⦋2⦌),
      f.app _ z = (Φ _⦋k⦌).δ j c →
        stdSimplex.δ j ≫ yonedaEquiv.symm c = yonedaEquiv.symm z ≫ f := fun j f z c e => by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp, e]
  obtain ⟨z, hz, hza, hzb⟩ := hΦ.exists_family 0 Λ[2, 2].ι w (yonedaEquiv.symm a)
    (yonedaEquiv.symm b) (by rw [e₁, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h])
    (horn₂₂.isPushout.hom_ext
      ((ht 1 _ y a (e₂ ▸ hya)).trans (congrArg (· ≫ _) w₁.symm))
      ((ht 0 _ x a (e₂ ▸ hxa)).trans (congrArg (· ≫ _) w₀.symm)))
    (horn₂₂.isPushout.hom_ext ((ht 1 _ y b hyb).trans (congrArg (· ≫ _) w₁.symm))
      ((ht 0 _ x b hxb).trans (congrArg (· ≫ _) w₀.symm)))
  refine ⟨yonedaEquiv z, ?_, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
    exact (congrArg (horn₂₂.ι₁₂ ≫ ·) hz).trans w₀
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
    exact (congrArg (horn₂₂.ι₀₂ ≫ ·) hz).trans w₁
  · rw [← yonedaEquiv_comp, ← e₂, hza, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, hzb, Equiv.apply_symm_apply]

/-- A pair of simplices of level `0`: `a` at the end `i` and `b` at the other end. -/
def endsAt (i : Fin 2) {n : ℕ} (a b : Φ _⦋0⦌ _⦋n⦌) : (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋n⦌ :=
  ![(b, a), (a, b)] i

/-- The ends of an arrow, as a pair. -/
theorem ends_app (i : Fin 2) {n : ℕ} (x : Φ _⦋1⦌ _⦋n⦌) :
    (segalFamilyEnds Φ).app _ x = endsAt i ((Φ.δ i).app _ x) ((Φ.δ i.rev).app _ x) := by
  fin_cases i <;> rfl

/-- The faces of a pair. -/
theorem δ_endsAt (i : Fin 2) {n : ℕ} (j : Fin (n + 2)) (a b : Φ _⦋0⦌ _⦋n + 1⦌) :
    (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).δ j (endsAt i a b) =
      endsAt i ((Φ _⦋0⦌).δ j a) ((Φ _⦋0⦌).δ j b) := by
  fin_cases i <;> rfl

/-- The members of a pair. -/
theorem endsAt_injective {i : Fin 2} {n : ℕ} {a b c d : Φ _⦋0⦌ _⦋n⦌}
    (h : endsAt i a b = endsAt i c d) : a = c ∧ b = d := by
  fin_cases i
  · exact (Prod.mk.inj h).symm
  · exact Prod.mk.inj h

/-- **Companions and conjoints exist** if arrows can be restricted.  Their morphism to the identity
is then a restriction. -/
theorem exists_companion_isCartesianEdge (hΦ : IsSegalFamily Φ)
    (h : InfinityCat.IsCartesianFibration (segalFamilyEnds Φ)) (i : Fin 2) (v : Φ _⦋0⦌ _⦋1⦌) :
    ∃ K : Companion i v, SSet.IsCartesianEdge (segalFamilyEnds Φ) ((Φ _⦋1⦌).δ 0 K.triangle) := by
  let leg := fun (j : Fin 2) => Φ.δ ((1 : Fin 3).succAbove j)
  -- degenerate triangles
  have leg_σ : ∀ (j : Fin 2) {n : ℕ} (x : Φ _⦋1⦌ _⦋n⦌), (leg j).app _ ((Φ.σ j).app _ x) = x :=
    fun j n x => app_map_map_eq_self (by fin_cases j <;> decide) x
  have leg_rev_σ : ∀ (j : Fin 2) {n : ℕ} (x : Φ _⦋1⦌ _⦋n⦌),
      (leg j.rev).app _ ((Φ.σ j).app _ x) = (Φ.σ 0).app _ ((Φ.δ j.rev).app _ x) :=
    fun j n x => app_map_map_eq (by fin_cases j <;> decide) x
  have leg_σ_rev : ∀ (j : Fin 2) {n : ℕ} (x : Φ _⦋1⦌ _⦋n⦌),
      (leg j).app _ ((Φ.σ j.rev).app _ x) = (Φ.σ 0).app _ ((Φ.δ j).app _ x) :=
    fun j n x => app_map_map_eq (by fin_cases j <;> decide) x
  have long_σ : ∀ (j : Fin 2) {n : ℕ} (x : Φ _⦋1⦌ _⦋n⦌), (Φ.δ 1).app _ ((Φ.σ j).app _ x) = x :=
    fun j n x => app_map_map_eq_self (by fin_cases j <;> decide) x
  have end_σ : ∀ (j : Fin 2) {n : ℕ} (x : Φ _⦋0⦌ _⦋n⦌), (Φ.δ j).app _ ((Φ.σ 0).app _ x) = x :=
    fun j n x => app_map_map_eq_self (by fin_cases j <;> decide) x
  have end_long : ∀ (j : Fin 2) {n : ℕ} (x : Φ _⦋2⦌ _⦋n⦌),
      (Φ.δ j).app _ ((Φ.δ 1).app _ x) = (Φ.δ j).app _ ((leg j).app _ x) :=
    fun j n x => app_map_map_eq (by fin_cases j <;> decide) x
  -- the morphism to the identity
  obtain ⟨e, he₀, hep, he⟩ := h.2 ((Φ.σ 0).app _ ((Φ _⦋0⦌).δ 0 v))
    (endsAt i v ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 0 v))) (by
      rw [δ_endsAt, ends_app i, end_σ, end_σ]
      exact congrArg (endsAt i _) (SSet.δ_comp_σ_self_apply 0 _))
  rw [← InfinityCat.isCartesianEdge_iff_isCoCartesianEdge_op] at he
  have hei : (Φ.δ i).app _ e = v := (endsAt_injective ((ends_app i e).symm.trans hep)).1
  have her : (Φ.δ i.rev).app _ e = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 0 v) :=
    (endsAt_injective ((ends_app i e).symm.trans hep)).2
  -- the morphism from the identity
  obtain ⟨t, ht₀, ht₁, htp⟩ := InfinityCat.IsCartesianEdge.exists_two_simplex he ((Φ.σ 0).app _ v)
    ((δ_naturality_apply (Φ.σ 0) 0 v).symm.trans he₀.symm)
    (endsAt i ((Φ _⦋0⦌).σ 0 v) ((Φ _⦋0⦌).σ 1 v))
    (by
      rw [δ_endsAt, hep]
      exact congrArg₂ (endsAt i) (SSet.δ_comp_σ_self_apply 0 _)
        (SSet.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) v))
    (by
      rw [δ_endsAt, ends_app i, end_σ, end_σ]
      exact congrArg₂ (endsAt i) (SSet.δ_comp_σ_succ_apply 0 _) (SSet.δ_comp_σ_self_apply 1 _))
  have hti := (endsAt_injective ((ends_app i t).symm.trans htp)).1
  have htr := (endsAt_injective ((ends_app i t).symm.trans htp)).2
  -- the two side by side
  obtain ⟨m, hm₀, hm₁, hmi, hmr⟩ : ∃ m : Φ _⦋2⦌ _⦋2⦌, (Φ _⦋2⦌).δ 0 m = (Φ.σ i).app _ e ∧
      (Φ _⦋2⦌).δ 1 m = (Φ.σ i.rev).app _ e ∧ (leg i).app _ m = t ∧
      (leg i.rev).app _ m = (Φ _⦋1⦌).σ 1 e := by
    have key := hΦ.exists_triangle_of_target ((Φ.σ i).app _ e) ((Φ.σ i.rev).app _ e)
    have h₀ : (Φ _⦋2⦌).δ 0 ((Φ.σ i.rev).app _ e) = (Φ _⦋2⦌).δ 0 ((Φ.σ i).app _ e) := by
      rw [← δ_naturality_apply, ← δ_naturality_apply, he₀]
      exact app_map_map_eq (by fin_cases i <;> decide) _
    have h₁ : (leg i).app _ ((Φ.σ i).app _ e) = (Φ _⦋1⦌).δ 0 t := (leg_σ i e).trans ht₀.symm
    have h₂ : (leg i.rev).app _ ((Φ.σ i).app _ e) = (Φ _⦋1⦌).δ 0 ((Φ _⦋1⦌).σ 1 e) := by
      rw [leg_rev_σ, her, σ_naturality_apply]
      exact (congrArg _ he₀.symm).trans
        (SSet.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) e).symm
    have h₃ : (leg i).app _ ((Φ.σ i.rev).app _ e) = (Φ _⦋1⦌).δ 1 t :=
      (leg_σ_rev i e).trans ((congrArg _ hei).trans ht₁.symm)
    have h₄ : (leg i.rev).app _ ((Φ.σ i.rev).app _ e) = (Φ _⦋1⦌).δ 1 ((Φ _⦋1⦌).σ 1 e) :=
      (leg_σ i.rev e).trans (SSet.δ_comp_σ_self_apply 1 e).symm
    have h₅ : (Φ.δ i.rev).app _ t = (Φ.δ i).app _ ((Φ _⦋1⦌).σ 1 e) := by
      rw [htr, σ_naturality_apply, hei]
    fin_cases i
    · obtain ⟨m, hm₀, hm₁, hm₂, hm⟩ := key ((Φ _⦋1⦌).σ 1 e) t h₅.symm h₀ h₂ h₁ h₄ h₃
      exact ⟨m, hm₀, hm₁, hm, hm₂⟩
    · exact key t ((Φ _⦋1⦌).σ 1 e) h₅ h₀ h₁ h₂ h₃ h₄
  -- the homotopy
  have hp : ∀ z : Φ _⦋0⦌ _⦋1⦌, (Φ _⦋0⦌).δ 2 ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 z)) = (Φ _⦋0⦌).σ 0 z :=
    fun z => (SSet.δ_comp_σ_of_gt_apply (n := 1) (i := 1) (j := 0) (by decide) _).trans
      (congrArg _ (SSet.δ_comp_σ_succ_apply 0 z))
  obtain ⟨ρ, hρ₀, hρ₁, hρ₂, hρp⟩ := InfinityCat.IsCartesianEdge.exists_three_simplex he
    ((Φ _⦋1⦌).σ 0 e) ((Φ _⦋1⦌).σ 0 e) ((Φ.δ 1).app _ m) (SSet.δ_comp_σ_self_apply 0 e) rfl
    (by rw [← δ_naturality_apply, hm₀, long_σ]; exact (SSet.δ_comp_σ_succ_apply 0 e).symm)
    (by rw [← δ_naturality_apply, hm₁, long_σ]; exact (SSet.δ_comp_σ_succ_apply 0 e).symm)
    (endsAt i ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 v))
      ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 0 v)))))
    (by
      rw [δ_endsAt, ends_app i, σ_naturality_apply, σ_naturality_apply, hei, her]
      exact congrArg₂ (endsAt i) (SSet.δ_comp_σ_self_apply 0 _) (SSet.δ_comp_σ_self_apply 0 _))
    (by
      rw [δ_endsAt, ends_app i, σ_naturality_apply, σ_naturality_apply, hei, her]
      exact congrArg₂ (endsAt i) (SSet.δ_comp_σ_succ_apply 0 _) (SSet.δ_comp_σ_succ_apply 0 _))
    (by
      rw [δ_endsAt, ends_app i, end_long, end_long, hmi, hmr, hti, σ_naturality_apply, her, hp, hp]
      exact congrArg (endsAt i _) (SSet.σ_comp_σ_apply (i := 0) (j := 0) le_rfl _))
  refine ⟨⟨(Φ _⦋1⦌).δ 1 e, t, (Φ _⦋2⦌).δ 2 m, (Φ _⦋1⦌).δ 3 ρ, hti, htr, ht₁, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ht₀.symm ▸ he⟩
  · exact (δ_naturality_apply _ 2 m).trans (congrArg _ hmi)
  · exact (δ_naturality_apply _ 2 m).trans
      ((congrArg _ hmr).trans ((SSet.δ_comp_σ_succ_apply 1 e).trans ht₀.symm))
  · exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl m).trans
      ((congrArg _ hm₁).trans (δ_naturality_apply (Φ.σ i.rev) 1 e).symm)
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) m).trans
      ((congrArg _ hm₀).trans (δ_naturality_apply (Φ.σ i) 1 e).symm)
  · exact (SSet.δ_comp_δ_apply (i := 2) (j := 2) le_rfl ρ).trans
      ((congrArg _ hρ₂).trans (δ_naturality_apply _ 2 m).symm)
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 2) (by decide) ρ).trans ((congrArg _ hρ₀).trans
      (SSet.δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) e))
  · exact (SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) ρ).trans ((congrArg _ hρ₁).trans
      (SSet.δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) e))
  · obtain ⟨hi, hr⟩ := endsAt_injective ((ends_app i ρ).symm.trans hρp)
    have hh : ∀ z : Φ _⦋0⦌ _⦋1⦌, (Φ _⦋0⦌).δ 3 ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 z)) =
        (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 z)) := fun z =>
      (SSet.δ_comp_σ_of_gt_apply (n := 1) (i := 2) (j := 0) (by decide) _).trans
        (congrArg _ (SSet.δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) z))
    have hi' : (Φ.δ i).app _ ((Φ _⦋1⦌).δ 3 ρ) =
        (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ.δ i).app _ ((Φ _⦋1⦌).δ 1 e))) := by
      rw [δ_naturality_apply, hi, hh, δ_naturality_apply, hei]
    have hr' : (Φ.δ i.rev).app _ ((Φ _⦋1⦌).δ 3 ρ) =
        (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ.δ i.rev).app _ ((Φ _⦋1⦌).δ 1 e))) := by
      rw [δ_naturality_apply, hr, hh, δ_naturality_apply, her]
    intro j
    fin_cases i <;> fin_cases j
    exacts [hi', hr', hr', hi']

/-- Companions and conjoints exist if arrows can be restricted. -/
theorem nonempty_companion (hΦ : IsSegalFamily Φ) (h : InfinityCat.IsCartesianFibration
    (segalFamilyEnds Φ))
    (i : Fin 2) (v : Φ _⦋0⦌ _⦋1⦌) : Nonempty (Companion i v) :=
  let ⟨K, _⟩ := exists_companion_isCartesianEdge hΦ h i v
  ⟨K⟩

end Supplements

end
