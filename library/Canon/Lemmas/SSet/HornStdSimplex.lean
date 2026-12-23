import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

/-!
# Horns in standard simplices and the projection `Δ[m] ⊗ X ⟶ X`

A map from a horn `Λ[n + 2, i]` to a standard simplex `Δ[m]` is given by its values on the
vertices, and it extends to `Δ[n + 2]` exactly when these values increase
(`SSet.HornStdSimplex.exists_fill_of_monotone`). A left horn whose edge `{0, 1}` is degenerate
therefore extends (`exists_fill_left`), and so does a right horn whose last edge is degenerate
(`exists_fill_right`), while the left horn `hornTwoZeroOne` in `Δ[1]` with edges `0 → 1` and
`0 → 0` does not (`not_exists_fill_hornTwoZeroOne`).

For the projection `Δ[m] ⊗ X ⟶ X` this says that an edge whose `Δ[m]`-component is degenerate is
coCartesian and Cartesian (`isCocartesianEdge_snd`, `isCartesianEdge_snd`), and that the edge
`(0 → 1, x)` of `Δ[1] ⊗ X` over a degenerate edge of `X` is not coCartesian
(`not_isCocartesianEdge_snd`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet.HornStdSimplex

/-- The `j`-th vertex of the image of a simplex under a map into a standard simplex. -/
theorem app_apply_eq {K : SSet.{u}} {m k : ℕ} (f : K ⟶ Δ[m]) (x : K _⦋k⦌)
    (j : Fin (k + 1)) :
    f.app _ x j = f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op x) 0 := by
  rw [NatTrans.naturality_apply]
  rfl

/-- A map into a standard simplex is determined by its values on vertices. -/
theorem stdSimplex_hom_ext {K : SSet.{u}} {m : ℕ} {f g : K ⟶ Δ[m]}
    (h : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ k => ?_
  apply stdSimplex.ext
  intro j
  change f.app _ x j = g.app _ x j
  rw [app_apply_eq f, app_apply_eq g, h]

/-- A vertex of a horn of dimension at least 2 is the constant simplex at its value. -/
theorem horn_vertex_eq {n : ℕ} {i : Fin (n + 3)} (w : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌) :
    w = horn.const n i (w.val 0) (op ⦋0⦌) :=
  Subtype.ext (stdSimplex.ext _ _ fun k => by fin_cases k; rfl)

/-- The vertex values of a horn `Λ[n + 2, i] ⟶ Δ[m]`. -/
def hornVertex {n m : ℕ} {i : Fin (n + 3)} (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ Δ[m])
    (j : Fin (n + 3)) : Fin (m + 1) :=
  σ.app _ (horn.const n i j (op ⦋0⦌)) 0

/-- The two ends of an edge of a horn are the corresponding vertex values. -/
theorem hornVertex_edge {n m : ℕ} {i : Fin (n + 3)} (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ Δ[m])
    (j j' : Fin (n + 3)) (hjj' : j ≤ j') (H : ({i, j, j'} : Finset (Fin (n + 3))).card ≤ n + 2) :
    σ.app _ (horn.edge (n + 2) i j j' hjj' H) 0 = hornVertex σ j ∧
      σ.app _ (horn.edge (n + 2) i j j' hjj' H) 1 = hornVertex σ j' := by
  have e₀ : (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
      (horn.edge (n + 2) i j j' hjj' H) = horn.const n i j (op ⦋0⦌) :=
    Subtype.ext (stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  have e₁ : (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
      (horn.edge (n + 2) i j j' hjj' H) = horn.const n i j' (op ⦋0⦌) :=
    Subtype.ext (stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  exact ⟨by rw [app_apply_eq σ _ 0, e₀]; rfl, by rw [app_apply_eq σ _ 1, e₁]; rfl⟩

/-- Along an edge of a horn the vertex values increase. -/
theorem hornVertex_le {n m : ℕ} {i : Fin (n + 3)} (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ Δ[m])
    (j j' : Fin (n + 3)) (hjj' : j ≤ j') (H : ({i, j, j'} : Finset (Fin (n + 3))).card ≤ n + 2) :
    hornVertex σ j ≤ hornVertex σ j' := by
  have := stdSimplex.monotone_apply (σ.app _ (horn.edge (n + 2) i j j' hjj' H))
    (show (0 : Fin 2) ≤ 1 by decide)
  obtain ⟨h₀, h₁⟩ := hornVertex_edge σ j j' hjj' H
  change σ.app _ (horn.edge (n + 2) i j j' hjj' H) 0 ≤
    σ.app _ (horn.edge (n + 2) i j j' hjj' H) 1 at this
  rwa [h₀, h₁] at this

/-- A horn `Λ[n + 2, i] ⟶ Δ[m]` with monotone vertex values extends to `Δ[n + 2]`. -/
theorem exists_fill_of_monotone {n m : ℕ} {i : Fin (n + 3)}
    (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ Δ[m]) (hmono : Monotone (hornVertex σ)) :
    ∃ l : Δ[n + 2] ⟶ Δ[m], Λ[n + 2, i].ι ≫ l = σ := by
  refine ⟨yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨_, hmono⟩)), ?_⟩
  refine stdSimplex_hom_ext fun w => stdSimplex.ext _ _ fun k => ?_
  fin_cases k
  conv_rhs => rw [horn_vertex_eq w]
  rfl

/-- A left horn `Λ[n + 2, 0] ⟶ Δ[m]` whose edge `{0, 1}` is degenerate extends to `Δ[n + 2]`. -/
theorem exists_fill_left {n m : ℕ} (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ Δ[m])
    (hdeg : σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) 0 =
      σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) 1) :
    ∃ l : Δ[n + 2] ⟶ Δ[m], Λ[n + 2, 0].ι ≫ l = σ := by
  refine exists_fill_of_monotone σ fun j j' hjj' => ?_
  by_cases H : ({0, j, j'} : Finset (Fin (n + 3))).card ≤ n + 2
  · exact hornVertex_le σ j j' hjj' H
  · have hc : ({0, j, j'} : Finset (Fin (n + 3))).card ≤ 3 := Finset.card_le_three
    obtain rfl : n = 0 := by omega
    have hj : j = 1 ∧ j' = 2 := by
      revert H hjj'
      revert j j'
      decide
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨h₀, h₁⟩ := hornVertex_edge σ 0 1 (Fin.zero_le _) (by decide)
    have h₀₁ : hornVertex σ 1 = hornVertex σ 0 := by rw [← h₀, ← h₁]; exact hdeg.symm
    rw [h₀₁]
    exact hornVertex_le σ 0 2 (Fin.zero_le _) (by decide)

/-- A right horn `Λ[n + 2, n + 2] ⟶ Δ[m]` whose last edge `{n + 1, n + 2}` is degenerate extends
to `Δ[n + 2]`. -/
theorem exists_fill_right {n m : ℕ} (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ Δ[m])
    (hdeg : σ.app _ (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
      (Fin.last (n + 2)) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) 0 =
      σ.app _ (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
      (Fin.last (n + 2)) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) 1) :
    ∃ l : Δ[n + 2] ⟶ Δ[m], Λ[n + 2, Fin.last (n + 2)].ι ≫ l = σ := by
  refine exists_fill_of_monotone σ fun j j' hjj' => ?_
  by_cases H : ({Fin.last (n + 2), j, j'} : Finset (Fin (n + 3))).card ≤ n + 2
  · exact hornVertex_le σ j j' hjj' H
  · have hc : ({Fin.last (n + 2), j, j'} : Finset (Fin (n + 3))).card ≤ 3 :=
      Finset.card_le_three
    obtain rfl : n = 0 := by omega
    have hj : j = 0 ∧ j' = 1 := by
      revert H hjj'
      revert j j'
      decide
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨h₀, h₁⟩ := hornVertex_edge σ 1 2 (by decide) (by decide)
    have h₁₂ : hornVertex σ 1 = hornVertex σ 2 := by rw [← h₀, ← h₁]; exact hdeg
    rw [h₁₂]
    exact hornVertex_le σ 0 2 (Fin.zero_le _) (by decide)

/-- The edges `0 → 1` and `0 → 0` of `Δ[1]` share their source. -/
theorem stdSimplex_δ_one_comp_const_zero :
    SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ 𝟙 Δ[1] =
      SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  rw [Category.comp_id, CosimplicialObject.δ]
  erw [← Functor.map_comp]
  congr 1
  ext i : 3
  fin_cases i; rfl

/-- The horn `Λ[2, 0] → Δ[1]` with edges `01 ↦ (0 → 1)` and `02 ↦ (0 → 0)`. -/
noncomputable def hornTwoZeroOne : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.horn₂₀.isPushout.desc (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    stdSimplex_δ_one_comp_const_zero

/-- The horn `hornTwoZeroOne` has no filler (vertices `0, 1, 0` are not monotone). -/
theorem not_exists_fill_hornTwoZeroOne :
    ¬ ∃ σ : Δ[2] ⟶ (Δ[1] : SSet.{u}), hornTwoZeroOne = Λ[2, 0].ι ≫ σ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.map_surjective σ
  have h₁ := SSet.horn₂₀.isPushout.inl_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  have h₂ := SSet.horn₂₀.isPushout.inr_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  rw [← hornTwoZeroOne, hσ, SSet.horn.ι_ι_assoc, CosimplicialObject.δ] at h₁ h₂
  erw [← Functor.map_comp] at h₁ h₂
  rw [← SSet.stdSimplex.map_id] at h₁
  have e₁ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₁)
  have e₂ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₂)
  have hm := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp only [Nat.reduceAdd, Fin.isValue, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, SimplexCategory.Hom.toOrderHom_mk, OrderHom.id_coe, id_eq,
    SimplexCategory.const_apply] at e₁ e₂
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 from rfl] at e₁
  rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 from rfl] at e₂
  rw [e₁, e₂] at hm
  exact absurd hm (by decide)

/-- An edge of `Q ⊗ X` whose `Q`-component is degenerate is coCartesian for the projection, when
`Q = Δ[m]`: left horns lift in the `Q`-direction by `exists_fill_left`. -/
theorem isCocartesianEdge_snd {m : ℕ} {X : SSet.{u}} (e : (Δ[m] ⊗ X : SSet.{u}) _⦋1⦌)
    (he : (fst Δ[m] X).app _ e 0 = (fst Δ[m] X).app _ e 1) :
    IsCocartesianEdge (snd (Δ[m] : SSet.{u}) X) e := by
  intro n σ τ hσ sq
  obtain ⟨l, hl⟩ := exists_fill_left (σ ≫ fst _ _) (by
    show ((fst Δ[m] X).app _ (σ.app _ _) : (Δ[m] : SSet.{u}) _⦋1⦌) 0 =
      ((fst Δ[m] X).app _ (σ.app _ _) : (Δ[m] : SSet.{u}) _⦋1⦌) 1
    rw [hσ]
    exact he)
  exact ⟨⟨{ l := lift l τ
            fac_left := by
              refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
              · rw [Category.assoc, lift_fst, hl]
              · rw [Category.assoc, lift_snd, sq.w]
            fac_right := lift_snd _ _ }⟩⟩

/-- An edge of `Q ⊗ X` whose `Q`-component is degenerate is Cartesian for the projection, when
`Q = Δ[m]`: right horns lift in the `Q`-direction by `exists_fill_right`. -/
theorem isCartesianEdge_snd {m : ℕ} {X : SSet.{u}} (e : (Δ[m] ⊗ X : SSet.{u}) _⦋1⦌)
    (he : (fst Δ[m] X).app _ e 0 = (fst Δ[m] X).app _ e 1) :
    IsCartesianEdge (snd (Δ[m] : SSet.{u}) X) e := by
  intro n σ τ hσ sq
  obtain ⟨l, hl⟩ := exists_fill_right (σ ≫ fst _ _) (by
    show ((fst Δ[m] X).app _ (σ.app _ _) : (Δ[m] : SSet.{u}) _⦋1⦌) 0 =
      ((fst Δ[m] X).app _ (σ.app _ _) : (Δ[m] : SSet.{u}) _⦋1⦌) 1
    rw [hσ]
    exact he)
  exact ⟨⟨{ l := lift l τ
            fac_left := by
              refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
              · rw [Category.assoc, lift_fst, hl]
              · rw [Category.assoc, lift_snd, sq.w]
            fac_right := lift_snd _ _ }⟩⟩

/-- The edge `(0 → 1, x)` of `Δ[1] ⊗ X` over the degenerate edge at a vertex `x` of `X` is not
coCartesian for the projection to `X`: the horn with edges `(0 → 1, x)` and `(0 → 0, x)` has no
filler, since `hornTwoZeroOne` has none. -/
theorem not_isCocartesianEdge_snd {X : SSet.{u}} (x : X _⦋0⦌) :
    ¬ IsCocartesianEdge (snd (Δ[1] : SSet.{u}) X) (yonedaEquiv (lift (𝟙 Δ[1]) (const x))) := by
  intro hc
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (stdSimplex.ext _ _ (by decide))
  have sq : CommSq (lift hornTwoZeroOne (const x)) Λ[2, 0].ι (snd Δ[1] X) (const x) :=
    ⟨by rw [lift_snd, comp_const]⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _
    (by rw [he, ← yonedaEquiv_comp, comp_lift, hornTwoZeroOne, horn₂₀.isPushout.inl_desc,
      comp_const]) sq
  exact not_exists_fill_hornTwoZeroOne ⟨l ≫ fst _ _, by rw [← Category.assoc, hl, lift_fst]⟩

end SSet.HornStdSimplex
