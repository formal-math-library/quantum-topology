import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternGeneration
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.RowSplitting

/-!
# The comparison at the half turns and the turns of framings

The canonical paths, the half turns of neighbours and the turns of one framing preserve the
comparison of two cocones on the surface of a gluing pattern: renumbered, they are the shadows of
motions of rows of discs, whose values the laws of cocones give by splitting and twists.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.GluingPattern.preserved_canonicalPath`, `Canon.GluingPattern.preserved_halfTurn`,
  `Canon.GluingPattern.preserved_framingTurn`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

open DiscCocone (comparablePaths Comparable)

universe w v u uE

variable {n : ℕ} {P : GluingPattern n} {k : Type w} [CommRing k] {A : Type u} [Category.{v} A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {σ σ' : DiscCocone k A E P.orientation}
  {η : σ.oneDisc P.frontDisc ⟶ σ'.oneDisc P.frontDisc} {r : ℕ}

/-- The canonical paths preserve the comparison. -/
theorem preserved_canonicalPath (c : P.PointFamily r) :
    HoldsAlong (preserved η r) (P.canonicalPath c) := by
  have h := preserved_straightHom (η := η) c (P.standardFamily (P.order c))
    (P.order_standardFamily _).symm
  rwa [straightHom_standardFamily rfl] at h

/-- A path preserves the comparison if it does after a renumbering. -/
theorem holdsAlong_of_subfamily (τ : Equiv.Perm (Fin r)) {c c' : P.PointFamily r} (γ : Path c c')
    (h : HoldsAlong (preserved η r) (γ.map (P.subfamily τ τ.injective).continuous)) :
    HoldsAlong (preserved η r) γ :=
  preserved_of_subfamily τ (pathHom γ) (by
    rwa [renumberClass, map_pathHom])

/-- A path whose class between straight classes is the shadow of a comparable isotopy preserves
the comparison. -/
theorem holdsAlong_of_lift {c c' : P.PointFamily r} (γ : Path c c')
    {e e' : DiscEmbeddings P.orientation r} (p : Path e e')
    (hp : ∀ X, Comparable (comparison η) (σ.value.transport p X) (σ'.value.transport p X))
    (h₀ : P.order (P.shadow r e) = P.order c) (h₁ : P.order (P.shadow r e') = P.order c')
    (h : pathHom (p.map (P.shadow r).continuous) ≫ P.straightHom _ c' h₁ =
      P.straightHom _ c h₀ ≫ pathHom γ) : HoldsAlong (preserved η r) γ := by
  refine preserved_of_lift (x := ⟨e⟩) (y := ⟨e'⟩) (pathHom p) h₀ h₁.symm ?_
    ((DiscCocone.comparablePaths_iff p).2 hp)
  rw [shadowClass, map_pathHom, ← inv_straightHom h₁, ← Category.assoc]
  exact (IsIso.eq_comp_inv _).2 h

/-- The half turn of the first two discs preserves the comparison. -/
theorem preserved_halfTurn_of_first {q : ℕ} (ν : Equiv.Perm (Fin (q + 2))) (m m' : Fin (q + 2))
    (hm : (m' : ℕ) = m + 1) (h₀ : ν m = 0) (h₁ : ν m' = 1) :
    HoldsAlong (preserved η (q + 2))
      ((HalfPlaneTuple.halfTurn ν m m' hm).map P.ofTuple.continuous) := by
  obtain ⟨c, μ, hc, -, -, hν⟩ := DiscConfiguration.exists_row_comp_pair_isSortedBy hm h₀ h₁
  have e₀ : P.order (P.shadow _ ((DiscConfiguration.pair q).precomp (P.rowDiscs c))) =
      P.order (P.standardFamily ν) := by
    rw [← DiscConfiguration.comp_precomp, order_standardFamily]
    exact order_shadow_rowDiscs hν
  have hswap : swapFirst q = Equiv.swap 0 1 :=
    Equiv.ext (Fin.cases rfl (Fin.cases rfl fun i => by
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
      · rfl
      · simp [Fin.ext_iff]))
  have e₁ : P.order (P.shadow _ ((DiscConfiguration.relabel (swapFirst q)).precomp
      ((DiscConfiguration.pair q).precomp (P.rowDiscs c)))) =
      P.order (P.standardFamily (ν * Equiv.swap m m')) := by
    rw [← DiscConfiguration.comp_precomp c, ← DiscConfiguration.comp_precomp,
      order_standardFamily, Equiv.mul_swap_eq_swap_mul, h₀, h₁, ← hswap]
    refine (order_shadow_rowDiscs (hν.relabel (swapFirst q))).trans ?_
    rw [hswap, Equiv.swap_inv]
  exact holdsAlong_of_lift _
    ((DiscMotion.halfTurn q).path (P.rowDiscs c) (DiscMotion.halfTurn_zero _)
      (DiscMotion.halfTurn_one _))
    (DiscCocone.comparable_halfTurn (comparableFuse_rowDiscs hc)
      (comparableRelabel_comparison η _ _)) e₀ e₁ (map_shadow_halfTurn hc hν hm h₀ h₁ e₀ e₁)

/-- The half turns of neighbours preserve the comparison. -/
theorem preserved_halfTurn (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (hm : (m' : ℕ) = m + 1) :
    HoldsAlong (preserved η r) ((HalfPlaneTuple.halfTurn ν m m' hm).map P.ofTuple.continuous) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by have := m'.2; omega⟩
  let π := Equiv.swap 0 m * Equiv.swap 1 (Equiv.swap 0 m m')
  have hne : Equiv.swap 0 m m' ≠ 0 := fun e => by
    have := (Equiv.swap 0 m).injective (e.trans (Equiv.swap_apply_right 0 m).symm)
    simp [this] at hm
  have hπ₀ : π 0 = m := by
    simp [π, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin (q + 2)) ≠ 1 by simp) hne.symm]
  have hπ₁ : π 1 = m' := by simp [π]
  let τ := ν * π
  refine holdsAlong_of_subfamily τ _ ?_
  have key := HoldsAlong.pathCast
    (a' := P.subfamily τ τ.injective (P.ofTuple (HalfPlaneTuple.standard ν)))
    (b' := P.subfamily τ τ.injective (P.ofTuple (HalfPlaneTuple.standard (ν * Equiv.swap m m'))))
    rfl (by rw [ofTuple_standard, ofTuple_standard, subfamily_standardFamily, mul_assoc])
    (preserved_halfTurn_of_first (η := η) (τ⁻¹ * ν) m m' hm (by simp [τ, ← hπ₀])
      (by simp [τ, ← hπ₁]))
  convert key using 1
  refine Path.ext (funext fun t => Subtype.ext (funext fun i => Prod.ext ?_ rfl))
  show P.unfold (HalfPlaneTuple.halfTurnPoint ν m m' t (τ i)) =
    P.unfold (HalfPlaneTuple.halfTurnPoint (τ⁻¹ * ν) m m' t i)
  congr 1

/-- The turns of one framing preserve the comparison. -/
theorem preserved_framingTurn (ν : Equiv.Perm (Fin r)) (i : Fin r) :
    HoldsAlong (preserved η r) (P.framingTurn ν i) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := i.2; omega⟩
  let τ := Equiv.swap 0 i
  refine holdsAlong_of_subfamily τ _ ?_
  let ν' := τ⁻¹ * ν
  have h₀ := order_shadow_rowDiscs (P := P) (DiscConfiguration.isSortedBy_rowOf ν')
  have hstd (L : Fin (q + 1) → ℂ) : P.order (P.framedStandard ν' L) = ν' :=
    (P.order_eq_of_point_eq (c := P.standardFamily ν') (τ := 1) fun _ => rfl).trans
      (by simp)
  have key : HoldsAlong (preserved η (q + 1)) (P.framingTurn ν' 0) :=
    holdsAlong_of_lift _
      ((DiscMotion.fullTurn q).path (P.rowDiscs (DiscConfiguration.rowOf ν'))
        (DiscMotion.fullTurn_zero _) (DiscMotion.fullTurn_one _))
      (DiscCocone.comparable_fullTurn _) (h₀.trans (hstd _).symm) (h₀.trans (hstd _).symm)
      (map_shadow_fullTurn (DiscConfiguration.isRow_rowOf _) (DiscConfiguration.isSortedBy_rowOf ν')
        _ _)
  have hsingle : ∀ k : Fin (q + 1), Pi.single (M := fun _ : Fin (q + 1) => ℂ) i
      (2 * Real.pi * Complex.I) (τ k) = Pi.single (M := fun _ : Fin (q + 1) => ℂ) 0
      (2 * Real.pi * Complex.I) k := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [τ]
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne]
      exact fun e => hk (τ.injective (e.trans (Equiv.swap_apply_left 0 i).symm))
  have hpt (L : Fin (q + 1) → ℂ) : P.subfamily τ τ.injective (P.framedStandard ν L) =
      P.framedStandard ν' (L ∘ τ) := rfl
  have key' := HoldsAlong.pathCast (a' := P.subfamily τ τ.injective (P.framedStandard ν 0))
    (b' := P.subfamily τ τ.injective (P.framedStandard ν (Pi.single i (2 * Real.pi * Complex.I))))
    (hpt 0) ((hpt _).trans (congrArg _ (funext hsingle))) key
  convert key' using 1
  refine Path.ext (funext fun t => ?_)
  show P.subfamily τ τ.injective (P.framedStandard ν (AffineMap.lineMap 0 _ (t : ℝ))) =
    P.framedStandard ν' (AffineMap.lineMap 0 _ (t : ℝ))
  rw [hpt]
  refine congrArg _ (funext fun k => ?_)
  simp [AffineMap.lineMap_apply_module, hsingle k]

end Canon.GluingPattern

end
