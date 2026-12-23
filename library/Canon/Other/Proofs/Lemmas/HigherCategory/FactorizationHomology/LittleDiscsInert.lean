import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsKan
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OpenCoverNerve

/-!
# Little discs over an inert map

Over an inert map of pointed sets each target disc holds one disc, which may grow linearly to the
whole of it. So the families of rectilinear embeddings with a given inert map are contractible.

## Main results

* `Canon.LittleDiscs.isContractibleSSet_mapPart_eq`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped unitInterval

namespace Canon

variable {n l l' : ℕ} {X Y : SegalGamma}

theorem SegalGamma.IsInert.injective {φ : X ⟶ Y} (hφ : SegalGamma.IsInert φ) {i j : Fin X.card}
    (h : φ.toFun i ≠ none) (e : φ.toFun i = φ.toFun j) : i = j := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
  exact (hφ t).unique ht (e.symm.trans ht)

namespace RectilinearFamily

variable (f : RectilinearFamily n X Y l) (hf : SegalGamma.IsInert f.map)

/-- A family over an inert map, grown linearly at the given times towards whole discs. -/
noncomputable def grown (t : C(TopologicalSimplex l, I)) : RectilinearFamily n X Y l where
  map := f.map
  centre i := ⟨fun s ↦ (1 - (t s : ℝ)) • f.centre i s, by fun_prop⟩
  radius i := ⟨fun s ↦ (1 - (t s : ℝ)) * f.radius i s + t s, by fun_prop⟩
  radius_pos i s := by
    rcases (t s).2.1.eq_or_lt with h | h
    · simp [← h, f.radius_pos i s]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (t s).2.2) (f.radius_pos i s).le) h
  inside i s h := by
    show ‖(1 - (t s : ℝ)) • f.centre i s‖ + _ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (t s).2.2)]
    show _ + ((1 - (t s : ℝ)) * f.radius i s + t s) ≤ 1
    nlinarith [f.inside i s h, (t s).2.1, (t s).2.2]
  separated i j s hne h e := absurd (hf.injective h e) hne
  centre_of_none i h := ContinuousMap.ext fun s ↦ by simp [f.centre_of_none i h]
  radius_of_none i h := ContinuousMap.ext fun s ↦ by simp [f.radius_of_none i h]
  radius_of_dim_zero h i := ContinuousMap.ext fun s ↦ by simp [f.radius_of_dim_zero h i]

/-- The whole discs, over an inert map. -/
def whole (n : ℕ) (φ : X ⟶ Y) (hφ : SegalGamma.IsInert φ) (l : ℕ) :
    RectilinearFamily n X Y l where
  map := φ
  centre _ := ContinuousMap.const _ 0
  radius _ := ContinuousMap.const _ 1
  radius_pos _ _ := one_pos
  inside _ _ _ := by simp
  separated i j _ hne h e := absurd (hφ.injective h e) hne
  centre_of_none _ _ := rfl
  radius_of_none _ _ := rfl
  radius_of_dim_zero _ _ := rfl

theorem grown_zero : f.grown hf (ContinuousMap.const _ 0) = f :=
  RectilinearFamily.ext rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [grown])
    (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [grown])

theorem grown_one : f.grown hf (ContinuousMap.const _ 1) = whole n f.map hf l :=
  RectilinearFamily.ext rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [grown, whole])
    (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [grown, whole])

theorem grown_comap (t : C(TopologicalSimplex l, I))
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (f.comap u).grown hf (t.comp u) = (f.grown hf t).comap u :=
  rfl

end RectilinearFamily

namespace LittleDiscs

open RectilinearFamily

/-- **The families over an inert map are contractible.** -/
theorem isContractibleSSet_mapPart_eq (n : ℕ) {φ : X ⟶ Y} (hφ : SegalGamma.IsInert φ) :
    IsContractibleSSet (mapPart n X Y (· = φ) : SSet.{0}) := by
  let M := (mapPart n X Y (· = φ) : SSet.{0})
  let time {L : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj L) :
      C(TopologicalSimplex L.unop.len, I) :=
    ⟨fun z ↦ ⟨(TopologicalSimplex.map (SSet.stdSimplex.objEquiv e) z).1 0,
      (TopologicalSimplex.map (SSet.stdSimplex.objEquiv e) z).2.1 0, stdSimplex.le_one _ 0⟩,
      ((continuous_apply 0).comp (continuous_subtype_val.comp
        (TopologicalSimplex.map (SSet.stdSimplex.objEquiv e)).continuous)).subtype_mk _⟩
  let p : (Δ[0] : SSet.{0}) ⟶ M :=
    { app := fun L ↦ ↾fun _ ↦ ⟨whole n φ hφ L.unop.len, rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  have hi : ∀ {L} (q : M.obj L), SegalGamma.IsInert (RectilinearFamily.map q.1) := fun q ↦
    (show RectilinearFamily.map q.1 = φ from q.2).symm ▸ hφ
  refine .of_homotopy_inverse _ p
    { h :=
        { app := fun L ↦ ↾fun q ↦ ⟨grown q.1.1 (hi q.1) (time q.2), q.1.2⟩
          naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_ }
      h₀ := ?_
      h₁ := ?_
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }
    { h := SSet.stdSimplex.isTerminalObj₀.from _
      h₀ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      h₁ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rel := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  · refine Eq.trans ?_ (grown_comap q.1.1 (hi q.1) (time q.2) (TopologicalSimplex.map u.unop))
    refine congrArg (grown _ _) (ContinuousMap.ext fun z ↦ Subtype.ext ?_)
    show (TopologicalSimplex.map (SSet.stdSimplex.objEquiv
          ((Δ[1] : SSet.{0}).map u q.2)) z).1 0 = _
    rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, TopologicalSimplex.map_comp]
    rfl
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_
    have h : time (L := L) (SSet.stdSimplex.const 1 0 L) = ContinuousMap.const _ 1 :=
      ContinuousMap.ext fun z ↦ Subtype.ext
        ((congrArg (fun p : TopologicalSimplex 1 ↦ p.1 0)
          (TopologicalSimplex.map_const_apply 0 z)).trans (Pi.single_eq_same (M := fun _ ↦ ℝ) 0 1))
    show grown q.1 (hi q) (time (SSet.stdSimplex.const 1 0 L)) = whole n φ hφ _
    exact (congrArg (grown _ _) h).trans
      ((grown_one _ _).trans (RectilinearFamily.ext q.2 rfl rfl))
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_
    have h : time (L := L) (SSet.stdSimplex.const 1 1 L) = ContinuousMap.const _ 0 :=
      ContinuousMap.ext fun z ↦ Subtype.ext
        ((congrArg (fun p : TopologicalSimplex 1 ↦ p.1 0)
          (TopologicalSimplex.map_const_apply 1 z)).trans
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (show (0 : Fin 2) ≠ 1 by decide) 1))
    show grown q.1 (hi q) (time (SSet.stdSimplex.const 1 1 L)) = q.1
    exact (congrArg (grown _ _) h).trans (grown_zero _ _)

end LittleDiscs

end Canon
