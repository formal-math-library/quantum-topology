import Canon.Other.Proofs.HigherCategory.FactorizationHomology.GridDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SmallGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsInert
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Products of configurations of intervals as families of discs

Over a map of multi-simplices a family of discs is a grid when all radii are equal, each coordinate
of a centre depends only on the edge in that direction, and the coordinates increase along the
edges with gaps of a diameter. These families are the images of products of configurations of
intervals of one length. They are closed under composition and convex, so they are contractible.

## Main definitions

* `Canon.RectilinearFamily.IsGrid`
* `Canon.LittleDiscs.gridMaps`

## Main results

* `Canon.LittleDiscs.rlp_gridMaps`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open scoped unitInterval
open SSet.modelCategoryQuillen

namespace Canon

variable {n l l' : ℕ} {A B C : (MultiSimplex n)ᵒᵖ}

namespace RectilinearFamily

/-- A family over a map of multi-simplices is a product of configurations of intervals: one radius,
each coordinate of a centre given by the edge in its direction and increasing along the edges. -/
structure IsGrid (f : A ⟶ B) (φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
    ((SegalGamma.ofSimplices n).obj B) l) : Prop where
  map_eq : φ.map = (SegalGamma.ofSimplices n).map f
  radius_eq : ∀ β β' s, φ.map.toFun β ≠ none → φ.map.toFun β' ≠ none →
    φ.radius β s = φ.radius β' s
  centre_eq : ∀ β β' i s, φ.map.toFun β ≠ none → φ.map.toFun β' ≠ none →
    finPiFinEquiv.symm β i = finPiFinEquiv.symm β' i → φ.centre β s i = φ.centre β' s i
  spaced : ∀ β β' γ γ' i s, φ.map.toFun β = some γ → φ.map.toFun β' = some γ' →
    finPiFinEquiv.symm γ i = finPiFinEquiv.symm γ' i →
    finPiFinEquiv.symm β i < finPiFinEquiv.symm β' i →
    φ.centre β s i + 2 * φ.radius β s ≤ φ.centre β' s i

variable {f : A ⟶ B} {g : B ⟶ C}
  {φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A) ((SegalGamma.ofSimplices n).obj B) l}
  {ψ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj B) ((SegalGamma.ofSimplices n).obj C) l}

theorem abs_coord_le_dist {m : ℕ} (v w : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |(v - w) i| ≤ dist v w :=
  ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v - w) i)).trans_eq
    (dist_eq_norm v w).symm

theorem IsGrid.covers (hφ : φ.IsGrid f) {β γ} (h : φ.map.toFun β = some γ) (i : Fin n) :
    SegalGamma.Covers (f.unop i) (finPiFinEquiv.symm γ i) (finPiFinEquiv.symm β i) :=
  (SegalGamma.ofSimplicesHom_eq_some_iff f.unop β γ).1
    ((congrArg (fun u : (SegalGamma.ofSimplices n).obj A ⟶ _ ↦ u.toFun β) hφ.map_eq).symm.trans h) i

theorem IsGrid.comap (hφ : φ.IsGrid f) (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (φ.comap u).IsGrid f where
  map_eq := hφ.map_eq
  radius_eq β β' s := hφ.radius_eq β β' (u s)
  centre_eq β β' i s := hφ.centre_eq β β' i (u s)
  spaced β β' γ γ' i s := hφ.spaced β β' γ γ' i (u s)

theorem isGrid_id (A : (MultiSimplex n)ᵒᵖ) (l : ℕ) :
    (RectilinearFamily.id n ((SegalGamma.ofSimplices n).obj A) l).IsGrid (𝟙 A) where
  map_eq := ((SegalGamma.ofSimplices n).map_id A).symm
  radius_eq _ _ _ _ _ := rfl
  centre_eq _ _ _ _ _ _ _ := rfl
  spaced β β' γ γ' i _ h h' e hlt := by
    obtain rfl : β = γ := Option.some.inj h
    obtain rfl : β' = γ' := Option.some.inj h'
    exact absurd e hlt.ne

theorem IsGrid.comp (hφ : φ.IsGrid f) (hψ : ψ.IsGrid g) : (φ.comp ψ).IsGrid (f ≫ g) where
  map_eq := by
    show φ.map ≫ ψ.map = _
    rw [hφ.map_eq, hψ.map_eq, ← CategoryTheory.Functor.map_comp]
  radius_eq β β' s h h' := by
    obtain ⟨γ, δ, hβ, hγ⟩ := exists_of_comp_ne_none h
    obtain ⟨γ', δ', hβ', hγ'⟩ := exists_of_comp_ne_none h'
    simp only [RectilinearFamily.comp, compRadius, hβ, hβ', hγ, hγ', Option.elim_some,
      ContinuousMap.mul_apply]
    rw [hψ.radius_eq γ γ' s (by simp [hγ]) (by simp [hγ']),
      hφ.radius_eq β β' s (by simp [hβ]) (by simp [hβ'])]
  centre_eq β β' i s h h' e := by
    obtain ⟨γ, δ, hβ, hγ⟩ := exists_of_comp_ne_none h
    obtain ⟨γ', δ', hβ', hγ'⟩ := exists_of_comp_ne_none h'
    simp only [RectilinearFamily.comp, compCentre, hβ, hβ', hγ, hγ', Option.elim_some,
      ContinuousMap.add_apply, ContinuousMap.coe_smul', Pi.smul_apply', PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    have eγ : finPiFinEquiv.symm γ i = finPiFinEquiv.symm γ' i :=
      (hφ.covers hβ i).unique (e ▸ hφ.covers hβ' i)
    rw [hψ.centre_eq γ γ' i s (by simp [hγ]) (by simp [hγ']) eγ,
      hψ.radius_eq γ γ' s (by simp [hγ]) (by simp [hγ']),
      hφ.centre_eq β β' i s (by simp [hβ]) (by simp [hβ']) e]
  spaced β β' δ δ' i s h h' eδ hlt := by
    obtain ⟨γ, -, hβ, hγ⟩ := exists_of_comp_ne_none (f := φ) (g := ψ) (i := β)
      (show (φ.comp ψ).map.toFun β ≠ none by simp [h])
    obtain ⟨γ', -, hβ', hγ'⟩ := exists_of_comp_ne_none (f := φ) (g := ψ) (i := β')
      (show (φ.comp ψ).map.toFun β' ≠ none by simp [h'])
    have hδ : ψ.map.toFun γ = some δ := by
      refine Eq.trans ?_ h
      exact (congrArg (fun o ↦ Option.bind o ψ.map.toFun) hβ).symm
    have hδ' : ψ.map.toFun γ' = some δ' := by
      refine Eq.trans ?_ h'
      exact (congrArg (fun o ↦ Option.bind o ψ.map.toFun) hβ').symm
    simp only [RectilinearFamily.comp, compCentre, compRadius, hβ, hβ', hδ, hδ', Option.elim_some,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_smul', Pi.smul_apply',
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hR : ψ.radius γ s = ψ.radius γ' s :=
      hψ.radius_eq γ γ' s (by simp [hδ]) (by simp [hδ'])
    have hr : φ.radius β s = φ.radius β' s :=
      hφ.radius_eq β β' s (by simp [hβ]) (by simp [hβ'])
    have hpos := ψ.radius_pos γ s
    rcases lt_trichotomy (finPiFinEquiv.symm γ i) (finPiFinEquiv.symm γ' i) with hγlt | eγ | hγgt
    · have h₁ := hψ.spaced γ γ' δ δ' i s hδ hδ' eδ hγlt
      have h₂ := φ.inside β s (by simp [hβ])
      have h₃ := φ.inside β' s (by simp [hβ'])
      have h₄ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (φ.centre β s) i)
      have h₅ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (φ.centre β' s) i)
      rw [← hR]
      nlinarith [le_abs_self (φ.centre β s i), neg_le_abs (φ.centre β' s i)]
    · have h₁ := hφ.spaced β β' γ γ' i s hβ hβ' eγ hlt
      rw [hψ.centre_eq γ γ' i s (by simp [hδ]) (by simp [hδ']) eγ, ← hR]
      nlinarith
    · have h₁ := hφ.covers hβ i
      have h₂ := hφ.covers hβ' i
      have h₃ : (((f.unop i).toOrderHom (finPiFinEquiv.symm γ' i).succ : Fin _) : ℕ) ≤
          (f.unop i).toOrderHom (finPiFinEquiv.symm γ i).castSucc :=
        Fin.le_def.1 ((f.unop i).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 hγgt))
      have := Fin.lt_def.1 hlt
      have := h₁.1
      have := h₂.2
      omega

/-- Grids over one map, mixed linearly at the given times. -/
noncomputable def mix {φ' : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
      ((SegalGamma.ofSimplices n).obj B) l} (hφ : φ.IsGrid f) (hφ' : φ'.IsGrid f)
    (t : C(TopologicalSimplex l, I)) :
    RectilinearFamily n ((SegalGamma.ofSimplices n).obj A) ((SegalGamma.ofSimplices n).obj B) l where
  map := φ.map
  centre β := ⟨fun s ↦ (1 - (t s : ℝ)) • φ.centre β s + (t s : ℝ) • φ'.centre β s, by fun_prop⟩
  radius β := ⟨fun s ↦ (1 - (t s : ℝ)) * φ.radius β s + (t s : ℝ) * φ'.radius β s, by fun_prop⟩
  radius_pos β s := by
    rcases (t s).2.1.eq_or_lt with h | h
    · simp [← h, φ.radius_pos β s]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (t s).2.2) (φ.radius_pos β s).le)
        (mul_pos h (φ'.radius_pos β s))
  inside β s h := by
    have h₁ := φ.inside β s h
    have h₂ := φ'.inside β s (by rw [hφ'.map_eq, ← hφ.map_eq]; exact h)
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (t s).2.2),
      Real.norm_of_nonneg (t s).2.1]
    show _ + ((1 - (t s : ℝ)) * φ.radius β s + (t s : ℝ) * φ'.radius β s) ≤ 1
    nlinarith [(t s).2.1, (t s).2.2]
  separated β β' s hne h e := by
    have hm : φ'.map = φ.map := hφ'.map_eq.trans hφ.map_eq.symm
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
    have hγ' := e.symm.trans hγ
    obtain ⟨i, hi⟩ : ∃ i, finPiFinEquiv.symm β i ≠ finPiFinEquiv.symm β' i := by
      by_contra hc
      push Not at hc
      exact hne (finPiFinEquiv.symm.injective (funext hc))
    have hr := hφ.radius_eq β β' s h (e ▸ h)
    have hr' := hφ'.radius_eq β β' s (hm ▸ h) (hm ▸ e ▸ h)
    show (1 - (t s : ℝ)) * φ.radius β s + _ + ((1 - (t s : ℝ)) * φ.radius β' s + _) ≤ _
    refine le_trans ?_ (abs_coord_le_dist _ _ i)
    simp only [ContinuousMap.coe_mk, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have h₁ := hφ.spaced β β' γ γ i s hγ hγ' rfl hlt
      have h₂ := hφ'.spaced β β' γ γ i s (hm ▸ hγ) (hm ▸ hγ') rfl hlt
      refine le_trans ?_ (neg_le_abs _)
      nlinarith [(t s).2.1, (t s).2.2]
    · have h₁ := hφ.spaced β' β γ γ i s hγ' hγ rfl hgt
      have h₂ := hφ'.spaced β' β γ γ i s (hm ▸ hγ') (hm ▸ hγ) rfl hgt
      refine le_trans ?_ (le_abs_self _)
      nlinarith [(t s).2.1, (t s).2.2]
  centre_of_none β h := ContinuousMap.ext fun s ↦ by
    simp [φ.centre_of_none β h,
      φ'.centre_of_none β (by rw [hφ'.map_eq, ← hφ.map_eq]; exact h)]
  radius_of_none β h := ContinuousMap.ext fun s ↦ by
    simp [φ.radius_of_none β h,
      φ'.radius_of_none β (by rw [hφ'.map_eq, ← hφ.map_eq]; exact h)]
  radius_of_dim_zero h β := ContinuousMap.ext fun s ↦ by
    simp [φ.radius_of_dim_zero h β, φ'.radius_of_dim_zero h β]

variable {φ' : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
  ((SegalGamma.ofSimplices n).obj B) l} (hφ : φ.IsGrid f) (hφ' : φ'.IsGrid f)

theorem isGrid_mix (t : C(TopologicalSimplex l, I)) : (mix hφ hφ' t).IsGrid f where
  map_eq := hφ.map_eq
  radius_eq β β' s h h' := by
    have hm : φ'.map = φ.map := hφ'.map_eq.trans hφ.map_eq.symm
    show (1 - (t s : ℝ)) * _ + _ = (1 - (t s : ℝ)) * _ + _
    rw [hφ.radius_eq β β' s h h', hφ'.radius_eq β β' s (hm ▸ h) (hm ▸ h')]
  centre_eq β β' i s h h' e := by
    have hm : φ'.map = φ.map := hφ'.map_eq.trans hφ.map_eq.symm
    show ((1 - (t s : ℝ)) • φ.centre β s + (t s : ℝ) • φ'.centre β s) i =
      ((1 - (t s : ℝ)) • φ.centre β' s + (t s : ℝ) • φ'.centre β' s) i
    simp only [PiLp.add_apply, PiLp.smul_apply]
    rw [hφ.centre_eq β β' i s h h' e, hφ'.centre_eq β β' i s (hm ▸ h) (hm ▸ h') e]
  spaced β β' γ γ' i s h h' e hlt := by
    have hm : φ'.map = φ.map := hφ'.map_eq.trans hφ.map_eq.symm
    have h₁ := hφ.spaced β β' γ γ' i s h h' e hlt
    have h₂ := hφ'.spaced β β' γ γ' i s (hm ▸ h) (hm ▸ h') e hlt
    show ((1 - (t s : ℝ)) • φ.centre β s + (t s : ℝ) • φ'.centre β s) i +
      2 * ((1 - (t s : ℝ)) * φ.radius β s + (t s : ℝ) * φ'.radius β s) ≤
      ((1 - (t s : ℝ)) • φ.centre β' s + (t s : ℝ) • φ'.centre β' s) i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [(t s).2.1, (t s).2.2]

theorem mix_zero : mix hφ hφ' (ContinuousMap.const _ 0) = φ :=
  RectilinearFamily.ext rfl (funext fun β ↦ ContinuousMap.ext fun s ↦ by simp [mix])
    (funext fun β ↦ ContinuousMap.ext fun s ↦ by simp [mix])

theorem mix_one : mix hφ hφ' (ContinuousMap.const _ 1) = φ' :=
  RectilinearFamily.ext (hφ.map_eq.trans hφ'.map_eq.symm)
    (funext fun β ↦ ContinuousMap.ext fun s ↦ by simp [mix])
    (funext fun β ↦ ContinuousMap.ext fun s ↦ by simp [mix])

omit hφ hφ' in
/-- Over every map of multi-simplices there is a grid, of small discs near the centre. -/
theorem exists_isGrid (f : A ⟶ B) (l : ℕ) :
    ∃ φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
      ((SegalGamma.ofSimplices n).obj B) l, φ.IsGrid f := by
  let θ := (SegalGamma.ofSimplices n).map f
  let S : ℝ := ∑ i, ((A.unop i).len : ℝ)
  let r : ℝ := 1 / (1 + 2 * S)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hr : 0 < r := by positivity
  let c : Fin (∏ i, (A.unop i).len) → EuclideanSpace ℝ (Fin n) := fun β ↦
    WithLp.toLp 2 fun i ↦ 2 * r * ((finPiFinEquiv.symm β i : ℕ) : ℝ)
  have key : ∀ β β' i, finPiFinEquiv.symm β i < finPiFinEquiv.symm β' i →
      c β i + 2 * r ≤ c β' i := fun β β' i h ↦ by
    have : ((finPiFinEquiv.symm β i : ℕ) : ℝ) + 1 ≤ (finPiFinEquiv.symm β' i : ℕ) := by
      exact_mod_cast (show (finPiFinEquiv.symm β i : ℕ) + 1 ≤ finPiFinEquiv.symm β' i from h)
    show 2 * r * _ + 2 * r ≤ 2 * r * _
    nlinarith
  have hinside : ∀ β, ‖c β‖ + r ≤ 1 := fun β ↦ by
    refine (add_le_add_left SmallGrid.norm_le_sum r).trans ?_
    calc ∑ i, |c β i| + r ≤ ∑ i, 2 * r * ((A.unop i).len : ℝ) + r := by
          gcongr with i
          show abs (2 * r * ((finPiFinEquiv.symm β i : ℕ) : ℝ)) ≤ _
          rw [abs_of_nonneg (by positivity)]
          gcongr
          exact (finPiFinEquiv.symm β i).2.le
      _ = r * (1 + 2 * S) := by rw [← Finset.mul_sum]; ring
      _ = 1 := one_div_mul_cancel (by positivity)
  have hsep : ∀ β β', β ≠ β' → 2 * r ≤ dist (c β) (c β') := fun β β' hne ↦ by
    obtain ⟨i, hi⟩ : ∃ i, finPiFinEquiv.symm β i ≠ finPiFinEquiv.symm β' i := by
      by_contra hc
      push Not at hc
      exact hne (finPiFinEquiv.symm.injective (funext hc))
    refine le_trans ?_ (abs_coord_le_dist _ _ i)
    rw [PiLp.sub_apply]
    rcases lt_or_gt_of_ne hi with h | h
    · exact le_trans (by linarith [key β β' i h]) (neg_le_abs _)
    · exact le_trans (by linarith [key β' β i h]) (le_abs_self _)
  refine ⟨{ map := θ
            centre := fun β ↦ ContinuousMap.const _ ((θ.toFun β).elim 0 fun _ ↦ c β)
            radius := fun β ↦ ContinuousMap.const _ ((θ.toFun β).elim 1 fun _ ↦ r)
            radius_pos := fun β s ↦ by cases θ.toFun β <;> simp [hr]
            inside := fun β s h ↦ by
              obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
              simpa [hγ] using hinside β
            separated := fun β β' s hne h e ↦ by
              obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
              have hγ' := e.symm.trans hγ
              simpa [hγ, hγ', two_mul] using hsep β β' hne
            centre_of_none := fun β h ↦ by simp [h]
            radius_of_none := fun β h ↦ by simp [h]
            radius_of_dim_zero := fun h β ↦ by
              subst h
              have : r = 1 := by simp [r, S]
              cases θ.toFun β <;> simp [this] },
    { map_eq := rfl
      radius_eq := fun β β' s h h' ↦ ?_
      centre_eq := fun β β' i s h h' e ↦ ?_
      spaced := fun β β' γ γ' i s h h' _ hlt ↦ ?_ }⟩
  · obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨γ', hγ'⟩ := Option.ne_none_iff_exists'.1 h'
    simp [show θ.toFun β = _ from hγ, show θ.toFun β' = _ from hγ']
  · obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨γ', hγ'⟩ := Option.ne_none_iff_exists'.1 h'
    simp [show θ.toFun β = _ from hγ, show θ.toFun β' = _ from hγ', c, e]
  · simpa [show θ.toFun β = _ from h, show θ.toFun β' = _ from h'] using key β β' i hlt

end RectilinearFamily

namespace LittleDiscs

open RectilinearFamily

variable {X Y : SegalGamma}

/-- The grids over a map of multi-simplices among the maps of two finite pointed sets, which are
those of its source and target. -/
def gridMaps (f : A ⟶ B) (X Y : SegalGamma) (hX : X = (SegalGamma.ofSimplices n).obj A)
    (hY : Y = (SegalGamma.ofSimplices n).obj B) : (homSpace n X Y).Subcomplex where
  obj L := {φ | (hX ▸ hY ▸ φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
    ((SegalGamma.ofSimplices n).obj B) L.unop.len).IsGrid f}
  map u φ hφ := by
    subst hX hY
    exact IsGrid.comap hφ _

theorem mem_gridMaps {f : A ⟶ B} {L : SimplexCategoryᵒᵖ}
    {φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
      ((SegalGamma.ofSimplices n).obj B) L.unop.len} :
    φ ∈ (gridMaps f _ _ rfl rfl).obj L ↔ φ.IsGrid f :=
  Iff.rfl

theorem kanComplex_gridMaps (f : A ⟶ B) :
    SSet.KanComplex (gridMaps f _ _ rfl rfl : SSet.{0}) := by
  refine SSet.KanComplex.iff.2 fun l i ρ hρ ↦ ?_
  have hρ' : SSet.horn.IsCompatible fun j hj ↦ ρ j hj ≫ (gridMaps f _ _ rfl rfl).ι := by
    cases l with
    | zero => trivial
    | succ l =>
      intro j k hj hk hjk
      simp only [← Category.assoc, hρ j k hj hk hjk]
  obtain ⟨τ, j₀, hτ, hm, hmem⟩ := exists_hornFiller_map n _ _ hρ'
  have grid : ∀ k : {j // j ≠ i}, RectilinearFamily.IsGrid f
      (SSet.yonedaEquiv (ρ k.1 k.2 ≫ (gridMaps f _ _ rfl rfl).ι)) :=
    fun k ↦ (SSet.yonedaEquiv (ρ k.1 k.2)).2
  have hmap : τ.map = (SegalGamma.ofSimplices n).map f := hm.trans (grid j₀).map_eq
  have hk : ∀ s, ∃ (k : {j // j ≠ i}) (x : TopologicalSimplex l), (∀ β, τ.centre β s =
      (SSet.yonedaEquiv (ρ k.1 k.2 ≫ (gridMaps f _ _ rfl rfl).ι)).centre β x) ∧
      ∀ β, τ.radius β s =
        (SSet.yonedaEquiv (ρ k.1 k.2 ≫ (gridMaps f _ _ rfl rfl).ι)).radius β x := fun s ↦
    let ⟨k, x, h⟩ := hmem s
    ⟨k, x, fun β ↦ congrArg (fun φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
        ((SegalGamma.ofSimplices n).obj B) 0 ↦ φ.centre β (stdSimplex.vertex 0)) h,
      fun β ↦ congrArg (fun φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
        ((SegalGamma.ofSimplices n).obj B) 0 ↦ φ.radius β (stdSimplex.vertex 0)) h⟩
  have hP : τ ∈ (gridMaps f _ _ rfl rfl).obj (op ⦋l + 1⦌) := by
    refine
      { map_eq := hmap
        radius_eq := fun β β' s h h' ↦ ?_
        centre_eq := fun β β' i s h h' e ↦ ?_
        spaced := fun β β' γ γ' i s h h' e hlt ↦ ?_ }
    all_goals obtain ⟨k, x, hc, hr⟩ := hk s
    all_goals have hk' := (grid k).map_eq.trans hmap.symm
    · rw [hr, hr]
      exact (grid k).radius_eq β β' x (hk'.symm ▸ h) (hk'.symm ▸ h')
    · rw [hc, hc]
      exact (grid k).centre_eq β β' i x (hk'.symm ▸ h) (hk'.symm ▸ h') e
    · rw [hc, hc, hr]
      exact (grid k).spaced β β' γ γ' i x (hk'.symm ▸ h) (hk'.symm ▸ h') e hlt
  refine ⟨SSet.yonedaEquiv.symm ⟨τ, hP⟩, fun j hj ↦ (cancel_mono (gridMaps f _ _ rfl rfl).ι).1 ?_⟩
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (hτ j hj))
  exact congrArg (SSet.stdSimplex.δ j ≫ ·) (SSet.yonedaEquiv.injective rfl)

/-- **Products of configurations of intervals over one map of multi-simplices are contractible.** -/
theorem isContractibleSSet_gridMaps (f : A ⟶ B) :
    IsContractibleSSet (gridMaps f _ _ rfl rfl : SSet.{0}) := by
  obtain ⟨φ₀, h₀⟩ := exists_isGrid f 0
  let std (l : ℕ) := φ₀.comap (ContinuousMap.const (TopologicalSimplex l) (stdSimplex.vertex 0))
  have hstd : ∀ l, (std l).IsGrid f := fun l ↦ h₀.comap _
  let time {L : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj L) :
      C(TopologicalSimplex L.unop.len, I) :=
    ⟨fun z ↦ ⟨(TopologicalSimplex.map (SSet.stdSimplex.objEquiv e) z).1 0,
      (TopologicalSimplex.map (SSet.stdSimplex.objEquiv e) z).2.1 0, stdSimplex.le_one _ 0⟩,
      ((continuous_apply 0).comp (continuous_subtype_val.comp
        (TopologicalSimplex.map (SSet.stdSimplex.objEquiv e)).continuous)).subtype_mk _⟩
  let p : (Δ[0] : SSet.{0}) ⟶ (gridMaps f _ _ rfl rfl : SSet.{0}) :=
    { app := fun L ↦ ↾fun _ ↦ ⟨std L.unop.len, hstd _⟩
      naturality := fun _ _ _ ↦ rfl }
  refine .of_homotopy_inverse _ p
    { h :=
        { app := fun L ↦ ↾fun q ↦ ⟨mix (show IsGrid f q.1.1 from q.1.2) (hstd _) (time q.2),
            isGrid_mix _ _ _⟩
          naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_ }
      h₀ := ?_
      h₁ := ?_
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }
    { h := SSet.stdSimplex.isTerminalObj₀.from _
      h₀ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      h₁ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rel := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  · have ht : time ((Δ[1] : SSet.{0}).map u q.2) =
        (time q.2).comp (TopologicalSimplex.map u.unop) := ContinuousMap.ext fun z ↦ Subtype.ext (by
      show (TopologicalSimplex.map (SSet.stdSimplex.objEquiv
            ((Δ[1] : SSet.{0}).map u q.2)) z).1 0 = _
      rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, TopologicalSimplex.map_comp]
      rfl)
    show mix (IsGrid.comap (show IsGrid f q.1.1 from q.1.2) (TopologicalSimplex.map u.unop))
      (hstd _) (time ((Δ[1] : SSet.{0}).map u q.2)) = _
    rw [ht]
    rfl
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_
    have h : time (L := L) (SSet.stdSimplex.const 1 0 L) = ContinuousMap.const _ 1 :=
      ContinuousMap.ext fun z ↦ Subtype.ext
        ((congrArg (fun p : TopologicalSimplex 1 ↦ p.1 0)
          (TopologicalSimplex.map_const_apply 0 z)).trans (Pi.single_eq_same (M := fun _ ↦ ℝ) 0 1))
    show mix (show IsGrid f q.1 from q.2) (hstd _) (time (SSet.stdSimplex.const 1 0 L)) = std _
    exact (congrArg (mix _ _) h).trans (mix_one _ _)
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_
    have h : time (L := L) (SSet.stdSimplex.const 1 1 L) = ContinuousMap.const _ 0 :=
      ContinuousMap.ext fun z ↦ Subtype.ext
        ((congrArg (fun p : TopologicalSimplex 1 ↦ p.1 0)
          (TopologicalSimplex.map_const_apply 1 z)).trans
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (show (0 : Fin 2) ≠ 1 by decide) 1))
    show mix (show IsGrid f q.1 from q.2) (hstd _) (time (SSet.stdSimplex.const 1 1 L)) = q.1
    exact (congrArg (mix _ _) h).trans (mix_zero _ _)

/-- Products of configurations of intervals over one map extend from every subcomplex. -/
theorem rlp_gridMaps (f : A ⟶ B) (hX : X = (SegalGamma.ofSimplices n).obj A)
    (hY : Y = (SegalGamma.ofSimplices n).obj B) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (Limits.terminal.from (gridMaps f X Y hX hY : SSet.{0})) := by
  subst hX hY
  have := kanComplex_gridMaps f
  have : SSet.KanComplex (⊤_ SSet.{0}) :=
    SSet.KanComplex.iff.2 fun _ _ _ _ ↦
      ⟨Limits.terminal.from _, fun _ _ ↦ Limits.terminal.hom_ext _ _⟩
  have hpt : IsWeakEquivalence (Limits.terminal.from (Δ[0] : SSet.{0})) :=
    have := Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ Limits.terminalIsTerminal
      (Limits.terminal.from (Δ[0] : SSet.{0}))
    IsWeakEquivalence.of_isIso _
  have h := (isContractibleSSet_gridMaps f).comp hpt
  rw [Limits.terminal.comp_from] at h
  exact IsWeakEquivalence.rlp_of_fibration h

end LittleDiscs

end Canon
