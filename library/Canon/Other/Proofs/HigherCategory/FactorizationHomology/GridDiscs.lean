import Canon.Other.Proofs.HigherCategory.FactorizationHomology.LittleDiscs
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps

/-!
# Grids of discs

A multi-simplex `([l₁], …, [lₙ])` indexes a grid of `l₁ ⋯ lₙ` discs of one radius in the unit disc
of `ℝⁿ`, placed in increasing order along each axis. Nested grids form a category over `(Δ^op)^n`
with a map into little discs, through which an algebra over little discs is compared with iterated
algebras.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

/-- A grid of discs in the unit disc, indexed by a multi-simplex: in direction `i` one coordinate
for each edge of the `i`-th simplex, increasing with gaps of at least a diameter, and one radius for
all discs.


-/
structure GridDiscs (n : ℕ) where
  /-- The multi-simplex whose tuples of edges index the discs. -/
  index : MultiSimplex n
  /-- The coordinates of the centres along each axis. -/
  coord : ∀ i, Fin (index i).len → ℝ
  /-- The common radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  spaced : ∀ i (e e' : Fin (index i).len), e < e' → coord i e + 2 * radius ≤ coord i e'
  inside : ∀ e : ∀ i, Fin (index i).len,
    ‖(WithLp.toLp 2 fun i ↦ coord i (e i) : EuclideanSpace ℝ (Fin n))‖ + radius ≤ 1

namespace GridDiscs

variable {n : ℕ}

/-- The centre of the disc at a tuple of edges. -/
noncomputable def centre (X : GridDiscs n) (β : Fin (∏ i, (X.index i).len)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ X.coord i (finPiFinEquiv.symm β i)

theorem two_radius_le_dist (X : GridDiscs n) {β β' : Fin (∏ i, (X.index i).len)} (h : β ≠ β') :
    2 * X.radius ≤ dist (X.centre β) (X.centre β') := by
  obtain ⟨i, hi⟩ : ∃ i, finPiFinEquiv.symm β i ≠ finPiFinEquiv.symm β' i := by
    by_contra hc
    push Not at hc
    exact h (finPiFinEquiv.symm.injective (funext hc))
  have hd : 2 * X.radius ≤ |X.coord i (finPiFinEquiv.symm β i) -
      X.coord i (finPiFinEquiv.symm β' i)| := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [abs_sub_comm]
      exact le_trans (by linarith [X.spaced i _ _ hlt]) (le_abs_self _)
    · exact le_trans (by linarith [X.spaced i _ _ hgt]) (le_abs_self _)
  rw [dist_eq_norm]
  exact hd.trans (by simpa [centre, Real.norm_eq_abs] using
    PiLp.norm_apply_le (X.centre β - X.centre β') i)

/-- A map of grids from `X` to `Y` is a map of multi-simplices carrying each disc of `X` which
has a target into that disc of `Y`. -/
def Nests (X Y : GridDiscs n) (θ : Y.index ⟶ X.index) : Prop :=
  ∀ β γ, (SegalGamma.ofSimplicesHom θ).toFun β = some γ →
    dist (X.centre β) (Y.centre γ) + X.radius ≤ Y.radius

theorem nests_id (X : GridDiscs n) : Nests X X (𝟙 X.index) := fun β γ h ↦ by
  have hid : SegalGamma.ofSimplicesHom (𝟙 X.index) = 𝟙 _ :=
    (SegalGamma.ofSimplices n).map_id (op X.index)
  rw [hid] at h
  obtain rfl : β = γ := Option.some.inj h
  simp

theorem Nests.comp {X Y Z : GridDiscs n} {θ : Y.index ⟶ X.index} {φ : Z.index ⟶ Y.index}
    (h : Nests X Y θ) (h' : Nests Y Z φ) : Nests X Z (φ ≫ θ) := fun β δ hβ ↦ by
  have hc : SegalGamma.ofSimplicesHom (φ ≫ θ) =
      SegalGamma.ofSimplicesHom θ ≫ SegalGamma.ofSimplicesHom φ :=
    (SegalGamma.ofSimplices n).map_comp θ.op φ.op
  rw [hc] at hβ
  obtain ⟨γ, hγ, hδ⟩ := Option.bind_eq_some_iff.1 hβ
  linarith [dist_triangle (X.centre β) (Y.centre γ) (Z.centre δ), h β γ hγ, h' γ δ hδ]

instance : Category (GridDiscs n) where
  Hom X Y := {θ : Y.index ⟶ X.index // Nests X Y θ}
  id X := ⟨𝟙 _, nests_id X⟩
  comp f g := ⟨g.1 ≫ f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.comp_id f.1)
  comp_id f := Subtype.ext (Category.id_comp f.1)
  assoc f g h := Subtype.ext (Category.assoc h.1 g.1 f.1).symm

/-- The multi-simplex of a grid, functorially.

-/
def toBase (n : ℕ) : GridDiscs n ⥤ (MultiSimplex n)ᵒᵖ where
  obj X := op X.index
  map f := f.1.op

/-- The rectilinear embeddings of a nesting, constant over the simplex. -/
noncomputable def family {X Y : GridDiscs n} (f : X ⟶ Y) (l : ℕ) :
    RectilinearFamily n (SegalGamma.mk (∏ i, (X.index i).len))
      (SegalGamma.mk (∏ i, (Y.index i).len)) l where
  map := SegalGamma.ofSimplicesHom f.1
  centre β := ContinuousMap.const _ (((SegalGamma.ofSimplicesHom f.1).toFun β).elim 0
    fun γ ↦ Y.radius⁻¹ • (X.centre β - Y.centre γ))
  radius β := ContinuousMap.const _ (((SegalGamma.ofSimplicesHom f.1).toFun β).elim 1
    fun _ ↦ if n = 0 then 1 else X.radius / Y.radius)
  radius_pos β s := by
    rcases (SegalGamma.ofSimplicesHom f.1).toFun β with - | γ
    · simp
    · by_cases hn : n = 0 <;> simp [hn, div_pos X.radius_pos Y.radius_pos]
  inside β s h := by
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
    by_cases hn : n = 0
    · subst hn
      simp [hγ, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ 0]
    have := f.2 β γ hγ
    rw [dist_eq_norm] at this
    simp only [hγ, hn, if_false, Option.elim_some, ContinuousMap.const_apply, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos Y.radius_pos]
    rw [inv_mul_eq_div, ← add_div, div_le_one Y.radius_pos]
    exact this
  separated β β' s hne h heq := by
    have hn : n ≠ 0 := by
      rintro rfl
      exact hne (finPiFinEquiv.symm.injective (Subsingleton.elim _ _))
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
    have hγ' := heq.symm.trans hγ
    simp only [hγ, hγ', hn, if_false, Option.elim_some, ContinuousMap.const_apply, dist_smul₀, norm_inv,
      Real.norm_eq_abs, abs_of_pos Y.radius_pos, dist_sub_right]
    rw [inv_mul_eq_div, ← add_div, div_le_div_iff_of_pos_right Y.radius_pos]
    linarith [X.two_radius_le_dist hne]
  centre_of_none β h := by rw [h]; rfl
  radius_of_none β h := by rw [h]; rfl
  radius_of_dim_zero h β := by
    rcases (SegalGamma.ofSimplicesHom f.1).toFun β with - | γ
    · rfl
    · simp [h]

/-- Grids of discs inside little discs: each grid goes to its finite pointed set of discs and a
nesting to the rectilinear embeddings it gives.

-/
noncomputable def toLittleDiscs (n : ℕ) : CoherentInclusion (LittleDiscs n) (GridDiscs n) where
  obj X := LittleDiscs.of (SegalGamma.mk (∏ i, (X.index i).len))
  map f L := family f L.unop.len
  map_restrict _ _ _ _ := rfl
  map_id X L := by
    have hid : SegalGamma.ofSimplicesHom (𝟙 X : X ⟶ X).1 = 𝟙 _ :=
      (SegalGamma.ofSimplices n).map_id (op X.index)
    refine RectilinearFamily.ext hid (funext fun β ↦ ?_) (funext fun β ↦ ?_)
    · show ContinuousMap.const _ _ = ContinuousMap.const _ _
      rw [hid]
      simp [CategoryStruct.id]
    · show ContinuousMap.const _ _ = ContinuousMap.const _ _
      rw [hid]
      simp [CategoryStruct.id, X.radius_pos.ne']
  map_comp {X Y Z} f g L := by
    have hc : SegalGamma.ofSimplicesHom (f ≫ g).1 =
        SegalGamma.ofSimplicesHom f.1 ≫ SegalGamma.ofSimplicesHom g.1 :=
      (SegalGamma.ofSimplices n).map_comp f.1.op g.1.op
    have hb : ∀ β, (SegalGamma.ofSimplicesHom (f ≫ g).1).toFun β =
        ((SegalGamma.ofSimplicesHom f.1).toFun β).bind (SegalGamma.ofSimplicesHom g.1).toFun :=
      fun β ↦ by rw [hc]; rfl
    refine RectilinearFamily.ext hc (funext fun β ↦ ?_) (funext fun β ↦ ?_)
    · show ContinuousMap.const _ _ = RectilinearFamily.compCentre (family f _) (family g _) β
      unfold RectilinearFamily.compCentre
      rw [hb]
      rcases hf : (SegalGamma.ofSimplicesHom f.1).toFun β with - | γ
      · simp [family, hf]
      rcases hg : (SegalGamma.ofSimplicesHom g.1).toFun γ with - | δ
      · simp [family, hf, hg]
      ext1 s
      by_cases hn : n = 0
      · subst hn
        exact Subsingleton.elim _ _
      simp [family, hf, hg, hn, smul_sub, smul_smul]
      field_simp [Y.radius_pos.ne', Z.radius_pos.ne']
      abel
    · show ContinuousMap.const _ _ = RectilinearFamily.compRadius (family f _) (family g _) β
      unfold RectilinearFamily.compRadius
      rw [hb]
      rcases hf : (SegalGamma.ofSimplicesHom f.1).toFun β with - | γ
      · simp [family, hf]
      rcases hg : (SegalGamma.ofSimplicesHom g.1).toFun γ with - | δ
      · simp [family, hf, hg]
      ext1 s
      by_cases hn : n = 0
      · simp [family, hf, hg, hn]
      simp [family, hf, hg, hn]
      field_simp [Y.radius_pos.ne', Z.radius_pos.ne']

end GridDiscs

end Canon
