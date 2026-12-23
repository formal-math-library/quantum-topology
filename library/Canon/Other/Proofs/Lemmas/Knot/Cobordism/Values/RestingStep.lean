import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventlessMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableKinds
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableMorse
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.StableValue
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut

/-!
# A step over one disc has a stable value in a column theory

Where the slices rest outside the disc of a column that stays elementary under small shifts, a
morphism of a pair of cuts of the degree of the column is a stable value, as a nearby surface
with the same slices at the two times has that pair of cuts with another motion. An isotopy of the
plane has the morphism of its relabelling as stable value, if it is one of every pair of cuts over
a disc that the surface misses which moves crossings and free circles as the relabelling does.

## Main results

* `LinkCobordism.ColumnTheory.IsLawful.isStableValue_of_resting`, and its cases for isotopy
  windows and Morse windows;
* `LinkCobordism.ColumnTheory.isStableValue_of_planar`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkCobordism.ColumnTheory

open CategoryTheory LinkHomology

variable {C : Type*} [Category C] {Θ : ColumnTheory C}

namespace IsLawful

variable (hΘ : Θ.IsLawful) {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {φ : Θ.obj X ⟶ Θ.obj Y}
  (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a X.link) (hL' : T.IsSliceAt b Y.link)
  (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
    ((x, t) ∈ T.carrier ↔ x ∈ X.link.image))

include hΘ hcol hL hL' hrest

/-- A morphism of a resting column that stays elementary, of its degree, is a stable value. -/
theorem isStableValue_of_resting {d : ℤ}
    (hstable : ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → S.IsElementaryColumn c r a b d)
    (hφ : Θ.IsColumnMap K d φ) : Θ.IsStableValue T a X b Y φ := by
  obtain ⟨ε₁, hε₁, helem⟩ := hstable
  obtain ⟨ε₂, hε₂, hnear⟩ := K.exists_nearby_motion hcol hrest
  refine ⟨{a, b}, min (min ε₁ ε₂) (1 / 2), lt_min (lt_min hε₁ hε₂) one_half_pos, fun t ht => ?_,
    fun w G hw hG hfix _ => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [⟨left_mem_Icc.2 hcol.lt.le, hcol.generic_start⟩,
      ⟨right_mem_Icc.2 hcol.lt.le, hcol.generic_end⟩]
  have hhalf : min (min ε₁ ε₂) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hGa : G.IsSliceAt a X.link := hG.isSliceAt hw hhalf (hfix a (by simp)) hL
  have hGb : G.IsSliceAt b Y.link := hG.isSliceAt hw hhalf (hfix b (by simp)) hL'
  have hends : ∀ t ∈ ({a, b} : Set ℝ), ∀ z,
      (z, t) ∈ G.carrier ↔ (z, t) ∈ T.carrier := by
    rintro t (rfl | rfl) z
    · exact Set.ext_iff.1 (hGa.1.trans hL.1.symm) z
    · exact Set.ext_iff.1 (hGb.1.trans hL'.1.symm) z
  obtain ⟨-, M, h₁, h₂, h₃⟩ := hnear w
    (hw.mono ((min_le_left _ _).trans (min_le_right _ _))) G hG.carrier_eq hends
  have hval := (HasValueWithin.refl (Θ := Θ) (T := G) (P := fun _ _ _ _ => True) hGa).step
    (helem w (hw.mono ((min_le_left _ _).trans (min_le_left _ _))) G hG.carrier_eq)
    trivial hGb (K.withMotion M h₁ h₂ h₃) (hΘ.withMotion M h₁ h₂ h₃ hφ)
  rw [Category.id_comp] at hval
  exact hval

/-- A morphism of degree zero of a resting isotopy window is a stable value. -/
theorem isStableValue_of_isotopyWindow (h : T.IsIsotopyWindow c r a b)
    (hφ : Θ.IsColumnMap K 0 φ) : Θ.IsStableValue T a X b Y φ := by
  obtain ⟨ε₁, hε₁, hwin⟩ := h.exists_stable
  obtain ⟨ε₂, hε₂, hcol'⟩ := hcol.exists_stable
  exact hΘ.isStableValue_of_resting hcol hL hL' hrest ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw S hS =>
    { toIsColumn := hcol' w (hw.mono (min_le_right _ _)) S hS
      kind := .inl ⟨rfl, hwin w (hw.mono (min_le_left _ _)) S hS a b hcol.subset
        (by simpa using hε₁.le) (by simpa using hε₁.le) id id⟩ }⟩ hφ

/-- A morphism of a resting Morse window, of degree one at an extremum of the time and minus one
at a saddle, is a stable value. -/
theorem isStableValue_of_morseWindow (h : T.IsMorseWindow c r a b) {d : ℤ}
    (hd : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p)
    (hφ : Θ.IsColumnMap K d φ) : Θ.IsStableValue T a X b Y φ :=
  hΘ.isStableValue_of_resting hcol hL hL' hrest (h.exists_stable_column hcol hd) hφ

end IsLawful

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {V : D.Drawing L} {V' : D'.Drawing L'} {M : D.Relabelling D'}

/-- An isotopy of the plane has a morphism as stable value, if that is a morphism of degree zero
of every pair of cuts over a missed disc whose motion moves crossings and free circles as the
relabelling does. -/
theorem isStableValue_of_planar (h : T.IsPlanarIsotopyPiece a b V V' M) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    {φ : Θ.obj ⟨L, D, V⟩ ⟶ Θ.obj ⟨L', D', V'⟩}
    (hφ : ∀ (G : LinkCobordism L₀ L₁) {c : ℝ × ℝ} {r : ℝ}
      (K : G.ColumnCut c r a b V V'), G.IsColumn c r a b → G.IsSliceAt a L → G.IsSliceAt b L' →
      (∀ τ ∈ Icc a b, G.IsGenericOver τ univ) →
      (∀ p ∈ G.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc c r) →
      (∀ x, V'.crossingPoint (M.crossing x) = K.motion.planeMap (V.crossingPoint x)) →
      (∀ z, V'.circleSet (M.circle z) = K.motion.spaceMap '' V.circleSet z) →
        Θ.IsColumnMap (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) K 0 φ) :
    Θ.IsStableValue T a ⟨L, D, V⟩ b ⟨L', D', V'⟩ φ := by
  obtain ⟨c, r, hcol, hout⟩ := h.exists_column hab hsub
  obtain ⟨K₀⟩ := hcol.exists_columnCut hL hL' V V'
  have hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ := fun _ hτ => h.isGenericOver hτ
  obtain ⟨ε₁, hε₁, hcol'⟩ := hcol.exists_stable
  obtain ⟨ε₂, hε₂, hgen'⟩ := exists_stable_generic_Icc hgen
  obtain ⟨ε₃, hε₃, hplane⟩ := K₀.motion.exists_planeMap_eq_of_generic hab.le hL hL' hgen V
  choose e he hcomp using K₀.motion.exists_image_range_eq_of_generic hab hL hL' hgen
  obtain ⟨ε₄, hε₄, hmiss⟩ := exists_stable_missed (T := T) (a := a) (b := b) fun p hp _ => hout p hp
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ 1 / 2 ∧ ∀ i, ε ≤ e i :=
    have hle : ∀ {x : ℝ}, 0 < x → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ x := fun hx =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hx)
    (hle hε₁).and ((hle hε₂).and ((hle hε₃).and ((hle hε₄).and
      ((hle one_half_pos).and (eventually_all.2 fun i => hle (he i))))))
  obtain ⟨ε, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨{a, b}, ε, hε, fun t ht => ?_, fun w G hw hG hfix _ => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [⟨left_mem_Icc.2 hab.le, hgen _ (left_mem_Icc.2 hab.le)⟩,
      ⟨right_mem_Icc.2 hab.le, hgen _ (right_mem_Icc.2 hab.le)⟩]
  have hGa : G.IsSliceAt a L := hG.isSliceAt hw h₅ (hfix a (by simp)) hL
  have hGb : G.IsSliceAt b L' := hG.isSliceAt hw h₅ (hfix b (by simp)) hL'
  have hGgen := hgen' w (hw.mono h₂) G hG.carrier_eq
  have hGcol := hcol' w (hw.mono h₁) G hG.carrier_eq
  have hGout := hmiss w (hw.mono h₄) G hG.carrier_eq
  obtain ⟨K⟩ := hGcol.exists_columnCut hGa hGb V V'
  have hval := (HasValueWithin.refl (Θ := Θ) (T := G) (P := fun _ _ _ _ => True)
    (X := ⟨L, D, V⟩) hGa).step (Z := ⟨L', D', V'⟩)
    (isElementaryColumn_of_missed hGcol hGout) trivial hGb K
    (hφ G K hGcol hGa hGb hGgen hGout
      (fun x => (h.crossingPoint_eq K₀.motion hL hgen x).trans
        (hplane w (hw.mono h₃) G hG.carrier_eq hGa hGb hGgen K.motion x).symm)
      (fun z => (h.circleSet_eq K₀.motion hL hL' hgen z).trans
        (hcomp (V.freeCircle z).1 w (hw.mono (h₆ _)) G hG.carrier_eq hGa hGb hGgen K.motion).symm))
  rw [Category.id_comp] at hval
  exact hval

end Canon.LinkCobordism.ColumnTheory

end
