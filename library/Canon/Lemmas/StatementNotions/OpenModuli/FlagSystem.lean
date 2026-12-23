/-
The system of oriented families of surfaces with flags of filling systems.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FlaggedFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.GluingComponents
import Canon.Lemmas.StatementNotions.OpenModuli.SmallFamilies

/-!
# The system of families of surfaces with flags of filling systems

## Main definitions

* `StatementNotions.OpenModuli.flagSystem`: the system of oriented families of surfaces with monotone
  families of filling systems.
* `StatementNotions.OpenModuli.orientedSystem`: the system of oriented families of surfaces.
-/

open CategoryTheory ChainFactorization Set
open scoped Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L : Type u} (T : OrientationTheory L)

theorem exists_isIso_turn {T : OrientationTheory L} {α β : OpenClosedBoundary L} {n : ℕ} {P : Type}
    [Preorder P] {x y : FlaggedFamily T α β n P} {d : ℤ}
    (h : ∃ φ, (if Even d then x else x.reverse).IsIso y φ) :
    ∃ φ, x.IsIso (if Even d then y else y.reverse) φ := by
  by_cases hd : Even d
  · rw [if_pos hd] at h ⊢
    exact h
  · rw [if_neg hd] at h ⊢
    have h : ∃ φ, x.reverse.reverse.IsIso y.reverse φ := ⟨_, h.choose_spec.reverse⟩
    rwa [x.reverse_reverse] at h

/-- The classes of families form a small type. -/
theorem FlaggedFamily.small_quotient {T : OrientationTheory L} {α β : OpenClosedBoundary L} {n : ℕ}
    {P : Type} [Preorder P] (s : Setoid (FlaggedFamily T α β n P))
    (hs : ∀ x y, s x y ↔ ∃ φ, FlaggedFamily.IsIso x y φ) : Small.{u} (Quotient s) := by
  refine SurfaceFamily.small_of_isIso (O := fun X => T.Or X ×
    {f : P → Set (ArcClass ((𝓡∂ 2).boundary X.carrier)) // (∀ k, X.IsFilling (f k)) ∧ Monotone f})
    (fun X o => (⟦⟨X, o.1, o.2.1, o.2.2.1, o.2.2.2⟩⟧ : Quotient s)) ?_ ?_
  · rintro ⟨x⟩
    exact ⟨x.surface, ⟨x.orientation, x.flag, x.isFilling_flag, x.monotone_flag⟩, rfl⟩
  · rintro X Y φ h ⟨a, f, hf, hf'⟩
    obtain ⟨b, hb⟩ := T.exists_carries h a
    exact ⟨⟨b, fun k => h.isEmbeddingFamily.arcs '' f k, fun k => h.isFilling (hf k),
      fun k l hkl => image_mono (hf' hkl)⟩, Quotient.sound (s.symm ((hs _ _).2 ⟨φ, h, hb,
        fun _ => rfl⟩))⟩

/-- The system of oriented families of surfaces with flags of filling systems. -/
def flagSystem : GluingSystem (SimplexCategory × Preord.{0}) L where
  Family α β c := FlaggedFamily T α.1 β.1 c.1.len c.2
  iso α β c :=
    { r := fun x y => ∃ φ, FlaggedFamily.IsIso x y φ
      iseqv := ⟨fun x => ⟨_, .refl x⟩, fun ⟨_, h⟩ => h.exists_symm, fun ⟨_, h⟩ ⟨_, h'⟩ =>
        ⟨_, h.trans h'⟩⟩ }
  small α β c := FlaggedFamily.small_quotient _ fun _ _ => .rfl
  pull θ x := x.pull θ.1.toOrderHom θ.2.hom
  reverse := FlaggedFamily.reverse
  degree x := T.degree x.surface
  pull_iso θ _ _ := fun ⟨_, h⟩ => ⟨_, h.pull _ _⟩
  pull_id x := x.exists_isIso_pull_id
  pull_comp θ η x :=
    x.exists_isIso_pull_comp η.1.toOrderHom θ.1.toOrderHom η.2.hom θ.2.hom
  reverse_iso := fun ⟨_, h⟩ => ⟨_, h.reverse⟩
  reverse_reverse x := by
    rw [x.reverse_reverse]
  pull_reverse θ x := by
    rw [x.pull_reverse]
  degree_iso := fun ⟨_, h⟩ => T.degree_isIso h.1
  degree_reverse _ := rfl
  degree_pull θ x := T.degree_comap _ _
  IsComposite x y z := ∃ i j, FlaggedFamily.IsComposite x y z i j
  exists_isComposite := FlaggedFamily.exists_isComposite
  isComposite_iso := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ ⟨_, hx⟩ ⟨_, hy⟩ => h.exists_isIso h' hx hy
  isComposite_pull θ := fun ⟨_, _, h⟩ => ⟨_, _, h.pull _ _⟩
  isComposite_reverse_left := fun ⟨_, _, h⟩ => ⟨_, _, h.reverse_left⟩
  isComposite_reverse_right := fun ⟨_, _, h⟩ => ⟨_, _, h.reverse_right⟩
  degree_isComposite {_ _ _ _ x y _} := fun ⟨_, _, h⟩ =>
    T.degree_isComposite h.1 x.orientation y.orientation
  IsUnion x y z := ∃ i j, FlaggedFamily.IsUnion x y z i j
  exists_isUnion := FlaggedFamily.exists_isUnion
  isUnion_iso := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ ⟨_, hx⟩ ⟨_, hy⟩ => h.exists_isIso h' hx hy
  isUnion_pull θ := fun ⟨_, _, h⟩ => ⟨_, _, h.pull _ _⟩
  isUnion_reverse_left := fun ⟨_, _, h⟩ => ⟨_, _, h.reverse_left⟩
  isUnion_reverse_right := fun ⟨_, _, h⟩ => ⟨_, _, h.reverse_right⟩
  degree_isUnion {_ _ _ _ _ x y _} := fun ⟨_, _, h⟩ =>
    T.degree_isUnion h.1 x.orientation y.orientation
  IsStrip := FlaggedFamily.IsStrip
  exists_isStrip {α _} c e := FlaggedFamily.exists_isStrip T _ c.1.len e α.2
  isStrip_iso := FlaggedFamily.IsStrip.exists_isIso
  isStrip_pull θ := fun h => h.pull _ _
  degree_isStrip := fun h => T.degree_isStrip h.1
  isComposite_assoc := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ ⟨_, _, h''⟩ => h.assoc h'' h'
  isComposite_strip := FlaggedFamily.exists_isComposite_strip
  strip_isComposite := FlaggedFamily.exists_strip_isComposite
  isStrip_trans := fun hx hy ⟨_, _, h⟩ => hx.trans hy h
  isStrip_union := fun hx hy ⟨_, _, h⟩ => h.isStrip hx hy
  interchange := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ ⟨_, _, hs⟩ ⟨_, _, hv⟩ ⟨_, _, hw⟩ ⟨_, _, ht⟩ => by
    obtain ⟨_, _, h⟩ := h.interchange h' hs hv hw
    exact exists_isIso_turn (h.exists_isIso ht (.refl _) (.refl _))
  isUnion_assoc := fun ⟨_, _, h⟩ ⟨_, _, hv⟩ ha ⟨_, _, ht⟩ ⟨_, _, hw⟩ ⟨_, _, hq⟩ hb ⟨_, _, ht'⟩ => by
    obtain ⟨_, _, h⟩ := h.assoc hv ha ht hw hq hb
    exact h.exists_isIso ht' (.refl _) (.refl _)
  isUnion_swap := fun ⟨_, _, h⟩ ha ⟨_, _, ht⟩ ⟨_, _, hq⟩ hb ⟨_, _, ht'⟩ => by
    obtain ⟨_, _, h⟩ := h.swap ha ht hq hb
    exact exists_isIso_turn (h.exists_isIso ht' (.refl _) (.refl _))
  isUnion_empty := fun ho ⟨_, _, h⟩ ha ⟨_, _, ht⟩ hb ⟨_, _, ht'⟩ => by
    obtain ⟨_, _, h⟩ := h.empty ho ha ht hb
    exact h.exists_isIso ht' (.refl _) (.refl _)

/-- An oriented family as one with an empty flag. -/
def FlaggedFamily.ofPair {T : OrientationTheory L} {α β : OpenClosedBoundary L} {n : ℕ}
    (x : Σ X : SurfaceFamily α β n, T.Or X) : FlaggedFamily T α β n Empty :=
  ⟨x.1, x.2, Empty.elim, fun k => k.elim, fun k => k.elim⟩

theorem FlaggedFamily.eq_ofPair {T : OrientationTheory L} {α β : OpenClosedBoundary L} {n : ℕ}
    (x : FlaggedFamily T α β n Empty) : x = ofPair ⟨x.surface, x.orientation⟩ := by
  obtain ⟨X, a, f, h, h'⟩ := x
  obtain rfl : f = Empty.elim := funext fun k => k.elim
  rfl

/-- The system of oriented families of surfaces. -/
def orientedSystem : GluingSystem SimplexCategory L :=
  ((flagSystem T).restrict ((𝟭 _).prod' ((Functor.const _).obj (.of Empty)))).comap
    (F := fun α β c => Σ X : SurfaceFamily α.1 β.1 c.len, T.Or X)
    (fun x => FlaggedFamily.ofPair x)
    (iso := fun α β c =>
      { r := fun x y => ∃ φ, SurfaceFamily.IsIso x.1 y.1 φ ∧ T.Carries φ x.2 y.2
        iseqv := ⟨fun x => ⟨_, .refl _, T.carries_refl _⟩, fun ⟨_, h, ho⟩ =>
          let ⟨_, h', e, _⟩ := h.exists_symm
          ⟨_, h', T.carries_symm h h' e ho⟩, fun ⟨_, h, ho⟩ ⟨_, h', ho'⟩ =>
          ⟨_, h.trans h', T.carries_trans h h' ho ho'⟩⟩ })
    (exists_congr fun φ => ⟨fun h => ⟨h.1, h.2, fun k => k.elim⟩, fun ⟨h, ho, _⟩ => ⟨h, ho⟩⟩)
    (pull := fun θ x => ⟨x.1.comap θ.toOrderHom, T.comap θ.toOrderHom x.2⟩)
    (fun θ x => (FlaggedFamily.eq_ofPair
      ((FlaggedFamily.ofPair x).pull θ.toOrderHom (OrderHom.id (α := Empty)))).symm)
    (reverse := fun x => ⟨x.1, T.neg x.2⟩)
    (fun x => rfl)
    (IsComposite := fun x y z => ∃ i j, SurfaceFamily.IsComposite x.1 y.1 z.1 i j ∧
      T.Glues i j x.2 y.2 z.2)
    (exists_congr fun i => exists_congr fun j =>
      ⟨fun h => ⟨h.1, h.2, fun k => k.elim⟩, fun ⟨h, ho, _⟩ => ⟨h, ho⟩⟩)
    (fun x y => by
      obtain ⟨Z, i, j, h⟩ := SurfaceFamily.exists_isComposite x.1 y.1
      obtain ⟨c, hc⟩ := T.exists_glues h x.2 y.2
      exact ⟨⟨Z, c⟩, i, j, h, hc⟩)
    (IsUnion := fun x y z => ∃ i j, SurfaceFamily.IsUnion x.1 y.1 z.1 i j ∧
      T.Glues j i y.2 x.2 z.2)
    (exists_congr fun i => exists_congr fun j =>
      ⟨fun h => ⟨h.1, h.2, fun k => k.elim⟩, fun ⟨h, ho, _⟩ => ⟨h, ho⟩⟩)
    (fun x y => by
      obtain ⟨Z, i, j, h⟩ := SurfaceFamily.exists_isUnion x.1 y.1
      obtain ⟨c, hc⟩ := T.exists_glues_union h x.2 y.2
      exact ⟨⟨Z, c⟩, i, j, h, hc⟩)
    (IsStrip := fun e x => ∃ h : SurfaceFamily.IsStrip e x.1, x.2 = T.one h)
    .rfl
    (fun {α β} c e => by
      obtain ⟨X, h⟩ := SurfaceFamily.exists_isStrip c.len e α.2
      exact ⟨⟨X, T.one h⟩, h, rfl⟩)

end StatementNotions.OpenModuli
