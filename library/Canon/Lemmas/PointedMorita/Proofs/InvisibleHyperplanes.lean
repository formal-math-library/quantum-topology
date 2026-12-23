import Canon.Lemmas.PointedMorita.Proofs.FlagSpaces

/-!
# Hyperplanes that an algebra does not see

Let a factorization algebra on `ℝⁿ` be constructible for some hyperplanes perpendicular to the axes,
only one of which is perpendicular to the axis `d`.  If the value of the algebra on a box that meets
this hyperplane is always that on either half of the box, then the algebra is constructible for the
other hyperplanes.

## Main results

* `FactorizationHomology.Stratification.Inverts.of_two_of_six`: the inclusions of boxes that go to
  equivalences have the property "two out of six".
* `FactorizationHomology.Stratification.IsConstructible.of_halves`
-/

universe u v

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat TopologicalSpace Set

noncomputable section

namespace InfinityCat

/-- The equivalences of an infinity-category have the property "two out of six". -/
theorem isInvertibleEdge_app_of_two_of_six {A : Type u} [Category.{v} A] {E : SSet.{max u v}}
    [Quasicategory E] (G : nerve A ⟶ E) {a b c d : A} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (hfg : E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ (f ≫ g))))
    (hgh : E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ (g ≫ h)))) :
    E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ f)) := by
  let k {x y : A} (l : x ⟶ y) :=
    Truncated.HomotopyCategory.homMk ((nerve.edgeMk l).map G).toTruncated
  have comp {x y z : A} (l : x ⟶ y) (l' : y ⟶ z) : k l ≫ k l' = k (l ≫ l') :=
    Truncated.HomotopyCategory.homMk_comp_homMk
      ((((nerve.nonempty_compStruct_iff _ _ _).2 (rfl : l ≫ l' = l ≫ l')).some).map G).toTruncated
  have h₁ : IsIso (k f ≫ k g) := comp f g ▸ (SSet.isInvertibleEdge_iff_isIso_homMk _).1 hfg
  have h₂ : IsIso (k g ≫ k h) := comp g h ▸ (SSet.isInvertibleEdge_iff_isIso_homMk _).1 hgh
  have := mono_of_mono (k g) (k h)
  have : IsSplitEpi (k g) := ⟨⟨⟨inv (k f ≫ k g) ≫ k f, by simp⟩⟩⟩
  have := isIso_of_mono_of_isSplitEpi (k g)
  exact (SSet.isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk f).map G)).2
    (IsIso.of_isIso_comp_right (k f) (k g))

end InfinityCat

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {X X₀ : Stratification n m} {r : SegalGamma} {𝒯 : Set (Set (Fin n))}
  {C : SymmetricMonoidalInfinityCategory.{u}} {A B : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total}
  {s : Set (Fin r)} {a b c c' : RnBox n} {d : Fin n} {p : ℝ}

/-- Of three inclusions of boxes the first goes to an equivalence if both composites of neighbours
do. -/
theorem Inverts.of_two_of_six (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ c') (h₁ : Inverts A s a c)
    (h₂ : Inverts A s b c') : Inverts A s a b := fun h =>
  isInvertibleEdge_app_of_two_of_six A
    (g := OpenFam.single.map (homOfLE ((copies s).monotone (RnBox.openSet_mono hbc))))
    (h := OpenFam.single.map (homOfLE ((copies s).monotone (RnBox.openSet_mono hcd))))
    (by rw [← Functor.map_comp]; exact h₁ (hab.trans hbc))
    (by rw [← Functor.map_comp]; exact h₂ (hbc.trans hcd))

/-- Boxes that do not meet the hyperplane perpendicular to the axis `d` meet the same flats if they
do so without this hyperplane. -/
theorem MeetSameFlats.of_notMem (hab : X₀.MeetSameFlats 𝒯 a.openSet.{u} b.openSet)
    (hd : range (X.cut d) ⊆ {p}) (he : ∀ e ≠ d, range (X.cut e) ⊆ range (X₀.cut e))
    {a' b' : RnBox n} (ha : ∀ e ≠ d, a'.lo e = a.lo e ∧ a'.hi e = a.hi e)
    (hb : ∀ e ≠ d, b'.lo e = b.lo e ∧ b'.hi e = b.hi e) (ha' : p ∉ Ioo (a'.lo d) (a'.hi d))
    (hb' : p ∉ Ioo (b'.lo d) (b'.hi d)) : X.MeetSameFlats 𝒯 a'.openSet.{u} b'.openSet := by
  rw [meetSameFlats_openSet_iff] at hab ⊢
  intro T hT x hx
  by_cases hdT : d ∈ T
  · have hp : x d = p := hd (hx d hdT)
    exact iff_of_false (fun h => ha' (hp ▸ h d hdT)) fun h => hb' (hp ▸ h d hdT)
  · have hne {e} (h : e ∈ T) : e ≠ d := fun h' => hdT (h' ▸ h)
    refine Iff.trans (forall₂_congr fun e h => ?_) ((hab T hT x fun e h => he e (hne h)
      (hx e h)).trans (forall₂_congr fun e h => ?_))
    · rw [(ha e (hne h)).1, (ha e (hne h)).2]
    · rw [(hb e (hne h)).1, (hb e (hne h)).2]

/-- The box `c` with the side `(x, y)` in the direction `d` has the other sides of `c`. -/
theorem withSide_of_ne {x y : ℝ} (h : x < y) : ∀ e ≠ d, (c.withSide d h).lo e = c.lo e ∧
    (c.withSide d h).hi e = c.hi e := fun e he => by
  simp [RnBox.withSide, he]

theorem withSide_self {x y : ℝ} (h : x < y) :
    (c.withSide d h).lo d = x ∧ (c.withSide d h).hi d = y := by
  simp [RnBox.withSide]

theorem withSide_le_withSide {x y x' y' : ℝ} (h : x < y) (h' : x' < y') (hbc : b ≤ c)
    (hx : x' ≤ x) (hy : y ≤ y') : b.withSide d h ≤ c.withSide d h' := fun e => by
  rcases eq_or_ne e d with rfl | he
  · rw [(withSide_self h).1, (withSide_self h).2, (withSide_self h').1, (withSide_self h').2]
    exact ⟨hx, hy⟩
  · rw [(withSide_of_ne h e he).1, (withSide_of_ne h e he).2, (withSide_of_ne h' e he).1,
      (withSide_of_ne h' e he).2]
    exact hbc e

theorem withSide_le {x y : ℝ} (h : x < y) (hx : c.lo d ≤ x) (hy : y ≤ c.hi d) :
    c.withSide d h ≤ c := fun e => by
  rcases eq_or_ne e d with rfl | he
  · rw [(withSide_self h).1, (withSide_self h).2]
    exact ⟨hx, hy⟩
  · rw [(withSide_of_ne h e he).1, (withSide_of_ne h e he).2]
    exact ⟨le_rfl, le_rfl⟩

theorem withSide_lo_hi (c : RnBox n) (d : Fin n) : c.withSide d (c.lo_lt_hi d) = c :=
  (withSide_le _ le_rfl le_rfl).antisymm fun e => by
    rcases eq_or_ne e d with rfl | he
    · rw [(withSide_self _).1, (withSide_self _).2]
      exact ⟨le_rfl, le_rfl⟩
    · rw [(withSide_of_ne _ e he).1, (withSide_of_ne _ e he).2]
      exact ⟨le_rfl, le_rfl⟩

/-- **A factorization algebra does not see a hyperplane** if its value on every box that meets the
hyperplane is that on each of the two halves of the box. -/
theorem IsConstructible.of_halves (hB : X.IsConstructible 𝒯 C B) (hd : range (X.cut d) ⊆ {p})
    (h₀ : ∀ e ≠ d, range (X.cut e) ⊆ range (X₀.cut e))
    (h : ∀ (s : Set (Fin r)) (c : RnBox n) {x y : ℝ} (hx : x < p) (hy : p < y),
      Inverts B s (c.withSide d hx) (c.withSide d (hx.trans hy)) ∧
        Inverts B s (c.withSide d hy) (c.withSide d (hx.trans hy))) : X₀.IsConstructible 𝒯 C B := by
  refine isConstructible_iff.2 ⟨hB.1, fun s a b hab hle => ?_⟩
  have hB' := (isConstructible_iff.1 hB).2
  have halves (c : RnBox n) (hx : c.lo d < p) (hy : p < c.hi d) :
      Inverts B s (c.withSide d hx) c ∧ Inverts B s (c.withSide d hy) c := by
    have := h s c hx hy
    rwa [withSide_lo_hi] at this
  by_cases hb : p ∈ Ioo (b.lo d) (b.hi d)
  · have key {x y x' y' : ℝ} (hx : x < y) (hy : x' < y') (h₁ : p ∉ Ioo x y) (h₂ : p ∉ Ioo x' y')
        (ha : Inverts B s (a.withSide d hx) a) (hb : Inverts B s (b.withSide d hy) b)
        (hax : a.lo d ≤ x) (hay : y ≤ a.hi d) (hbx : b.lo d ≤ x') (hby : y' ≤ b.hi d)
        (hxx : x' ≤ x) (hyy : y ≤ y') : Inverts B s a b := by
      have h := withSide_le_withSide (d := d) hx hy hle hxx hyy
      refine ha.of_trans (withSide_le hx hax hay) (Inverts.trans h (withSide_le hy hbx hby)
        (hB' s _ _ (hab.of_notMem hd h₀ (withSide_of_ne hx) (withSide_of_ne hy) ?_ ?_)) hb)
      · rwa [(withSide_self hx).1, (withSide_self hx).2]
      · rwa [(withSide_self hy).1, (withSide_self hy).2]
    have whole : Inverts B s (a.withSide d (a.lo_lt_hi d)) a := by
      rw [withSide_lo_hi]
      exact hB' s _ _ fun _ _ _ _ => Iff.rfl
    rcases lt_or_ge (a.lo d) p with h | h
    · have hbp := (halves b hb.1 hb.2).1
      rcases lt_or_ge p (a.hi d) with h' | h'
      · exact key h hb.1 (fun h => h.2.false) (fun h => h.2.false) (halves a h h').1 hbp le_rfl h'.le
          le_rfl hb.2.le (hle d).1 le_rfl hle
      · exact key (a.lo_lt_hi d) hb.1 (fun h => h.2.not_ge h') (fun h => h.2.false) whole hbp
          le_rfl le_rfl le_rfl hb.2.le (hle d).1 h' hle
    · exact key (a.lo_lt_hi d) hb.2 (fun h' => h'.1.not_ge h) (fun h => h.1.false) whole
        (halves b hb.1 hb.2).2 le_rfl le_rfl hb.1.le le_rfl h (hle d).2 hle
  · exact hB' s a b (hab.of_notMem hd h₀ (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
      (fun h => hb ⟨(hle d).1.trans_lt h.1, h.2.trans_le (hle d).2⟩) hb) hle

end FactorizationHomology.Stratification

end
