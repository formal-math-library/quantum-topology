/-
A curve of a middle level that misses a pair goes about a core: the descent, assembled.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Chart
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Euler
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly

/-!
# The descent on the discs of a middle level

Blocks carried by an isotopy onto a surface with its two sides give there two kinds of discs: one
of the bottom side that misses the bottom core and does not separate, and one of the top side
that parts the other two cores. Against a given pair of discs of the two sides the number of
crossings of the bottom circle drops when the bottom is moved to a core of unit residue, so it
comes down to disjoint circles. Then a curve that misses the pair, essential and a proper power
on both sides, goes onto a torus about a core. The descent runs on blocks against which the pair
is crossed unless some residue is no unit: if all are units, blocks turned upside down will do.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelBlocks`: blocks on a surface with sides, up to isotopy.
* `Manifold3.SeifertIsotopy.LevelBlocks.IsBottomDisc`,
  `Manifold3.SeifertIsotopy.LevelBlocks.IsDividingDisc`: the two kinds of discs.
* `Manifold3.SeifertIsotopy.LevelBlocks.IsModelFrame`: a frame carried from the standard one.
* `Manifold3.SeifertIsotopy.LevelBlocks.IsFramed`: two discs with a frame of the level.
* `Manifold3.SeifertIsotopy.LevelBlocks.LiesAboutCore`: a set goes by an isotopy onto a round
  torus about a core.
* `Manifold3.SeifertIsotopy.LevelBlocks.IsReady`: what the induction keeps of the blocks.
* `Manifold3.SeifertIsotopy.IsPairCurve`: a curve that misses a pair.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.liesAboutCore_of_inputs`: the induction.
* `Manifold3.SeifertIsotopy.exists_isotopic_subset_torus_of_pair`: the form used in the small case.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Blocks with a sweep, and an isotopy that carries a middle level with its lower and its upper
side onto `L`, `A` and `A'`. -/
structure LevelBlocks (o : Manifold.Orientation (𝓡 3) M) (L A A' : Set M) where
  /-- First row of the gluing. -/
  α : Fin 3 → ℤ
  /-- The multiplicities. -/
  β : Fin 3 → ℤ
  /-- Second row of the gluing. -/
  a : Fin 3 → ℤ
  /-- The residues. -/
  b : Fin 3 → ℤ
  /-- The blocks. -/
  blocks : SeifertBlocks o α β a b
  /-- The parameter of the height. -/
  ε : ℝ
  /-- The value of the level. -/
  t : ℝ
  /-- The end of the isotopy. -/
  map : M ≃ₜ M
  /-- The fibres of the cores are exceptional. -/
  two_le : ∀ j, 2 ≤ β j
  /-- The height is a sweep. -/
  isSweep : blocks.IsSweep ε
  /-- The parameter is small. -/
  small : ε ≤ 1 / 8 ∧ IsSaddleProfile (SeifertBlocks.Sweep.profile ε)
  /-- The level is between the saddles. -/
  mem : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε)
  /-- The map is isotopic to the identity. -/
  isotopic : Homeomorph.IsotopicThrough ⊤ map 1
  /-- The level goes to `L`. -/
  image_level : map '' (blocks.height ε ⁻¹' {t}) = L
  /-- The lower side goes to `A`. -/
  image_bottom : map '' (blocks.height ε ⁻¹' Iic t) = A
  /-- The upper side goes to `A'`. -/
  image_top : map '' (blocks.height ε ⁻¹' Ici t) = A'

variable {L A A' : Set M}

namespace LevelBlocks

/-- The image of the `j`th core. -/
def core (X : LevelBlocks o L A A') (j : Fin 3) : Set M :=
  X.map '' coreSet X.blocks j

/-- Some isotopy carries `γ` onto a round torus about one of the cores. -/
def LiesAboutCore (X : LevelBlocks o L A A') (γ : Set M) : Prop :=
  ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∃ j r, 0 < r ∧
    h '' γ ⊆ X.map '' (X.blocks.openTorus j '' {c | ‖c.1‖ = r})

/-- An essential disc of the bottom side that misses the bottom core and does not separate. -/
def IsBottomDisc (X : LevelBlocks o L A A') (E : Set M) : Prop :=
  IsSideDisc L A E ∧ Disjoint E (X.core 0) ∧ IsPreconnected (A \ E)

/-- An essential disc of the top side that parts the other two cores. -/
def IsDividingDisc (X : LevelBlocks o L A A') (E : Set M) : Prop :=
  IsSideDisc L A' E ∧ Disjoint E (X.core 1 ∪ X.core 2) ∧
    ∀ C ⊆ A' \ E, IsPreconnected C → Disjoint C (X.core 1) ∨ Disjoint C (X.core 2)

/-- An isotopy carries the chart of the middle level of the blocks onto the chart of the frame. -/
def IsModelFrame (X : LevelBlocks o L A A') {D D' : Set M}
    (Φ : LevelFrame L A A' D D' X.α X.β) : Prop :=
  ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
    k '' (X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}) = L ∧
    k '' (X.blocks.height X.ε ⁻¹' Iic SeifertBlocks.midValue) = A ∧
    k '' (X.blocks.height X.ε ⁻¹' Ici SeifertBlocks.midValue) = A' ∧
    ∀ z ∉ spots, Φ.chart z = k (X.blocks.levelChart X.small.2 z)

/-- A bottom disc and a dividing disc with a frame of the level along them from the model, such
that a compact connected piece of the level off one of them lies about a core. -/
def IsFramed (X : LevelBlocks o L A A') (D D' : Set M) : Prop :=
  X.IsBottomDisc D ∧ X.IsDividingDisc D' ∧
    (∃ Φ : LevelFrame L A A' D D' X.α X.β, X.IsModelFrame Φ) ∧
    ∀ K ⊆ L, IsCompact K → IsPreconnected K → (Disjoint K D ∨ Disjoint K D') → X.LiesAboutCore K

/-- If some residue is a unit, that of the bottom is, and at most one multiplicity is two. -/
def HasUnitBottom (X : LevelBlocks o L A A') : Prop :=
  (∀ j, HasUnitResidue X.β X.b j → HasUnitResidue X.β X.b 0) ∧
    ∀ i j, X.β i = 2 → X.β j = 2 → i = j

/-- The bottom is a unit one where possible, and the pair `E`, `E'` is crossed against the two
kinds of discs, the circle of `E` separating, or else some residue is no unit. -/
def IsReady (X : LevelBlocks o L A A') (E E' : Set M) : Prop :=
  X.HasUnitBottom ∧ (IsVerticalPair L E' E ∨ ∃ j, ¬HasUnitResidue X.β X.b j)

/-- What lies about a core of `X'` lies about one of `X`. -/
def CoresIn (X' X : LevelBlocks o L A A') : Prop :=
  ∀ γ, X'.LiesAboutCore γ → X.LiesAboutCore γ

end LevelBlocks

/-- An essential curve of the level, a proper power on both sides, that misses a pair and passes
its separating circle. -/
def IsPairCurve (L A A' E E' γ : Set M) : Prop :=
  IsPair L A A' E E' ∧ γ ⊆ L ∧ Disjoint (E ∪ E') γ ∧ IsProperPowerCurve A γ ∧
    IsProperPowerCurve A' γ ∧
    (∃ g : C(Circle, M), Injective g ∧ range g = γ ∧ ¬g.Nullhomotopic) ∧
    IsPassable L E γ ∧ IsPassable L E' γ

/-- Upside down, the curve still misses a pair. -/
theorem IsPairCurve.symm {E E' γ : Set M} (h : IsPairCurve L A A' E E' γ) :
    IsPairCurve L A' A E' E γ := by
  obtain ⟨⟨hE, hE', hn, hv⟩, hγ, hd, hA, hA', hg, hp, hp'⟩ := h
  exact ⟨⟨hE', hE, inter_comm E E' ▸ hn, hv.symm⟩, hγ, union_comm E E' ▸ hd, hA', hA, hg, hp', hp⟩

namespace LevelBlocks

/-- **The induction.** Disjoint circles put the curve about a core, the top ones where the circle
of `E'` separates, and otherwise other ready blocks with the same cores have a bottom disc with
fewer crossings. -/
theorem liesAboutCore_of_inputs {E E' γ : Set M}
    (hv : IsVerticalPair L E E' ∨ IsVerticalPair L E' E)
    (hframe : ∀ X : LevelBlocks o L A A', ∃ D F, X.IsFramed D F)
    (hclosed : ∀ (X : LevelBlocks o L A A') (D F : Set M), X.IsReady E E' → X.IsFramed D F →
      Disjoint (D ∩ L) (E ∩ L) → X.LiesAboutCore γ)
    (hclosed' : ∀ (X : LevelBlocks o L A A') (D F : Set M), X.IsReady E E' → X.IsFramed D F →
      IsVerticalPair L E E' → Disjoint (F ∩ L) (E' ∩ L) → X.LiesAboutCore γ)
    (hstep : ∀ (X : LevelBlocks o L A A') (D F : Set M), X.IsReady E E' → X.IsFramed D F →
      (∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X →
        Y.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard) →
      (D ∩ E ∩ L).Nonempty →
      (∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X →
        Y.IsFramed D₁ F₁ → (F₁ ∩ E' ∩ L).Nonempty ∨ IsVerticalPair L E' E) →
      ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
        X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard)
    (X : LevelBlocks o L A A') (hX : X.IsReady E E') : X.LiesAboutCore γ := by
  have hdisj : ∀ D F : Set M, ¬(D ∩ F ∩ L).Nonempty → Disjoint (D ∩ L) (F ∩ L) := fun D F h =>
    disjoint_left.2 fun x hx hx' => h ⟨x, ⟨hx.1, hx'.1⟩, hx.2⟩
  suffices key : ∀ (n : ℕ∞) (X : LevelBlocks o L A A') (D F : Set M), X.IsReady E E' →
      X.IsFramed D F → (D ∩ E ∩ L).encard = n → X.LiesAboutCore γ by
    obtain ⟨D, F, hD⟩ := hframe X
    exact key _ X D F hX hD rfl
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    intro X D F hX hD hn
    by_cases hmin : ∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X →
        Y.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard
    · by_cases hne : (D ∩ E ∩ L).Nonempty
      · by_cases hdiv : ∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' →
            Y.CoresIn X → Y.IsFramed D₁ F₁ → (F₁ ∩ E' ∩ L).Nonempty ∨ IsVerticalPair L E' E
        · obtain ⟨X', D', F', hX', hcores, hD', hlt⟩ := hstep X D F hX hD hmin hne hdiv
          exact hcores _ (ih _ (hn ▸ hlt) X' D' F' hX' hD' rfl)
        · push Not at hdiv
          obtain ⟨Y, D₁, F₁, hY, hcores, h₁, he, hc⟩ := hdiv
          exact hcores _ (hclosed' Y D₁ F₁ hY h₁ (hv.resolve_right hc)
            (hdisj _ _ (not_nonempty_iff_eq_empty.2 he)))
      · exact hclosed X D F hX hD (hdisj _ _ hne)
    · push Not at hmin
      obtain ⟨Y, D₁, F₁, hY, hcores, h₁, hlt⟩ := hmin
      exact hcores _ (ih _ (hn ▸ hlt) Y D₁ F₁ hY h₁ rfl)

end LevelBlocks

variable {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε : ℝ}

/-- **A curve that misses a pair lies about a core**, given frames for every structure, the
disjoint cases, the step, and blocks turned upside down where every residue is a unit. -/
theorem exists_isotopic_subset_torus_of_pair (hs : B.IsSweep ε)
    (hε : ε ≤ 1 / 8 ∧ IsSaddleProfile (SeifertBlocks.Sweep.profile ε))
    (hβ2 : ∀ i, 2 ≤ β i) (hβ3 : ∀ i, i ≠ 0 → 3 ≤ β i)
    (hres : ∀ j, HasUnitResidue β b j → HasUnitResidue β b 0)
    (hframe : ∀ (L A A' : Set M) (X : LevelBlocks o L A A'), ∃ D F, X.IsFramed D F)
    (hflip : ∀ (L A A' : Set M) (X : LevelBlocks o L A A'), X.HasUnitBottom →
      (∀ j, HasUnitResidue X.β X.b j) →
      ∃ Y : LevelBlocks o L A' A, Y.HasUnitBottom ∧ ∀ γ, Y.LiesAboutCore γ → X.LiesAboutCore γ)
    (hclosed : ∀ (L A A' E E' γ : Set M) (X : LevelBlocks o L A A') (D F : Set M),
      IsPairCurve L A A' E E' γ → X.IsReady E E' → X.IsFramed D F →
      Disjoint (D ∩ L) (E ∩ L) → X.LiesAboutCore γ)
    (hclosed' : ∀ (L A A' E E' γ : Set M) (X : LevelBlocks o L A A') (D F : Set M),
      IsPairCurve L A A' E E' γ → X.IsReady E E' → X.IsFramed D F → IsVerticalPair L E E' →
      Disjoint (F ∩ L) (E' ∩ L) → X.LiesAboutCore γ)
    (hstep : ∀ (L A A' E E' γ : Set M) (X : LevelBlocks o L A A') (D F : Set M),
      IsPairCurve L A A' E E' γ → X.IsReady E E' → X.IsFramed D F →
      (∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X →
        Y.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard) →
      (D ∩ E ∩ L).Nonempty →
      (∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X →
        Y.IsFramed D₁ F₁ → (F₁ ∩ E' ∩ L).Nonempty ∨ IsVerticalPair L E' E) →
      ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
        X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard) :
    ∀ t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε), ∀ D D',
      IsPair (B.height ε ⁻¹' {t}) (B.height ε ⁻¹' Iic t) (B.height ε ⁻¹' Ici t) D D' →
      ∀ γ ⊆ B.height ε ⁻¹' {t}, Disjoint (D ∪ D') γ →
        IsPassable (B.height ε ⁻¹' {t}) D γ → IsPassable (B.height ε ⁻¹' {t}) D' γ →
        IsProperPowerCurve (B.height ε ⁻¹' Iic t) γ →
        IsProperPowerCurve (B.height ε ⁻¹' Ici t) γ →
        (∃ g : C(Circle, M), Injective g ∧ range g = γ ∧ ¬g.Nullhomotopic) →
        ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∃ j r, 0 < r ∧
          h '' γ ⊆ B.openTorus j '' {c | ‖c.1‖ = r} := by
  intro t ht D D' hp γ hγ hdisj hD hD' hA hA' hess
  have hid : ((1 : M ≃ₜ M) : M → M) = id := rfl
  let X : LevelBlocks o (B.height ε ⁻¹' {t}) (B.height ε ⁻¹' Iic t) (B.height ε ⁻¹' Ici t) :=
    ⟨α, β, a, b, B, ε, t, 1, hβ2, hs, hε, ht, .refl (Subgroup.mem_top _), by simp [hid],
      by simp [hid], by simp [hid]⟩
  have two : ∀ i, β i = 2 → i = 0 := fun i hi => by_contra fun h => by
    have := hβ3 i h
    omega
  have hpc : IsPairCurve _ _ _ D D' γ := ⟨hp, hγ, hdisj, hA, hA', hess, hD, hD'⟩
  have key : ∀ {L A A' E E' γ : Set M} (X : LevelBlocks o L A A'), IsPairCurve L A A' E E' γ →
      X.IsReady E E' → X.LiesAboutCore γ := fun X h hX =>
    LevelBlocks.liesAboutCore_of_inputs h.1.2.2.2 (hframe _ _ _)
      (fun X D F => hclosed _ _ _ _ _ _ X D F h) (fun X D F => hclosed' _ _ _ _ _ _ X D F h)
      (fun X D F => hstep _ _ _ _ _ _ X D F h) X hX
  have hX : X.HasUnitBottom := ⟨hres, fun i j hi hj => (two i hi).trans (two j hj).symm⟩
  suffices hcore : X.LiesAboutCore γ by simpa [LevelBlocks.LiesAboutCore, X, hid] using hcore
  by_cases hX' : X.IsReady D D'
  · exact key X hpc hX'
  · simp only [LevelBlocks.IsReady, hX, true_and, not_or, not_exists, not_not] at hX'
    obtain ⟨Y, hY, hYX⟩ := hflip _ _ _ X hX hX'.2
    exact hYX _ (key Y hpc.symm ⟨hY, .inl (hp.2.2.2.resolve_right hX'.1)⟩)

end Manifold3.SeifertIsotopy

end
