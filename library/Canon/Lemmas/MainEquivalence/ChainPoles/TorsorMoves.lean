import Canon.ClassicalLanglands.TorsorMap

/-!
# Moves between sections of two torsors

Two torsors `E₀`, `E₁` are identified over a third base `S`, by a torsor `E` on `S` that maps to
both.  Sections of `E₀` and `E₁` over a space that maps to their bases then differ, over a space
that maps to `S`, by a point of the group.  Such moves do not change when all torsors are replaced
by inverse images.

## Main definitions and results

* `MainEquivalence.IsTorsorMove`: moves between some sections.
* `MainEquivalence.isTorsorMove_iff`: moves of inverse images.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {S₀ S₁ S Z₀ Z : Over B}
  {E₀ : SchemeTorsor G S₀} {E₁ : SchemeTorsor G S₁} {E : SchemeTorsor G S}
  {r₀ : S ⟶ S₀} {r₁ : S ⟶ S₁}

/-- The point `b` of the group moves a section of `E₁` to a section of `E₀`. -/
def IsTorsorMove (e₀ : MapOver r₀ E E₀) (e₁ : MapOver r₁ E E₁) (d : Z ⟶ Z₀) (z₀ : Z₀ ⟶ S₀)
    (z₁ : Z₀ ⟶ S₁) (z : Z ⟶ S) (b : Z ⟶ G) : Prop :=
  ∃ (s₀ : Z₀ ⟶ E₀.tot) (s₁ : Z₀ ⟶ E₁.tot) (t₀ t₁ : Z ⟶ E.tot),
    (s₀ ≫ E₀.proj = z₀ ∧ s₁ ≫ E₁.proj = z₁ ∧ t₀ ≫ E.proj = z ∧ t₁ ≫ E.proj = z) ∧
      t₀ ≫ e₀.hom = d ≫ s₀ ∧ t₁ ≫ e₁.hom = d ≫ s₁ ∧ lift t₁ b ≫ E.act = t₀

variable {S₀' S₁' S' : Over B} {E₀' : SchemeTorsor G S₀'} {E₁' : SchemeTorsor G S₁'}
  {E' : SchemeTorsor G S'} {r₀' : S' ⟶ S₀'} {r₁' : S' ⟶ S₁'}
  {e₀ : MapOver r₀ E E₀} {e₁ : MapOver r₁ E E₁} {e₀' : MapOver r₀' E' E₀'} {e₁' : MapOver r₁' E' E₁'}
  {f₀ : S₀' ⟶ S₀} {f₁ : S₁' ⟶ S₁} {f : S' ⟶ S} (m₀ : MapOver f₀ E₀' E₀) (m₁ : MapOver f₁ E₁' E₁)
  (m : MapOver f E' E) {d : Z ⟶ Z₀} {z₀ : Z₀ ⟶ S₀'} {z₁ : Z₀ ⟶ S₁'} {z : Z ⟶ S'} {b : Z ⟶ G}

/-- **Moves are those of inverse images.** -/
theorem isTorsorMove_iff (h₀ : e₀'.hom ≫ m₀.hom = m.hom ≫ e₀.hom)
    (h₁ : e₁'.hom ≫ m₁.hom = m.hom ≫ e₁.hom) (w₀ : z ≫ r₀' = d ≫ z₀) (w₁ : z ≫ r₁' = d ≫ z₁) :
    IsTorsorMove e₀' e₁' d z₀ z₁ z b ↔ IsTorsorMove e₀ e₁ d (z₀ ≫ f₀) (z₁ ≫ f₁) (z ≫ f) b := by
  constructor
  · rintro ⟨s₀, s₁, t₀, t₁, ⟨hs₀, hs₁, ht₀, ht₁⟩, h, h', hb⟩
    refine ⟨s₀ ≫ m₀.hom, s₁ ≫ m₁.hom, t₀ ≫ m.hom, t₁ ≫ m.hom, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Category.assoc, m₀.isPullback.w, ← Category.assoc, hs₀]
    · rw [Category.assoc, m₁.isPullback.w, ← Category.assoc, hs₁]
    · rw [Category.assoc, m.isPullback.w, ← Category.assoc, ht₀]
    · rw [Category.assoc, m.isPullback.w, ← Category.assoc, ht₁]
    · rw [Category.assoc, ← h₀, ← Category.assoc, h, Category.assoc]
    · rw [Category.assoc, ← h₁, ← Category.assoc, h', Category.assoc]
    · rw [← hb, Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd]
  · rintro ⟨s₀, s₁, t₀, t₁, ⟨hs₀, hs₁, ht₀, ht₁⟩, h, h', hb⟩
    let s₀' := m₀.isPullback.lift s₀ z₀ hs₀
    let s₁' := m₁.isPullback.lift s₁ z₁ hs₁
    let t₀' := m.isPullback.lift t₀ z ht₀
    let t₁' := m.isPullback.lift t₁ z ht₁
    refine ⟨s₀', s₁', t₀', t₁', ⟨m₀.isPullback.lift_snd _ _ _, m₁.isPullback.lift_snd _ _ _,
      m.isPullback.lift_snd _ _ _, m.isPullback.lift_snd _ _ _⟩, ?_, ?_, ?_⟩
    · apply m₀.isPullback.hom_ext
      · rw [Category.assoc, h₀, ← Category.assoc, m.isPullback.lift_fst, h, Category.assoc,
          m₀.isPullback.lift_fst]
      · rw [Category.assoc, e₀'.isPullback.w, ← Category.assoc, m.isPullback.lift_snd,
          Category.assoc, m₀.isPullback.lift_snd, w₀]
    · apply m₁.isPullback.hom_ext
      · rw [Category.assoc, h₁, ← Category.assoc, m.isPullback.lift_fst, h', Category.assoc,
          m₁.isPullback.lift_fst]
      · rw [Category.assoc, e₁'.isPullback.w, ← Category.assoc, m.isPullback.lift_snd,
          Category.assoc, m₁.isPullback.lift_snd, w₁]
    · apply m.isPullback.hom_ext
      · rw [Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
          m.isPullback.lift_fst, m.isPullback.lift_fst, hb]
      · rw [Category.assoc, E'.act_proj, lift_fst_assoc, m.isPullback.lift_snd,
          m.isPullback.lift_snd]

end MainEquivalence

end
