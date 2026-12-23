import Canon.Lemmas.MainEquivalence.Families.PairedChains

/-!
# Maps of pairs on a collage

Pairs of an object of a collage and one of another category, that agree on one side of the collage,
lift along maps when both objects do, and their maps factor when those of both objects do.

## Main results

* `SatakeTheory.MainEquivalence.PairedChain.exists_isHomLift`: lifts.
* `SatakeTheory.MainEquivalence.PairedChain.existsUnique_factor`: factorisation.
-/

universe v w u₁ u₂ u₃ u₄

open CategoryTheory
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence.PairedChain

section General

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] {p : A ⥤ B} {r : D ⥤ B}

/-- The second object of a pair moves along maps of the first one. -/
theorem exists_total
    (hr : ∀ (a : D) {d : B} (f : r.obj a ⟶ d), ∃ (b : D) (φ : a ⟶ b), r.IsHomLift f φ)
    (x : BaseChange p r) {b : A} (φ : x.base ⟶ b) :
    ∃ (c : D) (ψ : x.total ⟶ c), r.obj c = p.obj b ∧ r.IsHomLift (p.map φ) ψ := by
  obtain ⟨c, ψ, h⟩ := hr x.total (eqToHom x.obj_total ≫ p.map φ)
  exact ⟨c, ψ, IsHomLift.codomain_eq r (eqToHom x.obj_total ≫ p.map φ) ψ,
    (IsHomLift.lift_eqToHom_comp_iff r _ _ _).1 h⟩

/-- Maps of pairs factor when those of both objects do. -/
theorem existsUnique_pair
    (hp : ∀ {a b c : A} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    (hr : ∀ {a b c : D} (φ : a ⟶ b) (g : a ⟶ c) (w : r.obj b ⟶ r.obj c),
      r.map φ ≫ w = r.map g → ∃! χ : b ⟶ c, r.map χ = w ∧ φ ≫ χ = g)
    {x y z : BaseChange p r} (φ : x ⟶ y) (g : x ⟶ z) (w : p.obj y.base ⟶ p.obj z.base)
    (hw : p.map φ.base ≫ w = p.map g.base) :
    ∃! χ : y ⟶ z, p.map χ.base = w ∧ φ ≫ χ = g := by
  have key {s t : BaseChange p r} (m : s ⟶ t) : r.map m.total =
      eqToHom s.obj_total ≫ p.map m.base ≫ eqToHom t.obj_total.symm :=
    have := m.isHomLift
    IsHomLift.fac' r (p.map m.base) m.total
  obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := hp φ.base g.base w hw
  obtain ⟨ψ, ⟨h₃, h₄⟩, hv⟩ := hr φ.total g.total
    (eqToHom y.obj_total ≫ w ≫ eqToHom z.obj_total.symm) (by
      rw [key, key, ← hw]
      simp)
  exact ⟨⟨χ, ψ, IsHomLift.of_fac' _ _ _ y.obj_total z.obj_total (h₁.symm ▸ h₃)⟩,
    ⟨h₁, BaseChange.Hom.ext h₂ h₄⟩, fun m h => BaseChange.Hom.ext
      (hu _ ⟨h.1, congrArg BaseChange.Hom.base h.2⟩)
      (hv _ ⟨(key m).trans (by rw [h.1]), congrArg BaseChange.Hom.total h.2⟩)⟩

end General

variable {M : Type u₁} {N : Type u₂} {D : Type u₃} {B : Type u₄} [Category.{v} M] [Category.{v} N]
  [Category.{v} D] [Category.{w} B] {P : Mᵒᵖ ⥤ N ⥤ Type v} {p : Collage P ⥤ B} {r : D ⥤ B}
  {J : M ⥤ D} (h : J ⋙ r = Collage.inclLeft ⋙ p)

/-- Maps lift to pairs if they lift to both objects. -/
theorem exists_isHomLift
    (hp : ∀ (a : Collage P) {d : B} (f : p.obj a ⟶ d), ∃ (b : Collage P) (φ : a ⟶ b),
      p.IsHomLift f φ)
    (hr : ∀ (a : D) {d : B} (f : r.obj a ⟶ d), ∃ (b : D) (φ : a ⟶ b), r.IsHomLift f φ)
    (a : PairedChain h) {d : B} (f : (toFirst h ⋙ p).obj a ⟶ d) :
    ∃ (b : PairedChain h) (φ : a ⟶ b), (toFirst h ⋙ p).IsHomLift f φ := by
  obtain ⟨b, φ, hφ⟩ := hp ((toFirst h).obj a) f
  have hb := IsHomLift.codomain_eq p f φ
  have hf := IsHomLift.fac' p f φ
  rcases b with b | b
  · rcases a with a | a
    · exact ⟨Collage.left b, φ, IsHomLift.of_fac' _ _ _ rfl hb hf⟩
    · exact PEmpty.elim φ
  · obtain ⟨c, ψ, hc, hψ⟩ := exists_total hr ((toPairs h).obj a) φ
    refine ⟨Collage.right ⟨b, c, hc⟩, ?_⟩
    rcases a with a | a
    · exact ⟨(⟨φ, ψ, hψ⟩ : (left h).obj a ⟶ (right p r).obj ⟨b, c, hc⟩),
        IsHomLift.of_fac' _ _ _ rfl hb hf⟩
    · exact ⟨(⟨φ, ψ, hψ⟩ : a ⟶ ⟨b, c, hc⟩), IsHomLift.of_fac' _ _ _ rfl hb hf⟩

/-- Maps of pairs factor uniquely if maps of both objects do. -/
theorem existsUnique_factor
    (hp : ∀ {a b c : Collage P} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    (hr : ∀ {a b c : D} (φ : a ⟶ b) (g : a ⟶ c) (w : r.obj b ⟶ r.obj c),
      r.map φ ≫ w = r.map g → ∃! χ : b ⟶ c, r.map χ = w ∧ φ ≫ χ = g)
    {a b c : PairedChain h} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (toFirst h ⋙ p).obj b ⟶ (toFirst h ⋙ p).obj c)
    (hw : (toFirst h ⋙ p).map φ ≫ w = (toFirst h ⋙ p).map g) :
    ∃! χ : b ⟶ c, (toFirst h ⋙ p).map χ = w ∧ φ ≫ χ = g := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact hp (a := .left a) (b := .left b) (c := .left c) φ g w hw
  · exact existsUnique_pair hp hr ((toPairs h).map φ) ((toPairs h).map g) w hw
  · obtain ⟨χ, -⟩ := hp ((toFirst h).map φ) ((toFirst h).map g) w hw
    exact PEmpty.elim χ
  · obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ :=
      existsUnique_pair hp hr ((toPairs h).map φ) ((toPairs h).map g) w hw
    refine ⟨⟨χ.base, χ.total, χ.isHomLift⟩, ⟨h₁, h₂⟩, fun m hm => ?_⟩
    have e := hu ((toPairs h).map m) hm
    have e₁ := congrArg BaseChange.Hom.base e
    have e₂ := congrArg BaseChange.Hom.total e
    exact BaseChange.Hom.ext e₁ e₂
  · exact PEmpty.elim φ
  · exact PEmpty.elim φ
  · exact PEmpty.elim g
  · exact existsUnique_pair (p := Collage.inclRight ⋙ p)
      (fun {a b c} => hp (a := .right a) (b := .right b) (c := .right c)) hr φ g w hw

end SatakeTheory.MainEquivalence.PairedChain

end
