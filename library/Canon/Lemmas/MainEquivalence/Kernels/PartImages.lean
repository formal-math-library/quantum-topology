import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Couniversal arrows that are seen on a part

Let `b` be a couniversal arrow to `F`. Another arrow to `F` is couniversal if it is so on a part on
which `b` is determined by its restriction.

## Main result

* `SatakeTheory.MainEquivalence.bijective_of_part`
-/

namespace SatakeTheory.MainEquivalence

open CategoryTheory

variable {D W T E V U : Type*} [Category* D] [Category* W] [Category* T] [Category* E] [Category* V]
  [Category* U] {p : D ⥤ W} {j : W ⥤ T} {r : D ⥤ E} {s : W ⥤ V} {q : T ⥤ U} {p' : E ⥤ V}
  {j' : V ⥤ U} (e : r ⋙ p' ≅ p ⋙ s) (e' : s ⋙ j' ≅ j ⋙ q)

/-- **Couniversal arrows that are seen on a part.** -/
theorem bijective_of_part {F : E} {F₀ : D} {b : r.obj F₀ ⟶ F}
    (hb : ∀ X, Function.Bijective fun φ : X ⟶ F₀ => r.map φ ≫ b) {N : V} {R : W} {a : s.obj R ⟶ N}
    (ha : ∀ X, Function.Bijective fun φ : X ⟶ j.obj R => q.map φ ≫ e'.inv.app R ≫ j'.map a)
    {u : N ⟶ p'.obj F} {u₀ : R ⟶ p.obj F₀} (h : s.map u₀ ≫ e.inv.app F₀ ≫ p'.map b = a ≫ u)
    (hu : (p ⋙ j).IsUniversalArrowTo (j.map u₀)) {Z : T} {Z' : D} {t : Z ⟶ j.obj (p.obj Z')}
    (ht : (p ⋙ j).IsUniversalArrowTo t) (ht' : (p' ⋙ j').IsUniversalArrowTo
      (q.map t ≫ e'.inv.app (p.obj Z') ≫ j'.map (e.inv.app Z')))
    {c : q.obj Z ⟶ j'.obj N} (hc : ∀ X, Function.Bijective fun φ : X ⟶ Z => q.map φ ≫ c)
    {c' : r.obj Z' ⟶ F}
    (h' : q.map t ≫ e'.inv.app (p.obj Z') ≫ j'.map (e.inv.app Z' ≫ p'.map c') = c ≫ j'.map u)
    (X : D) : Function.Bijective fun φ : X ⟶ Z' => r.map φ ≫ c' := by
  obtain ⟨i, hi⟩ := (ha Z).2 c
  obtain ⟨i', hi'⟩ := (hc (j.obj R)).2 (e'.inv.app R ≫ j'.map a)
  dsimp only at hi hi'
  have : IsIso i := ⟨i', (hc Z).1 (by simp [hi, hi']), (ha _).1 (by simp [hi, hi'])⟩
  have hiu := (Functor.IsUniversalArrowTo.precomp_iff i _).2 hu
  obtain ⟨d, hd⟩ := (ht F₀).2 (i ≫ j.map u₀)
  obtain ⟨d', hd'⟩ := (hiu Z').2 t
  dsimp only [Functor.comp_map] at hd hd'
  have : IsIso d := ⟨d', (ht Z').1 (by simpa [reassoc_of% hd] using hd'),
    (hiu F₀).1 (by simpa [hd] using congrArg (· ≫ j.map (p.map d)) hd')⟩
  obtain rfl : r.map d ≫ b = c' := (ht' F).1 (by
    have h₁ := congrArg j'.map (e.inv.naturality d)
    have h₂ := e'.inv.naturality (p.map d)
    have h₃ := e'.inv.naturality u₀
    have h₄ := congrArg q.map hd
    have h₅ := congrArg j'.map h
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h₁ h₂ h₃ h₄ h₅ h' ⊢
    rw [← reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% h₄, reassoc_of% h₃, h₅, reassoc_of% hi, h'])
  have hX : (fun φ : X ⟶ Z' => r.map φ ≫ r.map d ≫ b) =
      (fun ψ => r.map ψ ≫ b) ∘ fun φ => φ ≫ d := funext fun φ => by simp
  rw [hX]
  exact (hb X).comp ((asIso d).homToEquiv (Z := X)).bijective

end SatakeTheory.MainEquivalence
