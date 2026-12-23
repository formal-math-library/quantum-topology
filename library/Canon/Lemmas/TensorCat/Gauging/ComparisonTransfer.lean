/-
Coherence squares transported along comparison isomorphisms.
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Transporting coherence along comparisons

Squares, unit laws and composition laws of comparison isomorphisms, transported along inverses.
They are used to compare two equivariantization pseudofunctors.
-/

open CategoryTheory

namespace TensorCat.Gauging

/-- A commuting square with inverted vertical maps. -/
theorem inv_square {C : Type*} [Category C] {M M' H H' : C} {q : M ⟶ M'} {c : M ⟶ H}
    {c' : M' ⟶ H'} {b : H ⟶ M} {b' : H' ⟶ M'} {t' : H ⟶ H'} (hb : b ≫ c = 𝟙 H)
    (hb' : c' ≫ b' = 𝟙 M') (h : q ≫ c' = c ≫ t') : t' ≫ b' = b ≫ q := by
  rw [← Category.comp_id q, ← hb', reassoc_of% h, reassoc_of% hb]

/-- Two squares transported along comparison isomorphisms. -/
theorem square_transfer {C : Type*} [Category C] {A A' B B' D D' H H' M M' : C} {jA : A ⟶ B}
    {jA' : A' ⟶ B'} {P : A ⟶ A'} {m : B ⟶ B'} {a : B ⟶ D} {a' : B' ⟶ D'} {t : D ⟶ D'}
    {f : D ⟶ H} {f' : D' ⟶ H'} {t' : H ⟶ H'} {b : H ⟶ M} {b' : H' ⟶ M'} {q : M ⟶ M'}
    (h₁ : P ≫ jA' = jA ≫ m) (h₂ : m ≫ a' = a ≫ t) (h₃ : f ≫ t' = t ≫ f')
    (h₄ : t' ≫ b' = b ≫ q) : P ≫ jA' ≫ a' ≫ f' ≫ b' = (jA ≫ a ≫ f ≫ b) ≫ q := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% h₃, h₄]

/-- The unit law transported along comparison isomorphisms. -/
theorem unit_transfer {C : Type*} [Category C] {A A' B B' W : C} {jA : A ⟶ B} {jA' : A' ⟶ B'}
    {ji : B' ⟶ A'} {P : A ⟶ A'} {m c : B ⟶ B'} {m' c' : W ⟶ A'} {c'i : A' ⟶ W}
    (hj : P ≫ jA' = jA ≫ m) (hc : c = m) (hc' : c' = m') (hci : c'i ≫ c' = 𝟙 A')
    (hjj : jA' ≫ ji = 𝟙 A') : (jA ≫ c ≫ ji ≫ c'i) ≫ m' = P := by
  subst hc hc'
  simp only [Category.assoc, hci, Category.comp_id]
  rw [← reassoc_of% hj, hjj, Category.comp_id]

/-- The composition law transported along comparison isomorphisms. -/
theorem composite_transfer {C : Type*} [Category C] {D : Type*} [Category D] (S : C ⥤ D)
    {P₁ Q₁ R₁ S₁ T₁ : C} {jm : P₁ ⟶ Q₁} {jn : Q₁ ⟶ P₁} {a : Q₁ ⟶ R₁} {f : R₁ ⟶ S₁}
    {a' : T₁ ⟶ S₁} {a'i : S₁ ⟶ T₁} {th : P₁ ⟶ T₁}
    {A A' B B' K K' W : D} {jA : A ⟶ B} {jA' : A' ⟶ B'} {P : A ⟶ A'} {m : B ⟶ B'}
    {c : B ⟶ S.obj R₁} {b : B' ⟶ S.obj Q₁} {m' : W ⟶ K} {b' : K ⟶ S.obj T₁} {c' : W ⟶ S.obj S₁}
    {c'i : S.obj S₁ ⟶ W} {b'i : S.obj T₁ ⟶ K} {b'' : S.obj P₁ ⟶ K'} {q : K' ⟶ K}
    (hj : P ≫ jA' = jA ≫ m) (hc : c = m ≫ b ≫ S.map a) (hc' : c' = m' ≫ b' ≫ S.map a')
    (hci : c'i ≫ c' = 𝟙 _) (hai : a' ≫ a'i = 𝟙 _) (hbi : b' ≫ b'i = 𝟙 _)
    (hn : S.map th ≫ b'i = b'' ≫ q) (hth : th = jm ≫ a ≫ f ≫ a'i) (hjj : jn ≫ jm = 𝟙 _) :
    (jA ≫ c ≫ S.map f ≫ c'i) ≫ m' = P ≫ (jA' ≫ b ≫ S.map jn ≫ b'') ≫ q := by
  have h₁ : c'i ≫ m' = S.map a'i ≫ b'i := by
    have h₂ : c'i ≫ m' = (c'i ≫ c') ≫ S.map a'i ≫ b'i := by
      rw [hc']
      simp only [Category.assoc]
      rw [← S.map_comp_assoc, hai, S.map_id, Category.id_comp, hbi, Category.comp_id]
    rw [h₂, hci, Category.id_comp]
  simp only [Category.assoc]
  have h₃ : S.map jn ≫ S.map jm = 𝟙 _ := by rw [← S.map_comp, hjj, S.map_id]
  rw [h₁, ← hn, hth]
  simp only [S.map_comp, Category.assoc]
  rw [reassoc_of% h₃, reassoc_of% hj, hc]
  simp [Category.assoc]

end TensorCat.Gauging
