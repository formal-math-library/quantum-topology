import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Abel

/-!
# Direct summands of finite direct sums of objects with scalar endomorphisms

Let `C` be a linear category over a field `k` and `X : I → C` a family of objects whose
endomorphisms are scalar multiples of the identity. This file shows that an idempotent
endomorphism of a finite direct sum of members of `X` is itself a finite sum of orthogonal
idempotents that factor through members of `X` (`exists_orthonormal_of_idempotent`), so that a
retract of such a direct sum is again one (`Decomposition.nonempty_of_retract`).

For a Hom-orthogonal family with nonzero members this gives Mathlib's `Simple` for the members
of the family (`simple_of_forall_decomposition`), the classification of simple objects
(`exists_iso_of_simple`) and a bilimit bicone on every decomposed object
(`Decomposition.exists_bicone`). The last section applies this to the Karoubi envelope: if
every object of `C` becomes a finite direct sum of members of a family in the envelope, so does
every object of the envelope (`nonempty_decomposition_karoubi`).
-/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Idempotent

/-- Moving an idempotent off a summand that it does not see. Let `e`, `p` be idempotent
endomorphisms of `Z` and `g` an endomorphism with `(g + p) ≫ e = e` and
`e ≫ g ≫ e ≫ g ≫ e = 0`. Then `e = x ≫ y` with `y ≫ x` an idempotent carried by `p`. -/
theorem exists_comp_eq_of_idempotent {Z : C} (e p g : Z ⟶ Z) (he : e ≫ e = e) (hp : p ≫ p = p)
    (h1 : (g + p) ≫ e = e) (hN : e ≫ g ≫ e ≫ g ≫ e = 0) :
    ∃ x y : Z ⟶ Z, x ≫ y = e ∧ (y ≫ x) ≫ (y ≫ x) = y ≫ x ∧ p ≫ (y ≫ x) = y ≫ x ∧
      (y ≫ x) ≫ p = y ≫ x := by
  have hpe : p ≫ e = e - g ≫ e := by
    rw [Preadditive.add_comp] at h1
    rw [eq_sub_iff_add_eq, add_comm]; exact h1
  have hxy : ((e + e ≫ g ≫ e) ≫ p) ≫ (p ≫ e) = e := by
    calc ((e + e ≫ g ≫ e) ≫ p) ≫ (p ≫ e) = (e + e ≫ g ≫ e) ≫ (p ≫ p) ≫ e := by
          simp only [Category.assoc]
      _ = (e + e ≫ g ≫ e) ≫ (e - g ≫ e) := by rw [hp, hpe]
      _ = e ≫ e - e ≫ g ≫ e + e ≫ g ≫ e ≫ e - e ≫ g ≫ e ≫ g ≫ e := by
          simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.assoc]; abel
      _ = e := by rw [he, hN]; abel
  have hex : e ≫ (e + e ≫ g ≫ e) ≫ p = (e + e ≫ g ≫ e) ≫ p := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% he]
  refine ⟨(e + e ≫ g ≫ e) ≫ p, p ≫ e, hxy, ?_, ?_, ?_⟩
  · calc ((p ≫ e) ≫ (e + e ≫ g ≫ e) ≫ p) ≫ (p ≫ e) ≫ (e + e ≫ g ≫ e) ≫ p
        = (p ≫ e) ≫ (((e + e ≫ g ≫ e) ≫ p) ≫ (p ≫ e)) ≫ (e + e ≫ g ≫ e) ≫ p := by
          simp only [Category.assoc]
      _ = (p ≫ e) ≫ (e + e ≫ g ≫ e) ≫ p := by rw [hxy, hex]
  · simp only [Category.assoc, reassoc_of% hp]
  · simp only [Category.assoc, hp]

/-- Splitting a summand off an idempotent. Let `e` be an idempotent endomorphism of `Z` carried
by `w ≫ u + p`, where `u : W ⟶ Z`, `w : Z ⟶ W`, and suppose that `u ≫ e ≫ w` is a nonzero
scalar. Then there are `a : W ⟶ Z` and `b : Z ⟶ W` with `a ≫ b = 𝟙 W` such that `e - b ≫ a`
is an idempotent carried by `p` and orthogonal to `a` and `b`. -/
theorem exists_split_of_idempotent {Z W : C} (e p : Z ⟶ Z) (u : W ⟶ Z) (w : Z ⟶ W)
    (he : e ≫ e = e) (h1 : (w ≫ u + p) ≫ e = e) (h2 : e ≫ (w ≫ u + p) = e)
    (c : k) (hc0 : c ≠ 0) (hc : u ≫ e ≫ w = c • 𝟙 W) :
    ∃ (a : W ⟶ Z) (b : Z ⟶ W), a ≫ b = 𝟙 W ∧ (e - b ≫ a) ≫ (e - b ≫ a) = e - b ≫ a ∧
      p ≫ (e - b ≫ a) = e - b ≫ a ∧ (e - b ≫ a) ≫ p = e - b ≫ a ∧ a ≫ (e - b ≫ a) = 0 ∧
      (e - b ≫ a) ≫ b = 0 := by
  have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
  have hpe : p ≫ e = e - w ≫ u ≫ e := by
    rw [Preadditive.add_comp] at h1
    rw [eq_sub_iff_add_eq, add_comm, ← Category.assoc]; exact h1
  have hep : e ≫ p = e - e ≫ w ≫ u := by
    rw [Preadditive.comp_add] at h2
    rw [eq_sub_iff_add_eq, add_comm]; exact h2
  have hab : (u ≫ e) ≫ (c⁻¹ • (e ≫ w)) = 𝟙 W := by
    rw [Linear.comp_smul, Category.assoc, ← Category.assoc e e w, he, hc, smul_smul, hcc,
      one_smul]
  have hae : (u ≫ e) ≫ e = u ≫ e := by rw [Category.assoc, he]
  have heb : e ≫ (c⁻¹ • (e ≫ w)) = c⁻¹ • (e ≫ w) := by
    rw [Linear.comp_smul, ← Category.assoc, he]
  have hpb : p ≫ (c⁻¹ • (e ≫ w)) = c⁻¹ • (e ≫ w) - w := by
    rw [Linear.comp_smul, ← Category.assoc, hpe, Preadditive.sub_comp, Category.assoc,
      Category.assoc, hc, Linear.comp_smul, Category.comp_id, smul_sub, smul_smul, hcc, one_smul]
  have hap : (u ≫ e) ≫ p = u ≫ e - c • u := by
    rw [Category.assoc, hep, Preadditive.comp_sub, ← Category.assoc e w u, ← Category.assoc u,
      hc, Linear.smul_comp, Category.id_comp]
  have hwa : w ≫ u ≫ e = w ≫ (u ≫ e) := rfl
  have hbu : c • ((c⁻¹ • (e ≫ w)) ≫ u) = e ≫ w ≫ u := by
    rw [Linear.smul_comp, smul_smul, mul_inv_cancel₀ hc0, one_smul, Category.assoc]
  rw [hwa] at hpe
  generalize u ≫ e = a at hab hae hap hpe
  generalize c⁻¹ • (e ≫ w) = b at hab heb hpb hbu
  refine ⟨a, b, hab, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, he,
      Category.assoc b a e, hae, ← Category.assoc e b a, heb, Category.assoc b a (b ≫ a),
      ← Category.assoc a b a, hab, Category.id_comp]
    abel
  · rw [Preadditive.comp_sub, hpe, ← Category.assoc p b a, hpb, Preadditive.sub_comp]
    abel
  · rw [Preadditive.sub_comp, hep, Category.assoc b a p, hap, Preadditive.comp_sub,
      Linear.comp_smul, hbu]
    abel
  · rw [Preadditive.comp_sub, hae, ← Category.assoc, hab, Category.id_comp, sub_self]
  · rw [Preadditive.sub_comp, heb, Category.assoc, hab, Category.comp_id, sub_self]

variable {I : Type w} {X : I → C}

/-- In an orthonormal system `a t : X (idx t) ⟶ Z`, `b t : Z ⟶ X (idx t)`, each `a t` is fixed
by the sum of the idempotents `b t ≫ a t`. -/
theorem comp_sum_of_orthonormal {Z : C} {T : Type*} [Fintype T] (idx : T → I)
    (a : ∀ t, X (idx t) ⟶ Z) (b : ∀ t, Z ⟶ X (idx t)) (hab : ∀ t, a t ≫ b t = 𝟙 (X (idx t)))
    (hab' : ∀ t t', t ≠ t' → a t ≫ b t' = 0) (t : T) : a t ≫ ∑ t', b t' ≫ a t' = a t := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single t]
  · rw [← Category.assoc, hab, Category.id_comp]
  · intro t' _ ht'
    rw [← Category.assoc, hab' t t' (Ne.symm ht'), zero_comp]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- In an orthonormal system `a t : X (idx t) ⟶ Z`, `b t : Z ⟶ X (idx t)`, each `b t` is fixed
by the sum of the idempotents `b t ≫ a t`. -/
theorem sum_comp_of_orthonormal {Z : C} {T : Type*} [Fintype T] (idx : T → I)
    (a : ∀ t, X (idx t) ⟶ Z) (b : ∀ t, Z ⟶ X (idx t)) (hab : ∀ t, a t ≫ b t = 𝟙 (X (idx t)))
    (hab' : ∀ t t', t ≠ t' → a t ≫ b t' = 0) (t : T) : (∑ t', b t' ≫ a t') ≫ b t = b t := by
  classical
  rw [Preadditive.sum_comp, Finset.sum_eq_single t]
  · rw [Category.assoc, hab, Category.comp_id]
  · intro t' _ ht'
    rw [Category.assoc, hab' t' t ht', comp_zero]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- An idempotent endomorphism `e` of `Z` that is carried by finitely many orthonormal pairs
`ι j : X (idx j) ⟶ Z`, `π j : Z ⟶ X (idx j)`, `j ∈ s`, of morphisms from and to objects with
scalar endomorphisms is the sum `∑ t, b t ≫ a t` of a finite orthonormal system of such
pairs. -/
theorem exists_orthonormal_of_idempotent_of_finset {Z : C} {J : Type*} (idx : J → I)
    (ι : ∀ j, X (idx j) ⟶ Z) (π : ∀ j, Z ⟶ X (idx j))
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hιπ : ∀ j, ι j ≫ π j = 𝟙 (X (idx j))) (hne : ∀ j j', j ≠ j' → ι j ≫ π j' = 0)
    (s : Finset J) :
    ∀ e : Z ⟶ Z, e ≫ e = e → (∑ j ∈ s, π j ≫ ι j) ≫ e = e → e ≫ (∑ j ∈ s, π j ≫ ι j) = e →
      ∃ (T : Type) (_ : Fintype T) (idx' : T → I) (a : ∀ t, X (idx' t) ⟶ Z)
        (b : ∀ t, Z ⟶ X (idx' t)),
        (∀ t, a t ≫ b t = 𝟙 (X (idx' t))) ∧ (∀ t t', t ≠ t' → a t ≫ b t' = 0) ∧
          ∑ t, b t ≫ a t = e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro e _ h1 _
    refine ⟨Empty, inferInstance, Empty.elim, fun t => t.elim, fun t => t.elim,
      fun t => t.elim, fun t => t.elim, ?_⟩
    rw [← h1]
    simp
  | insert j₀ s hj₀ ih =>
    intro e he h1 h2
    rw [Finset.sum_insert hj₀] at h1 h2
    have hp'p' : (∑ j ∈ s, π j ≫ ι j) ≫ (∑ j ∈ s, π j ≫ ι j) = ∑ j ∈ s, π j ≫ ι j := by
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · rw [Category.assoc, ← Category.assoc (ι j), hιπ, Category.id_comp]
      · intro j' _ hj'
        rw [Category.assoc, ← Category.assoc (ι j), hne j j' (Ne.symm hj'), zero_comp, comp_zero]
      · intro h; exact absurd hj h
    generalize (∑ j ∈ s, π j ≫ ι j) = p' at ih h1 h2 hp'p'
    obtain ⟨c, hc⟩ := hs (idx j₀) (ι j₀ ≫ e ≫ π j₀)
    by_cases hc0 : c = 0
    · -- the summand `j₀` does not occur: move `e` into the span of the others
      have hzero : ι j₀ ≫ e ≫ π j₀ = 0 := by rw [hc, hc0, zero_smul]
      have hN : e ≫ (π j₀ ≫ ι j₀) ≫ e ≫ (π j₀ ≫ ι j₀) ≫ e = 0 := by
        have : e ≫ (π j₀ ≫ ι j₀) ≫ e ≫ (π j₀ ≫ ι j₀) ≫ e
            = e ≫ π j₀ ≫ (ι j₀ ≫ e ≫ π j₀) ≫ ι j₀ ≫ e := by
          simp only [Category.assoc]
        rw [this, hzero, zero_comp, comp_zero, comp_zero]
      obtain ⟨x, y, hxy, he'e', h1', h2'⟩ :=
        exists_comp_eq_of_idempotent e p' (π j₀ ≫ ι j₀) he hp'p' h1 hN
      obtain ⟨T, hT, idx', a, b, hab, hab', hsum⟩ := ih (y ≫ x) he'e' h1' h2'
      have hae : ∀ t, a t ≫ y ≫ x = a t := fun t => by
        rw [← hsum]; exact comp_sum_of_orthonormal idx' a b hab hab' t
      refine ⟨T, hT, idx', fun t => a t ≫ y, fun t => x ≫ b t, ?_, ?_, ?_⟩
      · intro t
        rw [Category.assoc, ← Category.assoc y x, ← Category.assoc, hae, hab]
      · intro t t' htt'
        rw [Category.assoc, ← Category.assoc y x, ← Category.assoc, hae, hab' t t' htt']
      · have : ∑ t, (x ≫ b t) ≫ a t ≫ y = x ≫ (∑ t, b t ≫ a t) ≫ y := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun t _ => by simp only [Category.assoc]
        rw [this, hsum, Category.assoc, hxy, ← Category.assoc, hxy, he]
    · -- split off a copy of the summand `j₀`
      obtain ⟨a₀, b₀, hab₀, he'e', h1', h2', ha₀e', he'b₀⟩ :=
        exists_split_of_idempotent e p' (ι j₀) (π j₀) he h1 h2 c hc0 hc
      obtain ⟨T, hT, idx', a, b, hab, hab', hsum⟩ := ih (e - b₀ ≫ a₀) he'e' h1' h2'
      have hae : ∀ t, a t ≫ (e - b₀ ≫ a₀) = a t := fun t => by
        rw [← hsum]; exact comp_sum_of_orthonormal idx' a b hab hab' t
      have heb : ∀ t, (e - b₀ ≫ a₀) ≫ b t = b t := fun t => by
        rw [← hsum]; exact sum_comp_of_orthonormal idx' a b hab hab' t
      refine ⟨Option T, inferInstance, fun o => o.elim (idx j₀) idx',
        fun o => match o with
          | none => a₀
          | some t => a t,
        fun o => match o with
          | none => b₀
          | some t => b t, ?_, ?_, ?_⟩
      · rintro (_ | t)
        · exact hab₀
        · exact hab t
      · rintro (_ | t) (_ | t') h
        · exact absurd rfl h
        · change a₀ ≫ b t' = 0
          rw [← heb t', ← Category.assoc, ha₀e', zero_comp]
        · change a t ≫ b₀ = 0
          rw [← hae t, Category.assoc, he'b₀, comp_zero]
        · exact hab' t t' fun h' => h (congrArg some h')
      · rw [Fintype.sum_option]
        change b₀ ≫ a₀ + ∑ t, b t ≫ a t = e
        rw [hsum]; abel

end Idempotent

variable {I : Type w} {X : I → C}

/-- An idempotent endomorphism of a finite direct sum of objects with scalar endomorphisms is
the sum `∑ t, b t ≫ a t` of a finite orthonormal system of morphisms `a t : X (idx t) ⟶ Z`,
`b t : Z ⟶ X (idx t)`. -/
theorem exists_orthonormal_of_idempotent {Z : C} (D : Decomposition X Z)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (e : Z ⟶ Z) (he : e ≫ e = e) :
    ∃ (T : Type) (_ : Fintype T) (idx : T → I) (a : ∀ t, X (idx t) ⟶ Z)
      (b : ∀ t, Z ⟶ X (idx t)),
      (∀ t, a t ≫ b t = 𝟙 (X (idx t))) ∧ (∀ t t', t ≠ t' → a t ≫ b t' = 0) ∧
        ∑ t, b t ≫ a t = e := by
  refine exists_orthonormal_of_idempotent_of_finset D.idx D.ι D.π hs D.ι_π D.ι_π_ne
    Finset.univ e he ?_ ?_
  · rw [D.total, Category.id_comp]
  · rw [D.total, Category.comp_id]

/-- A retract of a finite direct sum of objects with scalar endomorphisms is a finite direct
sum of such objects. -/
theorem Decomposition.nonempty_of_retract {Z Y : C} (D : Decomposition X Z)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (i : Y ⟶ Z) (r : Z ⟶ Y)
    (hir : i ≫ r = 𝟙 Y) : Nonempty (Decomposition X Y) := by
  have he : (r ≫ i) ≫ (r ≫ i) = r ≫ i := by
    rw [Category.assoc, ← Category.assoc i r i, hir, Category.id_comp]
  obtain ⟨T, hT, idx, a, b, hab, hab', hsum⟩ := exists_orthonormal_of_idempotent D hs (r ≫ i) he
  have hae : ∀ t, a t ≫ r ≫ i = a t := fun t => by
    rw [← hsum]; exact comp_sum_of_orthonormal idx a b hab hab' t
  let ε : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨{
    n := Fintype.card T
    idx := fun j => idx (ε.symm j)
    ι := fun j => a (ε.symm j) ≫ r
    π := fun j => i ≫ b (ε.symm j)
    ι_π := fun j => by
      rw [Category.assoc, ← Category.assoc r i, ← Category.assoc, hae, hab]
    ι_π_ne := fun j j' h => by
      rw [Category.assoc, ← Category.assoc r i, ← Category.assoc, hae,
        hab' _ _ fun h' => h (ε.symm.injective h')]
    total := ?_ }⟩
  have h1 : ∑ j, (i ≫ b (ε.symm j)) ≫ a (ε.symm j) ≫ r = ∑ t, (i ≫ b t) ≫ a t ≫ r :=
    Equiv.sum_comp ε.symm fun t => (i ≫ b t) ≫ a t ≫ r
  have h2 : ∑ t, (i ≫ b t) ≫ a t ≫ r = i ≫ (∑ t, b t ≫ a t) ≫ r := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun t _ => by simp only [Category.assoc]
  rw [h1, h2, hsum, ← Category.assoc, ← Category.assoc, hir, Category.id_comp, hir]

/-- A member of a Hom-orthogonal family with scalar endomorphisms and nonzero identity is a
simple object, provided that every object is a finite direct sum of members of the family. -/
theorem simple_of_forall_decomposition (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hdec : ∀ Y : C, Nonempty (Decomposition X Y)) (i : I) (hX : 𝟙 (X i) ≠ 0) :
    Simple (X i) := by
  classical
  refine ⟨fun {Y} g _ => ⟨fun hiso hg => ?_, fun hg => ?_⟩⟩
  · apply hX
    subst hg
    rw [← IsIso.inv_hom_id (0 : Y ⟶ X i), comp_zero]
  · obtain ⟨D⟩ := hdec Y
    have hex : ∃ j, D.ι j ≫ g ≠ 0 := by
      by_contra hcon
      apply hg
      rw [← D.total_comp g]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [not_exists_not.mp hcon j, comp_zero]
    obtain ⟨j, hj⟩ := hex
    have hji : D.idx j = i := by
      by_contra hne
      exact hj (o.eq_zero hne _)
    obtain ⟨c, hc⟩ := hs i (D.incl i ⟨j, hji⟩ ≫ g)
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hj
      rw [zero_smul] at hc
      have : D.ι j = eqToHom (congrArg X hji) ≫ D.incl i ⟨j, hji⟩ := by
        simp [Decomposition.incl]
      rw [this, Category.assoc, hc, comp_zero]
    have h1 : (c⁻¹ • D.incl i ⟨j, hji⟩) ≫ g = 𝟙 (X i) := by
      rw [Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have h2 : g ≫ (c⁻¹ • D.incl i ⟨j, hji⟩) = 𝟙 Y := by
      rw [← cancel_mono g, Category.assoc, h1, Category.comp_id, Category.id_comp]
    exact ⟨⟨c⁻¹ • D.incl i ⟨j, hji⟩, h2, h1⟩⟩

/-- A simple object that is a finite direct sum of members of a family is isomorphic to a
member of the family. -/
theorem exists_iso_of_simple {S : C} [Simple S] (D : Decomposition X S) :
    ∃ i, Nonempty (X i ≅ S) := by
  have hex : ∃ j, D.ι j ≠ 0 := by
    by_contra hcon
    apply id_nonzero S
    rw [← D.total]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [not_exists_not.mp hcon j, comp_zero]
  obtain ⟨j, hj⟩ := hex
  have : IsSplitMono (D.ι j) := IsSplitMono.mk' ⟨D.π j, D.ι_π j⟩
  have : IsIso (D.ι j) := isIso_of_mono_of_nonzero hj
  exact ⟨D.idx j, ⟨asIso (D.ι j)⟩⟩

/-- Distinct members of a Hom-orthogonal family with nonzero identities are not isomorphic. -/
theorem isEmpty_iso_of_homOrthogonal (o : HomOrthogonal X) {i j : I} (hij : i ≠ j)
    (hX : 𝟙 (X i) ≠ 0) : IsEmpty (X i ≅ X j) := by
  refine ⟨fun e => hX ?_⟩
  rw [← e.hom_inv_id, o.eq_zero hij e.hom, zero_comp]

/-- A decomposed object is the vertex of a bilimit bicone over its summands. -/
theorem Decomposition.exists_bicone {Z : C} (D : Decomposition X Z) :
    ∃ b : Bicone (fun j : Fin D.n => X (D.idx j)), b.pt = Z ∧ Nonempty b.IsBilimit := by
  classical
  refine ⟨{ pt := Z, π := D.π, ι := D.ι, ι_π := fun j j' => ?_ }, rfl,
    ⟨isBilimitOfTotal _ D.total⟩⟩
  by_cases h : j = j'
  · subst h
    simp [D.ι_π]
  · rw [dif_neg h, D.ι_π_ne j j' h]

section Karoubi

open Idempotents

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k (Karoubi D)]
  {Y : I → Karoubi D}

/-- If every object of a preadditive category becomes, in its Karoubi envelope, a finite direct
sum of members of a family of objects with scalar endomorphisms, then so does every object of
the envelope. -/
theorem nonempty_decomposition_karoubi
    (hs : ∀ i (f : Y i ⟶ Y i), ∃ c : k, f = c • 𝟙 (Y i))
    (hdec : ∀ Z : D, Nonempty (Decomposition Y ((toKaroubi D).obj Z))) (P : Karoubi D) :
    Nonempty (Decomposition Y P) := by
  obtain ⟨E⟩ := hdec P.X
  exact E.nonempty_of_retract hs (Karoubi.decompId_i P) (Karoubi.decompId_p P)
    (Karoubi.decompId P).symm

end Karoubi

end CategoryTheory.Semisimple
