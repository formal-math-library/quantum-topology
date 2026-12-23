/-
The tricategory of a Segal diagram in algebraic form.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Data
import Canon.Lemmas.StatementNotions.SegalTricategory.Modifications
import Canon.Lemmas.StatementNotions.SegalTricategory.StringAxioms
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction
import Canon.Lemmas.StatementNotions.Trifunctor.UnitAxiom
import Canon.StatementNotions.Triequivalence

/-!
# The tricategory of a Segal diagram in algebraic form

A diagram of bicategories with the Segal condition is a tricategory in Segal form. Here it is
compared with the usual definition: there is a tricategory with composition, associator, unitors,
pentagonator and unit cells, with the same objects and the same bicategories of arrows, and a
trifunctor from the diagram to it that is an equivalence.

* `StatementNotions.SegalTricategory.TricategoryData.algebraic`: the tricategory.
* `StatementNotions.SegalTricategory.TricategoryData.trifunctor`: the trifunctor.
* `StatementNotions.SegalTricategory.exists_isTriequivalence`: the comparison theorem.
-/

universe w v u uO w₁ v₁ u₁

noncomputable section

open CategoryTheory Opposite CobordismLurie LabelledSimplex AlgebraicTricategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace StatementNotions.SegalTricategory

open Trifunctor

/-- A 1-cell that is an equivalence, as an adjoint equivalence. -/
def equivalenceOf {B : Type u} [Bicategory.{w, v} B] {a b : B} (f : a ⟶ b)
    (hf : Bicategory.IsEquivalence f) : Bicategory.Equivalence a b :=
  .mkOfAdjointifyCounit (f := f) (g := hf.choose) hf.choose_spec.1.some hf.choose_spec.2.some

/-- The components of an equivalence of pseudofunctors are equivalences. -/
theorem isEquivalence_hom_app {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u}
    [Bicategory.{w, v} B] {F G : A ⥤ᵖ B} (e : Bicategory.Equivalence F G) (a : A) :
    Bicategory.IsEquivalence (e.hom.app a) :=
  ⟨e.inv.app a, ⟨⟨e.unit.hom.as.app a, e.unit.inv.as.app a,
      congrArg (fun m => m.as.app a) e.unit.hom_inv_id,
      congrArg (fun m => m.as.app a) e.unit.inv_hom_id⟩⟩,
    ⟨⟨e.counit.hom.as.app a, e.counit.inv.as.app a,
      congrArg (fun m => m.as.app a) e.counit.hom_inv_id,
      congrArg (fun m => m.as.app a) e.counit.inv_hom_id⟩⟩⟩

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}

namespace TricategoryData

variable (T : TricategoryData D)

/-- Composable arrows are those of a string, up to equivalence. -/
theorem exists_string (hD : IsSegal D) {n : ℕ} (v : Fin (n + 1) → O)
    (A : ∀ i : Fin n, Arrow D (v i.castSucc) (v i.succ)) :
    ∃ τ : D.obj (op ⟨n, v⟩), ∀ i, ∃ x : A i ⟶ (T.string ⟨n, v⟩ τ).arr i.castSucc i.succ
      i.castSucc_le_succ, Bicategory.IsEquivalence x := by
  obtain ⟨τ, hτ⟩ := (isProduct_arrow hD ⟨n, v⟩).2 A
  refine ⟨τ, fun i => ?_⟩
  obtain ⟨f, g, ⟨e⟩, ⟨e'⟩⟩ := hτ i
  exact ⟨g, f, ⟨e'.symm⟩, ⟨e.symm⟩⟩

/-- The comparison of composites, as an equivalence. -/
def compositeEquivalence (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j)
    (jk : j ≤ k) : Bicategory.Equivalence
      (tensorOf T.comp (arrow D s i j ij) (arrow D s j k jk)) (arrow D s i k (ij.trans jk)) :=
  equivalenceOf (T.χ s ij jk)
    (Pseudofunctor.StrongTrans.isEquivalence_of_app _ (T.isEquivalence_χ s ij jk))

/-- The comparison of identities, as an equivalence. -/
def unitEquivalence (s : LabelledSimplex O) (i : Fin (s.len + 1)) : Bicategory.Equivalence
    (identityOf T.id (D.obj (op s)) (s.vert i)) (arrow D s i i le_rfl) :=
  equivalenceOf (T.ι s i)
    (Pseudofunctor.StrongTrans.isEquivalence_of_app _ (T.isEquivalence_ι s i))

variable {T}
  {π : ∀ {a b c d e : O} (A : Arrow D a b) (B : Arrow D b c) (C : Arrow D c d) (E : Arrow D d e),
    compHom T.comp (assocApp T.associator A B C) (𝟙 E) ≫
        assocApp T.associator A (compObj T.comp B C) E ≫
        compHom T.comp (𝟙 A) (assocApp T.associator B C E) ≅
      assocApp T.associator (compObj T.comp A B) C E ≫
        assocApp T.associator A B (compObj T.comp C E)}
  {μ : ∀ {a b c : O} (A : Arrow D a b) (B : Arrow D b c),
    assocApp T.associator A (idObj T.id b) B ≫ compHom T.comp (𝟙 A) (lApp T.leftUnitor B) ≅
      compHom T.comp (rApp T.rightUnitor A) (𝟙 B)}
  {ℓ : ∀ {a b c : O} (A : Arrow D a b) (B : Arrow D b c),
    assocApp T.associator (idObj T.id a) A B ≫ lApp T.leftUnitor (compObj T.comp A B) ≅
      compHom T.comp (lApp T.leftUnitor A) (𝟙 B)}
  {ρ : ∀ {a b c : O} (A : Arrow D a b) (B : Arrow D b c),
    assocApp T.associator A B (idObj T.id c) ≫ compHom T.comp (𝟙 A) (rApp T.rightUnitor B) ≅
      rApp T.rightUnitor (compObj T.comp A B)}
  (hD : IsSegal D)
  (hπ : ∀ (s : LabelledSimplex O) (τ : D.obj (op s)), (T.string s τ).PentagonatorOver π)
  (hμ : ∀ (s : LabelledSimplex O) (τ : D.obj (op s)), (T.string s τ).MiddleUnitOver μ)
  (hℓ : ∀ (s : LabelledSimplex O) (τ : D.obj (op s)), (T.string s τ).LeftUnitOver ℓ)
  (hρ : ∀ (s : LabelledSimplex O) (τ : D.obj (op s)), (T.string s τ).RightUnitOver ρ)

/-- The tricategory of a Segal diagram in algebraic form. -/
def algebraic : AlgebraicTricategory.{w, v, u, uO} where
  Obj := O
  Hom := Arrow D
  comp := T.comp
  id := T.id
  associator := T.associator
  leftUnitor := T.leftUnitor
  rightUnitor := T.rightUnitor
  pentagonator := π
  pentagonator_naturality {a b c d e A A' B B' C C' E E'} f g h k := by
    obtain ⟨v, rfl, rfl, rfl, rfl, rfl⟩ : ∃ v : Fin 5 → O,
        v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = e :=
      ⟨![a, b, c, d, e], rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨τ, hτ⟩ := T.exists_string hD v fun i => match i with
      | 0 => A' | 1 => B' | 2 => C' | 3 => E'
    refine (T.string ⟨4, v⟩ τ).pentagonator_naturality @π (i := 0) (j := 1) (k := 2) (l := 3)
      (m := 4) _ _ _ _ (hτ 0).choose_spec (hτ 1).choose_spec (hτ 2).choose_spec
      (hτ 3).choose_spec f g h k ?_
    exact hπ _ τ
  middleUnit := μ
  middleUnit_naturality {a b c A A' B B'} f g := by
    obtain ⟨v, rfl, rfl, rfl⟩ : ∃ v : Fin 3 → O, v 0 = a ∧ v 1 = b ∧ v 2 = c :=
      ⟨![a, b, c], rfl, rfl, rfl⟩
    obtain ⟨τ, hτ⟩ := T.exists_string hD v fun i => match i with
      | 0 => A' | 1 => B'
    refine (T.string ⟨2, v⟩ τ).middleUnit_naturality @μ (i := 0) (j := 1) (k := 2) _ _
      (hτ 0).choose_spec (hτ 1).choose_spec f g ?_
    exact hμ _ τ
  leftUnit := ℓ
  leftUnit_naturality {a b c A A' B B'} f g := by
    obtain ⟨v, rfl, rfl, rfl⟩ : ∃ v : Fin 3 → O, v 0 = a ∧ v 1 = b ∧ v 2 = c :=
      ⟨![a, b, c], rfl, rfl, rfl⟩
    obtain ⟨τ, hτ⟩ := T.exists_string hD v fun i => match i with
      | 0 => A' | 1 => B'
    refine (T.string ⟨2, v⟩ τ).leftUnit_naturality @ℓ (i := 0) (j := 1) (k := 2) _ _
      (hτ 0).choose_spec (hτ 1).choose_spec f g ?_
    exact hℓ _ τ
  rightUnit := ρ
  rightUnit_naturality {a b c A A' B B'} f g := by
    obtain ⟨v, rfl, rfl, rfl⟩ : ∃ v : Fin 3 → O, v 0 = a ∧ v 1 = b ∧ v 2 = c :=
      ⟨![a, b, c], rfl, rfl, rfl⟩
    obtain ⟨τ, hτ⟩ := T.exists_string hD v fun i => match i with
      | 0 => A' | 1 => B'
    refine (T.string ⟨2, v⟩ τ).rightUnit_naturality @ρ (i := 0) (j := 1) (k := 2) _ _
      (hτ 0).choose_spec (hτ 1).choose_spec f g ?_
    exact hρ _ τ
  associahedron := by
    refine associahedron_of_strings (leftUnitor := T.leftUnitor) (rightUnitor := T.rightUnitor) @π
      fun v A B C E F => ?_
    obtain ⟨τ, hτ⟩ := T.exists_string hD v fun i => match i with
      | 0 => A | 1 => B | 2 => C | 3 => E | 4 => F
    obtain ⟨x, hx⟩ := hτ 0
    obtain ⟨y, hy⟩ := hτ 1
    obtain ⟨z, hz⟩ := hτ 2
    obtain ⟨w, hw⟩ := hτ 3
    obtain ⟨t, ht⟩ := hτ 4
    exact ⟨T.string ⟨5, v⟩ τ, hπ _ τ, x, y, z, w, t, hx, hy, hz, hw, ht⟩
  unitPrisms := by
    refine unitPrisms_of_strings @π @μ @ℓ @ρ fun v A B C => ?_
    obtain ⟨τ, hτ⟩ := T.exists_string hD v fun i => match i with
      | 0 => A | 1 => B | 2 => C
    obtain ⟨x, hx⟩ := hτ 0
    obtain ⟨y, hy⟩ := hτ 1
    obtain ⟨z, hz⟩ := hτ 2
    exact ⟨T.string ⟨3, v⟩ τ, hπ _ τ, hμ _ τ, hℓ _ τ, hρ _ τ, x, y, z, hx, hy, hz⟩

/-- The trifunctor from a Segal diagram to its tricategory in algebraic form: the identity on
objects and on arrows. -/
def trifunctor : Trifunctor D (algebraic hD hπ hμ hℓ hρ) where
  segal := hD
  obj a := a
  hom s i j ij := arrow D s i j ij
  hom_restrict := arrow_restrict D
  χ := composites (𝒯 := algebraic hD hπ hμ hℓ hρ) (obj := fun a => a)
    (hom := fun s i j ij => arrow D s i j ij) (arrow_restrict D) T.compositeEquivalence T.χ_restrict
  χ_restrict := composites_restrict (𝒯 := algebraic hD hπ hμ hℓ hρ) (obj := fun a => a)
    (hom := fun s i j ij => arrow D s i j ij) _ _ _
  ι := units (𝒯 := algebraic hD hπ hμ hℓ hρ) (obj := fun a => a)
    (hom := fun s i j ij => arrow D s i j ij) (arrow_restrict D) T.unitEquivalence T.ι_restrict
  ι_restrict := units_restrict (𝒯 := algebraic hD hπ hμ hℓ hρ) (obj := fun a => a)
    (hom := fun s i j ij => arrow D s i j ij) _ _ _
  ω s _ _ _ _ ij jk kl τ := T.ω s ij jk kl τ
  ω_naturality s _ _ _ _ ij jk kl _ _ g := T.ω_naturality s ij jk kl g
  ω_restrict := T.ω_restrict
  γ s _ _ ij τ := T.γ s ij τ
  γ_naturality s _ _ ij _ _ g := T.γ_naturality s ij g
  γ_restrict := T.γ_restrict
  δ s _ _ ij τ := T.δ s ij τ
  δ_naturality s _ _ ij _ _ g := T.δ_naturality s ij g
  δ_restrict := T.δ_restrict
  hta1 := hta1_iff_forall.2 fun s _ _ _ _ _ ij jk kl lm τ =>
    (T.string s τ).hta1 (𝒯 := algebraic hD hπ hμ hℓ hρ) ij jk kl lm (hπ s τ)
  hta2 := hta2_iff_forall.2 fun s _ _ _ ij jk τ =>
    (T.string s τ).hta2 (𝒯 := algebraic hD hπ hμ hℓ hρ) ij jk (hμ s τ)

/-- The trifunctor to the tricategory in algebraic form is an equivalence. -/
theorem isTriequivalence_trifunctor : (trifunctor hD hπ hμ hℓ hρ).IsTriequivalence where
  isEquivalence_hom a b := by
    have h : (Pseudofunctor.id (Arrow D a b)).comp (Pseudofunctor.id (Arrow D a b)) =
        Pseudofunctor.id (Arrow D a b) :=
      Category.id_comp (𝟙 (D.obj (op (pair a b))))
    have e : Bicategory.Equivalent (Arrow D a b ⥤ᵖ Arrow D a b) (Pseudofunctor.id _)
        ((Pseudofunctor.id _).comp (Pseudofunctor.id _)) := by
      rw [h]
      exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
    change (arrow D (pair a b) 0 1).IsEquivalence
    exact arrow_pair D a b ▸ ⟨Pseudofunctor.id _, e, e⟩
  exists_areEquivalent c :=
    have h := isEquivalence_hom_app (T.leftUnitor c c) (idObj T.id c)
    ⟨c, idObj T.id c, idObj T.id c, ⟨_, h⟩, ⟨_, h⟩⟩

end TricategoryData

/-- **Tricategories in Segal form are tricategories**: a diagram of bicategories with the Segal
condition is equivalent to a tricategory in algebraic form, with the same objects. -/
theorem exists_isTriequivalence (hD : IsSegal D) :
    ∃ (𝒯 : AlgebraicTricategory.{w, v, u, uO}) (E : Trifunctor D 𝒯),
      Function.Bijective E.obj ∧ E.IsTriequivalence := by
  obtain ⟨T⟩ := nonempty_tricategoryData hD
  obtain ⟨π, hπ⟩ := T.exists_pentagonator hD
  obtain ⟨μ, hμ⟩ := T.exists_middleUnit hD
  obtain ⟨ℓ, hℓ⟩ := T.exists_leftUnit hD
  obtain ⟨ρ, hρ⟩ := T.exists_rightUnit hD
  exact ⟨_, T.trifunctor hD hπ hμ hℓ hρ, Function.bijective_id,
    TricategoryData.isTriequivalence_trifunctor hD hπ hμ hℓ hρ⟩

end StatementNotions.SegalTricategory
