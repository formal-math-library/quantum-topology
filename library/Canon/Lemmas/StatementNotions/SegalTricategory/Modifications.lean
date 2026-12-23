/-
The pentagonator and the unit cells of a Segal diagram.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Cells

/-!
# The pentagonator and the unit cells of a Segal diagram

In the tricategory of a Segal diagram, a cell between composites of arrows is determined by lying
over one string whose arrows are equivalent to them, and then it lies over all strings. This gives
the pentagonator (`exists_pentagonator`) and the three kinds of unit cells (`exists_middleUnit`,
`exists_leftUnit`, `exists_rightUnit`).
-/

universe w v u uO

noncomputable section

open CategoryTheory Opposite CobordismLurie LabelledSimplex AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

open Trifunctor

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}

/-- A 1-cell factors through every equivalence with the same source. -/
theorem exists_comp_iso {B : Type u} [Bicategory.{w, v} B] {a b c : B} {x : a ⟶ b}
    (hx : Bicategory.IsEquivalence x) (y : a ⟶ c) : ∃ p : b ⟶ c, Nonempty (x ≫ p ≅ y) := by
  obtain ⟨r, ⟨η⟩, -⟩ := hx
  exact ⟨r ≫ y, ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso η.symm y ≪≫ λ_ y⟩⟩

/-- Two composable arrows are equivalent to those of a string. -/
theorem exists_string₂ (hD : IsSegal D) {a b c : O} (A : Arrow D a b) (B : Arrow D b c) :
    ∃ (τ : D.obj (op (triple a b c))) (x : A ⟶ ((legs₂ D a b c).obj τ).1)
      (y : B ⟶ ((legs₂ D a b c).obj τ).2),
      Bicategory.IsEquivalence x ∧ Bicategory.IsEquivalence y := by
  obtain ⟨τ, ⟨e⟩⟩ := (isBiequivalence_legs₂ hD a b c).1 (A, B)
  exact ⟨τ, e.inv.1, e.inv.2,
    ⟨e.hom.1, ⟨(CategoryTheory.Prod.fst _ _).mapIso e.counit.symm⟩,
      ⟨(CategoryTheory.Prod.fst _ _).mapIso e.unit.symm⟩⟩,
    ⟨e.hom.2, ⟨(CategoryTheory.Prod.snd _ _).mapIso e.counit.symm⟩,
      ⟨(CategoryTheory.Prod.snd _ _).mapIso e.unit.symm⟩⟩⟩

/-- Maps of the arrows of a string of two arrows are those of a map of strings. -/
theorem exists_map₂ (hD : IsSegal D) {a b c : O} {τ τ' : D.obj (op (triple a b c))}
    {A : Arrow D a b} {B : Arrow D b c} {x : A ⟶ ((legs₂ D a b c).obj τ).1}
    {y : B ⟶ ((legs₂ D a b c).obj τ).2} (hx : Bicategory.IsEquivalence x)
    (hy : Bicategory.IsEquivalence y) (x' : A ⟶ ((legs₂ D a b c).obj τ').1)
    (y' : B ⟶ ((legs₂ D a b c).obj τ').2) :
    ∃ g : τ ⟶ τ', Nonempty (x ≫ ((legs₂ D a b c).map g).1 ≅ x') ∧
      Nonempty (y ≫ ((legs₂ D a b c).map g).2 ≅ y') := by
  obtain ⟨p, ⟨ip⟩⟩ := exists_comp_iso hx x'
  obtain ⟨q, ⟨iq⟩⟩ := exists_comp_iso hy y'
  obtain ⟨g, ⟨e⟩⟩ := ((isBiequivalence_legs₂ hD a b c).2 τ τ').essSurj.mem_essImage (p ×ₘ q)
  exact ⟨g, ⟨whiskerLeftIso x ((CategoryTheory.Prod.fst _ _).mapIso e) ≪≫ ip⟩,
    ⟨whiskerLeftIso y ((CategoryTheory.Prod.snd _ _).mapIso e) ≪≫ iq⟩⟩

/-- Four composable arrows are equivalent to those of a string. -/
theorem exists_string₄ (hD : IsSegal D) {a b c d e : O} (A : Arrow D a b) (B : Arrow D b c)
    (C : Arrow D c d) (E : Arrow D d e) :
    ∃ (τ : D.obj (op (quintuple a b c d e))) (x : A ⟶ ((legs₄ D a b c d e).obj τ).1.1.1)
      (y : B ⟶ ((legs₄ D a b c d e).obj τ).1.1.2) (z : C ⟶ ((legs₄ D a b c d e).obj τ).1.2)
      (w : E ⟶ ((legs₄ D a b c d e).obj τ).2), Bicategory.IsEquivalence x ∧
      Bicategory.IsEquivalence y ∧ Bicategory.IsEquivalence z ∧ Bicategory.IsEquivalence w := by
  obtain ⟨τ, ⟨e⟩⟩ := (isBiequivalence_legs₄ hD a b c d e).1 (((A, B), C), E)
  have η := (CategoryTheory.Prod.fst _ _).mapIso e.unit.symm
  have η' := (CategoryTheory.Prod.fst _ _).mapIso η
  have ε := (CategoryTheory.Prod.fst _ _).mapIso e.counit.symm
  have ε' := (CategoryTheory.Prod.fst _ _).mapIso ε
  exact ⟨τ, e.inv.1.1.1, e.inv.1.1.2, e.inv.1.2, e.inv.2,
    ⟨e.hom.1.1.1, ⟨(CategoryTheory.Prod.fst _ _).mapIso ε'⟩,
      ⟨(CategoryTheory.Prod.fst _ _).mapIso η'⟩⟩,
    ⟨e.hom.1.1.2, ⟨(CategoryTheory.Prod.snd _ _).mapIso ε'⟩,
      ⟨(CategoryTheory.Prod.snd _ _).mapIso η'⟩⟩,
    ⟨e.hom.1.2, ⟨(CategoryTheory.Prod.snd _ _).mapIso ε⟩,
      ⟨(CategoryTheory.Prod.snd _ _).mapIso η⟩⟩,
    ⟨e.hom.2, ⟨(CategoryTheory.Prod.snd _ _).mapIso e.counit.symm⟩,
      ⟨(CategoryTheory.Prod.snd _ _).mapIso e.unit.symm⟩⟩⟩

/-- Maps of the arrows of a string of four arrows are those of a map of strings. -/
theorem exists_map₄ (hD : IsSegal D) {a b c d e : O} {τ τ' : D.obj (op (quintuple a b c d e))}
    {A : Arrow D a b} {B : Arrow D b c} {C : Arrow D c d} {E : Arrow D d e}
    {x : A ⟶ ((legs₄ D a b c d e).obj τ).1.1.1} {y : B ⟶ ((legs₄ D a b c d e).obj τ).1.1.2}
    {z : C ⟶ ((legs₄ D a b c d e).obj τ).1.2} {w : E ⟶ ((legs₄ D a b c d e).obj τ).2}
    (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y)
    (hz : Bicategory.IsEquivalence z) (hw : Bicategory.IsEquivalence w)
    (x' : A ⟶ ((legs₄ D a b c d e).obj τ').1.1.1) (y' : B ⟶ ((legs₄ D a b c d e).obj τ').1.1.2)
    (z' : C ⟶ ((legs₄ D a b c d e).obj τ').1.2) (w' : E ⟶ ((legs₄ D a b c d e).obj τ').2) :
    ∃ g : τ ⟶ τ', Nonempty (x ≫ ((legs₄ D a b c d e).map g).1.1.1 ≅ x') ∧
      Nonempty (y ≫ ((legs₄ D a b c d e).map g).1.1.2 ≅ y') ∧
      Nonempty (z ≫ ((legs₄ D a b c d e).map g).1.2 ≅ z') ∧
      Nonempty (w ≫ ((legs₄ D a b c d e).map g).2 ≅ w') := by
  obtain ⟨p, ⟨ip⟩⟩ := exists_comp_iso hx x'
  obtain ⟨q, ⟨iq⟩⟩ := exists_comp_iso hy y'
  obtain ⟨r, ⟨ir⟩⟩ := exists_comp_iso hz z'
  obtain ⟨s, ⟨is⟩⟩ := exists_comp_iso hw w'
  obtain ⟨g, ⟨e⟩⟩ := ((isBiequivalence_legs₄ hD a b c d e).2 τ τ').essSurj.mem_essImage
    (((p ×ₘ q) ×ₘ r) ×ₘ s)
  have e₁ := (CategoryTheory.Prod.fst _ _).mapIso e
  have e₂ := (CategoryTheory.Prod.fst _ _).mapIso e₁
  exact ⟨g, ⟨whiskerLeftIso x ((CategoryTheory.Prod.fst _ _).mapIso e₂) ≪≫ ip⟩,
    ⟨whiskerLeftIso y ((CategoryTheory.Prod.snd _ _).mapIso e₂) ≪≫ iq⟩,
    ⟨whiskerLeftIso z ((CategoryTheory.Prod.snd _ _).mapIso e₁) ≪≫ ir⟩,
    ⟨whiskerLeftIso w ((CategoryTheory.Prod.snd _ _).mapIso e) ≪≫ is⟩⟩

namespace TricategoryData

variable (T : TricategoryData D)

/-- The pentagonator of a Segal diagram. -/
theorem exists_pentagonator (hD : IsSegal D) :
    ∃ π : ∀ {a b c d e : O} (A : Arrow D a b) (B : Arrow D b c) (C : Arrow D c d) (E : Arrow D d e),
        compHom T.comp (assocApp T.associator A B C) (𝟙 E) ≫
            assocApp T.associator A (compObj T.comp B C) E ≫
            compHom T.comp (𝟙 A) (assocApp T.associator B C E) ≅
          assocApp T.associator (compObj T.comp A B) C E ≫
            assocApp T.associator A B (compObj T.comp C E),
      ∀ (s : LabelledSimplex O) (τ : D.obj (op s)), (T.string s τ).PentagonatorOver π := by
  have h₀₁ : (0 : Fin 5) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 5) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 5) ≤ 3 := by decide
  have h₃₄ : (3 : Fin 5) ≤ 4 := by decide
  choose τ₀ x₀ y₀ z₀ w₀ hx₀ hy₀ hz₀ hw₀ using fun {a b c d e : O} (A : Arrow D a b)
    (B : Arrow D b c) (C : Arrow D c d) (E : Arrow D d e) => exists_string₄ hD A B C E
  choose t ht using fun {a b c d e : O} (A : Arrow D a b) (B : Arrow D b c) (C : Arrow D c d)
      (E : Arrow D d e) =>
    let S := T.string (quintuple a b c d e) (τ₀ A B C E)
    TriangleComm.exists_iso (S.isEquivalence_fold h₀₁ (h₁₂.trans (h₂₃.trans h₃₄)) (hx₀ A B C E)
      (S.isEquivalence_fold h₁₂ (h₂₃.trans h₃₄) (hy₀ A B C E)
        (S.isEquivalence_fold h₂₃ h₃₄ (hz₀ A B C E) (hw₀ A B C E))))
      (S.leftPath h₀₁ h₁₂ h₂₃ h₃₄ (x₀ A B C E) (y₀ A B C E) (z₀ A B C E) (w₀ A B C E))
      (S.rightPath h₀₁ h₁₂ h₂₃ h₃₄ (x₀ A B C E) (y₀ A B C E) (z₀ A B C E) (w₀ A B C E))
  have key : ∀ (v : Fin 5 → O) (τ : D.obj (op ⟨4, v⟩)) (A : Arrow D (v 0) (v 1))
      (B : Arrow D (v 1) (v 2)) (C : Arrow D (v 2) (v 3)) (E : Arrow D (v 3) (v 4))
      (x : A ⟶ (T.string ⟨4, v⟩ τ).arr 0 1 h₀₁) (y : B ⟶ (T.string ⟨4, v⟩ τ).arr 1 2 h₁₂)
      (z : C ⟶ (T.string ⟨4, v⟩ τ).arr 2 3 h₂₃) (w : E ⟶ (T.string ⟨4, v⟩ τ).arr 3 4 h₃₄),
      TriangleComm ((T.string ⟨4, v⟩ τ).leftPath h₀₁ h₁₂ h₂₃ h₃₄ x y z w)
        ((T.string ⟨4, v⟩ τ).rightPath h₀₁ h₁₂ h₂₃ h₃₄ x y z w) (t A B C E).hom := by
    intro v
    obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, v = ![a, b, c, d, e] :=
      ⟨v 0, v 1, v 2, v 3, v 4,
        funext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl⟩
    intro τ (A : Arrow D a b) (B : Arrow D b c) (C : Arrow D c d) (E : Arrow D d e) x y z w
    obtain ⟨g, ⟨ix⟩, ⟨iy⟩, ⟨iz⟩, ⟨iw⟩⟩ :=
      exists_map₄ hD (hx₀ A B C E) (hy₀ A B C E) (hz₀ A B C E) (hw₀ A B C E) x y z w
    exact (T.map g).pentagon ix iy iz iw (ht A B C E)
  refine ⟨t, fun s τ {i j k l m} ij jk kl lm A B C E x y z w => ?_⟩
  let θ : Fin 5 →o Fin (s.len + 1) := ⟨![i, j, k, l, m], Fin.monotone_iff_le_succ.2 fun p =>
    match p with | 0 => ij | 1 => jk | 2 => kl | 3 => lm⟩
  have h := key (s.vert ∘ θ) ((restrict D s θ).obj τ)
  rw [T.string_restrict s θ τ] at h
  exact h A B C E x y z w

/-- Cells between composites of two arrows that lie over every string, if the property `P` of lying
over a string holds for a cell over every string that the arrows are equivalent to, and is respected
by maps of strings and by faces. -/
theorem exists_cells₂ (hD : IsSegal D)
    {X Y : ∀ {a b c : O}, Arrow D a b → Arrow D b c → Arrow D a c}
    {f g : ∀ {a b c : O} (A : Arrow D a b) (B : Arrow D b c), X A B ⟶ Y A B}
    (P : ∀ {n : ℕ} {v : Fin (n + 1) → O}
      (S : ArrowString T.associator T.leftUnitor T.rightUnitor v) {i j k : Fin (n + 1)}
      (ij : i ≤ j) (jk : j ≤ k) {A : Arrow D (v i) (v j)} {B : Arrow D (v j) (v k)}
      (_ : A ⟶ S.arr i j ij) (_ : B ⟶ S.arr j k jk), (f A B ⟶ g A B) → Prop)
    (hP : ∀ {n : ℕ} {v : Fin (n + 1) → O}
      (S : ArrowString T.associator T.leftUnitor T.rightUnitor v) {i j k : Fin (n + 1)}
      (ij : i ≤ j) (jk : j ≤ k) {A : Arrow D (v i) (v j)} {B : Arrow D (v j) (v k)}
      (x : A ⟶ S.arr i j ij) (y : B ⟶ S.arr j k jk), Bicategory.IsEquivalence x →
        Bicategory.IsEquivalence y → ∃ t : f A B ≅ g A B, P S ij jk x y t.hom)
    (hmap : ∀ {n : ℕ} {v : Fin (n + 1) → O}
      {S S' : ArrowString T.associator T.leftUnitor T.rightUnitor v} (M : S.Map S')
      {i j k : Fin (n + 1)} {ij : i ≤ j} {jk : j ≤ k} {A : Arrow D (v i) (v j)}
      {B : Arrow D (v j) (v k)} {x : A ⟶ S.arr i j ij} {y : B ⟶ S.arr j k jk}
      {x' : A ⟶ S'.arr i j ij} {y' : B ⟶ S'.arr j k jk} (_ : x ≫ M.app ij ≅ x')
      (_ : y ≫ M.app jk ≅ y') {t : f A B ⟶ g A B}, P S ij jk x y t → P S' ij jk x' y' t)
    (hcomap : ∀ {m n : ℕ} {v : Fin (n + 1) → O}
      (S : ArrowString T.associator T.leftUnitor T.rightUnitor v) (θ : Fin (m + 1) →o Fin (n + 1))
      {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) {A : Arrow D (v (θ i)) (v (θ j))}
      {B : Arrow D (v (θ j)) (v (θ k))} {x : A ⟶ S.arr (θ i) (θ j) (θ.monotone ij)}
      {y : B ⟶ S.arr (θ j) (θ k) (θ.monotone jk)} {t : f A B ⟶ g A B},
      P (S.comap θ) ij jk x y t → P S (θ.monotone ij) (θ.monotone jk) x y t) :
    ∃ μ : ∀ {a b c : O} (A : Arrow D a b) (B : Arrow D b c), f A B ≅ g A B,
      ∀ (s : LabelledSimplex O) (τ : D.obj (op s)) {i j k : Fin (s.len + 1)} (ij : i ≤ j)
        (jk : j ≤ k) {A : Arrow D (s.vert i) (s.vert j)} {B : Arrow D (s.vert j) (s.vert k)}
        (x : A ⟶ (T.string s τ).arr i j ij) (y : B ⟶ (T.string s τ).arr j k jk),
        P (T.string s τ) ij jk x y (μ A B).hom := by
  have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  choose τ₀ x₀ y₀ hx₀ hy₀ using fun {a b c : O} (A : Arrow D a b) (B : Arrow D b c) =>
    exists_string₂ hD A B
  choose t ht using fun {a b c : O} (A : Arrow D a b) (B : Arrow D b c) =>
    hP (T.string (triple a b c) (τ₀ A B)) h₀₁ h₁₂ (x₀ A B) (y₀ A B) (hx₀ A B) (hy₀ A B)
  have key : ∀ (w : Fin 3 → O) (τ : D.obj (op ⟨2, w⟩)) (A : Arrow D (w 0) (w 1))
      (B : Arrow D (w 1) (w 2)) (x : A ⟶ (T.string ⟨2, w⟩ τ).arr 0 1 h₀₁)
      (y : B ⟶ (T.string ⟨2, w⟩ τ).arr 1 2 h₁₂), P (T.string ⟨2, w⟩ τ) h₀₁ h₁₂ x y (t A B).hom := by
    intro w
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, w = ![a, b, c] :=
      ⟨w 0, w 1, w 2, funext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl⟩
    intro τ (A : Arrow D a b) (B : Arrow D b c) x y
    obtain ⟨g, ⟨ix⟩, ⟨iy⟩⟩ := exists_map₂ hD (hx₀ A B) (hy₀ A B) x y
    exact hmap (T.map g) ix iy (ht A B)
  refine ⟨t, fun s τ {i j k} ij jk A B x y => ?_⟩
  let θ : Fin 3 →o Fin (s.len + 1) := ⟨![i, j, k], Fin.monotone_iff_le_succ.2 fun p =>
    match p with | 0 => ij | 1 => jk⟩
  have h := key (s.vert ∘ θ) ((restrict D s θ).obj τ)
  rw [T.string_restrict s θ τ] at h
  exact hcomap (T.string s τ) θ h₀₁ h₁₂ (h A B x y)

/-- The middle unit cells of a Segal diagram. -/
theorem exists_middleUnit (hD : IsSegal D) :
    ∃ μ : ∀ {a b c : O} (A : Arrow D a b) (B : Arrow D b c),
        assocApp T.associator A (idObj T.id b) B ≫ compHom T.comp (𝟙 A) (lApp T.leftUnitor B) ≅
          compHom T.comp (rApp T.rightUnitor A) (𝟙 B),
      ∀ (s : LabelledSimplex O) (τ : D.obj (op s)), (T.string s τ).MiddleUnitOver μ :=
  T.exists_cells₂ hD
    (f := fun A B => assocApp T.associator A (idObj T.id _) B ≫
      compHom T.comp (𝟙 A) (lApp T.leftUnitor B))
    (g := fun A B => compHom T.comp (rApp T.rightUnitor A) (𝟙 B))
    (fun S _ _ _ ij jk _ _ x y t =>
      TriangleComm (S.middleSource ij jk x y) (S.middleTarget ij jk x y) t)
    (fun S _ _ _ ij jk _ _ _ _ hx hy =>
      TriangleComm.exists_iso (S.isEquivalence_fold ij jk hx hy) _ _)
    (fun M _ _ _ _ _ _ _ _ _ _ _ ix iy _ h => M.middle ix iy h)
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- The left unit cells of a Segal diagram. -/
theorem exists_leftUnit (hD : IsSegal D) :
    ∃ ℓ : ∀ {a b c : O} (A : Arrow D a b) (B : Arrow D b c),
        assocApp T.associator (idObj T.id a) A B ≫ lApp T.leftUnitor (compObj T.comp A B) ≅
          compHom T.comp (lApp T.leftUnitor A) (𝟙 B),
      ∀ (s : LabelledSimplex O) (τ : D.obj (op s)), (T.string s τ).LeftUnitOver ℓ :=
  T.exists_cells₂ hD
    (f := fun A B => assocApp T.associator (idObj T.id _) A B ≫
      lApp T.leftUnitor (compObj T.comp A B))
    (g := fun A B => compHom T.comp (lApp T.leftUnitor A) (𝟙 B))
    (fun S _ _ _ ij jk _ _ x y t =>
      TriangleComm (S.leftSource ij jk x y) (S.leftTarget ij jk x y) t)
    (fun S _ _ _ ij jk _ _ _ _ hx hy =>
      TriangleComm.exists_iso (S.isEquivalence_fold ij jk hx hy) _ _)
    (fun M _ _ _ _ _ _ _ _ _ _ _ ix iy _ h => M.left ix iy h)
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- The right unit cells of a Segal diagram. -/
theorem exists_rightUnit (hD : IsSegal D) :
    ∃ ρ : ∀ {a b c : O} (A : Arrow D a b) (B : Arrow D b c),
        assocApp T.associator A B (idObj T.id c) ≫ compHom T.comp (𝟙 A) (rApp T.rightUnitor B) ≅
          rApp T.rightUnitor (compObj T.comp A B),
      ∀ (s : LabelledSimplex O) (τ : D.obj (op s)), (T.string s τ).RightUnitOver ρ :=
  T.exists_cells₂ hD
    (f := fun A B => assocApp T.associator A B (idObj T.id _) ≫
      compHom T.comp (𝟙 A) (rApp T.rightUnitor B))
    (g := fun A B => rApp T.rightUnitor (compObj T.comp A B))
    (fun S _ _ _ ij jk _ _ x y t =>
      TriangleComm (S.rightSource ij jk x y) (S.rightTarget ij jk x y) t)
    (fun S _ _ _ ij jk _ _ _ _ hx hy =>
      TriangleComm.exists_iso (S.isEquivalence_fold ij jk hx hy) _ _)
    (fun M _ _ _ _ _ _ _ _ _ _ _ ix iy _ h => M.right ix iy h)
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h

end TricategoryData

end StatementNotions.SegalTricategory
