import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtBasis
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChernPowers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ProjectorStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.TrivialLines

/-!
# The projective bundle formula for trivial vector bundles

The classes on the lines in a trivial vector bundle are the polynomials in the Chern class of the
tautological character, of degree less than the rank, with classes on the quotient stack as
coefficients.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.inverseImagePow`: the powers of a Chern class, as
  classes on inverse images.

## Main results

* `WebsterWilliamson.QuotientStack.VectorBundle.isExtBasis_of_value_eq_one`: the powers are a basis.
-/

universe w

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology

noncomputable section

theorem StatementNotions.EtaleCohomology.extMap_refl {A B : Type*} [Category* A] [Abelian A]
    [HasExt.{w} A] [Category* B] [Abelian B] [HasExt.{w} B] (R : Type*) [CommRing R] [Linear R A]
    [Linear R B] (V : A ⥤ B) [V.Additive] [V.Linear R] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] {X Y : A} {Y' : B} (f : V.obj Y ≅ Y') {n : ℕ} (x : Ext X Y n) :
    extMap R V (.refl _) f n x = (x.mapExactFunctor V).comp (Ext.mk₀ f.hom) (add_zero n) := by
  rw [extMap_apply, Iso.refl_inv, Ext.mk₀_id_comp]

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

section Square

variable [IsAlgClosed F] {S T U : QuotientStack k} {ρ : Map S T} (hρ : ρ.IsSmooth) {ψ : Map U S}
  {ι : Type} [Finite ι] (hψ : ψ.IsAffineBundle ι) {π : Map U T} (hπ : π.IsSmooth) (h : ρ.comp ψ = π)
  (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ)

include h hψ

/-- The composition with an affine bundle changes neither the kernel nor the image of the inverse
image of classes. -/
theorem mapExtAddHom_comp_of_isAffineBundle :
    (Function.Surjective ((inverseImage hπ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) n) ↔
      Function.Surjective ((inverseImage hρ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) n)) ∧
    ∀ x : Ext X (constantSheaf F ℓ ∅ b) n, x.mapExactFunctor (inverseImage hπ ℤ_[ℓ]) = 0 ↔
      x.mapExactFunctor (inverseImage hρ ℤ_[ℓ]) = 0 := by
  obtain ⟨E, hE⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ])
    (inverseImage_comp (F := F) hρ hψ.isSmooth hπ ℤ_[ℓ] h) (.refl _) (constantIso F hρ ℓ b) n
  have hb := bijective_mapExtAddHom_constantSheaf hψ ((inverseImage hρ ℤ_[ℓ]).obj X) ∅ b n
  let r := extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) (.refl ((inverseImage hρ ℤ_[ℓ]).obj X))
    (constantIso F hρ ℓ b) n
  let s := (inverseImage hψ.isSmooth ℤ_[ℓ]).mapExtAddHom ((inverseImage hρ ℤ_[ℓ]).obj X)
    (constantSheaf F ℓ ∅ b) n
  let t := (inverseImage hπ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) n
  replace hE (x) : s (r x) = E (t x) := hE x
  constructor
  · calc
      Function.Surjective t ↔ Function.Surjective (E ∘ t) := (E.toEquiv.comp_surjective t).symm
      _ ↔ Function.Surjective (s ∘ r) := .of_eq (congrArg Function.Surjective (funext hE).symm)
      _ ↔ Function.Surjective r := (Equiv.ofBijective s hb).comp_surjective r
      _ ↔ _ := surjective_extMap_iff _ _
  · intro x
    calc
      t x = 0 ↔ E (t x) = 0 := EmbeddingLike.map_eq_zero_iff.symm
      _ ↔ r x = 0 := by rw [← hE, map_eq_zero_iff s hb.1]
      _ ↔ _ := extMap_eq_zero_iff _ _ x

end Square

namespace ChernClasses

variable (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k} (χ : Character S)
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}

theorem comp_pow_succ' {i : ℕ} {b b' b'' : ℤ} {n m p : ℕ} (hb : b + (i + 1 : ℕ) = b'')
    (hn : n + 2 * (i + 1) = p) (hb' : b + i = b') (hb'' : b' + 1 = b'') (hm : n + 2 * i = m)
    (hp : m + 2 = p) (x : Ext P (constantSheaf F ℓ ∅ b) n) : x.comp (c.pow χ (i + 1) hb) hn =
      (x.comp (c.pow χ i hb') hm).comp (c.chern χ hb'') hp := by
  induction i generalizing b n with
  | zero =>
    obtain rfl : b = b' := (add_zero b).symm.trans hb'
    subst hm
    exact (c.comp_pow_one χ hb hn hb'' x).trans
      (congrArg (Ext.comp · (c.chern χ hb'') hp) (c.comp_pow_zero χ x).symm)
  | succ i ih =>
    have hb₁ : b + 1 + (i + 1 : ℕ) = b'' := by rw [← hb]; push_cast; ring
    have hb₂ : b + 1 + (i : ℕ) = b' := by rw [← hb']; push_cast; ring
    rw [c.comp_pow_succ χ hb hn rfl hb₁ rfl (by omega), ih hb₁ _ hb₂ (by omega),
      c.comp_pow_succ χ hb' hm rfl hb₂ rfl]

theorem mem_multiples_iff {n : ℕ} {b : ℤ} {m : ℕ} {x : Ext P (constantSheaf F ℓ ∅ b) m} :
    x ∈ c.multiples P (fun _ : Fin n ↦ χ) b m ↔ c.IsMultiple χ n x := by
  induction n generalizing b m with
  | zero =>
    exact ⟨fun _ ↦ .inr ⟨b, m, add_zero b, add_zero m, x, c.comp_pow_zero χ x⟩, fun _ ↦ trivial⟩
  | succ n ih =>
    constructor
    · rintro (rfl | ⟨b', m', hb, rfl, y, hy, rfl⟩)
      · exact .inl rfl
      · obtain rfl | ⟨a, l, ha, rfl, z, rfl⟩ := ih.1 hy
        · exact .inl (Ext.zero_comp ..)
        · exact .inr ⟨a, l, by rw [← hb, ← ha]; push_cast; ring, by omega, z,
            c.comp_pow_succ' χ _ _ ha hb rfl rfl z⟩
    · rintro (rfl | ⟨a, l, ha, rfl, z, rfl⟩)
      · exact .inl rfl
      · refine .inr ⟨a + n, l + 2 * n, by rw [← ha]; push_cast; ring, by omega, _,
          ih.2 (.inr ⟨a, l, rfl, rfl, z, rfl⟩), ?_⟩
        exact (c.comp_pow_succ' χ _ _ rfl _ rfl _ z).symm

variable {T : QuotientStack k} {ρ : Map S T} (hρ : ρ.IsSmooth)

/-- The powers of the Chern class of a character of the source of a map, as classes on the inverse
images of constant sheaves. -/
def inverseImagePow (b : ℤ) (i : ℕ) :
    Ext ((inverseImage hρ ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ (b - i))) (constantSheaf F ℓ ∅ b)
      (2 * i) :=
  (Ext.mk₀ (constantIso F hρ ℓ (b - i)).hom).comp (c.pow χ i (sub_add_cancel b _)) (zero_add _)

/-- The inverse image of the product with a power of the Chern class of a character. -/
theorem extMap_comp_pow {P₀ : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    (e : (inverseImage hρ ℤ_[ℓ]).obj P₀ ≅ P) {χ' : Character T} (hχ : χ'.pullback ρ = χ) {i : ℕ}
    {b b' : ℤ} (hb : b + i = b') {n m : ℕ} (hm : n + 2 * i = m)
    (x : Ext P₀ (constantSheaf F ℓ ∅ b) n) :
    extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) e (constantIso F hρ ℓ b') m (x.comp (c.pow χ' i hb) hm) =
      (extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) e (constantIso F hρ ℓ b) n x).comp (c.pow χ i hb)
        hm := by
  subst hχ
  induction i generalizing b n with
  | zero =>
    obtain rfl : b = b' := (add_zero b).symm.trans hb
    subst hm
    exact (congrArg (extMap _ _ _ _ _) (c.comp_pow_zero χ' x)).trans (c.comp_pow_zero _ _).symm
  | succ i ih =>
    have hb' : b + 1 + i = b' := by rw [← hb]; push_cast; ring
    rw [c.comp_pow_succ χ' hb hm rfl hb' rfl (by omega), ih,
      c.comp_pow_succ _ hb hm rfl hb' rfl (by omega)]
    exact congrArg (Ext.comp · _ _) (extMap_comp_chern hρ e c (fun _ _ _ _ ↦ rfl) rfl x)

end ChernClasses

section Comp

variable {S T U : QuotientStack k} {ρ : Map S T} (hρ : ρ.IsSmooth) {θ : Map U S} (hθ : θ.IsSmooth)
  {π : Map U T} (hπ : π.IsSmooth) (h : ρ.comp θ = π)
  (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ) (c : ChernClasses.{w} k F ℓ)

include h in
/-- The inverse images of the multiples of the powers of a Chern class are multiples of the powers
of its inverse image. -/
theorem exists_map_extTerm :
    ∃ r : Ext ((inverseImage hρ ℤ_[ℓ]).obj X) (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]]
        Ext ((inverseImage hπ ℤ_[ℓ]).obj X) (constantSheaf F ℓ ∅ b) n,
      (Function.Surjective r ↔ Function.Surjective ((inverseImage hθ ℤ_[ℓ]).mapExtAddHom
        ((inverseImage hρ ℤ_[ℓ]).obj X) (constantSheaf F ℓ ∅ b) n)) ∧
      (∀ x, r x = 0 ↔ x.mapExactFunctor (inverseImage hθ ℤ_[ℓ]) = 0) ∧
      ∀ (χ : Character S) {a : ℕ} (i : Fin a)
        (y : 2 * (i : ℕ) ≤ n → Ext X (constantSheaf F ℓ ∅ (b - (i : ℕ))) (n - 2 * (i : ℕ))),
        r (extTerm (inverseImage hρ ℤ_[ℓ]) (fun i : Fin a ↦ c.inverseImagePow χ hρ b i) i y) =
          extTerm (inverseImage hπ ℤ_[ℓ])
            (fun i : Fin a ↦ c.inverseImagePow (χ.pullback θ) hπ b i) i y := by
  subst h
  let e := inverseImageCompIso @hθ @hρ X
  refine ⟨extMap ℤ_[ℓ] (inverseImage hθ ℤ_[ℓ]) e (constantIso F hθ ℓ b) n,
    surjective_extMap_iff _ _, extMap_eq_zero_iff _ _, fun χ a i y ↦ ?_⟩
  rw [extTerm, extTerm]
  split_ifs with hi
  · have h₁ := extMap_extMap ℤ_[ℓ] _ (inverseImageComp F ℓ @hθ @hρ) (e := .refl _) (e' := e)
      (e'' := .refl _) (by
        rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
          Category.comp_id]
        rfl) (map_constantIso @hθ @hρ _) (y hi)
    rw [extMap_refl, extMap_refl] at h₁
    refine (congrArg (extMap ℤ_[ℓ] _ e _ n) (Ext.comp_assoc_of_second_deg_zero ..).symm).trans
      ((c.extMap_comp_pow _ @hθ e rfl _ _ _).trans ?_)
    rw [h₁]
    exact Ext.comp_assoc_of_second_deg_zero ..
  · exact map_zero _

end Comp

/-- An inverse image times a power of the Chern class of the new character of a trivial gerbe. -/
theorem gerbe.powTerm_refl (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k}
    {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ} {n a : ℕ} (i : Fin a)
    (y : 2 * (i : ℕ) ≤ n → Ext X (constantSheaf F ℓ ∅ (b - (i : ℕ))) (n - 2 * (i : ℕ))) :
    powTerm c (.refl _) i y = extTerm (inverseImage (isSmooth_projection S) ℤ_[ℓ])
      (fun i : Fin a ↦ c.inverseImagePow (character S) (isSmooth_projection S) b i) i y := by
  rw [powTerm, extTerm]
  split_ifs with h
  · rw [extMap_refl]
    exact Ext.comp_assoc_of_second_deg_zero ..
  · rfl

namespace VectorBundle

variable {S : QuotientStack k} {ι : Type} [Fintype ι] [DecidableEq ι] (V : VectorBundle S ι)

omit [Fintype k] in
theorem isSmooth_toGerbe : V.toGerbe.IsSmooth :=
  (gerbe.isPuncture_splitting (1 : Character S)).isSmooth.comp V.isSmooth_projection

variable (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F]
  (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A), V.value A g = 1) (b : ℤ) (n : ℕ)

include hV

/-- All classes on the lines in a trivial vector bundle come from the trivial gerbe, and those that
vanish are the multiples of a power of the Chern class. -/
theorem mapExtAddHom_toGerbe {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {P : Sheaf (etaleTopology S.gerbe F) (ModuleCat.{0} ℤ_[ℓ])}
    (e : (inverseImage (gerbe.isSmooth_projection S) ℤ_[ℓ]).obj X ≅ P) : Function.Surjective
      ((inverseImage V.isSmooth_toGerbe ℤ_[ℓ]).mapExtAddHom P (constantSheaf F ℓ ∅ b) n) ∧
        ∀ x : Ext P (constantSheaf F ℓ ∅ b) n,
          x.mapExactFunctor (inverseImage V.isSmooth_toGerbe ℤ_[ℓ]) = 0 ↔
            c.IsMultiple (gerbe.character S) (Fintype.card ι) x := by
  let χ (_ : Fin (Fintype.card ι)) : Character S.gerbe := gerbe.character S
  let ν := (lineSum.projection χ).comp (lineSum.nonzeroPart χ).inclusion
  have hν : ν.IsSmooth := (lineSum.isAffineBundle_projection χ).isSmooth.comp
    (lineSum.nonzeroPart χ).isSmooth_inclusion
  have hψ := V.isAffineBundle_vectorMap hV (Fintype.equivFin ι).symm
  have hq := lineSum.isAffineBundle_projection fun _ : Unit ↦ (1 : Character V.lines)
  have hπ : (V.toGerbe.comp (lineSum.projection fun _ : Unit ↦ (1 : Character V.lines))).IsSmooth :=
    V.isSmooth_toGerbe.comp hq.isSmooth
  have h₁ := lineSum.mapExtAddHom_nonzeroPart χ c P
    (fun _ _ _ hb _ ↦ gerbe.eq_zero_of_comp_character c e hb rfl) hν rfl b n
  have h₂ := mapExtAddHom_comp_of_isAffineBundle hν hψ hπ rfl P b n
  have h₃ := mapExtAddHom_comp_of_isAffineBundle V.isSmooth_toGerbe hq hπ rfl P b n
  exact ⟨h₃.1.1 (h₂.1.2 h₁.1), fun x ↦ (h₃.2 x).symm.trans ((h₂.2 x).trans
    ((h₁.2 x).trans (c.mem_multiples_iff _)))⟩

/-- **The projective bundle formula** for a trivial vector bundle: the powers of the Chern class of
the tautological character are a basis of the classes on the lines. -/
theorem isExtBasis_of_value_eq_one (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    IsExtBasis (inverseImage V.isSmooth_projection ℤ_[ℓ]) (fun i : Fin (Fintype.card ι) ↦
      c.inverseImagePow V.lineCharacter V.isSmooth_projection b i) X n := by
  intro w
  obtain ⟨h₁, h₂⟩ := V.mapExtAddHom_toGerbe c hV b n (.refl _)
  obtain ⟨r, hr, hr', h⟩ := exists_map_extTerm @(@gerbe.isSmooth_projection _ _ S)
    @(@isSmooth_toGerbe _ _ _ _ _ _ V) @(@isSmooth_projection _ _ _ _ _ _ V) rfl X b n c
  obtain ⟨z, rfl⟩ := hr.2 h₁ w
  refine (existsUnique_congr fun y ↦ ?_).1
    (gerbe.existsUnique_pow c (.refl _) (Fintype.card ι) z)
  rw [← h₂, ← hr', map_sub, map_sum, sub_eq_zero, eq_comm]
  exact Eq.congr_left (Finset.sum_congr rfl fun i _ ↦
    (congrArg r (gerbe.powTerm_refl c i (y i))).trans (h _ i (y i)))

end VectorBundle

end WebsterWilliamson.QuotientStack
