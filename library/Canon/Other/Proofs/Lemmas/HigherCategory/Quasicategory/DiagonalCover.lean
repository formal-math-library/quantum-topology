import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap

/-!
# Siftedness over a base from a cover

Let a monotone family of subcomplexes of a right fibration `p : K ⟶ S` over a quasicategory
consist of right fibrations over `S` with weakly equivalent diagonal base changes. If on the
fibres, and on the products of two fibres, the mapping simplices of the family model the whole,
then `p` has this property too.

## Main results

* `SSet.IsDiagonalEquivalence.of_cover`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {S K T : SSet.{u}} (F : T _⦋0⦌ → K.Subcomplex) (p : K ⟶ S)

/-- The values of a family in the fibre over a vertex. -/
abbrev fibreFamily (s : (Δ[0] : SSet.{u}) ⟶ S) (t : T _⦋0⦌) :
    (vertexFibre p s : SSet.{u}).Subcomplex :=
  (F t).preimage (vertexFibre p s).ι

/-- The pairs of simplices in the values of two families. -/
def pairFamily {K₁ K₂ : SSet.{u}} (A : T _⦋0⦌ → K₁.Subcomplex) (B : T _⦋0⦌ → K₂.Subcomplex)
    (t : T _⦋0⦌) : (K₁ ⊗ K₂).Subcomplex :=
  (A t).preimage (fst _ _) ⊓ (B t).preimage (snd _ _)

namespace baseChange

/-- The values of a family in the base change along the slice under a vertex. -/
noncomputable abbrev complexFamily (s : (Δ[0] : SSet.{u}) ⟶ S) (t : T _⦋0⦌) :
    (complex (coconeSpace_o.apex s) p : SSet.{u}).Subcomplex :=
  (F t).preimage ((complex (coconeSpace_o.apex s) p).ι ≫ fst _ _)

/-- The inclusion of the fibres preserves the values of a family. -/
theorem fibreFamily_le (s : (Δ[0] : SSet.{u}) ⟶ S) (t : T _⦋0⦌) :
    fibreFamily F p s t ≤ (complexFamily F p s t).preimage
      (fibreInclusion (coconeSpace_o.apex s) (coconeSpace_o.constantCocone_apex s) p) :=
  fun _ _ hx ↦ hx

variable {F p}

/-- In a value which is a right fibration the fibre is weakly equivalent to the base change. -/
theorem isWeakEquivalence_fibreMap (s : (Δ[0] : SSet.{u}) ⟶ S) (t : T _⦋0⦌)
    (hR : IsRightFibration_o ((F t).ι ≫ p)) :
    Canon.IsWeakEquivalence (mappingSimplex.fibreMap (fibreFamily_le F p s) t) := by
  let P := (F t).ι ≫ p
  let C := complex (coconeSpace_o.apex s) P
  let g : (fibreFamily F p s t : SSet.{u}) ⟶ (vertexFibre P s : SSet.{u}) :=
    { app := fun m ↦ ↾fun z ↦ ⟨⟨z.1.1, z.2⟩, z.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  let g' : (C : SSet.{u}) ⟶ (complexFamily F p s t : SSet.{u}) :=
    { app := fun m ↦ ↾fun z ↦ ⟨⟨(z.1.1.1, z.1.2), z.2⟩, z.1.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso g := ⟨⟨
    { app := fun m ↦ ↾fun z ↦ ⟨⟨z.1.1, z.2⟩, z.1.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have : IsIso g' := ⟨⟨
    { app := fun m ↦ ↾fun z ↦ ⟨(⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have e : mappingSimplex.fibreMap (fibreFamily_le F p s) t =
      g ≫ fibreInclusion (coconeSpace_o.apex s) (coconeSpace_o.constantCocone_apex s) P ≫ g' :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso g).comp
    ((coconeSpace_o.isWeakEquivalence_fibreInclusion s hR).comp
      (Canon.IsWeakEquivalence.of_isIso g'))

end baseChange

/-- Families of preimages of a monotone family are monotone. -/
theorem pairFamily_mono {K₁ K₂ : SSet.{u}} {A : T _⦋0⦌ → K₁.Subcomplex}
    {B : T _⦋0⦌ → K₂.Subcomplex} (hA : ∀ e : T _⦋1⦌, A (T.δ 1 e) ≤ A (T.δ 0 e))
    (hB : ∀ e : T _⦋1⦌, B (T.δ 1 e) ≤ B (T.δ 0 e)) (e : T _⦋1⦌) :
    pairFamily A B (T.δ 1 e) ≤ pairFamily A B (T.δ 0 e) :=
  fun m _ hx ↦ ⟨hA e m hx.1, hB e m hx.2⟩

/-- Along weak equivalences of two monotone families one mapping simplex of pairs models the product
if and only if the other does. -/
theorem isWeakEquivalence_snd_pairFamily_iff {K₁ K₂ K₁' K₂' : SSet.{u}}
    {A' : T _⦋0⦌ → K₁'.Subcomplex} {B' : T _⦋0⦌ → K₂'.Subcomplex}
    {A : T _⦋0⦌ → K₁.Subcomplex} {B : T _⦋0⦌ → K₂.Subcomplex}
    (hA' : ∀ e : T _⦋1⦌, A' (T.δ 1 e) ≤ A' (T.δ 0 e))
    (hB' : ∀ e : T _⦋1⦌, B' (T.δ 1 e) ≤ B' (T.δ 0 e))
    (hA : ∀ e : T _⦋1⦌, A (T.δ 1 e) ≤ A (T.δ 0 e))
    (hB : ∀ e : T _⦋1⦌, B (T.δ 1 e) ≤ B (T.δ 0 e))
    {g₁ : K₁' ⟶ K₁} {g₂ : K₂' ⟶ K₂}
    (hle₁ : ∀ t, A' t ≤ (A t).preimage g₁) (hle₂ : ∀ t, B' t ≤ (B t).preimage g₂)
    (hg₁ : Canon.IsWeakEquivalence g₁) (hg₂ : Canon.IsWeakEquivalence g₂)
    (h₁ : ∀ t, Canon.IsWeakEquivalence (mappingSimplex.fibreMap hle₁ t))
    (h₂ : ∀ t, Canon.IsWeakEquivalence (mappingSimplex.fibreMap hle₂ t)) :
    Canon.IsWeakEquivalence ((mappingSimplex (pairFamily A' B')).ι ≫ snd T (K₁' ⊗ K₂')) ↔
      Canon.IsWeakEquivalence ((mappingSimplex (pairFamily A B)).ι ≫ snd T (K₁ ⊗ K₂)) := by
  have hle : ∀ t, pairFamily A' B' t ≤ (pairFamily A B t).preimage (g₁ ⊗ₘ g₂) :=
    fun t m _ hx ↦ ⟨hle₁ t m hx.1, hle₂ t m hx.2⟩
  refine mappingSimplex.isWeakEquivalence_snd_iff_of_map hle (pairFamily_mono hA' hB')
    (pairFamily_mono hA hB) (hg₁.tensorHom hg₂) fun t ↦ ?_
  let u : (pairFamily A' B' t : SSet.{u}) ⟶ (A' t : SSet.{u}) ⊗ (B' t : SSet.{u}) :=
    { app := fun _ ↦ ↾fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      naturality := fun _ _ _ ↦ rfl }
  let v : (A t : SSet.{u}) ⊗ (B t : SSet.{u}) ⟶ (pairFamily A B t : SSet.{u}) :=
    { app := fun _ ↦ ↾fun z ↦ ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso u := ⟨⟨
    { app := fun _ ↦ ↾fun z ↦ ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have : IsIso v := ⟨⟨
    { app := fun _ ↦ ↾fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  rw [show mappingSimplex.fibreMap hle t = u ≫ (mappingSimplex.fibreMap hle₁ t ⊗ₘ
    mappingSimplex.fibreMap hle₂ t) ≫ v from
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl]
  exact (Canon.IsWeakEquivalence.of_isIso u).comp
    (((h₁ t).tensorHom (h₂ t)).comp (Canon.IsWeakEquivalence.of_isIso v))

namespace IsDiagonalEquivalence

open baseChange

variable {F p} [Quasicategory S]

omit [Quasicategory S] in
/-- A family whose mapping simplices model the fibres gives a map final over the base. -/
theorem isWeakEquivalence_baseChange_mappingSimplex (hp : IsRightFibration_o p)
    (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    (hR : ∀ t, IsRightFibration_o ((F t).ι ≫ p))
    (h₁ : ∀ s, Canon.IsWeakEquivalence
      ((mappingSimplex (fibreFamily F p s)).ι ≫ snd T (vertexFibre p s : SSet.{u})))
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex s)
      (π := ((mappingSimplex F).ι ≫ snd T K) ≫ p) ((mappingSimplex F).ι ≫ snd T K) rfl) := by
  let v := (mappingSimplex F).ι ≫ snd T K
  let A := baseChange.complexFamily F p s
  let g : (complex (coconeSpace_o.apex s) (v ≫ p) : SSet.{u}) ⟶ (mappingSimplex A : SSet.{u}) :=
    { app := fun m ↦ ↾fun z ↦ ⟨(z.1.1.1.1, ⟨(z.1.1.1.2, z.1.2), z.2⟩), z.1.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso g := ⟨⟨
    { app := fun m ↦ ↾fun z ↦ ⟨(⟨(z.1.1, z.1.2.1.1), z.2⟩, z.1.2.1.2), z.1.2.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have e : g ≫ (mappingSimplex A).ι ≫ snd _ _ = baseChange.map (coconeSpace_o.apex s) v rfl :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
  rw [← e]
  refine (Canon.IsWeakEquivalence.of_isIso g).comp ?_
  have hA : ∀ a : T _⦋1⦌, A (T.δ 1 a) ≤ A (T.δ 0 a) := fun a m _ hx ↦ hF a m hx
  have hle := fibreFamily_le F p s
  refine (Canon.IsWeakEquivalence.comp_iff_right (mappingSimplex.isWeakEquivalence_map hle
    (fun a m _ hx ↦ hF a m hx) hA fun t ↦ isWeakEquivalence_fibreMap s t (hR t))).1 ?_
  have e' : mappingSimplex.map hle ≫ (mappingSimplex A).ι ≫ snd _ _ =
      ((mappingSimplex (fibreFamily F p s)).ι ≫ snd _ _) ≫
        fibreInclusion (coconeSpace_o.apex s) (coconeSpace_o.constantCocone_apex s) p :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
  rw [e']
  exact (h₁ s).comp (coconeSpace_o.isWeakEquivalence_fibreInclusion s hp)

/-- If the values of a monotone family have the property and their mapping simplices model the
fibres and the products of two fibres, the right fibration has the property. -/
theorem of_cover (hp : IsRightFibration_o p) (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    (hR : ∀ t, IsRightFibration_o ((F t).ι ≫ p))
    (hD : ∀ t, IsDiagonalEquivalence ((F t).ι ≫ p))
    (h₁ : ∀ s, Canon.IsWeakEquivalence
      ((mappingSimplex (fibreFamily F p s)).ι ≫ snd T (vertexFibre p s : SSet.{u})))
    (h₂ : ∀ a b, Canon.IsWeakEquivalence
      ((mappingSimplex (pairFamily (fibreFamily F p a) (fibreFamily F p b))).ι ≫
        snd T ((vertexFibre p a : SSet.{u}) ⊗ (vertexFibre p b : SSet.{u})))) :
    IsDiagonalEquivalence p := by
  intro a b
  let v := (mappingSimplex F).ι ≫ snd T K
  let Ka := complex (coconeSpace_o.apex a) p
  let Kb := complex (coconeSpace_o.apex b) p
  let Kab := both a b p
  let P := pairFamily (complexFamily F p a) (complexFamily F p b)
  let D : T _⦋0⦌ → (Kab : SSet.{u}).Subcomplex := fun t ↦
    (F t).preimage (Kab.ι ≫ fst _ _ ≫ (Kb.ι ≫ fst _ _))
  have hDle : ∀ t, D t ≤ (P t).preimage (diagonalMap a b p) := fun t m _ hx ↦ ⟨hx, hx⟩
  have hDmono : ∀ e : T _⦋1⦌, D (T.δ 1 e) ≤ D (T.δ 0 e) := fun e m _ hx ↦ hF e m hx
  have hPmono : ∀ e : T _⦋1⦌, P (T.δ 1 e) ≤ P (T.δ 0 e) :=
    pairFamily_mono (fun e m _ hx ↦ hF e m hx) fun e m _ hx ↦ hF e m hx
  -- the values have the property
  have hfib : ∀ t, Canon.IsWeakEquivalence (mappingSimplex.fibreMap hDle t) := fun t ↦ by
    let π := (F t).ι ≫ p
    let g : (D t : SSet.{u}) ⟶ (both a b π : SSet.{u}) :=
      { app := fun m ↦ ↾fun z ↦
          ⟨(⟨(⟨z.1.1.1.1.1, z.2⟩, z.1.1.1.1.2), z.1.1.1.2⟩, z.1.1.2), z.1.2⟩
        naturality := fun _ _ _ ↦ rfl }
    let g' : (complex (coconeSpace_o.apex a) π : SSet.{u}) ⊗
        (complex (coconeSpace_o.apex b) π : SSet.{u}) ⟶ (P t : SSet.{u}) :=
      { app := fun m ↦ ↾fun z ↦ ⟨(⟨(z.1.1.1.1, z.1.1.2), z.1.2⟩,
          ⟨(z.2.1.1.1, z.2.1.2), z.2.2⟩), z.1.1.1.2, z.2.1.1.2⟩
        naturality := fun _ _ _ ↦ rfl }
    have : IsIso g := ⟨⟨
      { app := fun m ↦ ↾fun z ↦
          ⟨⟨(⟨(z.1.1.1.1.1, z.1.1.1.2), z.1.1.2⟩, z.1.2), z.2⟩, z.1.1.1.1.2⟩
        naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
    have : IsIso g' := ⟨⟨
      { app := fun m ↦ ↾fun z ↦ (⟨(⟨z.1.1.1.1, z.2.1⟩, z.1.1.1.2), z.1.1.2⟩,
          ⟨(⟨z.1.2.1.1, z.2.2⟩, z.1.2.1.2), z.1.2.2⟩)
        naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
    have e : mappingSimplex.fibreMap hDle t = g ≫ diagonalMap a b π ≫ g' :=
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
    rw [e]
    exact (Canon.IsWeakEquivalence.of_isIso g).comp
      ((hD t a b).comp (Canon.IsWeakEquivalence.of_isIso g'))
  -- their pairs model the product
  have hsnd : Canon.IsWeakEquivalence ((mappingSimplex P).ι ≫ snd T _) := by
    let ja := fibreInclusion (coconeSpace_o.apex a) (coconeSpace_o.constantCocone_apex a) p
    let jb := fibreInclusion (coconeSpace_o.apex b) (coconeSpace_o.constantCocone_apex b) p
    let Q := pairFamily (fibreFamily F p a) (fibreFamily F p b)
    have hQ : ∀ t, Q t ≤ (P t).preimage (ja ⊗ₘ jb) := fun t m _ hx ↦ ⟨hx.1, hx.2⟩
    have hQmono : ∀ e : T _⦋1⦌, Q (T.δ 1 e) ≤ Q (T.δ 0 e) :=
      pairFamily_mono (fun e m _ hx ↦ hF e m hx) fun e m _ hx ↦ hF e m hx
    have hQfib : ∀ t, Canon.IsWeakEquivalence (mappingSimplex.fibreMap hQ t) := fun t ↦ by
      let g : (Q t : SSet.{u}) ⟶ (fibreFamily F p a t : SSet.{u}) ⊗
          (fibreFamily F p b t : SSet.{u}) :=
        { app := fun m ↦ ↾fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
          naturality := fun _ _ _ ↦ rfl }
      let g' : (complexFamily F p a t : SSet.{u}) ⊗ (complexFamily F p b t : SSet.{u}) ⟶
          (P t : SSet.{u}) :=
        { app := fun m ↦ ↾fun z ↦ ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
          naturality := fun _ _ _ ↦ rfl }
      have : IsIso g := ⟨⟨
        { app := fun m ↦ ↾fun z ↦ ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
          naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
      have : IsIso g' := ⟨⟨
        { app := fun m ↦ ↾fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
          naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
      have e : mappingSimplex.fibreMap hQ t =
          g ≫ (mappingSimplex.fibreMap (fibreFamily_le F p a) t ⊗ₘ
            mappingSimplex.fibreMap (fibreFamily_le F p b) t) ≫ g' :=
        SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
      rw [e]
      exact (Canon.IsWeakEquivalence.of_isIso g).comp
        (((isWeakEquivalence_fibreMap a t (hR t)).tensorHom
          (isWeakEquivalence_fibreMap b t (hR t))).comp (Canon.IsWeakEquivalence.of_isIso g'))
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (mappingSimplex.isWeakEquivalence_map hQ hQmono hPmono hQfib)).1 ?_
    have e : mappingSimplex.map hQ ≫ (mappingSimplex P).ι ≫ snd _ _ =
        ((mappingSimplex Q).ι ≫ snd _ _) ≫ (ja ⊗ₘ jb) :=
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
    rw [e]
    exact (h₂ a b).comp ((coconeSpace_o.isWeakEquivalence_fibreInclusion a hp).tensorHom
      (coconeSpace_o.isWeakEquivalence_fibreInclusion b hp))
  -- the mapping simplex is final
  let g : (both a b (v ≫ p) : SSet.{u}) ⟶ (mappingSimplex D : SSet.{u}) :=
    { app := fun m ↦ ↾fun z ↦ ⟨(z.1.1.1.1.1.1,
        ⟨(⟨(z.1.1.1.1.1.2, z.1.1.1.2), z.1.1.2⟩, z.1.2), z.2⟩), z.1.1.1.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso g := ⟨⟨
    { app := fun m ↦ ↾fun z ↦
        ⟨(⟨(⟨(z.1.1, z.1.2.1.1.1.1), z.2⟩, z.1.2.1.1.1.2), z.1.2.1.1.2⟩, z.1.2.1.2), z.1.2.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  refine (Canon.IsWeakEquivalence.comp_iff_right (baseChange.isWeakEquivalence_bothMap a b hp v
    (isWeakEquivalence_baseChange_mappingSimplex hp hF hR h₁))).1 ?_
  have e : bothMap a b (π := v ≫ p) v rfl ≫ diagonalMap a b p =
      g ≫ mappingSimplex.map hDle ≫ (mappingSimplex P).ι ≫ snd _ _ :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso g).comp
    ((mappingSimplex.isWeakEquivalence_map hDle hDmono hPmono hfib).comp hsnd)

end IsDiagonalEquivalence

end SSet
