/-
The morphism of the tensor powers of the coend induced by the tangle of a framed link, and the
numbers it gives, after §7.2 of Lyubashenko's paper of 1995 on three-manifold invariants from
quantum groups at roots of unity.
-/
import Canon.Lyubashenko.CTangle
import Canon.BraidRep.Basic
import Canon.TensorCat.DualCoendAntipode

/-!
# The number of a framed link and an invariant element of the coend

Let `C` be a ribbon category that sits in a monoidal category `Ĉ` with the coend
`F = ∫^{X ∈ C} X ⊗ X∨`.  The morphisms that a tangle of a framed link with `m` components
represents, one for every choice of `m` colours, come from one morphism `F^{⊗m} ⟶ 𝟙`.
Preceded by the `m`-th power of a morphism `α : 𝟙 ⟶ F` it gives a scalar.

## Main definitions

* `Lyubashenko.IsInducedMorphism`: the morphism `Φ(T_L) : F^{⊗m} ⟶ 𝟙` of a tangle.
* `Lyubashenko.linkNumber`: the scalar `φ(T_L, α)` in `End_C 𝟙`.
* `Lyubashenko.IsLinkInvariant`: the scalar `τ(L, α)`, for an `α` fixed by the antipode.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace Lyubashenko

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The morphisms `i_{X₁} ⊗ ⋯ ⊗ i_{X_m}` from the image of `X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨` in `Ĉ`
to `F^{⊗m}`, through the structure of `ι` as a monoidal functor. -/
def powLegs (ι : C ⥤ D) [ι.Monoidal] {F : D} (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) :
    (m : ℕ) → (X : Fin m → C) → (ι.obj (cutObj m X) ⟶ BraidRep.tensorPow F m)
  | 0, _ => Functor.OplaxMonoidal.η ι
  | m + 1, X => Functor.OplaxMonoidal.δ ι (X 0 ⊗ (ᘁ(X 0) : C)) (cutObj m fun j => X j.succ) ≫
      (i (X 0) ⊗ₘ powLegs ι i m fun j => X j.succ)

/-- The power `α^{⊗m} : 𝟙 = 𝟙^{⊗m} ⟶ F^{⊗m}` of a morphism `α : 𝟙 ⟶ F`. -/
def powPoint {F : D} (α : 𝟙_ D ⟶ F) : (m : ℕ) → (𝟙_ D ⟶ BraidRep.tensorPow F m)
  | 0 => 𝟙 _
  | m + 1 => (λ_ (𝟙_ D)).inv ≫ (α ⊗ₘ powPoint α m)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (ι : C ⥤ D) [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {m : ℕ}
  {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}

/-- The morphism `Φ : F^{⊗m} ⟶ 𝟙` is the morphism `Φ(T_L)` induced by the tangle `f` of the
framed link `L`: `F` with the morphisms `i_X : X ⊗ X∨ ⟶ F` is the coend, and
`Φ ∘ (i_{X₁} ⊗ ⋯ ⊗ i_{X_m}) = Φ(T_L; X₁, …, X_m)` for every choice of the objects `X₁, …, X_m`.
When tensoring by an object of `Ĉ` has a right adjoint on either side, as in a cocompletion of
`C`, there is at most one such `Φ`.

See more: lyubashenko-invariants-mcg p.54
See more: lyubashenko-invariants-mcg p.53
See more: lyubashenko-invariants-mcg p.54
Convention: `Ĉ` is any monoidal category with a monoidal functor `ι` from `C` (in the source a cocompletion, with tensor product preserving colimits in each factor, so that `Φ` is unique); existence of `Φ` is not asserted; `C` is any preadditive ribbon category; `F^{⊗m}` is bracketed rightwards, ending in `𝟙`. -/
def IsInducedMorphism (_hF : TensorCat.IsDualCoend ι F i)
    (hf : IsCutTangle f L) (Φ : BraidRep.tensorPow F m ⟶ 𝟙_ D) : Prop :=
  ∀ X : Fin m → C,
    powLegs ι i m X ≫ Φ = ι.map (cTangleMorphism hθ hf X) ≫ Functor.OplaxMonoidal.η ι

/-- The number `φ(T_L, α) ∈ End_C 𝟙` of the tangle `f` of the framed link `L` and a morphism
`α : 𝟙 ⟶ F` to the coend: the composite
`𝟙 = 𝟙^{⊗m} ⟶ F^{⊗m} ⟶ 𝟙` of `α^{⊗m}` and the induced morphism `Φ(T_L)`, which is the image
of exactly one endomorphism of the unit object of `C`, as `C` is a full subcategory of `Ĉ`.

See more: lyubashenko-invariants-mcg p.54
See more: lyubashenko-invariants-mcg p.54
Convention: `Φ(T_L)` is given by a proof that it is the induced morphism, and is unique in the setting of the source; `Ĉ` is any monoidal category with a fully faithful monoidal functor from `C`, in the source a cocompletion of `C`, and the scalar is the endomorphism of `𝟙_C` carried to that composite. -/
noncomputable def linkNumber [ι.Full] [ι.Faithful] {hF : TensorCat.IsDualCoend ι F i}
    {hf : IsCutTangle f L} {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ D}
    (_hΦ : IsInducedMorphism hθ ι hF hf Φ) (α : 𝟙_ D ⟶ F) : 𝟙_ C ⟶ 𝟙_ C :=
  ι.preimage (Functor.OplaxMonoidal.η ι ≫ powPoint α m ≫ Φ ≫ Functor.LaxMonoidal.ε ι)

/-- The scalar `z ∈ End_C 𝟙` is the invariant `τ(L, α)` of the framed link `L` with `m`
components and of a morphism `α : 𝟙 ⟶ F` with `γ_F ∘ α = α`, where `γ_F` is the antipode of
the coend `F`: it is the number `φ(T_L, α)` of a tangle `T_L` of `L`.

See more: lyubashenko-invariants-mcg p.54
See more: lyubashenko-invariants-mcg p.53
See more: lyubashenko-invariants-mcg p.54
Convention: a relation between `L`, `α` and the scalar; that the scalar is the same for every tangle of `L` is Proposition 7.2.1 of the source, for which `γ_F ∘ α = α` is needed, and is not asserted here, nor is the existence of `Φ(T_L)`; `C` and `Ĉ` are as for `φ(T_L, α)`. -/
def IsLinkInvariant [ι.Full] [ι.Faithful] (hF : TensorCat.IsDualCoend ι F i)
    {γ : F ⟶ F} (_hγ : TensorCat.IsDualCoendAntipode ι F i γ) {α : 𝟙_ D ⟶ F}
    (_hα : α ≫ γ = α) (L : Knot.FramedLink (ℝ × ℝ × ℝ) m) (z : 𝟙_ C ⟶ 𝟙_ C) : Prop :=
  ∃ (f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []) (hf : IsCutTangle f L)
    (Φ : BraidRep.tensorPow F m ⟶ 𝟙_ D) (hΦ : IsInducedMorphism hθ ι hF hf Φ),
    linkNumber hθ ι hΦ α = z

end Lyubashenko
