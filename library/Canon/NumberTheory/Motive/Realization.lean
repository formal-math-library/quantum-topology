import Canon.Lemmas.ComplementaryLemmas.FilteredTensorCategory
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

open CategoryTheory Limits MonoidalCategory

noncomputable section

universe u v w

namespace FilteredVectCat

variable {K : Type u} [Field K]

/-- The `i`-th graded piece `gr^i Δ = Fil^i Δ / Fil^{i+1} Δ` of a filtered `K`-vector space `Δ`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 137, unnumbered (prose, inline
with Proposition 6.45).
Catalogue: nt-def-associated-graded-of-a-filtration. -/
abbrev gr (D : FilteredVectCat K) (i : ℤ) : Type u :=
  ↥(D.fil i) ⧸ (D.fil (i + 1)).comap (D.fil i).subtype

/-- The filtration of a filtered `K`-vector space `Δ` is trivial: `Fil^0 Δ = Δ` and `Fil^1 Δ = 0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §7.1.2, p. 147, unnumbered, prose.
Catalogue: nt-def-trivial-filtration-on-a-filtered-k-vector-space. -/
def IsTrivial (D : FilteredVectCat K) : Prop :=
  D.fil 0 = ⊤ ∧ D.fil 1 = ⊥

end FilteredVectCat

namespace AlgebraicGeometry

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) (W : Type u) [Group W]

/-- An `S`-point of the Hurwitz-type functor `H`: a proper smooth `S`-curve `X̃` with a `W`-action
and a finite flat `W`-invariant `S`-morphism `π : X̃ → X × S` that is a `W`-torsor over an open
`U ⊆ X × S` surjecting onto `S` and dense in every fibre of `X × S → S` (the action map
`∐_W X̃ → X̃ ×_{X × S} X̃` is an isomorphism over `U` and `π` is surjective over `U`).
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §5.2, unnumbered (inside the proof of
Proposition 5.2.1).
Catalogue: nt-con-auxiliary-hurwitz-type-moduli-functor-h-and-the-scheme-b-of. -/
structure HurwitzCover (S : Over (Spec (.of k))) where
  /-- The total space `X̃'_a`. -/
  cover : Scheme.{u}
  /-- The map `π_a : X̃'_a → X × S`. -/
  π : cover ⟶ pullback X.hom S.hom
  /-- The `W`-action on `X̃'_a` by automorphisms over `X × S`. -/
  act : W →* Aut (Over.mk π)
  /-- `X̃'_a → S` is proper. -/
  proper : IsProper (π ≫ pullback.snd X.hom S.hom)
  /-- `X̃'_a → S` is smooth of relative dimension one. -/
  smooth : SmoothOfRelativeDimension 1 (π ≫ pullback.snd X.hom S.hom)
  /-- `π` is finite. -/
  finite : IsFinite π
  /-- `π` is flat. -/
  flat : Flat π
  /-- `π` is a `W`-torsor over an open of `X × S` surjecting onto `S` and dense in every fibre. -/
  torsor : ∃ U : (pullback X.hom S.hom).Opens,
    (∀ s : S.left, Dense {y : (pullback.snd X.hom S.hom ⁻¹' {s} : Set ↥(pullback X.hom S.hom)) |
      y.1 ∈ SetLike.coe U}) ∧
    Set.SurjOn (pullback.snd X.hom S.hom) U Set.univ ∧ Surjective (π ∣_ U) ∧
    IsIso ((Sigma.desc fun w => pullback.lift (act w).hom.left (𝟙 cover)
      (show (act w).hom.left ≫ π = 𝟙 cover ≫ π from
        (Over.w (act w).hom).trans (Category.id_comp π).symm)) ∣_
      ((pullback.fst π π ≫ π) ⁻¹ᵁ U))

/-- The value `H(S)` of the Hurwitz-type functor: isomorphism classes of `HurwitzCover`s over `S`,
an isomorphism being a `W`-equivariant isomorphism of total spaces over `X × S`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §5.2, unnumbered (inside the proof of
Proposition 5.2.1).
Catalogue: nt-con-auxiliary-hurwitz-type-moduli-functor-h-and-the-scheme-b-of. -/
def HurwitzCover.classes (S : Over (Spec (.of k))) : Type (u + 1) :=
  Quot fun c c' : HurwitzCover X W S => ∃ e : c.cover ≅ c'.cover, e.hom ≫ c'.π = c.π ∧
    ∀ w, (c.act w).hom.left ≫ e.hom = e.hom ≫ (c'.act w).hom.left

variable {X W} (tD : Over X.left) (actT : W →* Aut tD) (tRS : tD.left.Opens)

/-- An `S`-point of `B'`: a `HurwitzCover` `X̃'_a` with a `W`-equivariant morphism
`γ : X̃'_a → t_D × S` over `X × S` such that `γ⁻¹(t_D^{rs} × S)` is dense in every fibre of
`X̃'_a → S`; here `t_D → X` carries the `W`-action `actT` and `t_D^{rs} = tRS` is the regular
semisimple open. Forgetting `γ` (`toHurwitzCover`) is the map `h : B' → H` on families; its
component at `S` on isomorphism classes is `HurwitzCover.WithMap.classesMap`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §5.2, unnumbered (inside the proof of
Proposition 5.2.1).
Catalogue: nt-con-auxiliary-hurwitz-type-moduli-functor-h-and-the-scheme-b-of. -/
structure HurwitzCover.WithMap (S : Over (Spec (.of k))) extends HurwitzCover X W S where
  /-- The map `γ : X̃'_a → t_D × S`. -/
  γ : cover ⟶ pullback (tD.hom ≫ X.hom) S.hom
  /-- `γ` is an `S`-morphism. -/
  over_S : γ ≫ pullback.snd _ _ = π ≫ pullback.snd _ _
  /-- `γ` lies over `X`. -/
  over_X : γ ≫ pullback.fst _ _ ≫ tD.hom = π ≫ pullback.fst _ _
  /-- `γ` is `W`-equivariant. -/
  equivariant : ∀ w, (act w).hom.left ≫ γ ≫ pullback.fst _ _ =
    γ ≫ pullback.fst _ _ ≫ (actT w).hom.left
  /-- `γ⁻¹(t_D^{rs} × S)` is dense in each fibre of `X̃'_a → S`. -/
  dense_rs : ∀ s : S.left, Dense {x : ((π ≫ pullback.snd X.hom S.hom) ⁻¹' {s} : Set ↥cover) |
    γ x.1 ∈ SetLike.coe (pullback.fst (tD.hom ≫ X.hom) S.hom ⁻¹ᵁ tRS)}

/-- The value `B'(S)`: isomorphism classes of `HurwitzCover.WithMap`s over `S`, an isomorphism
being a `W`-equivariant isomorphism of total spaces over `X × S` compatible with the maps `γ`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §5.2, unnumbered (inside the proof of
Proposition 5.2.1).
Catalogue: nt-con-auxiliary-hurwitz-type-moduli-functor-h-and-the-scheme-b-of. -/
def HurwitzCover.WithMap.classes (S : Over (Spec (.of k))) : Type (u + 1) :=
  Quot fun c c' : HurwitzCover.WithMap tD actT tRS S => ∃ e : c.cover ≅ c'.cover,
    e.hom ≫ c'.π = c.π ∧ e.hom ≫ c'.γ = c.γ ∧
    ∀ w, (c.act w).hom.left ≫ e.hom = e.hom ≫ (c'.act w).hom.left

variable {tD actT tRS} in
/-- The component `h_S : B'(S) → H(S)` at `S` of the morphism `h : B' → H` on isomorphism
classes: the class of `(X̃'_a, γ)` goes to the class of `X̃'_a` (forget `γ`).
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §5.2, unnumbered (inside the proof of
Proposition 5.2.1).
Catalogue: nt-con-auxiliary-hurwitz-type-moduli-functor-h-and-the-scheme-b-of. -/
def HurwitzCover.WithMap.classesMap (S : Over (Spec (.of k))) :
    HurwitzCover.WithMap.classes tD actT tRS S → HurwitzCover.classes X W S :=
  Quot.map HurwitzCover.WithMap.toHurwitzCover fun _ _ ⟨e, hπ, _, hw⟩ => ⟨e, hπ, hw⟩

end AlgebraicGeometry
