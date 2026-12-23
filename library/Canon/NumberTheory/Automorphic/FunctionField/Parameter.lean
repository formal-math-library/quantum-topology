import Canon.NumberTheory.Automorphic.FunctionField.Excursion
import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The *strict henselization* `O^{sh}_{Y,x} = colim_{(V,v)} Γ(V, O_V)` of `Y` at a geometric point
`x : Spec Ω → Y`: the colimit over the `x`-pointed étale neighbourhoods `(V, v)`, i.e. the fibre at
`pointSmallEtale x` of `V ↦ Γ(V, O_V)` on the small étale site.
See more: lafforgue-v-chtoucas, §0.4, p. 20, unnumbered, prose.
See more: drinfeld-gaitsgory-braden, Section 4.1.1-4.1.3, equation (4.1).
Catalogue: nt-def-specialization-map-tale-sheaf-theory. -/
abbrev strictHenselization (x : Spec (.of Ω) ⟶ Y) : CommRingCat.{u} :=
  (pointSmallEtale x).presheafFiber.obj ((Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ)

/-- The *strict localization* `Y_(x) = lim_{(V,v)} V` of `Y` at a geometric point
`x : Spec Ω → Y`: the spectrum of the strict henselization `O^{sh}_{Y,x}`. It is a `Y`-scheme
through `strictLocalization.toBase` and receives `x` through `strictLocalization.lift`.
Specialization arrows and `sp* : F_y → F_x` are morphisms of points and
`GrothendieckTopology.Point.Hom.sheafFiber`.
See more: lafforgue-v-chtoucas, §0.4, p. 20, unnumbered, prose.
See more: drinfeld-gaitsgory-braden, Section 4.1.1-4.1.3, equation (4.1).
Catalogue: nt-def-specialization-map-tale-sheaf-theory. -/
def strictLocalization (x : Spec (.of Ω) ⟶ Y) : Scheme.{u} :=
  Spec (strictHenselization x)

/-- The lift `Spec Ω → Y_(x)` of the geometric point `x`: `Spec` of the residue map
`O^{sh}_{Y,x} → Ω`, which sends the germ of `s ∈ Γ(V, O_V)` at `(V, v)` to `v^*(s) ∈ Γ(Spec Ω) = Ω`.
See more: lafforgue-v-chtoucas, §0.4, p. 20, unnumbered, prose.
See more: drinfeld-gaitsgory-braden, Section 4.1.1-4.1.3, equation (4.1).
Catalogue: nt-def-specialization-map-tale-sheaf-theory. -/
def strictLocalization.lift (x : Spec (.of Ω) ⟶ Y) : Spec (.of Ω) ⟶ Y.strictLocalization x :=
  Spec.map ((pointSmallEtale x).presheafFiberDesc
    (fun _ v => Scheme.Γ.map v.left.op ≫ (Scheme.ΓSpecIso (.of Ω)).hom) (by
      intro V W f v
      simp only [Functor.comp_map, Functor.op_map]
      rfl))

/-- The structure morphism `Y_(x) → Y` of the strict localization: for the chart
`U = Spec R → Y` of `Y.affineCover` through `x̄`, `Spec` of the germ map `Γ(U) → O^{sh}_{Y,x}` at
the `x`-pointed neighbourhood `(U, x|_U)`, followed by `U ≅ Spec Γ(U)` and `U → Y`.
See more: lafforgue-v-chtoucas, §0.4, p. 20, unnumbered, prose.
See more: drinfeld-gaitsgory-braden, Section 4.1.1-4.1.3, equation (4.1).
Catalogue: nt-def-specialization-map-tale-sheaf-theory. -/
def strictLocalization.toBase (x : Spec (.of Ω) ⟶ Y) : Y.strictLocalization x ⟶ Y :=
  let i := Y.affineCover.idx (x default)
  have : IsOpenImmersion (Y.affineCover.f i) := Y.affineCover.map_prop i
  have : Etale (Y.affineCover.f i) := inferInstance
  let v : Spec (.of Ω) ⟶ Y.affineCover.X i := IsOpenImmersion.lift (Y.affineCover.f i) x
    (show Set.range x ⊆ Set.range (Y.affineCover.f i) by
      rintro _ ⟨a, rfl⟩
      obtain rfl : a = default := Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _
      exact Y.affineCover.covers (x default))
  Spec.map ((pointSmallEtale x).toPresheafFiber (Etale.mk (Y.affineCover.f i))
      (Over.homMk v (IsOpenImmersion.lift_fac (Y.affineCover.f i) x _)) _) ≫
    (Y.affineCover.X i).isoSpec.inv ≫ Y.affineCover.f i

end Scheme

/-- The fixed geometric points and specialization arrow of §0.4, for `X` over `S` and a finite
set `I` of legs: the generic point `η` of `X`, an algebraic closure `F̄` of `F = κ(η)` (so
`η̄ : Spec F̄ → X`), a geometric point `η^I` over the generic point of
`X^I = ∏_{i ∈ I} X` (product over `S`), and a specialization arrow `sp : η^I → Δ(η̄)` for the
diagonal `Δ : X → X^I`, a morphism of points of the small étale site of `X^I`.
See more: lafforgue-v-chtoucas, §0.4, p. 20, unnumbered, prose.
Catalogue: nt-con-fixed-generic-geometric-point-and-specialization-arrow-i. -/
structure GenericSpecializationDatum {S : Scheme.{u}} (X : Over S) (I : Type*) [Finite I] where
  /-- The generic point `η` of `X`. -/
  generic : X.left
  isGenericPoint_generic : IsGenericPoint generic Set.univ
  /-- The algebraic closure `F̄` of the function field `F = κ(η)`. -/
  closure : Type u
  [instField : Field closure]
  [instAlgebra : Algebra (X.left.residueField generic) closure]
  [isAlgClosed : IsAlgClosed closure]
  [isAlgebraic : Algebra.IsAlgebraic (X.left.residueField generic) closure]
  /-- The separably closed field `Ω` of `η^I`. -/
  fieldI : Type u
  [instFieldI : Field fieldI]
  [isSepClosedI : IsSepClosed fieldI]
  /-- The geometric point `η^I : Spec Ω → X^I`. -/
  pointI : Spec (.of fieldI) ⟶ (∏ᶜ fun _ : I => X).left
  isGenericPoint_pointI : IsGenericPoint (pointI default) Set.univ
  /-- The specialization arrow `sp : η^I → Δ(η̄)`. -/
  sp : Scheme.pointSmallEtale pointI ⟶ Scheme.pointSmallEtale
    (Spec.map (CommRingCat.ofHom (algebraMap (X.left.residueField generic) closure)) ≫
      X.left.fromSpecResidueField generic ≫ (Pi.lift fun _ : I => 𝟙 X).left)

attribute [instance] GenericSpecializationDatum.instField GenericSpecializationDatum.instAlgebra
  GenericSpecializationDatum.isAlgClosed GenericSpecializationDatum.isAlgebraic
  GenericSpecializationDatum.instFieldI GenericSpecializationDatum.isSepClosedI

namespace Chtouca

variable {S : Scheme.{u}} {X : Over S} {I : Type*} [Finite I] {E : Type u} [CommRing E]
  {Λ : Type*} [Preorder Λ] [DecidableEq Λ]

/-- The specialization homomorphism `sp* : colim_µ H^{0,≤µ,E}_{N,I,W,Δ(η̄)} →
colim_µ H^{0,≤µ,E}_{N,I,W,η^I}` of `E`-modules, for an ind-system `F µ` of étale sheaves of
`E`-modules on `X^I` (standing for `µ ↦ H^{0,≤µ,E}_{N,I,W}`): the map of direct limits of the
stalks induced by `sp* = d.sp.sheafFiber : (F µ)_{Δ(η̄)} → (F µ)_{η^I}` for the specialization
arrow `sp : η^I → Δ(η̄)` of the datum `d`.
See more: lafforgue-v-chtoucas, equation (0.32), unnumbered.
Catalogue: nt-con-specialization-homomorphism-between-the-diagonal-and-generic. -/
def specializationHom (d : GenericSpecializationDatum X I)
    (F : Λ ⥤ Sheaf (Scheme.smallEtaleTopology (∏ᶜ fun _ : I => X).left) (ModuleCat.{u} E)) :
    Module.DirectLimit (fun μ => ((Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (algebraMap (X.left.residueField d.generic) d.closure)) ≫
          X.left.fromSpecResidueField d.generic ≫ (Pi.lift fun _ : I => 𝟙 X).left)).sheafFiber
          (A := ModuleCat.{u} E)).obj (F.obj μ))
      (fun _ _ h => ((Scheme.pointSmallEtale _).sheafFiber.map (F.map (homOfLE h))).hom) →ₗ[E]
    Module.DirectLimit
      (fun μ => ((Scheme.pointSmallEtale d.pointI).sheafFiber (A := ModuleCat.{u} E)).obj (F.obj μ))
      (fun _ _ h => ((Scheme.pointSmallEtale _).sheafFiber.map (F.map (homOfLE h))).hom) :=
  Module.DirectLimit.map (fun μ => (d.sp.sheafFiber.app (F.obj μ)).hom) (fun μ ν h => by
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, NatTrans.naturality])

end Chtouca

end AlgebraicGeometry

namespace HopfAlgebra

open AlgebraicGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Γ B : Type*} [CommRing B] [Algebra k B]

/-- The point `ξ_n(γ_1, …, γ_n) ∈ (Ĝⁿ // Ĝ)(k)` (`k = Q̄_ℓ`, `Ĝ = Spec H`): `Spec` of the
character `f ↦ Θ^ν_n(f)(γ_1, …, γ_n) = ν(Θ_n(f)(γ_1, …, γ_n))` of `O(Ĝⁿ // Ĝ)`, for the algebra
morphism `Θ_n : O(Ĝⁿ // Ĝ) → Fun(Gal(F̄/F)ⁿ, B)` and a character `ν : B → k`.
See more: lafforgue-v-chtoucas, §0.5, unnumbered (inside the proof of Proposition 0.37).
Catalogue: nt-con-the-points-n-and-semisimple-classes-n-ss-attached-to-a-galoi. -/
def excursionPoint (Θ : simultaneousConjInvariants (k := k) H n →ₐ[k] (Fin n → Γ) → B)
    (ν : B →ₐ[k] k) (γ : Fin n → Γ) : Spec (.of k) ⟶ simultaneousConjQuotient (k := k) H n :=
  Spec.map (CommRingCat.ofHom (ν.comp ((Pi.evalAlgHom k (fun _ => B) γ).comp Θ)).toRingHom)

/-- The semisimple class `ξ_n^ss(γ_1, …, γ_n)`: the semisimple tuples `(g_i) ∈ Ĝ(k)ⁿ` (Richardson)
lying above `ξ_n(γ_1, …, γ_n)`, i.e. `f(g_1, …, g_n) = Θ^ν_n(f)(γ_1, …, γ_n)` for every
`f ∈ O(Ĝⁿ // Ĝ)`; by Richardson's criterion one `Ĝ(k)`-conjugacy class.
See more: lafforgue-v-chtoucas, §0.5, unnumbered (inside the proof of Proposition 0.37).
Catalogue: nt-con-the-points-n-and-semisimple-classes-n-ss-attached-to-a-galoi. -/
def excursionSemisimpleClass (Θ : simultaneousConjInvariants (k := k) H n →ₐ[k] (Fin n → Γ) → B)
    (ν : B →ₐ[k] k) (γ : Fin n → Γ) : Set (Fin n → Points k H k) :=
  {g | IsSemisimpleTuple g ∧ ∀ f : simultaneousConjInvariants (k := k) H n,
    tupleEval g f.1 = FunctionField.excursionCharacterTheta ν (fun f => Θ f) f γ}

end HopfAlgebra
