import Canon.AlgebraicGeometry.FarguesFontaine.Ainf
import Canon.NumberTheory.PAdicHodge.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Perfectoid.FontaineTheta

universe u v w u₁ v₁

open CategoryTheory Ideal WittVector
open scoped TensorProduct

noncomputable section

namespace AlgHom
variable {A : Type u} {D : Type w} {V : Type v} [CommRing A] [CommRing D] [CommRing V]
  [Algebra A D] [Algebra A V]

/-- `(D, θ)` is an `A`-pro-infinitesimal thickening of `V`: `θ` is surjective and `D` is
separated and complete for the `ker θ`-adic topology.
See more: fontaine-corps-periodes, 1.1.1.
Catalogue: nt-def-pro-infinitesimal-thickening-and-its-universal-object. -/
def IsProInfinitesimalThickening (θ : D →ₐ[A] V) : Prop :=
  Function.Surjective θ ∧ IsAdicComplete (RingHom.ker θ) D

/-- `(D, θ)` is an `A`-infinitesimal thickening of `V` of order `≤ m`: a pro-infinitesimal
thickening with `(ker θ)^(m+1) = 0`.
See more: fontaine-corps-periodes, 1.1.2.
Catalogue: nt-def-infinitesimal-thickening-of-order-m-and-its-universal-object. -/
def IsInfinitesimalThickeningOfOrder (m : ℕ) (θ : D →ₐ[A] V) : Prop :=
  θ.IsProInfinitesimalThickening ∧ RingHom.ker θ ^ (m + 1) = ⊥

/-- `(D, θ)` is a formal `𝔭`-adic pro-infinitesimal `A`-thickening of `V`: an `A`-pro-infinitesimal
thickening (1.1.1) with `D` separated and complete for the `𝔭`-adic topology (as in §2.1.2).
See more: fontaine-corps-periodes, 1.1.3.
Catalogue: nt-def-formal-p-adic-pro-infinitesimal-and-infinitesimal-thickening. -/
def IsFormalProInfinitesimalThickening (𝔭 : Ideal A) (θ : D →ₐ[A] V) : Prop :=
  θ.IsProInfinitesimalThickening ∧ IsAdicComplete (𝔭.map (algebraMap A D)) D

/-- `(D, θ)` is an `A`-infinitesimal formal `𝔭`-adic thickening of `V` of order `≤ m`: a formal
`𝔭`-adic pro-infinitesimal thickening with `(ker θ)^(m+1) = 0`, i.e. an infinitesimal thickening
of order `≤ m` (1.1.2) with `D` separated and complete for the `𝔭`-adic topology.
See more: fontaine-corps-periodes, 1.1.3.
Catalogue: nt-def-formal-p-adic-pro-infinitesimal-and-infinitesimal-thickening. -/
def IsFormalInfinitesimalThickeningOfOrder (𝔭 : Ideal A) (m : ℕ) (θ : D →ₐ[A] V) : Prop :=
  θ.IsFormalProInfinitesimalThickening 𝔭 ∧ RingHom.ker θ ^ (m + 1) = ⊥

end AlgHom

/-- An `A`-algebra `D` with an `A`-algebra map `θ : D → V`; thickenings are full subcategories.
See more: fontaine-corps-periodes, 1.1.1.
Catalogue: nt-def-pro-infinitesimal-thickening-and-its-universal-object. -/
structure Algebra.Thickening (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V] where
  /-- The underlying `A`-algebra `D`. -/
  carrier : Type w
  [commRing : CommRing carrier]
  [algebra : Algebra A carrier]
  /-- The structure map `θ : D → V`. -/
  θ : carrier →ₐ[A] V

namespace Algebra.Thickening

attribute [instance] commRing algebra
variable {A : Type u} {V : Type v} [CommRing A] [CommRing V] [Algebra A V]

/-- The category of thickenings: a morphism `D₁ → D₂` is an `A`-algebra map `α`, `θ₂ ∘ α = θ₁`.
See more: fontaine-corps-periodes, 1.1.1.
Catalogue: nt-def-pro-infinitesimal-thickening-and-its-universal-object. -/
instance : Category (Algebra.Thickening.{u, v, w} A V) where
  Hom D E := {f : D.carrier →ₐ[A] E.carrier // E.θ.comp f = D.θ}
  id D := ⟨AlgHom.id A D.carrier, AlgHom.comp_id _⟩
  comp f g := ⟨g.1.comp f.1, by rw [← AlgHom.comp_assoc, g.2, f.2]⟩
  id_comp f := Subtype.ext (AlgHom.comp_id f.1)
  comp_id f := Subtype.ext (AlgHom.id_comp f.1)
  assoc f g h := Subtype.ext (AlgHom.comp_assoc h.1 g.1 f.1).symm

/-- `D` is universal among the thickenings with property `P`: `D` has `P` and is initial in the
full subcategory on `P` (`P = ·.θ.IsProInfinitesimalThickening`, or the variants of 1.1.2–1.1.3).
See more: fontaine-corps-periodes, 1.1.1.
Catalogue: nt-def-pro-infinitesimal-thickening-and-its-universal-object. -/
def IsUniversal (P : Algebra.Thickening.{u, v, w} A V → Prop)
    (D : Algebra.Thickening.{u, v, w} A V) : Prop :=
  P D ∧ ∀ E, P E → Nonempty (Unique (D ⟶ E))

end Algebra.Thickening

section RelativeAinf
variable (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (span {(p : V)}) V]

/-- Fontaine's `θ_A : A ⊗_ℤ W(R_V) → V`, `a ⊗ x ↦ a θ(x)`, the `A`-linear extension of
`θ : W(R_V) → V`, `(x_0, x_1, …) ↦ Σ pⁿ x_n^{(n)}` (Mathlib's `WittVector.fontaineTheta`).
See more: fontaine-corps-periodes, 1.2.2.
Catalogue: nt-con-fontaine-s-ring-a-inf-and-the-theta-map. -/
def WittVector.fontaineThetaBaseChange : A ⊗[ℤ] Ainf V p →ₐ[A] V :=
  AlgHom.liftEquiv ℤ A (Ainf V p) V (fontaineTheta V p).toIntAlgHom

/-- The ideal `(p) + ker θ_A` of `A ⊗_ℤ W(R_V)` defining the topology of `A_inf(V/A)`.
See more: fontaine-corps-periodes, 1.2.2.
Catalogue: nt-con-fontaine-s-ring-a-inf-and-the-theta-map. -/
def RelativeAinf.idealOfDefinition : Ideal (A ⊗[ℤ] Ainf V p) :=
  span {(p : A ⊗[ℤ] Ainf V p)} ⊔ RingHom.ker (fontaineThetaBaseChange A V p)

/-- Fontaine's `A_inf(V/A)`: the separated completion of `A ⊗_ℤ W(R_V)` for the
`(p, ker θ_A)`-adic topology.
See more: fontaine-corps-periodes, 1.2.2.
Catalogue: nt-con-fontaine-s-ring-a-inf-and-the-theta-map. -/
abbrev RelativeAinf : Type (max u v) :=
  AdicCompletion (RelativeAinf.idealOfDefinition A V p) (A ⊗[ℤ] Ainf V p)

namespace RelativeAinf

/-- `θ : A_inf(V/A) → V` as an `A`-algebra map: the extension of `θ_A` to the completion (`θ_A`
sends the `n`-th power of the ideal of definition into `pⁿV`, and `V` is `p`-adically complete).
See more: fontaine-corps-periodes, 1.2.2.
Catalogue: nt-con-fontaine-s-ring-a-inf-and-the-theta-map. -/
def thetaAlgHom : RelativeAinf A V p →ₐ[A] V :=
  have hn (n : ℕ) :
      idealOfDefinition A V p ^ n ≤ (span {(p : V)} ^ n).comap (fontaineThetaBaseChange A V p) :=
    (pow_right_mono (sup_le (span_le.2 (Set.singleton_subset_iff.2 (by
        simp only [coe_comap, Set.mem_preimage, map_natCast, SetLike.mem_coe,
          Submodule.mem_span_singleton_self])))
      fun x hx ↦ by simp only [mem_comap, RingHom.mem_ker.1 hx, zero_mem]) n).trans
      (le_comap_pow _ n)
  IsAdicComplete.liftAlgHom (span {(p : V)})
    (fun n ↦ (quotientMapₐ _ (fontaineThetaBaseChange A V p) (hn n)).comp
      ((AdicCompletion.evalₐ (idealOfDefinition A V p) n).restrictScalars A))
    fun {m n} hle ↦ by
      ext x
      induction x using AdicCompletion.induction_on with | h f => ?_
      have hf := Submodule.Quotient.eq _ |>.1 (AdicCompletion.AdicCauchySequence.mk_eq_mk hle f)
      simp only [smul_eq_mul, mul_top] at hf
      simpa only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
        AdicCompletion.evalₐ_mk, quotient_map_mkₐ, Quotient.mkₐ_eq_mk, Quotient.factorₐ_apply,
        Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub, mem_comap] using hn m hf

/-- `θ : A_inf(V/A) → V`, the ring map of `thetaAlgHom`.
See more: fontaine-corps-periodes, 1.2.2.
Catalogue: nt-con-fontaine-s-ring-a-inf-and-the-theta-map. -/
def theta : RelativeAinf A V p →+* V :=
  (thetaAlgHom A V p).toRingHom

/-- `(A_inf(V/A), θ)` as an `A`-thickening of `V`. By 1.2.1–1.2.2 of the source it has stronger
properties when Frobenius is surjective on `V/pV`; in general `θ` need not be surjective.
See more: fontaine-corps-periodes, 1.2.2.
Catalogue: nt-con-fontaine-s-ring-a-inf-and-the-theta-map. -/
def thickening : Algebra.Thickening.{u, v, max u v} A V where
  carrier := RelativeAinf A V p
  θ := thetaAlgHom A V p

/-- The filtration `Fil^m A_inf(V/A) = (ker θ)^m`.
See more: fontaine-corps-periodes, §1.3.3, unnumbered.
Catalogue: nt-not-fontaine-s-ring-a-inf-and-its-filtration. -/
def fil (m : ℕ) : Ideal (RelativeAinf A V p) :=
  RingHom.ker (theta A V p) ^ m

/-- `A_inf^(m) = A_inf(V/A)/Fil^{m+1}`, the universal `A`-infinitesimal thickening of order `≤ m`
when Frobenius is surjective on `V/pV` (1.2.1; e.g. §1.3.3's `V = O_C`, `A = O_K`).
See more: fontaine-corps-periodes, §1.3.3, unnumbered.
Catalogue: nt-not-fontaine-s-ring-a-inf-and-its-filtration. -/
abbrev truncation (m : ℕ) : Type (max u v) :=
  RelativeAinf A V p ⧸ fil A V p (m + 1)

/-- `θ : A_inf^(m) → V`, the `A`-algebra map induced by `θ` (`Fil^{m+1} ⊆ ker θ`).
See more: fontaine-corps-periodes, §1.3.3, unnumbered.
Catalogue: nt-not-fontaine-s-ring-a-inf-and-its-filtration. -/
def truncationTheta (m : ℕ) : truncation A V p m →ₐ[A] V :=
  Ideal.Quotient.liftₐ _ (thetaAlgHom A V p) fun _ ha ↦
    RingHom.mem_ker.1 (Ideal.pow_le_self (Nat.succ_ne_zero _) ha)

/-- `(A_inf^(m), θ)` as an `A`-thickening of `V` (the universal `A`-infinitesimal one of order
`≤ m` when Frobenius is surjective on `V/pV`, by 1.2.1 and §1.3.3, e.g. `V = O_C`, `A = O_K`).
See more: fontaine-corps-periodes, §1.3.3, unnumbered.
Catalogue: nt-not-fontaine-s-ring-a-inf-and-its-filtration. -/
def truncationThickening (m : ℕ) : Algebra.Thickening.{u, v, max u v} A V where
  carrier := truncation A V p m
  θ := truncationTheta A V p m

end RelativeAinf

end RelativeAinf

namespace CategoryTheory.Sheaf
variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {A : Type u} [CommRing A]

/-- `θ : F → O` is an infinitesimal thickening of order `≤ m` of sheaves of `A`-algebras:
locally surjective, with `(ker θ_U)^(m+1) = 0` on every object `U`.
See more: fontaine-corps-periodes, Remark 1.2.4(f).
Catalogue: nt-con-sheafified-universal-infinitesimal-thickenings-on-the-syntom. -/
def IsInfinitesimalThickeningOfOrder (m : ℕ) {F O : Sheaf J (CommAlgCat.{w} A)} (θ : F ⟶ O) :
    Prop :=
  Sheaf.IsLocallySurjective θ ∧ ∀ U, RingHom.ker (θ.hom.app U).hom ^ (m + 1) = ⊥

/-- The universal `A`-infinitesimal thickening `θ : O_inf^(m) → O` of order `≤ m` of a sheaf of
`A`-algebras `O` (Fontaine: `O = O_Y` on the small syntomic site of `Y = Spec A`).
See more: fontaine-corps-periodes, Remark 1.2.4(f).
Catalogue: nt-con-sheafified-universal-infinitesimal-thickenings-on-the-syntom. -/
structure UniversalInfinitesimalThickening (O : Sheaf J (CommAlgCat.{w} A)) (m : ℕ) where
  /-- The sheaf `O_inf^(m)`. -/
  sheaf : Sheaf J (CommAlgCat.{w} A)
  /-- The epimorphism `θ : O_inf^(m) → O`. -/
  θ : sheaf ⟶ O
  /-- `θ` is an infinitesimal thickening of order `≤ m`. -/
  isThickening : IsInfinitesimalThickeningOfOrder m θ
  /-- Every thickening `θG : G → O` of order `≤ m` factors uniquely through `θ`. -/
  universal (G : Sheaf J (CommAlgCat.{w} A)) (θG : G ⟶ O) :
    IsInfinitesimalThickeningOfOrder m θG → ∃! f : sheaf ⟶ G, f ≫ θG = θ

end CategoryTheory.Sheaf
