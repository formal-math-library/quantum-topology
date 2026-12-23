import Canon.Lemmas.Checks.RingTheory.SmoothEtaleCovering
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.Products
import Mathlib.RingTheory.Etale.Descent

/-!
# Torsors with a map to the space of a quotient stack

A map from an affine scheme to the quotient stack of a space by an affine algebraic group is a
torsor for the group over the scheme, together with an equivariant map to the space. As the group is
smooth, a torsor has a section on an étale covering.

## Main definitions

* `WebsterWilliamson.QuotientStack.Torsor S A`: the maps from the spectrum of `A` to the stack.
* `WebsterWilliamson.QuotientStack.Torsor.IsSmooth`: the smooth ones.

## Main results

* `WebsterWilliamson.QuotientStack.exists_universal_point`: a smooth algebra corepresents the group.
* `WebsterWilliamson.QuotientStack.Torsor.exists_etale_section`
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k]

/-- A map from the spectrum of `A` to the quotient stack: a torsor for the group over the spectrum
with an equivariant map to the space. The torsor is affine, as the group is. -/
structure Torsor (S : QuotientStack k) (A : Type) [CommRing A] [Algebra k A] where
  /-- The functions on the torsor. -/
  ring : Type
  [commRing : CommRing ring]
  [algebra : Algebra k ring]
  /-- The map to the spectrum of `A`. -/
  base : A →ₐ[k] ring
  faithfullyFlat : base.toRingHom.FaithfullyFlat
  /-- The action of the group on the points of the torsor. -/
  mulAction (D : Type) [CommRing D] [Algebra k D] : MulAction (S.Group D) (ring →ₐ[k] D)
  comp_smul {D E : Type} [CommRing D] [Algebra k D] [CommRing E] [Algebra k E] (f : D →ₐ[k] E)
    (g : S.Group D) (b : ring →ₐ[k] D) : f.comp (g • b) = mapGroup f g • f.comp b
  smul_comp_base {D : Type} [CommRing D] [Algebra k D] (g : S.Group D) (b : ring →ₐ[k] D) :
    (g • b).comp base = b.comp base
  existsUnique_smul {D : Type} [CommRing D] [Algebra k D] (b b' : ring →ₐ[k] D) :
    b.comp base = b'.comp base → ∃! g : S.Group D, g • b = b'
  /-- The map to the space. -/
  point : S.Points ring
  mapPoint_smul {D : Type} [CommRing D] [Algebra k D] (g : S.Group D) (b : ring →ₐ[k] D) :
    mapPoint (g • b) point = g • mapPoint b point

variable (S : QuotientStack k) [S.IsAlgebraic] in
/-- A smooth algebra has a universal point of an affine algebraic group. -/
theorem exists_universal_point : ∃ (H : CommAlgCat.{0} k) (γ : S.Group H), Algebra.Smooth k H ∧
    ∀ (D : Type) [CommRing D] [Algebra k D] (g : S.Group D),
      ∃! f : H →ₐ[k] D, mapGroup f γ = g := by
  obtain ⟨H, hH, ⟨h⟩⟩ := exists_corepresentableBy_group S
  let γ : S.Group H := h.homEquiv (𝟙 H)
  have hγ (D : Type) [CommRing D] [Algebra k D] (u : S.Group D) :
      ∃! g : H →ₐ[k] D, mapGroup g γ = u := by
    have e (g : H ⟶ .of k D) : mapGroup g.hom γ = h.homEquiv g := (h.homEquiv_eq g).symm
    exact ⟨(h.homEquiv.symm u).hom, (e _).trans (h.homEquiv.apply_symm_apply u), fun g hg ↦
      congrArg CommAlgCat.Hom.hom <| h.homEquiv.eq_symm_apply.2 <|
        (e (CommAlgCat.ofHom g)).symm.trans hg⟩
  refine ⟨H, γ, ⟨?_, ?_⟩, hγ⟩
  · refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f ↦ ?_
    obtain ⟨g, hg⟩ := Supplements.WebsterWilliamson.surjective_mapGroup (S := S) hI
      (mapGroup f γ)
    obtain ⟨f', hf', -⟩ := hγ B g
    exact ⟨f', (hγ _ _).unique (by rw [mapGroup_comp, hf', hg]) rfl⟩
  · exact Algebra.FinitePresentation.of_finiteType.1 hH

namespace Torsor

attribute [local instance] mulAction

variable {S : QuotientStack k} {A : Type} [CommRing A] [Algebra k A] (t : Torsor S A)

instance : CommRing t.ring := t.commRing

instance : Algebra k t.ring := t.algebra

/-- The map to the quotient stack is smooth: the map from the torsor to the space has the lifting
property for the quotients by ideals with square zero. -/
def IsSmooth : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra k D] (I : Ideal D), I ^ 2 = ⊥ →
    ∀ (y : S.Points D) (b : t.ring →ₐ[k] D ⧸ I),
      mapPoint b t.point = mapPoint (Ideal.Quotient.mkₐ k I) y →
        ∃ b' : t.ring →ₐ[k] D, (Ideal.Quotient.mkₐ k I).comp b' = b ∧ mapPoint b' t.point = y

/-- A torsor for a smooth group is smooth over its base. -/
theorem smooth_base [S.IsAlgebraic] : t.base.toRingHom.Smooth := by
  obtain ⟨H, γ, hH, hγ⟩ := exists_universal_point S
  let := t.base.toRingHom.toAlgebra
  have : IsScalarTower k A t.ring := .of_algebraMap_eq fun c ↦ (t.base.commutes c).symm
  have : Module.FaithfullyFlat A t.ring := t.faithfullyFlat
  let i : t.ring →ₐ[k] t.ring ⊗[A] t.ring :=
    Algebra.TensorProduct.includeLeft (R := A) (S := k) (A := t.ring) (B := t.ring)
  let j : t.ring →ₐ[k] t.ring ⊗[A] t.ring :=
    (Algebra.TensorProduct.includeRight (R := A) (A := t.ring) (B := t.ring)).restrictScalars k
  have hij : i.comp t.base = j.comp t.base := AlgHom.ext fun a ↦
    Algebra.TensorProduct.tmul_one_eq_one_tmul (A := t.ring) (B := t.ring) a
  obtain ⟨g, hg, -⟩ := t.existsUnique_smul i j hij
  obtain ⟨v, hv, -⟩ := hγ _ g
  let l : t.ring →ₐ[k] t.ring ⊗[k] H := Algebra.TensorProduct.includeLeft
  let w : H →ₐ[k] t.ring ⊗[k] H := Algebra.TensorProduct.includeRight
  let r : t.ring →ₐ[k] t.ring ⊗[k] H := mapGroup w γ • l
  have hlr : r.comp t.base = l.comp t.base := t.smul_comp_base _ _
  let ψ : t.ring ⊗[k] H →ₐ[t.ring] t.ring ⊗[A] t.ring :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) v fun _ _ ↦ .all _ _
  let l' : t.ring →ₐ[A] t.ring ⊗[k] H := Algebra.TensorProduct.includeLeft
  let r' : t.ring →ₐ[A] t.ring ⊗[k] H := ⟨r.toRingHom, fun a ↦ congr($hlr a)⟩
  let φ : t.ring ⊗[A] t.ring →ₐ[k] t.ring ⊗[k] H :=
    (Algebra.TensorProduct.productMap l' r').restrictScalars k
  let ψ' : t.ring ⊗[k] H →ₐ[k] t.ring ⊗[A] t.ring := ψ.restrictScalars k
  have h₁ : φ.comp i = l :=
    AlgHom.ext fun b ↦ congr($(Algebra.TensorProduct.productMap_left l' r') b)
  have h₂ : φ.comp j = r :=
    AlgHom.ext fun b ↦ congr($(Algebra.TensorProduct.productMap_right l' r') b)
  have h₃ : ψ'.comp l = i := AlgHom.ext fun b ↦ by simp [ψ', ψ, l, i]
  have h₄ : ψ'.comp w = v := AlgHom.ext fun b ↦ by simp [ψ', ψ, w]
  have h₅ : ψ'.comp r = j := by
    rw [t.comp_smul, h₃, ← mapGroup_comp, h₄, hv, hg]
  have h₆ : φ.comp v = w := (hγ _ _).unique
    ((t.existsUnique_smul l r hlr.symm).unique (by
      rw [mapGroup_comp, hv, ← h₁, ← t.comp_smul, hg, h₂]) rfl) rfl
  have h₇ : φ.comp ψ' = .id k _ :=
    Algebra.TensorProduct.ext ((congrArg φ.comp h₃).trans h₁) ((congrArg φ.comp h₄).trans h₆)
  have h₈ (x : t.ring ⊗[A] t.ring) : ψ' (φ x) = x := by
    induction x with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b c =>
      have h : b ⊗ₜ[A] c = i b * j c := by simp [i, j]
      rw [h, map_mul, map_mul]
      exact congr($((congrArg ψ'.comp h₁).trans h₃) b * $((congrArg ψ'.comp h₂).trans h₅) c)
  have : Function.Bijective ψ := Function.bijective_iff_has_inverse.2
    ⟨φ, fun x ↦ congr($h₇ x), h₈⟩
  have : Algebra.Smooth t.ring (t.ring ⊗[A] t.ring) := .of_equiv (.ofBijective ψ this)
  exact RingHom.smooth_algebraMap.2 (.of_smooth_tensorProduct_of_faithfullyFlat t.ring)

/-- A torsor has a section on an étale covering. -/
theorem exists_etale_section [S.IsAlgebraic] : ∃ (B : CommAlgCat.{0} k) (i : A →ₐ[k] B)
    (s : t.ring →ₐ[k] B), i.toRingHom.Etale ∧ i.toRingHom.FaithfullyFlat ∧ s.comp t.base = i := by
  let := t.base.toRingHom.toAlgebra
  have : Algebra.Smooth A t.ring := t.smooth_base
  have : Module.FaithfullyFlat A t.ring := t.faithfullyFlat
  obtain ⟨B, _, _, h₁, h₂, ⟨u⟩⟩ := Checks.SmoothEtale.exists_etale_section
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := t.ring))
  let : Algebra k B := Algebra.compHom B (algebraMap k A)
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ ↦ rfl
  have e (a : A) : u (t.base a) = algebraMap A B a := u.commutes a
  exact ⟨.of k B, IsScalarTower.toAlgHom k A B, ⟨u.toRingHom, fun c ↦ by
    rw [← t.base.commutes]; exact e _⟩, RingHom.etale_algebraMap.2 h₁,
    (RingHom.faithfullyFlat_algebraMap_iff).2 h₂, AlgHom.ext e⟩

variable {t} in
/-- A section of the torsor over an étale algebra gives a smooth point. -/
theorem IsSmooth.isSmooth_mapPoint (ht : t.IsSmooth) {B : Type} [CommRing B] [Algebra k B]
    {i : A →ₐ[k] B} (hi : i.toRingHom.Etale) {u : t.ring →ₐ[k] B} (hu : u.comp t.base = i) :
    QuotientStack.IsSmooth (mapPoint u t.point) := by
  intro D _ _ I hI y f g hg
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨b, hb, hb'⟩ := ht D I hI y (g • f.comp u) (by rw [t.mapPoint_smul, mapPoint_comp, hg])
  let : Algebra A B := i.toRingHom.toAlgebra
  let : Algebra A D := (b.comp t.base).toRingHom.toAlgebra
  have : Algebra.FormallyEtale A B := hi.formallyEtale
  have e₁ : q.comp (b.comp t.base) = f.comp i := by
    rw [← AlgHom.comp_assoc, hb, t.smul_comp_base, AlgHom.comp_assoc, hu]
  let fA : B →ₐ[A] D ⧸ I := ⟨f.toRingHom, fun a ↦ congr($e₁ a).symm⟩
  obtain ⟨f₁, h₁⟩ := (Algebra.FormallyEtale.comp_bijective (R := A) (A := B) I hI).2 fA
  have e₂ (a : A) : f₁ (i a) = b (t.base a) := f₁.commutes a
  let f' : B →ₐ[k] D := ⟨f₁.toRingHom, fun c ↦ by simp⟩
  have h₂ : q.comp f' = f := AlgHom.ext fun a ↦ congr($h₁ a)
  obtain ⟨g', hg', -⟩ := t.existsUnique_smul (f'.comp u) b (by
    rw [AlgHom.comp_assoc, hu]
    exact AlgHom.ext e₂)
  refine ⟨f', g', h₂, ?_, ?_⟩
  · refine (t.existsUnique_smul (f.comp u) (g • f.comp u) (t.smul_comp_base ..).symm).unique ?_ rfl
    rw [← hb, ← hg', t.comp_smul, ← AlgHom.comp_assoc, h₂]
  · rw [← mapPoint_comp, ← t.mapPoint_smul, hg', hb']

end Torsor

end WebsterWilliamson.QuotientStack
