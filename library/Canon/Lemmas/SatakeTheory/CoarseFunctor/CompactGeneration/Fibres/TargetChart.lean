import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ChartActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Finite
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.LocalFrame
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Torsion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.TransferForms

/-!
# Finitely generated cohomology of forms on a target chart

The cohomology of forms on the coproduct of a chart of framed bundles with an algebra `S` with
values in a bundle and in the operators from `S` is finitely generated over the operators of `S`, if
the coproduct is locally a torsor of frames over an open part of `S` and the bundle is contracted at
the points outside of it.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.finite_homology_of_frames`
* `SatakeTheory.CoarseFunctor.Fibres.finite_homology_of_lieHom`: actions through homomorphisms.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands DerivedGeometry
open SatakeTheory.CoarseFunctor.Point (IsContracting)
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres

attribute [local instance] rightModule rightModule_smulCommClass rightModule_isHorizontalSMul
attribute [local instance 100] LieRing.ofAssociativeRing

open PolynomialExtension

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {n σ : Type} [Fintype n]
  [DecidableEq n] [Fintype σ] [DecidableEq σ]

/-- **Finitely generated cohomology of forms on a target chart.** Let the constants of a chart of
framed bundles with ring `A` and those of an algebra `S` with coordinates act on an algebra `C` over
both.  Suppose that functions `h i` of `S` generate the unit ideal of `C`, that the localisations of
`C` at them are torsors of frames over those of `S`, and that at the points where all of them vanish
there are elements that contract the bundle `E`.  If the bundles `E'` over `A` and `E` over `S`
agree over `C`, forms with values in `E'` and the operators from `S` to `C` have finitely generated
cohomology over the operators of `S`. -/
theorem finite_homology_of_frames {𝔟 : Type u} [LieRing 𝔟] [LieAlgebra k 𝔟] [Module.Finite k 𝔟]
    [LieRingModule (𝔟 × FrameLie k n σ) k] [LieRinehartRing k (𝔟 × FrameLie k n σ)]
    (hk : ∀ (x : 𝔟 × FrameLie k n σ) (t : k), ⁅x, t⁆ = 0)
    -- the target
    {S L E : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] {N₀ : ℕ}
    (b : CoordinateSystem k S (Fin N₀)) [LieRing L] [LieAlgebra k L] [Module S L]
    [LieRingModule L S] [LieRinehartRing S L] [LieRinehartAlgebra k S L] [Module.Finite S L]
    [Module.Projective S L] [AddCommGroup E] [Module S E] [Module.Finite S E]
    [Module.Projective S E] [LieRingModule L E] [IsFlatConnection S L E] {θ : 𝔟 →ₗ⁅k⁆ L}
    (hθ : IsBaseChange S θ.toLinearMap) [LieRingModule (𝔟 × FrameLie k n σ) S]
    [IsFlatConnection k (𝔟 × FrameLie k n σ) S]
    (hS : ∀ (x : 𝔟 × FrameLie k n σ) (s : S), ⁅x, s⁆ = ⁅θ x.1, s⁆) [Module k E]
    [IsScalarTower k S E] [LieRingModule (𝔟 × FrameLie k n σ) E]
    [IsEquivariantModule S (𝔟 × FrameLie k n σ) E] [IsFlatConnection k (𝔟 × FrameLie k n σ) E]
    (hE : ∀ (x : 𝔟 × FrameLie k n σ) (e : E), ⁅x, e⁆ = ⁅θ x.1, e⁆)
    (ρ : ConstantAction k S (𝔟 × FrameLie k n σ) (differentialOperators k S))
    (hρ : ρ.coeff = (mulOperator (k := k)).toRingHom) (hfield : ∀ x s, (ρ.field x).1 s = ⁅x, s⁆)
    -- the coproduct
    {C : Type u} [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C] [Module.Flat S C]
    [LieRingModule (𝔟 × FrameLie k n σ) C] [IsFlatConnection k (𝔟 × FrameLie k n σ) C]
    [IsEquivariantModule C (𝔟 × FrameLie k n σ) C] [IsEquivariantModule S (𝔟 × FrameLie k n σ) C]
    {y : σ → C} (hy : ∀ (x : 𝔟 × FrameLie k n σ) j, ⁅x, y j⁆ = algebraMap k C (x.2.2 j)) {v : Cˣ}
    -- the local frames
    {κ : Type} [Finite κ] {h : κ → S}
    (hC : Ideal.span (Set.range fun i => algebraMap S C (h i)) = ⊤) {R B : κ → Type u}
    [∀ i, CommRing (R i)] [∀ i, Algebra S (R i)] [∀ i, IsLocalization.Away (h i) (R i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)] [∀ i, Algebra (R i) (B i)] [∀ i, Algebra S (B i)]
    [∀ i, Algebra C (B i)] [∀ i, IsScalarTower k C (B i)] [∀ i, IsScalarTower S C (B i)]
    [∀ i, IsScalarTower S (R i) (B i)] [∀ i, IsLocalization.Away (algebraMap S C (h i)) (B i)]
    (π : ∀ i, C →ₐ[S] R i) {M : ∀ i, (Matrix n n (B i))ˣ} {r : ∀ i, (B i)ˣ}
    (hD : ∀ i (x : FrameLie k n σ), ∃ D : Derivation k (B i) (B i),
      (∀ a, D (algebraMap C (B i) a) = algebraMap C (B i) ⁅((0, x) : 𝔟 × FrameLie k n σ), a⁆) ∧
        (∀ p q, D ((M i).1 p q) = ∑ l, x.1.1 l q • (M i).1 p l) ∧ D (r i) = x.1.2 • (r i : B i))
    {f g : ∀ i, σ → B i} (hf : ∀ i j, f i j ∈ Algebra.adjoin (R i) (frameEntries (M i) (r i)))
    (hg : ∀ i j, g i j ∈ Algebra.adjoin (R i) (frameEntries (M i) (r i)))
    (hfg : ∀ i, ∑ j, g i j * f i j = 1)
    (hv : ∀ i, algebraMap C (B i) v = ∑ j, f i j * algebraMap C (B i) (y j))
    (hB : ∀ i (b : B i), ∃ j : ℕ, algebraMap C (B i) v ^ j * b ∈ Algebra.adjoin (R i)
      (frameEntries (M i) (r i) ∪ Set.range fun j => algebraMap C (B i) (y j)))
    -- the contractions
    (hcontr : ∀ t : S →ₐ[k] k, (∀ i, t (h i) = 0) → ∃ ξ : L, IsContracting (RingHom.ker t) E ξ)
    -- the source
    {A E' : Type u} [CommRing A] [Algebra k A] [Algebra A C] [IsScalarTower k A C]
    [LieRingModule (FrameLie k n σ × 𝔟) k] [LieRinehartRing k (FrameLie k n σ × 𝔟)]
    [LieRingModule (FrameLie k n σ × 𝔟) A] [IsFlatConnection k (FrameLie k n σ × 𝔟) A]
    [AddCommGroup E'] [Module A E'] [Module k E'] [IsScalarTower k A E']
    [LieRingModule (FrameLie k n σ × 𝔟) E'] [IsEquivariantModule A (FrameLie k n σ × 𝔟) E']
    [IsFlatConnection k (FrameLie k n σ × 𝔟) E']
    (ρ' : ConstantAction k A (FrameLie k n σ × 𝔟) (differentialOperators k C))
    (hρ' : ρ'.coeff = (mulOperator (k := k)).toRingHom.comp (algebraMap A C))
    (hfield' : ∀ x a, (ρ'.field x).1 a = ⁅x.swap, a⁆) (Ψ : C ⊗[A] E' ≃ₗ[C] C ⊗[S] E)
    (hΨ : ∀ (x : FrameLie k n σ × 𝔟) a e,
      ⁅x.swap, Ψ (a ⊗ₜ e)⁆ = Ψ (⁅x.swap, a⁆ ⊗ₜ e + a ⊗ₜ ⁅x, e⁆)) (p : ℕ) :
    Module.Finite (differentialOperators k S)ᵐᵒᵖ
      ((formsComplex k (differentialOperators k S)ᵐᵒᵖ (FrameLie k n σ × 𝔟)
        (E' ⊗[A] ρ'.Representation (transferOperators k S C))).homology p) := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : IsNoetherianRing (differentialOperators k S)ᵐᵒᵖ :=
    isNoetherianRing_iff.2 (b.differentialFrame.transpose.isNoetherian_of_finite
      (differentialOperators k S)ᵐᵒᵖ)
  have hθ₀ : θ 0 = 0 := map_zero θ
  have hσ (a a' : σ → k) : ⁅a, a'⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
  have hSk (x : 𝔟 × FrameLie k n σ) (t : k) : ⁅x, algebraMap k S t⁆ = 0 := by
    have h₁ : ⁅θ x.1, (1 : S)⁆ = 0 := by
      simpa using LieRinehartRing.leibniz_mul_right (θ x.1) (1 : S) 1
    refine (congrArg (⁅x, ·⁆) (Algebra.algebraMap_eq_smul_one t)).trans
      ((IsFlatConnection.lie_smul x t (1 : S)).trans ?_)
    rw [hk, zero_smul, zero_add, hS, h₁, smul_zero]
  let c (j : σ) : oneCocycles k (𝔟 × FrameLie k n σ) S :=
    ⟨(Algebra.linearMap k S) ∘ₗ LinearMap.proj j ∘ₗ LinearMap.snd k _ _ ∘ₗ LinearMap.snd k _ _,
      fun x x' => by
        have h : algebraMap k S (⁅x.2.2, x'.2.2⁆ j) = 0 := by rw [hσ, Pi.zero_apply, map_zero]
        exact h.trans (by
          change 0 = ⁅x, algebraMap k S (x'.2.2 j)⁆ - ⁅x', algebraMap k S (x.2.2 j)⁆
          rw [hSk, hSk, sub_zero])⟩
  have hD₀ (x : FrameLie k n σ) : ρ.field (0, x) = 0 := Subtype.ext (LinearMap.ext fun s => by
    rw [hfield, hS, hθ₀, zero_lie]
    rfl)
  have hE₀ (x : FrameLie k n σ) (e : E) : ⁅((0, x) : 𝔟 × FrameLie k n σ), e⁆ = 0 := by
    rw [hE, hθ₀, zero_lie]
  have hN (M : Type u) [AddCommGroup M] [Module (differentialOperators k S) M] (x : FrameLie k n σ)
      (t : E ⊗[S] ρ.Representation M) : ⁅((0, x) : 𝔟 × FrameLie k n σ), t⁆ = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => exact lie_zero _
    | tmul e m =>
      have hm : ⁅((0, x) : 𝔟 × FrameLie k n σ), m⁆ = 0 :=
        (congrArg (· • m) (hD₀ x)).trans (zero_smul _ m)
      rw [lie_tmul, hE₀, hm, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    | add t t' ht ht' => rw [lie_add, ht, ht', add_zero]
  have hyc (x : 𝔟 × FrameLie k n σ) (j : σ) : ⁅x, y j⁆ = algebraMap S C ((c j).1 x) :=
    (hy x j).trans (IsScalarTower.algebraMap_apply k S C _)
  have hc (i j : σ) : (c i).1 (0, 0, Pi.single j 1) = if i = j then 1 else 0 := by
    change algebraMap k S ((Pi.single j 1 : σ → k) i) = _
    rw [Pi.single_apply, apply_ite (algebraMap k S), map_one, map_zero]
  refine finite_homology_transfer (γ := LinearEquiv.prodComm k (FrameLie k n σ) 𝔟) (fun _ _ => rfl)
    hρ hfield hρ' hfield' Ψ hΨ (finite_homology_representation b.differentialFrame ρ hρ c y
      (fun _ => logCocycle k (𝔟 × FrameLie k n σ) v) hyc h (fun x j => Prod.ext (lie_zero x.1)
        (Prod.ext (lie_zero x.2.1) (hσ _ _))) hc (fun j => hE₀ _) (fun j => hD₀ _) hC
      (fun i M _ _ hM => quasiIso_comparison_of_bijective hk (hN M) hM (π i) (hD i)
        (fun _ _ => rfl) hyc (hf i) (hg i) (hfg i) (hv i) (hB i))
      (fun M _ _ hM => acyclic_forms_of_isContracting b ρ hk hθ hρ (fun x => Subtype.ext
        (LinearMap.ext fun s => (hfield _ s).trans (hS _ s))) (fun x => hE _) hcontr (hρ ▸ hM)) p)

/-- **Finitely generated cohomology of forms on a target chart**, for actions through homomorphisms:
the constants of the target act on `S` and `E` through `η`, and the constants of both charts act on
`C` through `φ`. -/
theorem finite_homology_of_lieHom {𝔟 : Type u} [LieRing 𝔟] [LieAlgebra k 𝔟] [Module.Finite k 𝔟]
    -- the target
    {S L E : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] {N₀ : ℕ}
    (b : CoordinateSystem k S (Fin N₀)) [LieRing L] [LieAlgebra k L] [Module S L]
    [LieRingModule L S] [LieRinehartRing S L] [LieRinehartAlgebra k S L] [Module.Finite S L]
    [Module.Projective S L] [AddCommGroup E] [Module S E] [Module.Finite S E]
    [Module.Projective S E] [LieRingModule L E] [IsFlatConnection S L E] {η : 𝔟 →ₗ⁅k⁆ L}
    (hη : IsBaseChange S η.toLinearMap)
    -- the coproduct
    {C : Type u} [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C] [Module.Flat S C]
    {L' : Type u} [LieRing L'] [LieAlgebra k L'] [Module C L'] [LieRingModule L' C]
    [LieRinehartRing C L'] [LieRinehartAlgebra k C L'] {φ : FrameLie k n σ × 𝔟 →ₗ⁅k⁆ L'}
    (hφ : ∀ x (s : S), ⁅φ x, algebraMap S C s⁆ = algebraMap S C ⁅η x.2, s⁆)
    {y : σ → C} (hy : ∀ x j, ⁅φ x, y j⁆ = algebraMap k C (x.1.2 j)) {v : Cˣ}
    -- the local frames
    {κ : Type} [Finite κ] {h : κ → S}
    (hC : Ideal.span (Set.range fun i => algebraMap S C (h i)) = ⊤) {R B : κ → Type u}
    [∀ i, CommRing (R i)] [∀ i, Algebra S (R i)] [∀ i, IsLocalization.Away (h i) (R i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)] [∀ i, Algebra (R i) (B i)] [∀ i, Algebra S (B i)]
    [∀ i, Algebra C (B i)] [∀ i, IsScalarTower k C (B i)] [∀ i, IsScalarTower S C (B i)]
    [∀ i, IsScalarTower S (R i) (B i)] [∀ i, IsLocalization.Away (algebraMap S C (h i)) (B i)]
    (π : ∀ i, C →ₐ[S] R i) {M : ∀ i, (Matrix n n (B i))ˣ} {r : ∀ i, (B i)ˣ}
    (hD : ∀ i (x : FrameLie k n σ), ∃ D : Derivation k (B i) (B i),
      (∀ a, D (algebraMap C (B i) a) = algebraMap C (B i) ⁅φ (x, 0), a⁆) ∧
        (∀ p q, D ((M i).1 p q) = ∑ l, x.1.1 l q • (M i).1 p l) ∧ D (r i) = x.1.2 • (r i : B i))
    {f g : ∀ i, σ → B i} (hf : ∀ i j, f i j ∈ Algebra.adjoin (R i) (frameEntries (M i) (r i)))
    (hg : ∀ i j, g i j ∈ Algebra.adjoin (R i) (frameEntries (M i) (r i)))
    (hfg : ∀ i, ∑ j, g i j * f i j = 1)
    (hv : ∀ i, algebraMap C (B i) v = ∑ j, f i j * algebraMap C (B i) (y j))
    (hB : ∀ i (b : B i), ∃ j : ℕ, algebraMap C (B i) v ^ j * b ∈ Algebra.adjoin (R i)
      (frameEntries (M i) (r i) ∪ Set.range fun j => algebraMap C (B i) (y j)))
    -- the contractions
    (hcontr : ∀ t : S →ₐ[k] k, (∀ i, t (h i) = 0) → ∃ ξ : L, IsContracting (RingHom.ker t) E ξ)
    -- the source
    {A E' : Type u} [CommRing A] [Algebra k A] [Algebra A C] [IsScalarTower k A C]
    [LieRingModule (FrameLie k n σ × 𝔟) k] [LieRinehartRing k (FrameLie k n σ × 𝔟)]
    [LieRingModule (FrameLie k n σ × 𝔟) A] [IsFlatConnection k (FrameLie k n σ × 𝔟) A]
    [AddCommGroup E'] [Module A E'] [Module k E'] [IsScalarTower k A E']
    [LieRingModule (FrameLie k n σ × 𝔟) E'] [IsEquivariantModule A (FrameLie k n σ × 𝔟) E']
    [IsFlatConnection k (FrameLie k n σ × 𝔟) E']
    (ρ : ConstantAction k A (FrameLie k n σ × 𝔟) (differentialOperators k C))
    (hρ : ρ.coeff = (mulOperator (k := k)).toRingHom.comp (algebraMap A C))
    (hfield : ∀ x a, (ρ.field x).1 a = ⁅φ x, a⁆) (Ψ : C ⊗[A] E' ≃ₗ[C] C ⊗[S] E)
    (hΨ : ∀ (x : FrameLie k n σ × 𝔟) (D : C ⊗[S] E →+ C ⊗[S] E),
      (∀ a e, D (a ⊗ₜ e) = ⁅φ x, a⁆ ⊗ₜ e + a ⊗ₜ ⁅η x.2, e⁆) →
        ∀ a e, D (Ψ (a ⊗ₜ e)) = Ψ (⁅φ x, a⁆ ⊗ₜ e + a ⊗ₜ ⁅x, e⁆)) (p : ℕ) :
    Module.Finite (differentialOperators k S)ᵐᵒᵖ
      ((formsComplex k (differentialOperators k S)ᵐᵒᵖ (FrameLie k n σ × 𝔟)
        (E' ⊗[A] ρ.Representation (transferOperators k S C))).homology p) := by
  let swap : 𝔟 × FrameLie k n σ →ₗ⁅k⁆ FrameLie k n σ × 𝔟 :=
    (LieHom.snd k 𝔟 (FrameLie k n σ)).prod (LieHom.fst k 𝔟 (FrameLie k n σ))
  let _ : LieRingModule (𝔟 × FrameLie k n σ) k := trivialLieRingModule _ k
  have hk (x : 𝔟 × FrameLie k n σ) (t : k) : ⁅x, t⁆ = 0 := rfl
  have := lieRinehartRing_of_trivial hk
  let η' : 𝔟 × FrameLie k n σ →ₗ⁅k⁆ L := η.comp (LieHom.fst k 𝔟 (FrameLie k n σ))
  let _ : LieRingModule (𝔟 × FrameLie k n σ) S := LieRingModule.compLieHom S η'
  let _ : LieRingModule (𝔟 × FrameLie k n σ) E := LieRingModule.compLieHom E η'
  let _ : LieRingModule (𝔟 × FrameLie k n σ) C := LieRingModule.compLieHom C (φ.comp swap)
  let _ : Module k E := Module.compHom E (algebraMap k S)
  have : IsScalarTower k S E := .of_algebraMap_smul fun _ _ => rfl
  have : IsFlatConnection k (𝔟 × FrameLie k n σ) S :=
    isFlatConnection_of_lieHom (S := S) (φ := η') (fun _ _ => rfl) hk
  have : IsFlatConnection k (𝔟 × FrameLie k n σ) E :=
    isFlatConnection_of_lieHom (S := S) (φ := η') (fun _ _ => rfl) hk
  have : IsFlatConnection k (𝔟 × FrameLie k n σ) C :=
    isFlatConnection_of_lieHom (S := C) (φ := φ.comp swap) (fun _ _ => rfl) hk
  have : IsEquivariantModule S (𝔟 × FrameLie k n σ) S :=
    isEquivariantModule_of_lieHom (φ := η') (fun _ _ => rfl) fun _ _ => rfl
  have : IsEquivariantModule S (𝔟 × FrameLie k n σ) E :=
    isEquivariantModule_of_lieHom (φ := η') (fun _ _ => rfl) fun _ _ => rfl
  have : IsEquivariantModule C (𝔟 × FrameLie k n σ) C :=
    isEquivariantModule_of_lieHom (φ := φ.comp swap) (fun _ _ => rfl) fun _ _ => rfl
  have : IsEquivariantModule S (𝔟 × FrameLie k n σ) C :=
    isEquivariantModule_of_algebraMap fun x => hφ x.swap
  let D (x : FrameLie k n σ × 𝔟) : C ⊗[S] E →+ C ⊗[S] E :=
    AddMonoidHom.mk' (fun t => ⁅x.swap, t⁆) (lie_add x.swap)
  exact finite_homology_of_frames hk b hη (fun _ _ => rfl) (fun _ _ => rfl)
    (.ofDerivations k S S _ hk) rfl (fun _ _ => rfl) (fun x => hy x.swap) hC π hD hf hg hfg hv hB
    hcontr ρ hρ hfield Ψ (fun x => hΨ x (D x) fun a e => lie_tmul x.swap a e) p

end SatakeTheory.CoarseFunctor.Fibres
