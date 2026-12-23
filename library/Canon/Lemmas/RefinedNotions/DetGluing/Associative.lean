/-
Associativity of the isomorphisms that the Mayer–Vietoris sequence gives.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.Gluing

/-!
# Three composable surfaces and the Mayer–Vietoris sequence

The isomorphisms of determinant lines that the Mayer–Vietoris sequences of composite surfaces give
are associative.

## Main statements

* `RefinedNotions.DetGluing.IsMayerVietoris.assoc`: associativity.
-/

open AlgebraicTopology ChainFactorization Function Set StatementNotions.OpenModuli
open scoped TensorProduct

universe u

namespace RefinedNotions.DetGluing

variable {L K : Type u} [CommRing K] {d : ℤ} {n : ℕ} {α β γ δ : OpenBoundary L}
  {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily β.1 γ.1 n} {W : OpenClosedFamily γ.1 δ.1 n}
  {V : OpenClosedFamily α.1 γ.1 n} {U : OpenClosedFamily β.1 δ.1 n} {Z : OpenClosedFamily α.1 δ.1 n}
  {i : ExtendedSimplex n → X.carrier → V.carrier} {j : ExtendedSimplex n → Y.carrier → V.carrier}
  {k : ExtendedSimplex n → V.carrier → Z.carrier} {l : ExtendedSimplex n → W.carrier → Z.carrier}
  {p : ExtendedSimplex n → Y.carrier → U.carrier} {q : ExtendedSimplex n → W.carrier → U.carrier}
  {m : ExtendedSimplex n → U.carrier → Z.carrier}

/-- The isomorphisms of the lines of composites are associative. -/
theorem lineEquiv_assoc (h₁ : OpenClosedFamily.IsComposite X Y V i j)
    (h₂ : OpenClosedFamily.IsComposite V W Z k l) (h₃ : OpenClosedFamily.IsComposite Y W U p q)
    (h₄ : OpenClosedFamily.IsComposite X U Z (fun b => k b ∘ i b) m)
    (hp : ∀ b y, m b (p b y) = k b (j b y)) (hq : ∀ b w, m b (q b w) = l b w)
    (w : surfaceLine K d W.outgoingPart) (y : surfaceLine K d Y.outgoingPart)
    (x : surfaceLine K d X.outgoingPart) :
    h₂.lineEquiv K d (w ⊗ₜ h₁.lineEquiv K d (y ⊗ₜ x)) =
      h₄.lineEquiv K d (h₃.lineEquiv K d (w ⊗ₜ y) ⊗ₜ x) := by
  have g₁ := OpenClosedFamily.isComposite_toOpen_iff.2 h₁
  have g₂ := OpenClosedFamily.isComposite_toOpen_iff.2 h₂
  have g₃ := OpenClosedFamily.isComposite_toOpen_iff.2 h₃
  have ox := (nonempty_detOrientation X.toOpen).some
  have oy := (nonempty_detOrientation Y.toOpen).some
  have ow := (nonempty_detOrientation W.toOpen).some
  have hv := g₁.isPieces.exists_isGlued ox oy
  have hu := g₃.isPieces.exists_isGlued oy ow
  have hz := g₂.isPieces.exists_isGlued hv.choose ow
  have hx := (exists_eq_smul_power (X := X.toOpen) (X.relativeEquiv x) ox).choose_spec
  have hy := (exists_eq_smul_power (X := Y.toOpen) (Y.relativeEquiv y) oy).choose_spec
  have hw := (exists_eq_smul_power (X := W.toOpen) (W.relativeEquiv w) ow).choose_spec
  have H := (SurfaceFamily.detOrientationTheory L).assoc g₁ g₂ g₃
    (OpenClosedFamily.isComposite_toOpen_iff.2 h₄) hp hq hv.choose_spec
      hz.choose_spec hu.choose_spec
  exact Z.relativeEquiv.injective ((h₂.relativeEquiv_lineEquiv hz.choose_spec
    (h₁.relativeEquiv_lineEquiv hv.choose_spec hx hy) hw).trans
      ((congrArg (· • _) (mul_assoc _ _ _).symm).trans (h₄.relativeEquiv_lineEquiv H hx
        (h₃.relativeEquiv_lineEquiv hu.choose_spec hy hw)).symm))

theorem smul_apply_smul_eq {A B M N P : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module K A] [Module K B] [Module K M] [Module K N]
    [Module K P] {f : M ⊗[K] A ≃ₗ[K] P} {g : B ⊗[K] N ≃ₗ[K] P} {a : A} {b : B} {y : M} {z : N}
    (h : f (y ⊗ₜ a) = g (b ⊗ₜ z)) {r s t u : ℤˣ} (hu : r * s = t * u) :
    r • f (y ⊗ₜ (s • a)) = t • g ((u • b) ⊗ₜ z) := by
  rw [Units.smul_def s, Units.smul_def u, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    map_zsmul, map_zsmul, ← Units.smul_def, ← Units.smul_def, smul_smul, smul_smul, hu, h]

/-- The isomorphisms that the Mayer–Vietoris sequences give for three composable surfaces are
associative: both ways from `det Σ₃ ⊗ det Σ₂ ⊗ det Σ₁` to `det (Σ₃ ∘ Σ₂ ∘ Σ₁)` agree. -/
theorem IsMayerVietoris.assoc (h₁ : OpenClosedFamily.IsComposite X Y V i j)
    (h₂ : OpenClosedFamily.IsComposite V W Z k l) (h₃ : OpenClosedFamily.IsComposite Y W U p q)
    (h₄ : OpenClosedFamily.IsComposite X U Z (fun b => k b ∘ i b) m)
    (hp : ∀ b y, m b (p b y) = k b (j b y)) (hq : ∀ b w, m b (q b w) = l b w)
    {φ₁ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d V.outgoingPart}
    {φ₂ : surfaceLine K d W.outgoingPart ⊗[K] surfaceLine K d V.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    {φ₃ : surfaceLine K d W.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d U.outgoingPart}
    {φ₄ : surfaceLine K d U.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (H₁ : IsMayerVietoris (totalMap h₁.left.1.1) (totalMap h₁.right.1.1) φ₁)
    (H₂ : IsMayerVietoris (totalMap h₂.left.1.1) (totalMap h₂.right.1.1) φ₂)
    (H₃ : IsMayerVietoris (totalMap h₃.left.1.1) (totalMap h₃.right.1.1) φ₃)
    (H₄ : IsMayerVietoris (totalMap h₄.left.1.1) (totalMap h₄.right.1.1) φ₄)
    (w : surfaceLine K d W.outgoingPart) (y : surfaceLine K d Y.outgoingPart)
    (x : surfaceLine K d X.outgoingPart) : φ₂ (w ⊗ₜ φ₁ (y ⊗ₜ x)) = φ₄ (φ₃ (w ⊗ₜ y) ⊗ₜ x) := by
  refine ((isMayerVietoris_iff h₂).1 H₂ w _).trans ((congrArg
    (fun v => _ • h₂.lineEquiv K d (w ⊗ₜ v)) ((isMayerVietoris_iff h₁).1 H₁ y x)).trans
      (Eq.trans (smul_apply_smul_eq (lineEquiv_assoc h₁ h₂ h₃ h₄ hp hq w y x) ?_)
        (((isMayerVietoris_iff h₄).1 H₄ _ x).trans (congrArg
          (fun v => _ • h₄.lineEquiv K d (v ⊗ₜ x)) ((isMayerVietoris_iff h₃).1 H₃ w y))).symm))
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨d * (lineSign V.outgoingPart - lineSign U.outgoingPart), by ring⟩

end RefinedNotions.DetGluing
