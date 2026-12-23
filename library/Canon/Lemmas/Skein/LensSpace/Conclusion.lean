import Canon.Lemmas.Skein.LensSpace.Assembly
import Canon.Lemmas.Skein.LensSpace.IntegralBasis
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.LensSpace.Gluing
import Canon.Lemmas.Skein.LensSpace.CoreCables
import Canon.Lemmas.Skein.LensSpace.CoreCircles
import Canon.Lemmas.Skein.LensSpace.Bridge
import Canon.Lemmas.Skein.CoreComplement.TwoCircles
import Canon.Lemmas.Skein.OpensChart
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.Shadow.Span

/-!
# The skein module of a lens space from its two solid tori

Let `π` present the oriented three-manifold `M` as the lens space `L(p, q)`.  The torus chart of
`π` carries the thickened torus onto the complement `W` of the two cores, the tube charts of `π`
and of the exchanged presentation carry the open solid torus onto the complements `U₁`, `U₂` of
one core each, and the two inclusions of `W` are, in these charts, the shell and the shell after
the inverse of the gluing map.

The skein module of `W` maps onto the skein module of `M` with kernel the sum of the kernels of
the maps to the skein modules of `U₁` and `U₂`
(`Skein.SkeinModule.surjective_and_ker_map_val_compl_circles`).  By the theorem of Frohman and
Gelca on the solid torus the first kernel is the left ideal `J` of the skein algebra of the torus,
and the second is its image under the gluing map.  So the skein module of `M` is the tensor
product presentation of Frohman and Gelca, and over `ℤ[A, A⁻¹]` it is free on the images of the
powers `(1, 0)_T ^ k`, `0 ≤ k ≤ p / 2`, of the longitude: the theorem of Hoste and Przytycki.

## Main results

* `Skein.Lens.IsCover.surjective_and_ker_map_torusChart`: the torus chart induces a surjection
  of skein modules, with kernel the sum of the kernels of the two pushes into the solid tori.
* `Skein.Lens.exists_linearEquiv_lensSkein`: the skein module of `M` is the tensor product of
  Frohman and Gelca.
* `Skein.Lens.exists_basis_map_torusChart_pow`: the basis over `ℤ[A, A⁻¹]`.
* `Skein.Lens.free_and_basis_of_isCover`, `Skein.Lens.free_and_basis_of_isLensSpaceProjection`:
  the theorem of Hoste and Przytycki for every framing of the first core and all its parallel
  copies.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

open QuantumTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

section Ring

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The thickened torus in a lens space.**  Let `π` present `M` as the lens space `L(p, q)` and
let `a q - b p = -1`.  The torus chart induces a surjection from the skein algebra of the torus
onto the skein module of `M`.  Its kernel is the sum of the kernel of the push into the first
solid torus, the map induced by the shell, and of the kernel of the push into the second solid
torus, the map induced by the shell after the gluing map of the inverse matrix. -/
theorem IsCover.surjective_and_ker_map_torusChart (h : IsCover p q o π) (hp : p ≠ 0) {a b : ℤ}
    (hdet : a * q - b * p = -1) :
    Surjective (SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
        (torusChart p q π)) ∧
      LinearMap.ker (SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
          (torusChart p q π)) =
        LinearMap.ker (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation annulusOrientation) R A shell) ⊔
        LinearMap.ker ((SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation annulusOrientation) R A shell).comp
          (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
            (thickenedOrientation Surface.torusOrientation) R A (gluing (-q) b p (-a)))) := by
  have h' : IsCover p (-a) o (π ∘ swap) := h.comp_swap hdet
  have hdet' : -q * -a - b * p = -1 := by linarith
  have : CompactSpace M := h.compactSpace
  -- the complements of the cores
  let W : Opens M :=
    ⟨(coreA π ∪ coreB π)ᶜ, (h.isClosed_coreA.union h.isClosed_coreB).isOpen_compl⟩
  let U₁ : Opens M := ⟨(coreB π)ᶜ, h.isClosed_coreB.isOpen_compl⟩
  let U₂ : Opens M := ⟨(coreA π)ᶜ, h.isClosed_coreA.isOpen_compl⟩
  have hWU₁ : W ≤ U₁ := fun x hx hB => hx (Or.inr hB)
  have hWU₂ : W ≤ U₂ := fun x hx hA => hx (Or.inl hA)
  obtain ⟨hsurj, hker⟩ := SkeinModule.surjective_and_ker_map_val_compl_circles (R := R) (A := A)
    (W := W) (U₁ := U₁) (U₂ := U₂) o h.finrank_eq (h.isTubedCircle_coreA hp)
    (h.isTubedCircle_coreB hp hdet) h.disjoint_coreA_coreB rfl rfl rfl hWU₁ hWU₂
  -- the torus chart through the second tube
  have h₂ : ∀ x, tubeChart p (-a) (π ∘ swap) ((shell ∘ gluing (-q) b p (-a)) x) =
      torusChart p q π x := fun x => by
    have h1 : tubeChart p (-a) (π ∘ swap) ((shell ∘ gluing (-q) b p (-a)) x) =
        torusChart p (-a) (π ∘ swap) (gluing (-q) b p (-a) x) := rfl
    have h2 := gluing_gluing hdet' x
    rw [neg_neg, neg_neg] at h2
    rw [h1, h.torusChart_swap hp hdet, h2]
  have hs₂ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (shell ∘ gluing (-q) b p (-a)) := contMDiff_shell.comp (contMDiff_gluing _ _ _ _)
  have hs₂o : (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation annulusOrientation) (shell ∘ gluing (-q) b p (-a)) := fun x =>
    (preserves_shell _).comp (preserves_gluing hdet' x)
      (contMDiff_shell.mdifferentiableAt (by simp))
      ((contMDiff_gluing _ _ _ _).mdifferentiableAt (by simp))
  obtain ⟨hΦ, hkerΦ⟩ := SkeinModule.surjective_and_ker_map_of_charts (R := R) (A := A)
    (h.contMDiff_torusChart hp) (h.injective_torusChart hp) (h.preserves_torusChart hp)
    (h.contMDiff_tubeChart hp) (h.injective_tubeChart hp) (h.preserves_tubeChart hp)
    (h'.contMDiff_tubeChart hp) (h'.injective_tubeChart hp) (h'.preserves_tubeChart hp)
    contMDiff_shell preserves_shell hs₂ hs₂o (fun _ => rfl) h₂
    (W := W) (U₁ := U₁) (U₂ := U₂) (h.range_torusChart hp) (h.range_tubeChart hp)
    ((h'.range_tubeChart hp).trans (by rw [coreB_comp_swap]; rfl)) hWU₁ hWU₂ hsurj hker
  rw [SkeinModule.map_comp contMDiff_shell injective_shell preserves_shell
    (contMDiff_gluing _ _ _ _) (injective_gluing hdet') (preserves_gluing hdet')] at hkerΦ
  exact ⟨hΦ, hkerΦ⟩

/-- **The skein module of a lens space is the tensor product of Frohman and Gelca.**  Let `π`
present `M` as the lens space `L(p, q)` and let `a q - b p = -1`.  The skein module of `M` is
isomorphic to the tensor product presentation of the skein module of the lens space glued by the
matrix `(a p; b q)`, the class `1 ⊗ αᵏ` corresponding to the image under the torus chart of the
power `(1, 0)_T ^ k` of the longitude. -/
theorem exists_linearEquiv_lensSkein (h : IsCover p q o π) (hp : p ≠ 0) {a b : ℤ}
    (hdet : a * q - b * p = -1) :
    ∃ e : LensSkein R A a b p q ≃ₗ[R] SkeinModule o R A, ∀ k : ℕ,
      e (LensSkein.corePow R A a b p q k) =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (torusChart p q π)
          (torusThreaded R A (1, 0) ^ k) := by
  obtain ⟨⟨Υ, ⟨-, hΥ⟩, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  have hdet' : -q * -a - b * p = -1 := by linarith
  obtain ⟨hΦ, hkerΦ⟩ := h.surjective_and_ker_map_torusChart R A hp hdet
  obtain ⟨e, he⟩ := exists_lensSkein_linearEquiv_of_torus R A Υ hΥ hdet
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (torusChart p q π)) hΦ
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation annulusOrientation) R A shell)
    (map_shell_eq_zero_iff R A Υ hΥ)
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation Surface.torusOrientation) R A (gluing (-q) b p (-a)))
    (by
      have h1 := map_gluing_algebraMap R A hdet' 1
      rwa [map_one] at h1)
    (map_gluing_torusThreaded R A hdet') hkerΦ
  refine ⟨e, fun k => ?_⟩
  have hk : Υ (torusThreaded R A (1, 0) ^ k) = threaded A detForm (1, 0) ^ k := by
    rw [map_pow, hΥ]
  rw [corePow_eq_lensClass, ← he, hk]

end Ring

variable (A : (LaurentPolynomial ℤ)ˣ)

/-- **The basis of the skein module of a lens space over `ℤ[A, A⁻¹]`.**  Let `π` present `M` as
the lens space `L(p, q)`, with `p ≥ 1` coprime to `q`.  The skein module of `M` over the Laurent
polynomials, with the variable as parameter, is free on the images under the torus chart of the
powers `(1, 0)_T ^ k`, `0 ≤ k ≤ p / 2`, of the longitude. -/
theorem exists_basis_map_torusChart_pow (h : IsCover p q o π) (hp : p ≠ 0)
    (hpq : IsCoprime (p : ℤ) q) (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    ∃ B : Module.Basis (Fin (p / 2 + 1)) (LaurentPolynomial ℤ)
        (SkeinModule o (LaurentPolynomial ℤ) A),
      ∀ k, B k = SkeinModule.map (thickenedOrientation Surface.torusOrientation) o
        (LaurentPolynomial ℤ) A (torusChart p q π)
        (torusThreaded (LaurentPolynomial ℤ) A (1, 0) ^ (k : ℕ)) := by
  obtain ⟨u, v, huv⟩ := hpq
  have hdet : -v * q - u * p = -1 := by linarith
  obtain ⟨e, he⟩ := exists_linearEquiv_lensSkein (LaurentPolynomial ℤ) A h hp hdet
  obtain ⟨B₀, hB₀⟩ := exists_basis_lens_corePow_laurent A hA (-v) u q p (Nat.pos_of_ne_zero hp)
    hdet
  exact ⟨B₀.map e, fun k => by rw [Module.Basis.map_apply, hB₀, he]⟩

/-- **The theorem of Hoste and Przytycki for a presentation.**  Let `π` present `M` as the lens
space `L(p, q)`, with `p ≥ 1` coprime to `q`.  The skein module of `M` over `ℤ[A, A⁻¹]` is free
of rank `p / 2 + 1`; the first core has a framing, every framed link has parallel copies, and for
every framing `K` of the first core and all framed links `L k` made of `k` parallel copies of
`K`, `0 ≤ k ≤ p / 2`, the classes of the `L k` form a basis. -/
theorem free_and_basis_of_isCover (h : IsCover p q o π) (hp : p ≠ 0)
    (hpq : IsCoprime (p : ℤ) q) (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    Module.Free (LaurentPolynomial ℤ) (SkeinModule o (LaurentPolynomial ℤ) A) ∧
      Module.finrank (LaurentPolynomial ℤ) (SkeinModule o (LaurentPolynomial ℤ) A) = p / 2 + 1 ∧
      (∃ (K : FramedLink I M) (L : Fin (p / 2 + 1) → FramedLink I M),
        K.IsFramingOf (coreA π) ∧ ∀ k, (L k).IsCableOf (k : ℕ) K) ∧
      ∀ (K : FramedLink I M) (L : Fin (p / 2 + 1) → FramedLink I M),
        K.IsFramingOf (coreA π) → (∀ k, (L k).IsCableOf (k : ℕ) K) →
        ∃ b : Module.Basis (Fin (p / 2 + 1)) (LaurentPolynomial ℤ)
            (SkeinModule o (LaurentPolynomial ℤ) A),
          ∀ k, b k = SkeinModule.mk o (LaurentPolynomial ℤ) A (L k) := by
  obtain ⟨B, hB⟩ := exists_basis_map_torusChart_pow A h hp hpq hA
  refine ⟨Module.Free.of_basis B, ?_, ?_, fun K L hK hL =>
    h.exists_basis_mk_cable_of_isFramingOf_coreA A hp B hB hK hL⟩
  · rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  · obtain ⟨K, hK⟩ := h.exists_isFramingOf_coreA hp
    obtain ⟨n, b, hb, hKb⟩ := K.exists_bands
    exact ⟨K, fun k => cable I b fun _ => (k : ℕ), hK, fun k => ⟨n, b, hb, hKb, rfl⟩⟩

/-- **The theorem of Hoste and Przytycki for a projection of the sphere.**  Let `π` be a
projection of the sphere of `ℂ²` onto the oriented manifold `M` presenting it as the lens space
`L(p, q)`, `p ≥ 1`.  The skein module of `M` over `ℤ[A, A⁻¹]` is free of rank `p / 2 + 1`; the
image of the circle `w = 0` has a framing, and for every framing `K` of it and all framed links
`L k` made of `k` parallel copies of `K`, `0 ≤ k ≤ p / 2`, the classes of the `L k` form a
basis. -/
theorem free_and_basis_of_isLensSpaceProjection (o : Manifold.Orientation I M) (hp : 0 < p)
    {π : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (hπ : Manifold3.IsLensSpaceProjection I p q π)
    (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    Module.Free (LaurentPolynomial ℤ) (SkeinModule o (LaurentPolynomial ℤ) A) ∧
      Module.finrank (LaurentPolynomial ℤ) (SkeinModule o (LaurentPolynomial ℤ) A) = p / 2 + 1 ∧
      (∃ (K : FramedLink I M) (L : Fin (p / 2 + 1) → FramedLink I M),
        K.IsFramingOf (π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0}) ∧
          ∀ k, (L k).IsCableOf (k : ℕ) K) ∧
      ∀ (K : FramedLink I M) (L : Fin (p / 2 + 1) → FramedLink I M),
        K.IsFramingOf (π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0}) →
        (∀ k, (L k).IsCableOf (k : ℕ) K) →
        ∃ b : Module.Basis (Fin (p / 2 + 1)) (LaurentPolynomial ℤ)
            (SkeinModule o (LaurentPolynomial ℤ) A),
          ∀ k, b k = SkeinModule.mk o (LaurentPolynomial ℤ) A (L k) := by
  obtain ⟨q', π', hcov, hcop, hcA, -, -, -⟩ := exists_isCover_of_isLensSpaceProjection hp o hπ
  have h := free_and_basis_of_isCover A hcov hp.ne' hcop hA
  rwa [hcA] at h

end Skein.Lens
