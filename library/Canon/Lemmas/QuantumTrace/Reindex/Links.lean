/-
The quantum traces of two face-homotopic smooth ideal triangulations agree on framed links, up
to the relabelling of the Chekhov–Fock algebras.
-/
import Canon.Lemmas.QuantumTrace.Reindex.FaceDiffeomorph
import Canon.Lemmas.QuantumTrace.Reindex.FaceIsotopic
import Canon.Lemmas.QuantumTrace.Reindex.FaceHomotopy
import Canon.Lemmas.QuantumTrace.Reindex.LinkClass
import Canon.Lemmas.QuantumTrace.Naturality.FaceTrace
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Lemmas.Surface.IdealRealization.Separated

/-!
# Face-homotopic triangulations: the quantum traces agree on links

Let `lam` and `lam'` be smooth ideal triangulations of an oriented surface which are
face-homotopic (`Surface.IdealTriangulation.IsFaceHomotopic`): a homotopy from the identity
ends at a map carrying every face `f` of `lam` into the face `τ f` of `lam'`, the side `k` into
the side `k + r f`.  The face-wise diffeomorphism `Ψ` of
`Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_faceMap_rotate` is then homotopic to the
identity, because two maps which carry the faces of `lam` to the faces of `lam'` in the same
way are joined by the face-wise straight homotopy.  So `Ψ` keeps every closed curve in its free
homotopy class, and the image under `Ψ` of a framed link has the class of the link among the
stated tangles.  The face trace being natural under face-wise diffeomorphisms, the quantum
trace of `lam'` at the class of a framed link is the image of the quantum trace of `lam` under
the relabelling map.

## Main statements

* `Surface.IdealTriangulation.IsFaceHomotopic.exists_diffeomorph_loopHomotopic`: the face-wise
  diffeomorphism, with the free homotopies.
* `Skein.IsQuantumTrace.coe_apply_mk_ofLink_eq_relabel`: the two quantum traces on a framed
  link.
* `Skein.IsQuantumTrace.coe_apply_mk_ofParam_eq_relabel_of_fin_zero`: the same for the stated
  tangle of a parametrisation without arcs.
-/

open scoped Manifold ContDiff
open Set MulOpposite

noncomputable section

universe u v t

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F F' E E' : Type*}
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}

/-- **Face-homotopic smooth triangulations are joined by a face-wise diffeomorphism which is
homotopic to the identity.**  There is an orientation-preserving diffeomorphism `Ψ` of the
surface which carries every face `f` of `lam` onto the face `τ f` of `lam'`, the side `x i = 0`
into the side `y (i + r f) = 0`, and which carries every continuous closed curve of period `1`
to a freely homotopic curve. -/
theorem IsFaceHomotopic.exists_diffeomorph_loopHomotopic {τ : F ≃ F'} {r : F → Fin 3}
    (hH : lam.IsFaceHomotopic lam' τ r) (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E')
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k)) :
    ∃ Ψ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, o.Preserves o Ψ ∧
      (∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
        (∀ x, Ψ (lam.faceMap f x) = lam'.faceMap (τ f) (β x)) ∧
        ∀ (i : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) i = 0 →
          ((β x : idealTriangle) : Fin 3 → ℝ) (i + r f) = 0) ∧
      ∀ γ : ℝ → S, Continuous γ → Function.Periodic γ 1 → LoopHomotopic γ (Ψ ∘ γ) := by
  obtain ⟨Ψ, hΨo, hΨ⟩ := h.exists_diffeomorph_faceMap_rotate h' σ τ r hside
  refine ⟨Ψ, hΨo, hΨ, fun γ hγ hp => ?_⟩
  obtain ⟨H, hH0, -, hH1⟩ := hH
  choose ψ hψc hψ hψs using hH1
  choose β hβ hβs using hΨ
  obtain ⟨G, hG0, hG1, -⟩ := lam.exists_homotopy_of_faceMap_comm lam' τ r
    (Ψ := Ψ) (h := fun x => H (1, x)) (β := fun f x => β f x) (ψ := ψ)
    (fun f => (β f).continuous) hψc hβ hψ hβs hψs
  -- the identity and `Ψ` are both homotopic to the last stage of `H`
  let e₁ : C(S, S) := ⟨fun x => H (1, x), by fun_prop⟩
  let Ψc : C(S, S) := ⟨Ψ, Ψ.continuous⟩
  have h1 : (ContinuousMap.id S).Homotopic e₁ :=
    ⟨⟨H, fun x => hH0 x, fun x => rfl⟩⟩
  have h2 : Ψc.Homotopic e₁ := ⟨⟨G, fun x => hG0 x, fun x => hG1 x⟩⟩
  exact LoopHomotopic.comp_of_homotopic (h1.trans h2.symm) hγ hp

end IdealTriangulation

end Surface

namespace Skein

open Surface

/-- **A parametrised tangle without arcs is a framed link**: its stated tangle is the tangle of
the framed link of the thickened surface with the same points. -/
theorem StatedTangle.exists_ofLink_eq_ofParam {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    {X : Set S} {L : Type*} {n : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin 0 → ℝ × ℝ → S × ℝ} (hp : IsTangleParam I X c a)
    (st : Fin 0 → Bool → L) :
    ∃ K₀ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      RibbonCurl.ofLink X L K₀ = StatedTangle.ofParam hp st :=
  ⟨⟨bandSystemSet c a, n, c, hp.1.1, bandSystemSet_fin_zero_right c a⟩,
    Subtype.ext (Prod.ext rfl (funext fun l => (bandEnds_fin_zero a st l).symm))⟩

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F F' : Type v} {E E' : Type t}
  [Fintype F] [Fintype F'] {lam : Surface.IdealTriangulation S F E}
  {lam' : Surface.IdealTriangulation S F' E'}

/-- **The quantum traces of face-homotopic triangulations agree on framed links.**  Let `lam`,
`lam'` be smooth ideal triangulations of an oriented surface which are face-homotopic for the
bijection `τ` of the faces and the rotations `r`, the edges corresponding through `σ`.  Then a
quantum trace takes, at the class of a framed link, values for `lam'` and for `lam` which
correspond under the relabelling map of the Chekhov–Fock algebras. -/
theorem coe_apply_mk_ofLink_eq_relabel (hTr : IsQuantumTrace w Tr) (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hH : lam.IsFaceHomotopic lam' τ r)
    (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    (Tr S o F' E' lam' h' (op (CoarseStatedSkein.mk o R _
        (RibbonCurl.ofLink ((𝓡∂ 2).boundary S) ℤˣ K))) : ChekhovFock R w lam'.side) =
      ChekhovFock.relabel w lam.side lam'.side σ τ r hside
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _
          (RibbonCurl.ofLink ((𝓡∂ 2).boundary S) ℤˣ K))) : ChekhovFock R w lam.side) := by
  have : T2Space (IdealRealization lam.side) := IdealRealization.t2Space lam.sideLeTwo
  have : T2Space S := lam.toHomeomorph.t2Space
  obtain ⟨Ψ, hΨo, hΨ, hloop⟩ := hH.exists_diffeomorph_loopHomotopic h h' σ hside
  have h1 : ∀ x, Ψ.symm (Ψ x) = x := Ψ.symm_apply_apply
  have h2 : ∀ y, Ψ (Ψ.symm y) = y := Ψ.apply_symm_apply
  have hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, Ψ (lam.faceMap f x) = lam'.faceMap (τ f) (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) (i + r f) = 0 := by
    intro f
    obtain ⟨β, hβ, hβs⟩ := hΨ f
    exact ⟨β, hβ, FaceIsotopy.coord_eq_zero_iff_of_side_add β (r f) hβs⟩
  have key := (hTr.isFaceTrace h).coe_apply_mapEmbedding (hTr.isFaceTrace h') σ τ r hside h1 h2
    Ψ.contMDiff Ψ.symm.contMDiff hΨo hΨo.diffeomorph_symm hface
    (RibbonCurl.ofLink ((𝓡∂ 2).boundary S) ℤˣ K)
  rw [← key]
  congr 3
  exact (TangleSkein.mk_mapEmbedding_ofLink_of_loopHomotopic R (w⁻¹ ^ 2) h1 h2
    Ψ.symm.contMDiff _ (fun γ hγ hp => hloop γ hγ.continuous hp) K).symm

/-- **The quantum traces of face-homotopic triangulations agree on tangles without arcs.**  The
statement of `Skein.IsQuantumTrace.coe_apply_mk_ofLink_eq_relabel` for the stated tangle of a
parametrisation with closed components only. -/
theorem coe_apply_mk_ofParam_eq_relabel_of_fin_zero (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E') (τ : F ≃ F')
    (r : F → Fin 3) (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hH : lam.IsFaceHomotopic lam' τ r) {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin 0 → ℝ × ℝ → S × ℝ} (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (st : Fin 0 → Bool → ℤˣ) :
    (Tr S o F' E' lam' h' (op (CoarseStatedSkein.mk o R _ (StatedTangle.ofParam hp st))) :
        ChekhovFock R w lam'.side) =
      ChekhovFock.relabel w lam.side lam'.side σ τ r hside
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (StatedTangle.ofParam hp st))) :
          ChekhovFock R w lam.side) := by
  have : T2Space (IdealRealization lam.side) := IdealRealization.t2Space lam.sideLeTwo
  have : T2Space S := lam.toHomeomorph.t2Space
  obtain ⟨K₀, hK₀⟩ := StatedTangle.exists_ofLink_eq_ofParam hp st
  rw [← hK₀]
  exact hTr.coe_apply_mk_ofLink_eq_relabel h h' σ τ r hside hH K₀

end IsQuantumTrace

end Skein
