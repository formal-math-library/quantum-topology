/-
The symmetry of SL3 quantum traces under a sign change of the root of q.
-/
import Canon.Lemmas.QuantumTrace.SLn.TorusSign
import Canon.Lemmas.QuantumTrace.SLn.TraceArcValues
import Canon.Lemmas.QuantumTrace.SLn.TraceUnique
import Canon.Lemmas.Skein.SLnSkein.BaseChange
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Sign changes act on `SL₃` quantum traces

Let `σ` be an involution of the coefficients with `σ w = -w`.  Conjugating a quantum trace at
`w` by the semilinear sign change of the skein algebra (`-1` for each vertex) and by that of the
torus (the side parity) gives a quantum trace at `w` again.  On a surface without boundary both
signs disappear on closed webs, so a trace that is invariant under the conjugation on disjoint
triangles, hence everywhere, has coefficients fixed by `σ`.  This is the descent of the `SL₃`
trace to `ℤ[ω, ω⁻¹]`.

## Main results

* `Skein.exists_twistedTrace`: the conjugate of a quantum trace.
* `Skein.coeff_trace_fixed`: the coefficients on closed webs are fixed.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

universe u v t

namespace Skein

variable {R : Type*} [CommRing R]

namespace FramedWeb

/-- Lifts along a gluing have as many vertices as the web. -/
theorem ncard_vertices_of_mem_lifts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S S₀ : Type u}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [TopologicalSpace S₀]
    [ChartedSpace H S₀] [IsManifold I ∞ S₀] {o : Manifold.Orientation I S}
    {o₀ : Manifold.Orientation I S₀} {n : ℕ} {a b : Set S₀} {pr : S₀ → S}
    (h : Surface.IsEdgeGluing o₀ o a b pr) {W : FramedWeb I S n} {W₀ : FramedWeb I S₀ n}
    (hW : W₀ ∈ lifts pr W) : W₀.vertices.ncard = W.vertices.ncard := by
  obtain ⟨⟨x, -, ha⟩, ⟨y, -, hb⟩, -, -, -, hq, -, -, -, hfib, -⟩ := h
  obtain ⟨-, hv, -⟩ := hW
  obtain ⟨nC, nE, c, e, s, -, -, hv₀, -⟩ := W₀.exists_param
  have hint : ∀ p ∈ W₀.vertices, p.1 ∈ I.interior S₀ := fun p hp => by
    rw [hv₀] at hp
    exact hp.1
  have hinj : InjOn (Prod.map pr (id : ℝ → ℝ)) W₀.vertices := by
    rintro ⟨p, s⟩ hp ⟨p', s'⟩ hp' he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    have hnb : ∀ z ∈ W₀.vertices, z.1 ∉ a ∧ z.1 ∉ b := fun z hz => by
      have := hint z hz
      rw [← I.compl_boundary] at this
      exact ⟨fun hza => this (connectedComponentIn_subset _ _ (ha ▸ hza)),
        fun hzb => this (connectedComponentIn_subset _ _ (hb ▸ hzb))⟩
    rcases hfib p p' h1 with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact Prod.ext h h2
    · exact absurd h (hnb _ hp).1
    · exact absurd h (hnb _ hp).2
  have himg : Prod.map pr (id : ℝ → ℝ) '' W₀.vertices = W.vertices := by
    rw [hv]
    exact image_preimage_eq _ (hq.surjective.prodMap Function.surjective_id)
  rw [← himg, hinj.ncard_image]

/-- A closed web has an even number of vertices, if `n` is odd. -/
theorem even_ncard_vertices_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} (hn : Odd n)
    {W : FramedWeb I S n} (hW : W.IsClosed) : Even W.vertices.ncard := by
  obtain ⟨nC, nE, c, e, s, hp, -, hv, hs⟩ := W.exists_param
  have hall : ∀ x, (endFrame e x).proj.1 ∈ I.interior S := fun x => by
    rw [← I.compl_boundary]
    intro hx
    have h := hW (s x.1 x.2)
    rw [hs] at h
    exact (eq_empty_iff_forall_notMem.1 h) _ ⟨hx, x, rfl, rfl⟩
  have h := ncard_interiorEnds hp
  rw [eq_univ_of_forall (s := {x : Fin nE × Bool | (endFrame e x).proj.1 ∈ I.interior S}) hall,
    ncard_univ] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  rw [← hv] at h
  have heven : Even (n * W.vertices.ncard) := h ▸ Even.mul_left even_two nE
  exact (Nat.even_mul.1 heven).resolve_left (Nat.not_even_iff_odd.2 hn)

end FramedWeb

namespace StatedSLnSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- The semilinear sign change of the stated `SL₃` skein algebra, for `σ v = -v`. -/
theorem exists_semilinearSign [T2Space S] (σ : R →+* R) (v : Rˣ) (hv : σ (v : R) = -(v : R)) :
    ∃ Θ : StatedSLnSkein 3 o R v →+* StatedSLnSkein 3 o R v,
      (∀ r, Θ (algebraMap R _ r) = algebraMap R _ (σ r)) ∧
      ∀ W, Θ (mk o R v W) = ((-1 : R) ^ W.vertices.ncard) • mk o R v W := by
  obtain ⟨β, hβr, hβ⟩ := exists_baseChange (o := o) (n := 3) σ (v := v) (v' := -v)
    (Units.ext (by simpa using hv))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : StatedSLnSkein 3 o R (-v) →ₐ[R] StatedSLnSkein 3 o R v,
      ∀ W, ρ (mk o R (-v) W) = ((-1 : R) ^ W.vertices.ncard) • mk o R v W := by
    have h := exists_vertexSign (o := o) (-v)
    rw [neg_neg] at h
    exact h
  exact ⟨ρ.toRingHom.comp β, fun r => by simp [hβr], fun W => by simp [hβ, hρ]⟩

end StatedSLnSkein

/-- **The conjugate of a quantum trace under a sign change** is a quantum trace. -/
theorem exists_twistedTrace {σ : R →+* R} (hσ : ∀ r, σ (σ r) = r) {w : Rˣ}
    (hw : σ (w : R) = -(w : R))
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] FockGoncharovTorus R w lam 3))
    (hTr : IsSLnQuantumTrace 3 w Tr) :
    ∃ Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] FockGoncharovTorus R w lam 3),
      IsSLnQuantumTrace 3 w Tr' ∧
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o)
        (Ψ : FockGoncharovTorus R w lam 3 →+* FockGoncharovTorus R w lam 3),
        (∀ r x, Ψ (r • x) = σ r • Ψ x) →
        (∀ a, Ψ (QuantumTorus.e w (lam.nForm 3) a) =
          ((-1 : R) ^ (lam.sideParity a).val) • QuantumTorus.e w (lam.nForm 3) a) →
        ∀ W, Tr' S o F E lam h (StatedSLnSkein.mk o R (w ^ 3) W) =
          ((-1 : R) ^ W.vertices.ncard) • Ψ (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ 3) W)) := by
  have hw3 : σ ((w ^ 3 : Rˣ) : R) = -((w ^ 3 : Rˣ) : R) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hw, Odd.neg_pow (by decide)]
  have hsign : ∀ k : ℕ, σ ((-1 : R) ^ k) = (-1) ^ k := fun k => by simp
  -- the conjugate on one surface
  have hone : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o),
      ∃ T : StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] FockGoncharovTorus R w lam 3,
        ∀ (Θ : StatedSLnSkein 3 o R (w ^ 3) →+* StatedSLnSkein 3 o R (w ^ 3))
          (Ψ : FockGoncharovTorus R w lam 3 →+* FockGoncharovTorus R w lam 3),
          (∀ r, Θ (algebraMap R _ r) = algebraMap R _ (σ r)) →
          (∀ W, Θ (StatedSLnSkein.mk o R (w ^ 3) W) =
            ((-1 : R) ^ W.vertices.ncard) • StatedSLnSkein.mk o R (w ^ 3) W) →
          (∀ r x, Ψ (r • x) = σ r • Ψ x) →
          (∀ a, Ψ (QuantumTorus.e w (lam.nForm 3) a) =
            ((-1 : R) ^ (lam.sideParity a).val) • QuantumTorus.e w (lam.nForm 3) a) →
          ∀ x, T x = Ψ (Tr S o F E lam h (Θ x)) := by
    intro S _ _ _ o F E _ lam h
    have : T2Space S := lam.t2Space
    obtain ⟨Θ₁, hΘ₁r, hΘ₁⟩ := StatedSLnSkein.exists_semilinearSign (o := o) σ (w ^ 3) hw3
    obtain ⟨Ψ₁, hΨ₁s, hΨ₁e⟩ := FockGoncharovTorus.exists_signTwist σ w hw lam
    refine ⟨{ Ψ₁.comp ((Tr S o F E lam h).toRingHom.comp Θ₁) with
      commutes' := fun r => ?_ }, fun Θ Ψ hΘr hΘ hΨs hΨe x => ?_⟩
    · change Ψ₁ (Tr S o F E lam h (Θ₁ (algebraMap R _ r))) = _
      rw [hΘ₁r, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hΨ₁s, hσ, map_one,
        Algebra.algebraMap_eq_smul_one]
    · have e1 : Θ = Θ₁ := StatedSLnSkein.ringHom_ext (fun r => by rw [hΘr, hΘ₁r])
        fun W => by rw [hΘ, hΘ₁]
      have e2 : ∀ y, Ψ₁ y = Ψ y := by
        intro y
        have hy : y ∈ Submodule.span R (range (QuantumTorus.e w (lam.nForm 3))) := by
          rw [QuantumTorus.span_e]; trivial
        induction hy using Submodule.span_induction with
        | mem z hz => obtain ⟨a, rfl⟩ := hz; rw [hΨe, hΨ₁e]
        | zero => simp
        | add z z' _ _ hz hz' => rw [map_add, map_add, hz, hz']
        | smul r z _ hz => rw [hΨs, hΨ₁s, hz]
      change Ψ₁ (Tr S o F E lam h (Θ₁ x)) = _
      rw [e1, e2]
  choose T hT using hone
  refine ⟨T, ⟨?_, hTr.2.1, ?_⟩, ?_⟩
  · intro S S₀ _ _ _ _ _ _ o o₀ F E E₀ _ lam lam₀ h h₀ a b pr hpr θ hθ
    have : T2Space S := lam.t2Space
    have : T2Space S₀ := lam₀.t2Space
    obtain ⟨Θ, hΘr, hΘ⟩ := StatedSLnSkein.exists_semilinearSign (o := o) σ (w ^ 3) hw3
    obtain ⟨Θ₀, hΘ₀r, hΘ₀⟩ := StatedSLnSkein.exists_semilinearSign (o := o₀) σ (w ^ 3) hw3
    obtain ⟨Ψ, hΨs, hΨe⟩ := FockGoncharovTorus.exists_signTwist σ w hw lam
    obtain ⟨Ψ₀, hΨ₀s, hΨ₀e⟩ := FockGoncharovTorus.exists_signTwist σ w hw lam₀
    let θ' : StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] StatedSLnSkein 3 o₀ R (w ^ 3) :=
      { Θ₀.comp (θ.toRingHom.comp Θ) with
        commutes' := fun r => by
          change Θ₀ (θ (Θ (algebraMap R _ r))) = _
          rw [hΘr, AlgHom.commutes, hΘ₀r, hσ] }
    have hθ' : ∀ x, θ' x = Θ₀ (θ (Θ x)) := fun x => rfl
    have hsm : ∀ (r : R) (y : StatedSLnSkein 3 o₀ R (w ^ 3)), Θ₀ (r • y) = σ r • Θ₀ y :=
      fun r y => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, hΘ₀r]
    have hsplit : StatedSLnSkein.IsSplittingHom a b pr θ' := by
      refine ⟨hθ.1, fun W hW => ?_⟩
      rw [hθ', hΘ, map_smul, hθ.2 W hW, hsm, hsign]
      have hii : ∀ y, Θ₀ (Θ₀ y) = y := RingHom.congr_fun (StatedSLnSkein.ringHom_ext
        (φ := Θ₀.comp Θ₀) (ψ := RingHom.id _) (fun r => by simp [hΘ₀r, hσ]) fun U => by
          simp only [RingHom.comp_apply, RingHom.id_apply, hΘ₀, hsm, hsign, smul_smul]
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul])
      let φ : StatedSLnSkein 3 o₀ R (w ^ 3) →+ StatedSLnSkein 3 o₀ R (w ^ 3) :=
        AddMonoidHom.mk' (fun y => (-1 : R) ^ W.vertices.ncard • Θ₀ y)
          fun y y' => by rw [map_add, smul_add]
      have hφ : Function.Injective φ := fun y y' he => by
        have := congrArg (fun z : StatedSLnSkein 3 o₀ R (w ^ 3) =>
          Θ₀ (((-1 : R) ^ W.vertices.ncard) • z)) he
        simpa [φ, smul_smul, ← mul_pow, hii] using this
      change φ _ = _
      rw [finsum_mem_def, φ.map_finsum_of_injective hφ]
      refine finsum_congr fun W₀ => ?_
      by_cases hW₀ : W₀ ∈ FramedWeb.lifts pr W
      · rw [indicator_of_mem hW₀]
        change ((-1 : R) ^ W.vertices.ncard) • Θ₀ (StatedSLnSkein.mk o₀ R (w ^ 3) W₀) = _
        rw [hΘ₀, FramedWeb.ncard_vertices_of_mem_lifts hθ.1 hW₀, smul_smul, ← mul_pow,
          neg_one_mul, neg_neg, one_pow, one_smul]
      · rw [indicator_of_notMem hW₀, map_zero]
    have hinv : θ'.toRingHom.comp Θ = Θ₀.comp θ.toRingHom := by
      refine StatedSLnSkein.ringHom_ext (fun r => ?_) fun W => ?_
      · simp [hθ', hΘr, hΘ₀r, hσ]
      · change Θ₀ (θ (Θ (Θ _))) = Θ₀ (θ _)
        rw [hΘ, Algebra.smul_def, map_mul, hΘr, hsign, hΘ, ← Algebra.smul_def, smul_smul, ← mul_pow,
          neg_one_mul, neg_neg, one_pow, one_smul]
    refine AlgHom.ext fun x => ?_
    simp only [AlgHom.comp_apply]
    rw [hT S₀ o₀ F E₀ lam₀ h₀ Θ₀ Ψ₀ hΘ₀r hΘ₀ hΨ₀s hΨ₀e, hT S o F E lam h Θ Ψ hΘr hΘ hΨs hΨe,
      show Θ₀ (θ x) = θ' (Θ x) from (RingHom.congr_fun hinv x).symm,
      ← FockGoncharovTorus.signTwist_cutting σ hpr hΨs hΨe hΨ₀s hΨ₀e]
    exact congrArg Ψ₀ (AlgHom.congr_fun
      (hTr.1 S S₀ o o₀ F E E₀ lam lam₀ h h₀ a b pr hpr θ' hsplit) (Θ x))
  · intro D _ _ _ o F E _ τ hτ hside
    refine (FurtherTheorems.SLnQuantumTrace.forall_hasArcValues_iff hTr.2.1 hτ hside).1 fun f =>
      ⟨hside, fun a s t W => ?_⟩
    have hv := (hTr.hasArcValues hτ hside f).2
    have : T2Space D := τ.t2Space
    obtain ⟨Θ, hΘr, hΘ⟩ := StatedSLnSkein.exists_semilinearSign (o := o) σ (w ^ 3) hw3
    obtain ⟨Ψ, hΨs, hΨe⟩ := FockGoncharovTorus.exists_signTwist σ w hw τ
    have hbd : ∀ k, τ.edgeSet (τ.side f k) ⊆ (𝓡∂ 2).boundary D := fun k p hp => by
      rw [τ.boundary_eq_iUnion_edgeSet]
      exact mem_iUnion₂.2 ⟨_, ⟨(f, k), rfl, fun q hq => hside hq⟩, hp⟩
    have hnov : ∀ A B s' t', A ⊆ (𝓡∂ 2).boundary D → B ⊆ (𝓡∂ 2).boundary D →
        FramedWeb.IsSimpleArc W A B s' t' → W.vertices.ncard = 0 := by
      rintro A B s' t' hA hB ⟨γ, -, -, hv, -, h0, h1, -⟩
      rw [hv, eq_empty_of_forall_notMem (s := webVertices fun _ : Fin 1 => γ) ?_, ncard_empty]
      rintro p ⟨hp, ⟨j, e⟩, rfl⟩
      rw [← (𝓡∂ 2).compl_boundary] at hp
      cases e
      · exact hp (hA h0)
      · exact hp (hB h1)
    have hfix := signTwist_cornerValue τ f hside hΨe a s t
    refine ⟨fun hW => ?_, fun hW => ?_⟩
    · rw [hT D o F E τ hτ Θ Ψ hΘr hΘ hΨs hΨe, hΘ, hnov _ _ _ _ (hbd a) (hbd (a + 2)) hW,
        pow_zero, one_smul, (hv a s t W).1 hW, hfix.1]
    · rw [hT D o F E τ hτ Θ Ψ hΘr hΘ hΨs hΨe, hΘ, hnov _ _ _ _ (hbd (a + 2)) (hbd a) hW,
        pow_zero, one_smul, (hv a s t W).2 hW, hfix.2]
  · intro S _ _ _ o F E _ lam h Ψ hΨs hΨe W
    have : T2Space S := lam.t2Space
    obtain ⟨Θ, hΘr, hΘ⟩ := StatedSLnSkein.exists_semilinearSign (o := o) σ (w ^ 3) hw3
    rw [hT S o F E lam h Θ Ψ hΘr hΘ hΨs hΨe, hΘ, map_smul, hΨs, hsign]

/-- **Parity.**  A quantum trace that on disjoint triangles is invariant under the sign change has
on closed webs of a surface without boundary coefficients fixed by the involution. -/
theorem coeff_trace_fixed {σ : R →+* R} (hσ : ∀ r, σ (σ r) = r) {w : Rˣ}
    (hw : σ (w : R) = -(w : R))
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃ θ : StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] StatedSLnSkein 3 o₀ R (w ^ 3),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] FockGoncharovTorus R w lam 3))
    (hTr : IsSLnQuantumTrace 3 w Tr)
    (htri : ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
      [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) D)
      (F : Type v) (E : Type t) [Fintype F] (τ : Surface.IdealTriangulation D F E)
      (hτ : τ.IsSmooth (𝓡∂ 2) o),
      Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) →
      ∀ Ψ : FockGoncharovTorus R w τ 3 →+* FockGoncharovTorus R w τ 3,
        (∀ r x, Ψ (r • x) = σ r • Ψ x) →
        (∀ a, Ψ (QuantumTorus.e w (τ.nForm 3) a) =
          ((-1 : R) ^ (τ.sideParity a).val) • QuantumTorus.e w (τ.nForm 3) a) →
        ∀ W, Ψ (Tr D o F E τ hτ (StatedSLnSkein.mk o R (w ^ 3) W)) =
          ((-1 : R) ^ W.vertices.ncard) • Tr D o F E τ hτ (StatedSLnSkein.mk o R (w ^ 3) W))
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
    {F : Type v} {E : Type t} [Fintype F] {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hb : (𝓡∂ 2).boundary S = ∅)
    {W : FramedWeb (𝓡∂ 2) S 3} (hW : W.IsClosed)
    (a : lam.smallVertices 3 → ℤ) :
    σ (QuantumTorus.coeff w (lam.nForm 3) (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ 3) W)) a) =
      QuantumTorus.coeff w (lam.nForm 3) (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ 3) W)) a := by
  obtain ⟨Tr', hTr', hval⟩ := exists_twistedTrace hσ hw Tr hTr
  have heq := hTr'.eq_of_eq_triangles hsplit hTr fun D _ _ _ oD F E _ τ hτ hside => by
    obtain ⟨ΨD, hΨs, hΨe⟩ := FockGoncharovTorus.exists_signTwist σ w hw τ
    have hgen : ∀ W, Tr' D oD F E τ hτ (StatedSLnSkein.mk oD R (w ^ 3) W) =
        Tr D oD F E τ hτ (StatedSLnSkein.mk oD R (w ^ 3) W) := fun W => by
      rw [hval D oD F E τ hτ ΨD hΨs hΨe, htri D oD F E τ hτ hside ΨD hΨs hΨe, smul_smul,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    exact AlgHom.coe_ringHom_injective (StatedSLnSkein.ringHom_ext
      (fun r => (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm) hgen)
  obtain ⟨Ψ, hΨs, hΨe⟩ := FockGoncharovTorus.exists_signTwist σ w hw lam
  have h1 := hval S o F E lam h Ψ hΨs hΨe W
  rw [heq S o F E lam h, (FramedWeb.even_ncard_vertices_of_isClosed (by decide) hW).neg_one_pow,
    one_smul] at h1
  have key : ∀ y, QuantumTorus.coeff w (lam.nForm 3) (Ψ y) =
      (QuantumTorus.coeff w (lam.nForm 3) y).mapRange σ (map_zero σ) := by
    intro y
    have hy : y ∈ Submodule.span R (range (QuantumTorus.e w (lam.nForm 3))) := by
      rw [QuantumTorus.span_e]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      simp [hΨe, lam.sideParity_eq_zero hb, QuantumTorus.coeff_e]
    | zero => simp
    | add z z' _ _ hz hz' =>
      rw [map_add, map_add, map_add, hz, hz', Finsupp.mapRange_add (map_add σ)]
    | smul r z _ hz =>
      rw [hΨs, map_smul, map_smul, hz]
      ext c
      simp
  exact (DFunLike.congr_fun ((congrArg (QuantumTorus.coeff w (lam.nForm 3)) h1).trans (key _))
    a).symm.trans rfl

end Skein
