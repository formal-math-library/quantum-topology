/-
Change of coefficients of SLn quantum traces.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Torus
import Canon.Lemmas.QuantumTrace.SLn.TraceArcValues
import Canon.Lemmas.Skein.SLnSkein.BaseChange
import Canon.Lemmas.Surface.FlatComparison.PuncturedBordered

/-!
# Change of coefficients of quantum traces

If splitting homomorphisms exist over `R` and are unique over `R'`, a homomorphism `R → R'`
carrying `w` to `w'` carries a quantum trace at `w` to one at `w'`, which sends the class of a web
to the image of its trace over `R`.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

universe u v t

namespace Skein

variable {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ}

/-- A web has finitely many lifts: they have the same points over the boundary, finitely many,
and differ only in their states there. -/
theorem FramedWeb.lifts_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S S₀ : Type u} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [TopologicalSpace S₀] [ChartedSpace H S₀]
    [IsManifold I ∞ S₀] (pr : S₀ → S) (W : FramedWeb I S n) : (lifts pr W).Finite := by
  rcases (lifts pr W).eq_empty_or_nonempty with h | ⟨W₁, h₁⟩
  · rw [h]; exact finite_empty
  have hsub : ∀ (U : FramedWeb I S₀ n) (k : Fin n),
      U.states k ⊆ {p | p ∈ U.carrier ∧ p.1 ∈ I.boundary S₀} := by
    intro U k p hp
    obtain ⟨nC, nE, c, e, s, -, hf, -, hs⟩ := U.exists_param
    rw [hs] at hp
    obtain ⟨hb, x, rfl, -⟩ := hp
    refine ⟨⟨⟨(e x.1 (endTime x.2)).proj,
      (1 : ℝ) • curveVelocity (e x.1) (Icc 0 1) (endTime x.2),
      (1 : ℝ) • (e x.1 (endTime x.2)).2 +
        (0 : ℝ) • curveVelocity (e x.1) (Icc 0 1) (endTime x.2)⟩, ?_, rfl⟩, hb⟩
    rw [hf]
    exact .inr (mem_iUnion.2 ⟨x.1, endTime x.2, by cases x.2 <;> simp [endTime], 1, 1, 0, one_pos,
      one_pos, rfl⟩)
  have hfinite : {p | p ∈ W₁.carrier ∧ p.1 ∈ I.boundary S₀}.Finite := by
    obtain ⟨nC, nE, c, e, s, ⟨hc, he, -⟩, hf, -, -⟩ := W₁.exists_param
    refine (finite_range fun x => (endFrame e x).proj).subset ?_
    rintro p ⟨⟨x, hx, rfl⟩, hb⟩
    rw [hf] at hx
    rcases hx with hx | hx
    · obtain ⟨i, r, -, a, b, c', -, -, rfl⟩ := mem_iUnion.1 hx
      have := (hc i).2.2 r
      rw [← I.compl_boundary] at this
      exact absurd hb this
    · obtain ⟨j, r, hr, a, b, c', -, -, rfl⟩ := mem_iUnion.1 hx
      rcases eq_or_lt_of_le hr.1 with h0 | h0
      · exact ⟨(j, false), by simp [endFrame, endTime, h0]⟩
      rcases eq_or_lt_of_le hr.2 with h1 | h1
      · exact ⟨(j, true), by simp [endFrame, endTime, h1]⟩
      have := (he j).2 r ⟨h0, h1⟩
      rw [← I.compl_boundary] at this
      exact absurd hb this
  refine Finite.of_finite_image (f := fun U => U.states)
    ((Finite.pi fun _ : Fin n => hfinite.finite_subsets).subset ?_) ?_
  · rintro _ ⟨U, hU, rfl⟩
    refine mem_univ_pi.2 fun k p hp => ?_
    obtain ⟨⟨x, hx, rfl⟩, hb⟩ := hsub U k hp
    exact ⟨⟨x, by rwa [hU.1, ← h₁.1] at hx, rfl⟩, hb⟩
  · exact fun U hU U' hU' h => FramedWeb.ext (hU.1.trans hU'.1.symm) (hU.2.1.trans hU'.2.1.symm) h

/-- The change of coefficients of the tori commutes with cutting. -/
theorem FockGoncharovTorus.baseChange_cutting {S S₀ : Type*} [TopologicalSpace S]
    [TopologicalSpace S₀] {F E E₀ : Type*} [Fintype F] {lam : IdealTriangulation S F E}
    {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}
    (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (f : R →+* R') {w : Rˣ} {w' : R'ˣ}
    (hw : f (w : R) = (w' : R')) (x : FockGoncharovTorus R w lam n) :
    QuantumTorus.baseChange f hw (cutting w h n x) =
      cutting w' h n (QuantumTorus.baseChange f hw x) := by
  have hx : x ∈ Submodule.span R (range (QuantumTorus.e w (lam.nForm n))) := by
    rw [QuantumTorus.span_e]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    simp [cutting, QuantumTorus.lift_e, QuantumTorus.baseChange_e]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy =>
    rw [map_smul, QuantumTorus.baseChange_smul, QuantumTorus.baseChange_smul, map_smul, hy]

/-- The change of coefficients carries corner values to corner values. -/
theorem baseChange_cornerValue {D : Type*} [TopologicalSpace D] {F E : Type*} [Fintype F]
    (τ : IdealTriangulation D F E) (g : F) (f : R →+* R') {w : Rˣ} {w' : R'ˣ}
    (hw : f (w : R) = (w' : R')) (a : Fin 3) (s t : Fin n) :
    QuantumTorus.baseChange f hw (slnCornerValue w τ g a s t) = slnCornerValue w' τ g a s t ∧
      QuantumTorus.baseChange f hw (slnReverseCornerValue w τ g a s t) =
        slnReverseCornerValue w' τ g a s t := by
  simp only [slnCornerValue, slnReverseCornerValue]
  split_ifs <;> simp [map_sum, QuantumTorus.baseChange_e]

/-- **Change of coefficients of a quantum trace.** -/
theorem exists_traceBaseChange (f : R →+* R') {w : Rˣ} {w' : R'ˣ} (hw : f (w : R) = (w' : R'))
    (hex : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), Surface.IsPuncturedBordered o →
      Surface.IsEdgeGluing o₀ o a b pr →
      ∃ θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    (huni : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), Surface.IsPuncturedBordered o →
      ∀ θ θ' : StatedSLnSkein n o R' (w' ^ n) →ₐ[R'] StatedSLnSkein n o₀ R' (w' ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ → StatedSLnSkein.IsSplittingHom a b pr θ' →
          θ = θ')
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n))
    (hTr : IsSLnQuantumTrace n w Tr) :
    ∃ Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o R' (w' ^ n) →ₐ[R'] FockGoncharovTorus R' w' lam n),
      IsSLnQuantumTrace n w' Tr' ∧
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o) (W : FramedWeb (𝓡∂ 2) S n),
        Tr' S o F E lam h (StatedSLnSkein.mk o R' (w' ^ n) W) =
          QuantumTorus.baseChange f hw (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) W)) := by
  have hwn : Units.map (f : R →* R') (w ^ n) = w' ^ n := by
    rw [map_pow]
    exact congrArg (· ^ n) (Units.ext hw)
  have hone : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o),
      ∃ T' : StatedSLnSkein n o R' (w' ^ n) →ₐ[R'] FockGoncharovTorus R' w' lam n,
        ∀ W, T' (StatedSLnSkein.mk o R' (w' ^ n) W) =
          QuantumTorus.baseChange f hw (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) W)) := by
    intro S _ _ _ o F E _ lam h
    have hh := StatedSLnSkein.exists_algHom_of_ringHom (o := o) f (w ^ n) (Tr S o F E lam h)
      (QuantumTorus.baseChange f hw :
        FockGoncharovTorus R w lam n →+* FockGoncharovTorus R' w' lam n) fun r => by
        rw [Algebra.algebraMap_eq_smul_one, QuantumTorus.baseChange_smul, map_one,
          Algebra.algebraMap_eq_smul_one]
    rw [hwn] at hh
    exact hh
  choose T hT using hone
  refine ⟨T, ⟨?_, hTr.2.1, ?_⟩, hT⟩
  · intro S S₀ _ _ _ _ _ _ o o₀ F E E₀ _ lam lam₀ h h₀ a b pr hpr θ' hθ'
    rcases isEmpty_or_nonempty F with hF | hF
    · obtain ⟨x, -, -⟩ := hθ'.1.1
      exact absurd (lam₀.exists_faceMap_eq x) fun ⟨g, _⟩ => hF.false g
    have hS : IsPuncturedBordered o := h.isPuncturedBordered
    obtain ⟨θ, hθ⟩ := hex S S₀ o o₀ a b pr hS hθ'.1
    obtain ⟨β₀, hβ₀r, hβ₀⟩ := StatedSLnSkein.exists_baseChange (o := o₀) f hwn
    obtain ⟨θ'', hθ''⟩ : ∃ θ'' : StatedSLnSkein n o R' (w' ^ n) →ₐ[R']
        StatedSLnSkein n o₀ R' (w' ^ n), ∀ W, θ'' (StatedSLnSkein.mk o R' (w' ^ n) W) =
          β₀ (θ (StatedSLnSkein.mk o R (w ^ n) W)) := by
      have hh := StatedSLnSkein.exists_algHom_of_ringHom (o := o) f (w ^ n) θ β₀ hβ₀r
      rw [hwn] at hh
      exact hh
    have hsum : ∀ W : FramedWeb (𝓡∂ 2) S n,
        β₀ (∑ᶠ W₀ ∈ FramedWeb.lifts pr W, StatedSLnSkein.mk o₀ R (w ^ n) W₀) =
          ∑ᶠ W₀ ∈ FramedWeb.lifts pr W, StatedSLnSkein.mk o₀ R' (w' ^ n) W₀ := fun W => by
      rw [finsum_mem_eq_finite_toFinset_sum _ (FramedWeb.lifts_finite pr W),
        finsum_mem_eq_finite_toFinset_sum _ (FramedWeb.lifts_finite pr W), map_sum]
      exact Finset.sum_congr rfl fun W₀ _ => hβ₀ W₀
    have heq : θ'' = θ' := huni S S₀ o o₀ a b pr hS θ'' θ'
      ⟨hθ.1, fun W hW => by rw [hθ'', hθ.2 W hW, hsum]⟩ hθ'
    subst heq
    refine RingQuot.ringQuot_ext' R' _ _ (FreeAlgebra.hom_ext (funext fun W => ?_))
    change T S₀ o₀ F E₀ lam₀ h₀ (θ'' (StatedSLnSkein.mk o R' (w' ^ n) W)) =
      FockGoncharovTorus.cutting w' hpr n
        (T S o F E lam h (StatedSLnSkein.mk o R' (w' ^ n) W))
    have key : (T S₀ o₀ F E₀ lam₀ h₀).toRingHom.comp β₀ =
        (QuantumTorus.baseChange f hw).comp (Tr S₀ o₀ F E₀ lam₀ h₀).toRingHom := by
      refine StatedSLnSkein.ringHom_ext (fun r => ?_) fun U => ?_
      · change T S₀ o₀ F E₀ lam₀ h₀ (β₀ (algebraMap R _ r)) =
          QuantumTorus.baseChange f hw (Tr S₀ o₀ F E₀ lam₀ h₀ (algebraMap R _ r))
        rw [hβ₀r, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one (A :=
          FockGoncharovTorus R w lam₀ n), QuantumTorus.baseChange_smul, map_one,
          Algebra.algebraMap_eq_smul_one]
      · change T S₀ o₀ F E₀ lam₀ h₀ (β₀ (StatedSLnSkein.mk o₀ R (w ^ n) U)) = _
        rw [hβ₀, hT S₀ o₀ F E₀ lam₀ h₀ U]
        rfl
    rw [hθ'' W, hT S o F E lam h W]
    have e1 := AlgHom.congr_fun (hTr.1 S S₀ o o₀ F E E₀ lam lam₀ h h₀ a b pr hpr θ hθ)
      (StatedSLnSkein.mk o R (w ^ n) W)
    simp only [AlgHom.comp_apply] at e1
    exact ((RingHom.congr_fun key (θ (StatedSLnSkein.mk o R (w ^ n) W))).trans
      (congrArg (QuantumTorus.baseChange f hw :
        FockGoncharovTorus R w lam₀ n →+* FockGoncharovTorus R' w' lam₀ n) e1)).trans
      (FockGoncharovTorus.baseChange_cutting (n := n) hpr f hw
        (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) W)))
  · intro D _ _ _ o F E _ τ hτ hside
    refine (FurtherTheorems.SLnQuantumTrace.forall_hasArcValues_iff hTr.2.1 hτ hside).1 fun g =>
      ⟨hside, fun a s t W => ⟨fun hW => ?_, fun hW => ?_⟩⟩
    all_goals have hv := (hTr.hasArcValues hτ hside g).2
    · rw [hT, (hv a s t W).1 hW, (baseChange_cornerValue τ g f hw a s t).1]
    · rw [hT, (hv a s t W).2 hW, (baseChange_cornerValue τ g f hw a s t).2]

end Skein
