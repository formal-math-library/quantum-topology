/-
The skein lasagna module of the 4-ball.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.Lasagna.UnitBall.Split
import Canon.Models.LasagnaBall.Evaluate
import Canon.Models.LasagnaBall.InducedIsotopy
import Canon.Models.LasagnaBall.Insertion
import Canon.Models.LasagnaBall.Radial
import Canon.Models.LasagnaBall.Straighten

/-!
# The skein lasagna module of the 4-ball is link homology

Evaluating the diagram of a filling gives a left inverse of labelling the radial filling.  It is
also a right inverse: after an isotopy fixing the boundary every filling is the radial filling
with a diagram inserted into its ball.

## Main results

* `Lasagna.skeinModule_unitBall_equiv`: the isomorphism, for every lasagna algebra.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

-- So that model spaces get the charted space structure that they have in the statement.
attribute [local instance 2000] chartedSpaceSelf

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N} {W : Type} [TopologicalSpace W]
  [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {bd : OrientedFramedLink (𝓡∂ 4) W}

/-- The class of a filling with one ball is linear in its label. -/
theorem SkeinModule.mk_single_linear {K : SphereLink} (F : Filling o bd fun _ : Fin 1 => K)
    (p : ℤ × ℤ) (a b : R) (x y : A.space K p) :
    (SkeinModule.mk ⟨1, fun _ => K, F, fun _ => p, fun _ => a • x + b • y⟩ :
        SkeinModule A o bd) =
      a • SkeinModule.mk ⟨1, fun _ => K, F, fun _ => p, fun _ => x⟩ +
        b • SkeinModule.mk ⟨1, fun _ => K, F, fun _ => p, fun _ => y⟩ := by
  have hu : ∀ z : A.space K p,
      Function.update (fun _ : Fin 1 => (0 : A.space K p)) 0 z = fun _ => z := fun z => by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  let π : (LabelledFilling A o bd →₀ R) →ₗ[R] SkeinModule A o bd := Submodule.mkQ _
  show π _ = a • π _ + b • π _
  rw [← map_smul, ← map_smul, ← map_add]
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inl ?_)))
  refine ⟨1, fun _ => K, F, fun _ => p, fun _ => 0, 0, a, b, x, y, ?_⟩
  rw [hu, hu, hu]

/-- For every lasagna algebra over a commutative ring the radial filling gives the link
homology as the skein lasagna module of the ball. -/
theorem skeinModule_unitBall_equiv {R : Type} [CommRing R] {N : ℕ}
    (A : Theory.{0} R N) {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (o : Manifold.Orientation (𝓡∂ 4) W) (j : W → EuclideanSpace ℝ (Fin 4))
    (hj : IsUnitBall o j)
    (L : OrientedFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (bd : OrientedFramedLink (𝓡∂ 4) W)
    (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (hbd : bd.IsMappedTo j K)
    (hL : L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K) :
    (∀ r : ℝ, 0 < r → r < 1 → ∃ (D : Diagram (fun _ : Unit => L) L)
      (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial ∧
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface ∧
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun q = r • q) ∧
    ∀ (D : Diagram (fun _ : Unit => L) L) (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial →
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface →
      ∃ Φ : (⨁ p, A.space L p) ≃ₗ[R] SkeinModule A o bd,
        (∀ p (v : A.space L p), Φ (DirectSum.of (fun p => A.space L p) p v) =
          SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩) ∧
        ∀ p, Submodule.map (Φ : (⨁ p, A.space L p) →ₗ[R] SkeinModule A o bd)
            (LinearMap.range (DirectSum.lof R (ℤ × ℤ) (fun p => A.space L p) p)) =
          SkeinModule.gradedPiece A o bd p := by
  let e : Fin 1 ≃ Unit := Equiv.ofUnique _ _
  refine ⟨fun r h0 h1 => ?_, fun D F hD hF => ?_⟩
  · obtain ⟨D, hD, hr⟩ := Diagram.exists_isRadial L h0 h1
    obtain ⟨F₀, hF₀⟩ := hj.exists_filling hbd hL D
    exact ⟨D, F₀.reindex e, hD, ⟨fun _ => hF₀.1 (), hF₀.2⟩, hr⟩
  obtain ⟨Ψ, hΨ⟩ := hj.exists_evaluationMap hbd hL A
  let φ : ∀ p, A.space L p →ₗ[R] SkeinModule A o bd := fun p =>
    { toFun := fun v => SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩
      map_add' := fun x y => by
        simpa using SkeinModule.mk_single_linear (A := A) F p 1 1 x y
      map_smul' := fun a x => by
        simpa using SkeinModule.mk_single_linear (A := A) F p a 0 x x }
  let Φ : (⨁ p, A.space L p) →ₗ[R] SkeinModule A o bd := DirectSum.toModule R _ _ φ
  have hΦ : ∀ p (v : A.space L p), Φ (DirectSum.of (fun p => A.space L p) p v) =
      SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩ := fun p v =>
    DirectSum.toModule_lof (φ := φ) R p v
  have hΨF : ∀ p (v : A.space L p),
      Ψ (SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩) =
        DirectSum.of (fun p => A.space L p) (D.surface.degree N fun _ => p)
          (A.evaluate D (fun _ => p) fun _ => v) := fun p v =>
    (hΨ F (D.reindex e) hF _ _).trans (A.of_evaluate_reindex D e (fun a b hab => absurd (Subsingleton.elim a b) hab.ne) (fun _ => p) fun _ => v)
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun v => ?_
    show Ψ (Φ (DirectSum.of (fun p => A.space L p) p v)) = _
    rw [hΦ, hΨF, A.evaluate_radial' D hD p v]
    rfl
  obtain ⟨r, hr, hball⟩ := hD.exists_isStraight
  have hgen : ∀ G : LabelledFilling A o bd, Φ (Ψ (SkeinModule.mk G)) = SkeinModule.mk G := by
    rintro ⟨n, Ls, G, d, v⟩
    obtain ⟨D₀, hD₀⟩ := hj.exists_diagram hbd hL G
    obtain ⟨f₁, D₁, a, hf₁, ha, hD₁⟩ := D₀.exists_isStraight_image
    obtain ⟨G₁, hG₁⟩ := hj.exists_filling hbd hL D₁
    obtain ⟨f₂, D'', D', hf₂, hD'', hb, hc, hfr, hn⟩ := ha.exists_split hr.pos hr.lt_one
    obtain ⟨G₂, hG₂⟩ := hj.exists_filling hbd hL D''
    have h : (SkeinModule.mk ⟨n, Ls, G, d, v⟩ : SkeinModule A o bd) =
        Φ (DirectSum.of (fun p => A.space L p) (D'.surface.degree N d) (A.evaluate D' d v)) := by
      rw [hΦ, hj.mk_eq_of_isImageUnder hf₁ hD₀ hG₁ hD₁ d v,
        hj.mk_eq_of_isImageUnder hf₂ hG₁ hG₂ hD'' d v]
      exact hj.mk_eq_of_split hD hball hF hG₂ hb hc hfr hn d v
    rw [h]
    exact congrArg Φ (LinearMap.congr_fun hΨΦ _)
  have hΦΨ : Φ.comp Ψ = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    let π : (LabelledFilling A o bd →₀ R) →ₗ[R] SkeinModule A o bd := Submodule.mkQ _
    obtain ⟨x, rfl⟩ : ∃ y, π y = x := Submodule.mkQ_surjective _ x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single G c =>
      rw [← Finsupp.smul_single_one G c, map_smul, map_smul, map_smul]
      exact congrArg (c • ·) (hgen G)
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ hΦΨ hΨΦ, hΦ, fun p => le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    show Φ (DirectSum.of (fun p => A.space L p) p v) ∈ _
    rw [hΦ]
    by_cases hv : v = 0
    · rw [← hΦ, hv, map_zero, map_zero]
      exact zero_mem _
    · refine Submodule.subset_span ⟨_, ?_, rfl⟩
      have hdeg : (D.surface.degree N fun _ : Unit => p) = p := by
        by_contra hne
        have h := congrArg (fun x : ⨁ q, A.space L q => x p) (A.evaluate_radial' D hD p v)
        simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)] at h
        exact hv h.symm
      show F.surface.degree N _ = p
      rw [← hj.degree_eq (D := D.reindex e) hF]
      refine Eq.trans ?_ hdeg
      show (∑ _i : Fin 1, p) + _ = (∑ _i : Unit, p) + _
      rw [Fin.sum_univ_one, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
      rfl
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨n, Ls, G, d, v⟩, hG, rfl⟩
    obtain ⟨D₀, hD₀⟩ := hj.exists_diagram hbd hL G
    refine ⟨Ψ (SkeinModule.mk ⟨n, Ls, G, d, v⟩), ?_, LinearMap.congr_fun hΦΨ _⟩
    rw [hΨ G D₀ hD₀ d v]
    have hdeg : D₀.surface.degree N d = p := (hj.degree_eq hD₀ d).trans hG
    subst hdeg
    exact ⟨_, rfl⟩

end Lasagna

end
