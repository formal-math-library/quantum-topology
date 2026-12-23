/-
The standard glued field of a capping of the exterior piece of a surgery.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingRule
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TorusTube
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.CoreField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GlueTangent
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.LinkPieceExterior

/-!
# The standard glued field of a capping

Let the new tubes of a surgery be the solid tori of a capping run backwards and turned.  Fields of
class zero on the tori, which run forwards along their cores at the rates of the tubes, glue to a
field which is horizontal on the ends of the capped piece and runs backwards along the new cores.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.exists_coreField_torus`: the fields of the tori.
* `SeibergWitten.TorsionSide.Comparison.Capping.exists_standard_gluedField`: the glued field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The push of a solid torus is the identity deep inside. -/
private theorem TorusFilling.push_coreTube_eventuallyEq {E N : TorusManifold}
    (f : TorusFilling E N) {n : ℕ} {b : Basis (Fin n) ℤ f.solidPiece.H}
    (d : f.solidPiece.Data b) {p : ℝ × ℂ} (hp : ‖p.2‖ < Real.exp (-23)) :
    d.push =ᶠ[𝓝 (f.coreTube p)] id := by
  filter_upwards [f.isLocalDiffeomorph_coreTube.isLocalHomeomorph.isOpenMap.image_mem_nhds
    ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp)] with x hx
  obtain ⟨q, hq, rfl⟩ := hx
  rcases d.forall_notMem_or_exists_endMap (f.coreTube q) with h | ⟨i, y, hy⟩
  · exact d.push_of_forall_notMem h
  have h1 : awayCoordinates (torusCover (d.endCoord i y)) = (Circle.exp q.1, q.2) :=
    f.bijective_solidPieceMap.1 hy
  have h2 := norm_snd_awayCoordinates (torusCover (d.endCoord i y))
  rw [h1] at h2
  have h3 : y 2 < -23 := by
    rw [← d.endCoord_two i y]
    exact Real.exp_lt_exp.1 (lt_of_eq_of_lt h2.symm hq)
  rw [← hy, d.push_endMap]
  show f.solidPiece.endMap i (d.endCoord i) (seamLift y) = f.solidPiece.endMap i (d.endCoord i) y
  congr 1
  simp [seamLift, seamPush_eq_self h3.le]

/-- The derivative of a composite of a smooth map, a smooth map and a differentiable one. -/
private theorem mfderiv_comp_comp_apply {P M : TorusManifold} {F : P.carrier → M.carrier}
    {T : ℝ × ℂ → P.carrier} {G : ℝ × ℂ → ℝ × ℂ} {p a : ℝ × ℂ}
    (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F (T (G p)))
    (hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (G p)) (hG : DifferentiableAt ℝ G p) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (F ∘ T ∘ G) p a : E3) =
      mfderiv (𝓡 3) (𝓡 3) F (T (G p))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (G p) (fderiv ℝ G p a)) := by
  rw [mfderiv_comp p hF (hT.comp p hG.mdifferentiableAt),
    mfderiv_comp p hT hG.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- Scaling out a positive sign. -/
private theorem smul_eq_div_smul_neg {t : ℝ} (ht : 0 < t) (c : ℝ) (Y : E3) :
    c • Y = (c / t) • (-t • -Y) := by
  rw [neg_smul, smul_neg t, neg_neg, smul_smul, div_mul_cancel₀ c ht.ne']

namespace Comparison.Capping

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear)

/-- The conclusion for one parametrised solid torus. -/
private def HasCoreFields {P : TorusManifold} (u : C(Circle × ℂ, P.carrier)) (m : P.H) : Prop :=
  IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun p : ℝ × ℂ => u (Circle.exp p.1, p.2)) ∧
  ∀ {n : ℕ} (b : Basis (Fin n) ℤ P.H) (d : P.Data b),
    (∀ p : ℝ × ℂ, ‖p.2‖ < Real.exp (-23) → d.push =ᶠ[𝓝 (u (Circle.exp p.1, p.2))] id) ∧
    ∀ γ₀ : ℂ, 0 < γ₀.re → ∃ W : P.Field, IsEndField d.isFrame d.endField W ∧
      (∀ x, 0 < d.exhaustion x →
        direction d.isFrame W x = direction d.isFrame d.endField x) ∧
      d.fieldClass m W = 0 ∧
      (∀ i y, ∃ v : Fin 3 → ℝ, v 2 = 0 ∧ (W (P.endMap i (d.endCoord i) y) : E3) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (d.endCoord i)) y v) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 / 2 → (W (u (Circle.exp p.1, p.2)) : E3) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q : ℝ × ℂ => u (Circle.exp q.1, q.2)) p
          (tubeVector γ₀ p.2)

private theorem hasCoreFields_torus :
    ∀ {E : (ofDegree fillSign glueSign).Piece} (c : Capping E) (j : c.Tori),
      HasCoreFields (c.torusTube (linearTorus hlin) j) (c.torusCore (linearTorus hlin) j)
  | _, nil _ => fun j => j.elim
  | _, cons f c => fun j => match j with
    | .inl _ => by
      have h : HasCoreFields (linearTorus hlin f).tube (linearTorus hlin f).core := by
        rw [linearTorus, f.filling.tube_fillingTorus, f.filling.core_fillingTorus]
        exact ⟨f.filling.isLocalDiffeomorph_coreTube, fun b d =>
          ⟨fun p hp => f.filling.push_coreTube_eventuallyEq d hp,
            fun γ₀ hγ => f.filling.exists_coreField d hγ⟩⟩
      exact h
    | .inr j => hasCoreFields_torus c j

variable {E : (ofDegree fillSign glueSign).Piece} (c : Capping E)

/-- **The field of the core on each solid torus of a capping.** -/
theorem exists_coreField_torus (j : c.Tori) {n : ℕ}
    {b : Basis (Fin n) ℤ (c.torus (linearTorus hlin) j).H}
    (d : (c.torus (linearTorus hlin) j).Data b) {γ₀ : ℂ} (hγ₀ : 0 < γ₀.re) :
    ∃ W : (c.torus (linearTorus hlin) j).Field, IsEndField d.isFrame d.endField W ∧
      (∀ x, 0 < d.exhaustion x →
        direction d.isFrame W x = direction d.isFrame d.endField x) ∧
      d.fieldClass (c.torusCore (linearTorus hlin) j) W = 0 ∧
      (∀ i y, ∃ v : Fin 3 → ℝ, v 2 = 0 ∧
        (W ((c.torus (linearTorus hlin) j).endMap i (d.endCoord i) y) : E3) =
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3)
            ((c.torus (linearTorus hlin) j).endMap i (d.endCoord i)) y v) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 / 2 →
        (W (c.torusTube (linearTorus hlin) j (Circle.exp p.1, p.2)) : E3) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
            (fun q : ℝ × ℂ => c.torusTube (linearTorus hlin) j (Circle.exp q.1, q.2)) p
            (tubeVector γ₀ p.2) :=
  ((hasCoreFields_torus hlin c j).2 b d).2 γ₀ hγ₀

/-- **The standard glued field**: of class zero on the solid tori, horizontal on the ends of the
capped piece, backwards along the new cores. -/
theorem exists_standard_gluedField {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {σ : Fin L.numComponents → ℝ × ℂ → c.closed.manifold.carrier}
    (hsign : ∀ i, 0 < Canon.tubeSign (τ i)) {e : Fin L.numComponents → c.Tori}
    (he : Injective e)
    (hcores : ∀ i, ∃ s : ℤ, ∀ (t : ℝ) (z : ℂ),
      σ i (t, z) = (c.cut (linearTorus hlin)).incl (some (e i))
        (c.torusTube (linearTorus hlin) (e i)
          (Circle.exp (-(2 * Real.pi * t)), z * Canon.unitPoint (s * t))))
    {d : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Data
      (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH} {r : ℝ}
    (hm : (c.cut (linearTorus hlin)).IsMatched d r) (N : (c.cut (linearTorus hlin)).Neck d) :
    ∃ (ws : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Field)
        (vs : c.closed.manifold.Field) (ε : ℝ), 0 < ε ∧ N.IsGluedField ws vs ∧
        (∀ j, (d (some j)).fieldClass (c.torusCore (linearTorus hlin) j) (ws (some j)) = 0) ∧
        (∀ x, 0 < (d none).exhaustion x → ∀ X : TangentSpace (𝓡 3) x,
          Canon.differential (𝓡 3) (𝓡 3) ((c.cut (linearTorus hlin)).incl none) x X =
              (vs ((c.cut (linearTorus hlin)).incl none x) : EuclideanSpace ℝ (Fin 3)) →
            (d none).isFrame.coeff 2 x X = 0) ∧
        ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ ε → ∃ s : ℝ, 0 < s ∧
          (vs (σ i p) : EuclideanSpace ℝ (Fin 3)) = s • (-Canon.tubeSign (τ i) •
            Canon.differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)) := by
  classical
  choose s hs using hcores
  let γ : c.Tori → ℂ :=
    Function.extend e (fun i => ⟨2 * Real.pi, -(2 * Real.pi * s i)⟩) fun _ => 1
  have hγ : ∀ j, 0 < (γ j).re := fun j => by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [γ, he.extend_apply, Real.pi_pos]
    · simp [γ, Function.extend_apply' _ _ _ hj]
  choose W hW hWd hWc hWt hWp using fun j => c.exists_coreField_torus hlin j (d (some j)) (hγ j)
  let ws : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Field
    | none => (d none).endField
    | some j => W j
  have hws : ∀ a, IsEndField (d a).isFrame (d a).endField (ws a)
    | none => (d none).isEndField
    | some j => hW j
  have hwsd : ∀ a z, 1 < (d a).exhaustion z →
      direction (d a).isFrame (ws a) z = direction (d a).isFrame (d a).endField z
    | none => fun _ _ => rfl
    | some j => fun z hz => hWd j z (zero_lt_one.trans hz)
  obtain ⟨vs, hvs, hhor, hnear⟩ := TorusCut.Neck.exists_gluedField_tangent (N := N) hm none ws
    hws hwsd fun a ha => by
      rcases a with _ | j
      exacts [absurd rfl ha, hWt j]
  refine ⟨ws, vs, Real.exp (-24), Real.exp_pos _, hvs, hWc, hhor, fun i p hp => ?_⟩
  set u := c.torusTube (linearTorus hlin) (e i)
  set T : ℝ × ℂ → _ := fun q : ℝ × ℂ => u (Circle.exp q.1, q.2)
  set G : ℝ × ℂ → ℝ × ℂ :=
    fun q => (-(2 * Real.pi * q.1), q.2 * Canon.unitPoint (s i * q.1)) with hG
  have hu : ∀ t : ℝ, Canon.unitPoint t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) :=
    Canon.unitPoint_eq_exp
  have hGd : HasFDerivAt G (fderiv ℝ G p) p := by
    refine DifferentiableAt.hasFDerivAt ?_
    simp only [hG, hu]
    fun_prop
  have hG1 : fderiv ℝ G p (1, 0) = -tubeVector (γ (e i)) (G p).2 := by
    have h1 : HasDerivAt (fun t : ℝ => G (t, p.2))
        (-(2 * Real.pi), (((2 * Real.pi * s i : ℝ) : ℂ) * Complex.I) * (G p).2) p.1 := by
      simp only [hG, hu]
      refine ((((hasDerivAt_id p.1).const_mul (2 * Real.pi)).neg).congr_deriv (by simp)).prodMk ?_
      refine (((((hasDerivAt_id p.1).const_mul (s i : ℝ)).const_mul (2 * Real.pi)).ofReal_comp
        |>.mul_const Complex.I).cexp.const_mul p.2).congr_deriv ?_
      push_cast
      simp
      ring
    have h2 : HasDerivAt (fun t : ℝ => G (t, p.2)) (fderiv ℝ G p (1, 0)) p.1 :=
      hGd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    rw [h2.unique h1, show γ (e i) = _ from he.extend_apply _ _ i]
    refine Prod.ext rfl ?_
    simp [tubeVector, Complex.real_smul]
    ring
  have hnG : ‖(G p).2‖ = ‖p.2‖ := by
    simp [hG, hu, Complex.norm_exp]
  have hsmall : ‖(G p).2‖ < Real.exp (-23) := by
    rw [hnG]
    exact hp.trans_lt (Real.exp_lt_exp.2 (by norm_num))
  have hhalf : ‖(G p).2‖ ≤ 1 / 2 := by
    refine hsmall.le.trans ?_
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) two_pos]
    linarith [Real.add_one_le_exp (23 : ℝ)]
  obtain ⟨c', hc', hcv⟩ := hnear (some (e i)) (T (G p))
    (((hasCoreFields_torus hlin c (e i)).2 _ (d (some (e i)))).1 (G p) hsmall)
  have hσ : σ i = (c.cut (linearTorus hlin)).incl (some (e i)) ∘ T ∘ G :=
    funext fun q => hs i q.1 q.2
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (G p) :=
    (hasCoreFields_torus hlin c (e i)).1.mdifferentiable (by simp) (G p)
  have hd : (Canon.differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) : E3) =
      -(mfderiv (𝓡 3) (𝓡 3) ((c.cut (linearTorus hlin)).incl (some (e i))) (T (G p))
        (W (e i) (T (G p))) : E3) := by
    show (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) : E3) = _
    rw [hσ]
    refine (mfderiv_comp_comp_apply (G := G) (T := T)
      (((c.cut (linearTorus hlin)).isLocalDiffeomorph_incl _).mdifferentiable (by simp) _)
      hT hGd.differentiableAt).trans ?_
    refine (congrArg (fun v => mfderiv (𝓡 3) (𝓡 3) _ (T (G p))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (G p) v)) hG1).trans ?_
    refine ((congrArg (mfderiv (𝓡 3) (𝓡 3) _ (T (G p))) (map_neg _ _)).trans (map_neg _ _)).trans ?_
    exact congrArg (fun v : E3 => -(mfderiv (𝓡 3) (𝓡 3)
      ((c.cut (linearTorus hlin)).incl (some (e i))) (T (G p)) v : E3))
      (hWp (e i) (G p) hhalf).symm
  refine ⟨c' / Canon.tubeSign (τ i), div_pos hc' (hsign i), ?_⟩
  refine ((congrArg (fun x => (vs x : E3)) (congrFun hσ p)).trans hcv).trans ?_
  exact (smul_eq_div_smul_neg (hsign i) c' _).trans
    (congrArg (fun v : E3 => (c' / Canon.tubeSign (τ i)) • (-Canon.tubeSign (τ i) • v)) hd.symm)

end Comparison.Capping

end SeibergWitten.TorsionSide

end
