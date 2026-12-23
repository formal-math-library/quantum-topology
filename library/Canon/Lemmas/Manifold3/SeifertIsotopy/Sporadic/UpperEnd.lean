/-
The data of a saddle carried to the corners of another spanning level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelTransfer
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleEnd

/-!
# The upper end

A spanning level is one of the opposite height with the same arcs, so the end of a band at an upper
saddle is found in the corners of a spanning level below it. The transfer between two spanning
levels with aligned crossings takes all its data to the corners of the lower one: the foot with its
lift, the classes of the two caps and the conjugation of the runs.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.exists_upperEnd`
* `Manifold3.SeifertIsotopy.IsBandPushed.isArcClass_arc_transfer`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

section

variable {X : Type*} [TopologicalSpace X]

private theorem symm_trans_rev {x y z : X} (U : Path.Homotopic.Quotient x y)
    (V : Path.Homotopic.Quotient y z) : (U.trans V).symm = V.symm.trans U.symm := by
  induction U using Path.Homotopic.Quotient.ind with | mk u =>
  induction V using Path.Homotopic.Quotient.ind with | mk v =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  rfl

private theorem symm_symm_class {x y : X} (U : Path.Homotopic.Quotient x y) :
    U.symm.symm = U := by
  induction U using Path.Homotopic.Quotient.ind with | mk u =>
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

private theorem trans_symm_cancel {x y z : X} (U : Path.Homotopic.Quotient x y)
    (Z : Path.Homotopic.Quotient x z) : U.trans (U.symm.trans Z) = Z := by
  rw [← Path.Homotopic.Quotient.trans_assoc]
  simp

/-- A conjugation of runs carried between two levels by segments. -/
private theorem conj_transfer {A A' B B' C C' D D' : X} (Ka : Path.Homotopic.Quotient A A')
    (Kb : Path.Homotopic.Quotient B B') (Kc : Path.Homotopic.Quotient C C')
    (Kd : Path.Homotopic.Quotient D D') {R : Path.Homotopic.Quotient A C}
    {R₁ : Path.Homotopic.Quotient B D} {R' : Path.Homotopic.Quotient A' C'}
    {R₁' : Path.Homotopic.Quotient B' D'} (hR : R' = (Ka.symm.trans R).trans Kc)
    (hR₁ : R₁' = (Kb.symm.trans R₁).trans Kd) (el : A = C) (el₁ : B = D) (el' : A' = C')
    (el₁' : B' = D') (hKc : Kc.cast el el' = Ka) (hKd : Kd.cast el₁ el₁' = Kb)
    {L : Path.Homotopic.Quotient A' B'}
    (hL : (L.trans (R₁'.cast rfl el₁')).trans L.symm = R'.cast rfl el') :
    ((Ka.trans (L.trans Kb.symm)).trans (R₁.cast rfl el₁)).trans
        (Ka.trans (L.trans Kb.symm)).symm = R.cast rfl el := by
  subst el el₁ el' el₁'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hKc hKd hL ⊢
  subst hR hR₁ hKc hKd
  have h2 := congrArg (fun Z => (Kc.trans Z).trans Kc.symm) hL
  simp only [Path.Homotopic.Quotient.trans_assoc, trans_symm_cancel,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] at h2
  simpa only [Path.Homotopic.Quotient.trans_assoc, symm_trans_rev, symm_symm_class] using h2

/-- The class across the seam carried between two levels by segments. -/
private theorem arc_transfer {A A' B B' C C' D D' : X} (Ka : Path.Homotopic.Quotient A A')
    (Kb : Path.Homotopic.Quotient B B') (Kc : Path.Homotopic.Quotient C C')
    (Kd : Path.Homotopic.Quotient D D') {W : Path.Homotopic.Quotient A C}
    {W₁ : Path.Homotopic.Quotient B D} {W' : Path.Homotopic.Quotient A' C'}
    {W₁' : Path.Homotopic.Quotient B' D'} (hW : W' = (Ka.symm.trans W).trans Kc)
    (hW₁ : W₁' = (Kb.symm.trans W₁).trans Kd) (L : Path.Homotopic.Quotient A' B') :
    Kc.trans (((W'.symm.trans L).trans W₁').trans Kd.symm) =
      (W.symm.trans (Ka.trans (L.trans Kb.symm))).trans W₁ := by
  subst hW hW₁
  simp only [Path.Homotopic.Quotient.trans_assoc, symm_trans_rev, symm_symm_class,
    trans_symm_cancel, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- An arc carried between two levels by segments. -/
private theorem arc_conj {A A' C C' : X} (Ka : Path.Homotopic.Quotient A A')
    (Kc : Path.Homotopic.Quotient C C') {W : Path.Homotopic.Quotient A C}
    {W' : Path.Homotopic.Quotient A' C'} (hW : W' = (Ka.symm.trans W).trans Kc) :
    Ka.trans (W'.trans Kc.symm) = W := by
  subst hW
  simp [Path.Homotopic.Quotient.trans_assoc, trans_symm_cancel]

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {a : ℝ × ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {U : Set M}
  {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q t₀ : ℤ} {c c' d d' t ta tb : ℝ}
  {η : I} {n : ℕ} {τ e : ℤ} {θ θ' φ φ' : ℤ → ℝ} {w v : ℤ → ℝ → ℝ × ℝ}
  {P : Finset {y : M // h y = ta}} {cc : ZMod n → C(I, {y : M // h y = ta})}
  {Q : Finset {y : M // h y = tb}} {dd : ZMod n → C(I, {y : M // h y = tb})}

namespace IsBandPushed

/-- **The end at a saddle in the corners of another level.** The data of the end of the band at a
saddle next to the spanning level `tb`, as `exists_saddleEnd` gives them, carried to the corners of
the spanning level `ta` with aligned crossings. -/
theorem exists_upperEnd (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (hS : IsStripSide a U Φ ψ δ q t₀) (G : IsBandGraph γ a h ta τ θ θ' w P cc)
    (he : ∀ i, θ' i + δ = θ (i + e)) (G' : IsBandGraph γ a h tb τ φ φ' v Q dd)
    (he' : ∀ i, φ' i + δ = φ (i + e)) (hta : ta ∈ Icc c' d') (htb : tb ∈ Icc c' d')
    (hal : ∀ i, ∀ x ∈ uIcc (θ i) (φ i), h (a (-1, x)) ∈ uIcc ta tb)
    (htr : ∀ {x y : ↥(bandDomain (h ∘ a) c' d')} (p p' : Path x y),
      (∀ s, (h ∘ a) (p s) ∈ uIcc ta tb) → (∀ s, (h ∘ a) (p' s) ∈ uIcc ta tb) →
        (p.map hp.push.continuous).Homotopic (p'.map hp.push.continuous))
    {l : ℤ} (L : Path ((hp.isPushed hS G' he' htb).base l)
      ((hp.isPushed hS G' he' htb).base (l + 1)))
    (Z : C(I, Cover))
    (hZ : (∀ s, Z s ∈ pushDomain h Φ c d η) ∧
      Z 0 = IsStripSide.liftArc ψ G'.family.arc l 0 ∧
      Z 1 = IsStripSide.liftArc ψ G'.family.arc (l + 1) 0 ∧
      ∀ s, ((L s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (Z s))
    {cap cap' : ℝ → ℝ × ℝ}
    (hcap : hp.IsArcClass cap (G'.bandCorner htb l) (G'.bandCorner htb (l + 1))
      (Path.Homotopic.Quotient.mk L))
    (hcap' : hp.IsArcClass cap' (G'.bandCorner htb (l + (τ + e)))
      (G'.bandCorner htb (l + 1 + (τ + e)))
      (((Path.Homotopic.Quotient.mk ((hp.isPushed hS G' he' htb).arc l)).symm.trans
        (Path.Homotopic.Quotient.mk L)).trans
          (Path.Homotopic.Quotient.mk ((hp.isPushed hS G' he' htb).arc (l + 1)))))
    (hconj : ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + e) = n * jc → q * jc + t₀ * k' ≠ 0 →
      ∀ (el : (hp.isPushed hS G' he' htb).base l =
          (hp.isPushed hS G' he' htb).base (l + k' * (τ + e)))
        (el' : (hp.isPushed hS G' he' htb).base (l + 1) =
          (hp.isPushed hS G' he' htb).base (l + 1 + k' * (τ + e))),
        ((L.trans (((hp.isPushed hS G' he' htb).run (l + 1) k').cast rfl el')).trans
          L.symm).Homotopic (((hp.isPushed hS G' he' htb).run l k').cast rfl el)) :
    ∃ (H : Path ((hp.isPushed hS G he hta).base l) ((hp.isPushed hS G he hta).base (l + 1)))
      (Z' : C(I, Cover)),
      ((∀ s, Z' s ∈ pushDomain h Φ c d η) ∧ Z' 0 = IsStripSide.liftArc ψ G.family.arc l 0 ∧
        Z' 1 = IsStripSide.liftArc ψ G.family.arc (l + 1) 0 ∧
        ∀ s, ((H s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (Z' s)) ∧
      hp.IsArcClass cap (G.bandCorner hta l) (G.bandCorner hta (l + 1))
        (Path.Homotopic.Quotient.mk H) ∧
      hp.IsArcClass cap' (G.bandCorner hta (l + (τ + e))) (G.bandCorner hta (l + 1 + (τ + e)))
        (((Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc l)).symm.trans
          (Path.Homotopic.Quotient.mk H)).trans
            (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc (l + 1)))) ∧
      ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + e) = n * jc → q * jc + t₀ * k' ≠ 0 →
        ∀ (el : (hp.isPushed hS G he hta).base l =
            (hp.isPushed hS G he hta).base (l + k' * (τ + e)))
          (el' : (hp.isPushed hS G he hta).base (l + 1) =
            (hp.isPushed hS G he hta).base (l + 1 + k' * (τ + e))),
          ((H.trans (((hp.isPushed hS G he hta).run (l + 1) k').cast rfl el')).trans
            H.symm).Homotopic (((hp.isPushed hS G he hta).run l k').cast rfl el) := by
  obtain ⟨K, hK, hper, harc, hrun⟩ := hp.exists_levelTransfer hS G he G' he' hta htb hal htr
  have hA : ∀ i, ∃ A : Path (G.bandCorner hta i) (G'.bandCorner htb i),
      (∀ s, ((A s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).1 = -1) ∧
      K i = Path.Homotopic.Quotient.mk (A.map hp.push.continuous) := fun i => by
    obtain ⟨A, hA, e₀, e₁, hKi⟩ := hK i _ _ (G.coe_bandCorner hta i) (G'.coe_bandCorner htb i)
    exact ⟨A, hA, hKi.trans (Path.Homotopic.Quotient.cast_rfl_rfl _)⟩
  choose A hA1 hAK using hA
  obtain ⟨Z', hZ', h0, h1, hlift⟩ := hp.exists_lift_conj (A l) (A (l + 1)) L Z hZ.1 hZ.2.2.2
    (u := 0) (z := 0) (hZ.2.1.trans (shift_zero _).symm) (hZ.2.2.1.trans (shift_zero _).symm)
  refine ⟨((A l).map hp.push.continuous).trans
      (L.trans ((A (l + 1)).map hp.push.continuous).symm), Z',
    ⟨hZ', h0.trans (shift_zero _), h1.trans (shift_zero _), hlift⟩, ?_, ?_,
    fun k' jc hk hw el el' => ?_⟩
  · exact hcap.conj hS (A l) (hA1 l) (A (l + 1)) (hA1 (l + 1))
  · refine (congrArg (hp.IsArcClass cap' _ _) ?_).mp
      (hcap'.conj hS (A (l + (τ + e))) (hA1 _) (A (l + 1 + (τ + e))) (hA1 _))
    exact ((congrArg₂ (fun X Y => X.trans ((((Path.Homotopic.Quotient.mk
        ((hp.isPushed hS G' he' htb).arc l)).symm.trans (Path.Homotopic.Quotient.mk L)).trans
          (Path.Homotopic.Quotient.mk ((hp.isPushed hS G' he' htb).arc (l + 1)))).trans Y.symm))
        (hAK _) (hAK _)).symm.trans (arc_transfer (K l) (K (l + 1)) _ _ (harc l) (harc (l + 1))
          (Path.Homotopic.Quotient.mk L))).trans
      (congrArg₂ (fun X Y => ((Path.Homotopic.Quotient.mk
        ((hp.isPushed hS G he hta).arc l)).symm.trans
          (X.trans ((Path.Homotopic.Quotient.mk L).trans Y.symm))).trans
            (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc (l + 1))))
        (hAK l) (hAK (l + 1)))
  · have hbase : ∀ i : ℤ, (hp.isPushed hS G' he' htb).base i =
        (hp.isPushed hS G' he' htb).base (i + jc * n) := fun i => by
      refine hp.push_congr (z := G'.bandCorner htb i) (z' := G'.bandCorner htb (i + jc * n)) ?_
      show coverMap (ψ (v i _)) = coverMap (ψ (v (i + jc * n) _))
      rw [G'.family.period_mul, hS.coverMap_add_int]
    have hi : ∀ i : ℤ, i + k' * (τ + e) = i + jc * n := fun i => by rw [hk]; ring
    have hKper : ∀ i i' : ℤ, i' = i + jc * n → ∀ e₀ e₁, (K i').cast e₀ e₁ = K i := by
      rintro i i' rfl
      exact hper i jc
    have elb := (hbase l).trans (congrArg (hp.isPushed hS G' he' htb).base (hi l).symm)
    have elb' := (hbase (l + 1)).trans (congrArg (hp.isPushed hS G' he' htb).base (hi (l + 1)).symm)
    refine Path.Homotopic.Quotient.eq.1 ?_
    exact (congrArg₂ (fun X Y => ((X.trans ((Path.Homotopic.Quotient.mk L).trans Y.symm)).trans
        ((Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).run (l + 1) k')).cast
          rfl el')).trans
          (X.trans ((Path.Homotopic.Quotient.mk L).trans Y.symm)).symm)
        (hAK l) (hAK (l + 1))).symm.trans
      (conj_transfer (K l) (K (l + 1)) _ _ (hrun l k') (hrun (l + 1) k') el el' elb elb'
        (hKper _ _ (hi l) el elb) (hKper _ _ (hi (l + 1)) el' elb')
        (Path.Homotopic.Quotient.eq.2 (hconj k' jc hk hw elb elb')))

/-- **The class of an arc in the corners of another level.** An arc with the class of the arc `l`
of the level `tb` has that of the arc `l` of the level `ta` with aligned crossings. -/
theorem isArcClass_arc_transfer (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (hS : IsStripSide a U Φ ψ δ q t₀) (G : IsBandGraph γ a h ta τ θ θ' w P cc)
    (he : ∀ i, θ' i + δ = θ (i + e)) (G' : IsBandGraph γ a h tb τ φ φ' v Q dd)
    (he' : ∀ i, φ' i + δ = φ (i + e)) (hta : ta ∈ Icc c' d') (htb : tb ∈ Icc c' d')
    (hal : ∀ i, ∀ x ∈ uIcc (θ i) (φ i), h (a (-1, x)) ∈ uIcc ta tb)
    (htr : ∀ {x y : ↥(bandDomain (h ∘ a) c' d')} (p p' : Path x y),
      (∀ s, (h ∘ a) (p s) ∈ uIcc ta tb) → (∀ s, (h ∘ a) (p' s) ∈ uIcc ta tb) →
        (p.map hp.push.continuous).Homotopic (p'.map hp.push.continuous))
    {L : ℝ → ℝ × ℝ} {l : ℤ}
    (hL : hp.IsArcClass L (G'.bandCorner htb l) (G'.bandCorner htb (l + (τ + e)))
      (Path.Homotopic.Quotient.mk ((hp.isPushed hS G' he' htb).arc l))) :
    hp.IsArcClass L (G.bandCorner hta l) (G.bandCorner hta (l + (τ + e)))
      (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc l)) := by
  obtain ⟨K, hK, -, harc, -⟩ := hp.exists_levelTransfer hS G he G' he' hta htb hal htr
  have hA : ∀ i, ∃ A : Path (G.bandCorner hta i) (G'.bandCorner htb i),
      (∀ s, ((A s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).1 = -1) ∧
      K i = Path.Homotopic.Quotient.mk (A.map hp.push.continuous) := fun i => by
    obtain ⟨A, hA, e₀, e₁, hKi⟩ := hK i _ _ (G.coe_bandCorner hta i) (G'.coe_bandCorner htb i)
    exact ⟨A, hA, hKi.trans (Path.Homotopic.Quotient.cast_rfl_rfl _)⟩
  choose A hA1 hAK using hA
  refine (congrArg (hp.IsArcClass L _ _) ?_).mp
    (hL.conj hS (A l) (hA1 l) (A (l + (τ + e))) (hA1 _))
  exact ((congrArg₂ (fun X Y => X.trans ((Path.Homotopic.Quotient.mk
      ((hp.isPushed hS G' he' htb).arc l)).trans Y.symm)) (hAK l) (hAK _)).symm.trans
    (arc_conj (K l) (K (l + (τ + e))) (harc l)))

end IsBandPushed

end Manifold3.SeifertIsotopy

end
