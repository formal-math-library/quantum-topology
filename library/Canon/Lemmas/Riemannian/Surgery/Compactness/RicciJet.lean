/-
The Ricci tensor as a smooth function of the value and the first two derivatives of the metric.
-/
import Canon.Lemmas.Gauge.Patching.GaugeLimit
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution
import Canon.Lemmas.Riemannian.Surgery.Compactness.InitialBound
import Canon.Lemmas.Riemannian.Surgery.Compactness.MetricBound

/-!
# The Ricci tensor of the two-jet

* `Riemannian.Coord.formDomain`: the bilinear forms with invertible matrix.
* `Riemannian.Coord.ricOfJet`: a fixed expression in `(g, ∂g, ∂²g)`, smooth on
  `Riemannian.Coord.jetTwoDomain` (`Riemannian.Coord.isSmoothOnJets_ricOfJet`), which gives the
  Ricci tensor of every metric.

A limit of metrics with all derivatives is thereby a limit of their Ricci tensors
(`Riemannian.Coord.tendstoNear_ricOfJet`).
-/

open scoped ContDiff Topology
open Set Filter
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The bilinear forms on the model space. -/
abbrev Form (n : ℕ) := Space n →L[ℝ] Space n →L[ℝ] ℝ

/-- The value and the first two derivatives of a metric. -/
abbrev JetTwo (n : ℕ) :=
  (Form n × (Space n →L[ℝ] Form n)) × (Space n →L[ℝ] Space n →L[ℝ] Form n)

section Jet

/- The generic facts on jets are proved for abstract spaces, where the norms of nested spaces of
linear maps are cheap to check. -/

variable {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The chain rule along the one-jet of a map. -/
theorem fderiv_of_eqOn_oneJet {φ : F × (E →L[ℝ] F) → W} {O : Set F} {g : E → F} {h : E → W}
    {U : Set E} {y : E} (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ (O ×ˢ univ)) (hU : IsOpen U)
    (hy : y ∈ U) (hg : ContDiffOn ℝ ∞ g U) (hgy : g y ∈ O)
    (hh : EqOn h (fun z => φ (g z, fderiv ℝ g z)) U) :
    DifferentiableAt ℝ h y ∧ fderiv ℝ h y = (fderiv ℝ φ (g y, fderiv ℝ g y)).comp
      ((fderiv ℝ g y).prod (fderiv ℝ (fderiv ℝ g) y)) := by
  have hd := ((((hφ.contDiffAt ((hO.prod isOpen_univ).mem_nhds
    (show (g y, fderiv ℝ g y) ∈ O ×ˢ univ from ⟨hgy, mem_univ _⟩))).differentiableAt
      (by simp)).hasFDerivAt.comp y
    ((((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).prodMk
      ((((hg.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
        (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt))).congr_of_eventuallyEq
    (hh.eventuallyEq_of_mem (hU.mem_nhds hy)))
  exact ⟨hd.differentiableAt, hd.fderiv⟩

/-- A function of the two-jet is smooth on an open set. As a predicate over abstract spaces it
states smoothness on the jets of forms without checking their nested norms again. -/
structure IsSmoothOnJets (Φ : (F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F) → W)
    (S : Set ((F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F))) : Prop where
  isOpen : IsOpen S
  contDiffOn : ContDiffOn ℝ ∞ Φ S

/-- A smooth function of the two-jet passes to limits with all derivatives. -/
theorem IsSmoothOnJets.tendstoNear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {ι : Type*}
    {l : Filter ι} {f : ι → E → F} {g : E → F} {x : E}
    {S : Set ((F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F))}
    {Φ : (F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F) → W} (hΦ : IsSmoothOnJets Φ S)
    (h : TendstoNear l f g x) (hx : ((g x, fderiv ℝ g x), fderiv ℝ (fderiv ℝ g) x) ∈ S) :
    TendstoNear l (fun i z => Φ ((f i z, fderiv ℝ (f i) z), fderiv ℝ (fderiv ℝ (f i)) z))
      (fun z => Φ ((g z, fderiv ℝ g z), fderiv ℝ (fderiv ℝ g) z)) x :=
  ((h.prodMk h.fderiv).prodMk h.fderiv.fderiv).comp hΦ.isOpen hΦ.contDiffOn hx

/-- A bilinear expression in a smooth function of the value and in the derivative is smooth on
one-jets. -/
theorem contDiffOn_bilin_oneJet {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {O : Set F}
    (B : A →L[ℝ] (E →L[ℝ] F) →L[ℝ] W) {a : F → A} (ha : ContDiffOn ℝ ∞ a O) :
    ContDiffOn ℝ ∞ (fun J : F × (E →L[ℝ] F) => B (a J.1) J.2) (O ×ˢ univ) :=
  B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn
    (ha.comp contDiffOn_fst fun _ hJ => hJ.1) contDiffOn_snd

end Jet

/-- The matrix of a bilinear form. -/
noncomputable def formMatrix (A : Form n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => A (vec i) (vec j)

/-- The bilinear forms with invertible matrix. -/
def formDomain (n : ℕ) : Set (Form n) := {A | (formMatrix A).det ≠ 0}

/-- The two-jets with invertible metric. -/
def jetTwoDomain (n : ℕ) : Set (JetTwo n) := {J | J.1.1 ∈ formDomain n}

/-- The Christoffel symbols of a one-jet. -/
noncomputable def gammaOfJet (J : Form n × (Space n →L[ℝ] Form n)) :
    Fin n → Fin n → Fin n → ℝ :=
  gammaJetMap n (fun i j => (formMatrix J.1)⁻¹ i j) J.2

/-- The Ricci tensor in the Christoffel symbols and their derivative. -/
noncomputable def ricOfGamma
    (P : (Fin n → Fin n → Fin n → ℝ) × (Space n →L[ℝ] Fin n → Fin n → Fin n → ℝ))
    (a : Fin 2 → Fin n) : ℝ :=
  ∑ i, (P.2 (vec i) i (a 0) (a 1) - P.2 (vec (a 0)) i i (a 1)
    + ∑ m, P.1 i i m * P.1 m (a 0) (a 1) - ∑ m, P.1 i (a 0) m * P.1 m i (a 1))

/-- The Ricci tensor of a two-jet. -/
noncomputable def ricOfJet (J : JetTwo n) : Form n :=
  tensorMap n (ricOfGamma (gammaOfJet J.1, (fderiv ℝ gammaOfJet J.1).comp (J.1.2.prod J.2)))

/-- The matrix of a form depends smoothly on it. -/
theorem contDiff_formMatrix (i j : Fin n) : ContDiff ℝ ∞ fun A : Form n => formMatrix A i j :=
  (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const

/-- The determinant depends smoothly on the form. -/
theorem contDiff_det_formMatrix : ContDiff ℝ ∞ fun A : Form n => (formMatrix A).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ =>
    contDiff_const.mul (contDiff_prod fun i _ => contDiff_formMatrix _ _)

/-- The forms with invertible matrix form an open set. -/
theorem isOpen_formDomain (n : ℕ) : IsOpen (formDomain n) :=
  isOpen_ne.preimage contDiff_det_formMatrix.continuous

/-- The inverse matrix depends smoothly on the form. -/
theorem contDiffOn_inv_formMatrix (p q : Fin n) :
    ContDiffOn ℝ ∞ (fun A : Form n => (formMatrix A)⁻¹ p q) (formDomain n) := by
  have hadj : ContDiff ℝ ∞ fun A : Form n => (formMatrix A).adjugate p q := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun a _ => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact contDiff_formMatrix _ _
  refine (hadj.contDiffOn.div contDiff_det_formMatrix.contDiffOn fun A hA => hA).congr
    fun A _ => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Pi.div_apply]
  ring

/-- The Christoffel symbols depend smoothly on the one-jet. -/
theorem contDiffOn_gammaOfJet :
    ContDiffOn ℝ ∞ (gammaOfJet (n := n)) (formDomain n ×ˢ univ) :=
  contDiffOn_bilin_oneJet (gammaJetMap n)
    (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => contDiffOn_inv_formMatrix i j)

/-- The derivative of a smooth function of a one-jet along a two-jet depends smoothly on the
two-jet.  Stated for abstract spaces, as instance paths on the jets of forms are slow to check. -/
private theorem contDiffOn_fderiv_comp_jet {V F W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set F} {γ : F × (V →L[ℝ] F) → W} (hO : IsOpen O)
    (hγ : ContDiffOn ℝ ∞ γ (O ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun J : (F × (V →L[ℝ] F)) × (V →L[ℝ] V →L[ℝ] F) =>
      (γ J.1, (fderiv ℝ γ J.1).comp (J.1.2.prod J.2))) {J | J.1.1 ∈ O} := by
  have hm : MapsTo (Prod.fst : (F × (V →L[ℝ] F)) × (V →L[ℝ] V →L[ℝ] F) → _)
      {J | J.1.1 ∈ O} (O ×ˢ univ) := fun J hJ => ⟨hJ, mem_univ _⟩
  refine (hγ.comp contDiffOn_fst hm).prodMk (ContDiffOn.clm_comp
    ((hγ.fderiv_of_isOpen (hO.prod isOpen_univ) (by simp)).comp contDiffOn_fst hm) ?_)
  refine (((contDiffOn_const (c := ContinuousLinearMap.inl ℝ F (V →L[ℝ] F))).clm_comp
    (contDiff_snd.comp contDiff_fst).contDiffOn).add
    ((contDiffOn_const (c := ContinuousLinearMap.inr ℝ F (V →L[ℝ] F))).clm_comp
      contDiffOn_snd)).congr fun J _ => ?_
  ext v <;> simp

/-- The expression of the Ricci tensor in the Christoffel symbols and their derivative is smooth. -/
private theorem contDiff_ricOfGamma : ContDiff ℝ ∞ (ricOfGamma (n := n)) := by
  refine contDiff_pi.2 fun a => ?_
  have hp : ∀ (v : Space n) (i j k : Fin n), ContDiff ℝ ∞
      (fun P : (Fin n → Fin n → Fin n → ℝ) × (Space n →L[ℝ] Fin n → Fin n → Fin n → ℝ) =>
        P.2 v i j k) := fun v i j k =>
    contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 (contDiff_snd.clm_apply contDiff_const) i) j) k
  have hq : ∀ i j k : Fin n, ContDiff ℝ ∞
      (fun P : (Fin n → Fin n → Fin n → ℝ) × (Space n →L[ℝ] Fin n → Fin n → Fin n → ℝ) =>
        P.1 i j k) := fun i j k =>
    contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 contDiff_fst i) j) k
  exact ContDiff.sum fun i _ => (((hp _ _ _ _).sub (hp _ _ _ _)).add
    (ContDiff.sum fun m _ => (hq _ _ _).mul (hq _ _ _))).sub
    (ContDiff.sum fun m _ => (hq _ _ _).mul (hq _ _ _))

/-- A smooth expression in a function of the one-jet and its derivative along the two-jet is
smooth. -/
private theorem isSmoothOnJets_of_oneJet {V F W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {O : Set F} {γ : F × (V →L[ℝ] F) → W}
    (hO : IsOpen O) (hγ : ContDiffOn ℝ ∞ γ (O ×ˢ univ)) {Ψ : W × (V →L[ℝ] W) → X}
    (hΨ : ContDiff ℝ ∞ Ψ) :
    IsSmoothOnJets (fun J : (F × (V →L[ℝ] F)) × (V →L[ℝ] V →L[ℝ] F) =>
      Ψ (γ J.1, (fderiv ℝ γ J.1).comp (J.1.2.prod J.2))) {J | J.1.1 ∈ O} :=
  ⟨hO.preimage (continuous_fst.comp continuous_fst),
    hΨ.comp_contDiffOn (contDiffOn_fderiv_comp_jet hO hγ)⟩

/-- The two-jets with invertible metric form an open set, on which the Ricci tensor depends
smoothly on the two-jet. -/
theorem isSmoothOnJets_ricOfJet : IsSmoothOnJets (ricOfJet (n := n)) (jetTwoDomain n) :=
  isSmoothOnJets_of_oneJet (isOpen_formDomain n) contDiffOn_gammaOfJet
    ((tensorMap n).contDiff.comp contDiff_ricOfGamma)

variable {g : Space n → Form n} {U : Set (Space n)} {y : Space n}

/-- The two-jet of a metric lies in the domain. -/
theorem jetTwo_mem_domain (hg : IsMetricOn g U) (hy : y ∈ U) :
    ((g y, fderiv ℝ g y), fderiv ℝ (fderiv ℝ g) y) ∈ jetTwoDomain n :=
  (det_gram_pos hg hy).ne'

/-- **The Ricci tensor of a metric is that of its two-jet.** -/
theorem ricOfJet_eq (hg : IsMetricOn g U) (hy : y ∈ U) :
    ricOfJet ((g y, fderiv ℝ g y), fderiv ℝ (fderiv ℝ g) y) =
      tensorMap n (ricJetVal g 0 y) := by
  have hU := hg.isOpen
  have hγ : ∀ z ∈ U, gammaVal g z = gammaOfJet (g z, fderiv ℝ g z) := fun z hz => by
    rw [gammaVal_eq hg hz]
    rfl
  obtain ⟨hdiff, hfd⟩ := fderiv_of_eqOn_oneJet (isOpen_formDomain n) contDiffOn_gammaOfJet hU hy
    hg.contDiffOn (det_gram_pos hg hy).ne' hγ
  have hpd : ∀ c i j k : Fin n,
      pd c (gamma g i j k) y = fderiv ℝ (gammaVal g) y (vec c) i j k := fun c i j k => by
    let L : (Fin n → Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → Fin n → ℝ) i))
    have h : HasFDerivAt (gamma g i j k) (L.comp (fderiv ℝ (gammaVal g) y)) y :=
      L.hasFDerivAt.comp y hdiff.hasFDerivAt
    rw [pd, h.fderiv]
    rfl
  show tensorMap n _ = tensorMap n _
  congr 1
  funext a
  show ricOfGamma _ a = ric g (a 0) (a 1) y
  rw [← hfd, ← hγ y hy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [riem_eq hg hy, hpd, hpd]
  rfl

/-- The equation of a flow through the two-jet. -/
theorem IsFlowOn.hasDerivWithinAt_ricOfJet {G : ℝ → Space n → Form n} {I : Set ℝ} {t : ℝ}
    (hG : IsFlowOn G I U) (ht : t ∈ I) (hy : y ∈ U) :
    HasDerivWithinAt (fun s => G s y)
      ((-2 : ℝ) • ricOfJet ((G t y, fderiv ℝ (G t) y), fderiv ℝ (fderiv ℝ (G t)) y)) I t := by
  rw [ricOfJet_eq (hG.isMetricOn t) hy]
  exact hG.hasDerivWithinAt_tensor ht hy

/-- The Ricci tensors of converging metrics converge, as functions of the two-jets. -/
theorem tendstoNear_ricOfJet {ι : Type*} {l : Filter ι} {F : ι → Space n → Form n}
    (h : TendstoNear l F g y) (hy : g y ∈ formDomain n) :
    TendstoNear l (fun m z => ricOfJet ((F m z, fderiv ℝ (F m) z), fderiv ℝ (fderiv ℝ (F m)) z))
      (fun z => ricOfJet ((g z, fderiv ℝ g z), fderiv ℝ (fderiv ℝ g) z)) y :=
  haveI : FiniteDimensional ℝ (Form n) := inferInstance
  isSmoothOnJets_ricOfJet.tendstoNear h hy

end Coord

end Riemannian
