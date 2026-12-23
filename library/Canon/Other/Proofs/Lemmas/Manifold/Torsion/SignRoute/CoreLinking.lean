import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleBox
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeLoopLinking
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.LinkExtension

/-!
# Linking values extended over a carried new core

In a setup of a surgery with a further component linking each component once, the linking values
of a component plus minus the entry of the linking matrix times those of the further component
extend over a carried new core, and wind round it once for the component of that core and not at
all for the others.

## Main results

* `Canon.SpatialFramedLink.exists_coreLinkExtension`
-/

noncomputable section

open Set Topology Finset AffineMap
open scoped Manifold unitInterval Real ContDiff

namespace Canon

/-- A squeezed point on a circle about the origin lies on the circle of the squeezed radius. -/
theorem squeeze_ofReal_mul {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ = 1) :
    squeeze δ z = ((δ / √2 : ℝ) : ℂ) * z := by
  rw [squeeze_eq hδ, hz, Complex.real_smul, one_pow, one_add_one_eq_two, ← div_eq_mul_inv]

/-- A non-zero number is a positive multiple of a point of the unit circle. -/
theorem exists_mul_unitPoint_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ r θ : ℝ, 0 < r ∧ r = ‖z‖ ∧ z = r * unitPoint θ := by
  refine ⟨‖z‖, z.arg / (2 * π), norm_pos_iff.2 hz, rfl, ?_⟩
  rw [unitPoint, show 2 * π * (z.arg / (2 * π)) = z.arg by field_simp, Circle.coe_exp]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

namespace SpatialFramedLink

open SolidTorus (coverManifoldOrientation)
open BasedChainComplex (weighted)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

open Classical in
/-- Over a carried new core the linking values of a component less the entry of the linking
matrix times those of a component linking all once extend, winding once round the core of the
component and not round the others. -/
theorem exists_coreLinkExtension {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) {a b : Fin F.numComponents}
    (hp : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ b) 0)
    {solid : ℝ × ℂ → M} {δ : ℝ} (hδ : 0 < δ) (h : M ≃ₜ M)
    (T : SmoothTriangulation 3 M) [Fintype {s // s ∈ T.complex.faces}]
    {d : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℤ}
    (hsub : ∀ r s, d r s ≠ 0 → r.1 ⊆ s.1)
    (hedge : ∀ (t : {s // s ∈ T.complex.faces}) v w, v < w → t.1 = {v, w} →
      (∀ x : {s // s ∈ T.complex.faces}, x.1 = {w} → d x t = 1) ∧
        ∀ x : {s // s ∈ T.complex.faces}, x.1 = {v} → d x t = -1)
    {C Qb : Finset (Fin T.numVertices)} (hQC : Qb ⊆ C) {L : Link}
    (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) {Φ : C(ℝ × ℂ, M)}
    (hΦ : ∀ p, Φ p = h (solid (p.1, squeeze δ p.2)))
    (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p) (hopen : IsOpenMap Φ)
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ T.simplex C)
    (hcore : range (fun t : ℝ => Φ (t, 0)) = T.simplex Qb)
    (hstar : ∀ s : {s // s ∈ T.complex.faces}, (∃ v ∈ s.1, v ∈ Qb) →
      T.simplex s.1 ⊆ range Φ)
    (hsymm : ∀ (t u r : ℝ) (y : ↥(T.simplex C)ᶜ), 0 < r →
      (y : M) = h (solid (t, r * unitPoint u)) →
        (e.symm y : SphereThree) = toSphereThree (τ b (u, r * unitPoint t)))
    {i j : Fin L.numComponents} (hi : L.curve i = F.curve a)
    (hj : ∀ l, ∃ hd : AreDisjointLoops (F.curve l) (L.curve j), Canon.linkingNumber hd = 1)
    (g : Fin L.numComponents → {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℝ)
    (hg : ∀ l, ∀ r s : {s // s ∈ T.complex.faces}, r.1 ⊆ s.1 → ¬r.1 ⊆ C →
      ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
        (x : M) = T.homeo ⟨simplexBarycentre s.1, mem_iUnion₂.2 ⟨s.1, s.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces s.2).1).1⟩⟩ →
        (y : M) = T.homeo ⟨simplexBarycentre r.1, mem_iUnion₂.2 ⟨r.1, r.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces r.2).1).1⟩⟩ →
        (∀ t : I, (γ t : M) ∈ T.simplex s.1) →
          g l r s = (L.linkingCocycle l (Hurewicz.pathSimplex (γ.map e.symm.continuous)) : ℝ)) :
    ∃ (u : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℝ)
      (φ E : {s // s ∈ T.complex.faces} → ℝ),
      (∀ t : {s // s ∈ T.complex.faces}, ¬t.1 ⊆ C → E t = 0) ∧
      (∀ x t t' s : {s // s ∈ T.complex.faces}, x.1.card = 1 → x.1 ⊆ Qb → d x t ≠ 0 →
        d t s ≠ 0 → d x t' ≠ 0 → d t' s ≠ 0 → u x t + u t s = u x t' + u t' s) ∧
      (∀ x t s : {s // s ∈ T.complex.faces}, x.1 ⊆ Qb → d x t ≠ 0 → ¬t.1 ⊆ C → d t s ≠ 0 →
        g i t s + ((-F.linkingMatrix b a : ℤ) : ℝ) * g j t s = u t s + (φ s - φ t)) ∧
      (∀ t : {s // s ∈ T.complex.faces}, ¬(t.1.card = 2 ∧ t.1 ⊆ Qb) → E t = 0) ∧
      (∀ (t : {s // s ∈ T.complex.faces}) v w, v < w → t.1 = {v, w} → t.1 ⊆ Qb → ∀ θ : C(I, ℝ),
        (∀ (c : I) (z : geometricRealization T.complex), (z : Fin T.numVertices → ℝ) =
          lineMap (Pi.single v 1 : Fin T.numVertices → ℝ)
            (Pi.single w 1 : Fin T.numVertices → ℝ) (c : ℝ) → Φ (θ c, 0) = T.homeo z) →
          E t = if θ 0 < θ 1 then 1 else -1) ∧
      ∑ x with x.1.card = 1 ∧ x.1 ⊆ Qb, ∑ t : {s // s ∈ T.complex.faces} with t.1.card = 2,
        weighted d u x t * E t = if a = b then 1 else 0 := by
  have hT := hτ.1
  have hu : ∀ t, unitPoint t ≠ 0 := fun t => Circle.coe_ne_zero _
  obtain ⟨r, hr0, hrδ, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ z : ℂ, ‖z‖ = 1 → squeeze δ z = r * z := by
    refine ⟨δ / √2, div_pos hδ (Real.sqrt_pos.2 two_pos), ?_, fun z => squeeze_ofReal_mul hδ⟩
    rw [div_lt_iff₀ (Real.sqrt_pos.2 two_pos)]
    exact lt_mul_of_one_lt_right hδ Real.one_lt_sqrt_two
  -- the auxiliary component misses the tube
  have hmiss : ∀ t z, ‖z‖ < δ → ∀ s, L.curve j s ≠ τ b (t, z) := by
    intro t z hz s hs
    by_cases hz0 : z = 0
    · subst hz0
      rw [hT.core] at hs
      exact (hj b).choose.apply_ne t s hs.symm
    obtain ⟨ρ, θ, hρ, hρz, hzθ⟩ := exists_mul_unitPoint_eq hz0
    have hn : ‖(ρ : ℂ) * unitPoint t‖ = ρ := by
      rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
    obtain ⟨w, hw⟩ := exists_squeeze_eq hδ (hn.trans_lt (hρz ▸ hz))
    have hw0 : w ≠ 0 := fun e' => by
      rw [e', squeeze_zero] at hw
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (hu t) hw.symm
    have hy := hsymm θ t ρ ⟨Φ (θ, w), hoffC _ hw0⟩ hρ (by rw [← hw]; exact hΦ (θ, w))
    rw [← hzθ, ← hs] at hy
    refine (e.symm ⟨Φ (θ, w), hoffC _ hw0⟩).2 ?_
    rw [hy]
    exact mem_image_of_mem toSphereThree (mem_iUnion.2 ⟨j, s, rfl⟩)
  have hm1 : ∀ s, L.curve j s ∉ range fun t => τ b (t, (r : ℂ)) := fun s ⟨t, ht⟩ =>
    hmiss t r (by simpa [abs_of_pos hr0] using hrδ) s ht.symm
  -- the two loops
  let δl : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => τ b (0, r * unitPoint t)
  let δm : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => τ b (t, (r : ℂ))
  have hlc : ContDiff ℝ 1 δl := ((hT.smooth b).comp (contDiff_const.prodMk
    (contDiff_const.mul contDiff_unitPoint))).of_le (by simp)
  have hmc : ContDiff ℝ 1 δm :=
    ((hT.smooth b).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hlp : Function.Periodic δl 1 := fun t => by simp [δl, unitPoint_add_one]
  have hmp : Function.Periodic δm 1 := fun t => hT.periodic b t _
  have hla : AreDisjointLoops δl (F.curve a) :=
    ⟨hlc, (F.smooth a).of_le (by simp), hlp, F.periodic a, fun s t e' =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (hu s)
        (hT.eq_imp b a _ (t, 0) (e'.trans (hT.core a t).symm)).2.1⟩
  have hma : AreDisjointLoops δm (F.curve a) :=
    ⟨hmc, (F.smooth a).of_le (by simp), hmp, F.periodic a, fun s t e' =>
      Complex.ofReal_ne_zero.2 hr0.ne'
        (hT.eq_imp b a _ (t, 0) (e'.trans (hT.core a t).symm)).2.1⟩
  have hlj : AreDisjointLoops δl (L.curve j) :=
    ⟨hlc, (L.smooth j).of_le (by simp), hlp, L.periodic j, fun s t e' =>
      hmiss 0 _ (by
        rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr0.le]
        exact hrδ) t e'.symm⟩
  have hmj : AreDisjointLoops δm (L.curve j) :=
    ⟨hmc, (L.smooth j).of_le (by simp), hmp, L.periodic j, fun s t e' => hm1 t ⟨s, e'⟩⟩
  have hli : AreDisjointLoops δl (L.curve i) := hi ▸ hla
  have hmi : AreDisjointLoops δm (L.curve i) := hi ▸ hma
  -- their linking numbers
  have e₁ : Canon.linkingNumber hli = if a = b then 1 else 0 := by
    rw [← hT.linkingNumber_discCircle hp hr0 hla]
    simp only [Canon.linkingNumber, hi, δl]
  have e₂ : Canon.linkingNumber hlj = 0 :=
    hT.linkingNumber_discCircle_of_notMem hr0 hrδ (fun t z hz s => hmiss t z hz s) hlj
  have e₃ : Canon.linkingNumber hmi = F.linkingMatrix b a := by
    rw [← linkingNumber_longitude_of_pos hτ b a hr0 hma.symm, linkingNumber_comm hma]
    simp only [Canon.linkingNumber, hi, δm]
  have e₄ : Canon.linkingNumber hmj = 1 := by
    obtain ⟨hd, hd1⟩ := hj b
    rw [hT.linkingNumber_longitude_of_notMem hr0 hrδ (fun t z hz s => hmiss t z hz s) hmj hd, hd1]
  obtain ⟨u, φ, E, h1, h2, h3, h4, h5, h6⟩ := T.exists_linkExtension hsub hedge hQC e hper hopen
    hinj hoffC hcore hstar i j hli hlj hmi hmj
    (fun t hx => by
      refine (hsymm t 0 r _ hr0 ?_).trans ?_
      · show Φ _ = _
        rw [hΦ, hr 1 norm_one]
        simp [unitPoint]
      · rfl)
    (fun t hx => by
      refine (hsymm 0 t r _ hr0 ?_).trans ?_
      · show Φ _ = _
        rw [hΦ, hr _ (by simp [Complex.norm_exp])]
        simp [unitPoint, Circle.coe_exp]
      · simp [δm, unitPoint])
    (k := -F.linkingMatrix b a) (by rw [e₃, e₄]; ring) g hg
  refine ⟨u, φ, E, h1, h2, h3, h4, h5, h6.trans ?_⟩
  rw [e₁, e₂]
  split_ifs <;> simp

end SpatialFramedLink

end Canon

end
