import Canon.Other.Proofs.Knot.BoundarySlope
import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Turns
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction
import Mathlib.Analysis.Convex.Contractible

/-!
# When a surface with one boundary curve of integral slope is essential

A path connected, π₁-injective surface that meets the boundary torus of a knot exterior in one
curve, a graph over the longitude of slope `m`, is essential as soon as no non-zero power of the
meridian is homotopic to a loop in it and its boundary loop vanishes in every homomorphism to
`ℤ / 2`.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval Real

namespace Canon.StateSurface

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X} (hτ : IsTube τ)

/-- The plane over the boundary torus, sheared so that the horizontal lines follow the translates of
the graph `z ↦ u z` and the vertical ones the meridian. -/
def torusLift (u : C(Circle, Circle)) : C(ℝ × ℝ, knotExterior τ) :=
  ⟨fun z => hτ.isTubeFamily.boundaryTorus ()
    (Circle.exp z.1, u (Circle.exp z.1) * Circle.exp z.2),
    ((hτ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).comp
      (by fun_prop)).subtype_mk _⟩

/-- The parametrisation of the boundary torus is an embedding. -/
theorem isEmbedding_boundaryTorus [T2Space X] :
    IsEmbedding (hτ.isTubeFamily.boundaryTorus ()) :=
  (Continuous.isClosedEmbedding
    ((hτ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _)
    fun _ _ h => SolidTorus.boundaryMap_injective
      (hτ.isEmbedding.injective (congrArg Subtype.val h))).isEmbedding

/-- Shifting the lift by a period changes nothing. -/
theorem torusLift_add_period (u : C(Circle, Circle)) (z : ℝ × ℝ) (i j : ℤ) :
    torusLift hτ u (z + (i * (2 * π), j * (2 * π))) = torusLift hτ u z := by
  show hτ.isTubeFamily.boundaryTorus () _ = hτ.isTubeFamily.boundaryTorus () _
  refine congrArg _ ?_
  simp [Circle.exp_add]

/-- `β` is the image of a path in the plane from `p` to `q`. -/
def LiftsTo (u : C(Circle, Circle)) {a b : knotExterior τ} (β : Path a b) (p q : ℝ × ℝ) : Prop :=
  ∃ w : Path p q, ∀ t, β t = torusLift hτ u (w t)

variable {hτ} {u : C(Circle, Circle)} {a b c : knotExterior τ} {p q r : ℝ × ℝ}

/-- Lifts are composed. -/
theorem LiftsTo.trans {β : Path a b} {γ : Path b c} (h : LiftsTo hτ u β p q)
    (h' : LiftsTo hτ u γ q r) : LiftsTo hτ u (β.trans γ) p r := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := h'
  refine ⟨v.trans w, fun t => ?_⟩
  simp only [Path.trans_apply]
  split_ifs
  exacts [hv _, hw _]

/-- Lifts are reversed. -/
theorem LiftsTo.symm {β : Path a b} (h : LiftsTo hτ u β p q) : LiftsTo hτ u β.symm q p := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v.symm, fun t => hv _⟩

/-- Lifts are shifted by periods. -/
theorem LiftsTo.shift {β : Path a b} (h : LiftsTo hτ u β p q) (i j : ℤ) :
    LiftsTo hτ u β (p + (i * (2 * π), j * (2 * π))) (q + (i * (2 * π), j * (2 * π))) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v.map (f := fun z : ℝ × ℝ => z + (i * (2 * π), j * (2 * π))) (by fun_prop),
    fun t => (hv t).trans (torusLift_add_period hτ u _ i j).symm⟩

/-- Paths with lifts between the same points are homotopic. -/
theorem LiftsTo.homotopic {β β' : Path a b} (h : LiftsTo hτ u β p q)
    (h' : LiftsTo hτ u β' p q) : β.Homotopic β' := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := h'
  refine ⟨{
    toFun := fun z => torusLift hτ u ((1 - (z.1 : ℝ)) • v z.2 + (z.1 : ℝ) • w z.2)
    continuous_toFun := (torusLift hτ u).continuous.comp (by fun_prop)
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · simpa using (hv t).symm
  · simpa using (hw t).symm
  · rcases ht with rfl | rfl
    · show torusLift hτ u _ = β 0
      rw [hv 0, v.source, w.source, ← add_smul, sub_add_cancel, one_smul]
    · show torusLift hτ u _ = β 1
      rw [hv 1, v.target, w.target, ← add_smul, sub_add_cancel, one_smul]

/-- A constant path has a constant lift. -/
theorem liftsTo_refl (h : a = torusLift hτ u p) : LiftsTo hτ u (Path.refl a) p p :=
  ⟨Path.refl p, fun _ => h⟩

variable (hτ)

/-- Every path in the boundary torus lifts from any point over its start. -/
theorem exists_liftsTo [T2Space X] (u : C(Circle, Circle)) {a b : knotExterior τ} (β : Path a b)
    (hβ : ∀ t, β t ∈ range (hτ.isTubeFamily.boundaryTorus ())) {p : ℝ × ℝ}
    (hp : torusLift hτ u p = a) : ∃ q, LiftsTo hτ u β p q ∧ torusLift hτ u q = b := by
  have hT := isEmbedding_boundaryTorus hτ
  choose g hg using hβ
  have hgc : Continuous g := hT.continuous_iff.2 (by
    rw [show hτ.isTubeFamily.boundaryTorus () ∘ g = β from funext hg]
    exact β.continuous)
  have hg0 : g 0 = (Circle.exp p.1, u (Circle.exp p.1) * Circle.exp p.2) :=
    hT.injective (by rw [hg, β.source]; exact hp.symm)
  have hcov := Circle.isCoveringMap_exp
  let γ₁ : C(I, Circle) := ⟨fun t => (g t).1, hgc.fst⟩
  let γ₂ : C(I, Circle) := ⟨fun t => (u (g t).1)⁻¹ * (g t).2, by fun_prop⟩
  have h₁ : γ₁ 0 = Circle.exp p.1 := congrArg Prod.fst hg0
  have h₂ : γ₂ 0 = Circle.exp p.2 := by
    show (u (g 0).1)⁻¹ * (g 0).2 = _
    rw [hg0]
    exact inv_mul_cancel_left _ _
  let ℓ₁ := hcov.liftPath γ₁ p.1 h₁
  let ℓ₂ := hcov.liftPath γ₂ p.2 h₂
  have hu : ∀ t, Circle.exp (ℓ₁ t) = γ₁ t := congr_fun (hcov.liftPath_lifts γ₁ p.1 h₁)
  have hv : ∀ t, Circle.exp (ℓ₂ t) = γ₂ t := congr_fun (hcov.liftPath_lifts γ₂ p.2 h₂)
  let w : Path p (ℓ₁ 1, ℓ₂ 1) :=
    { toFun := fun t => (ℓ₁ t, ℓ₂ t)
      continuous_toFun := by fun_prop
      source' := Prod.ext (hcov.liftPath_zero γ₁ p.1 h₁) (hcov.liftPath_zero γ₂ p.2 h₂)
      target' := rfl }
  have hw : ∀ t, β t = torusLift hτ u (w t) := fun t => by
    rw [← hg t]
    refine congrArg (hτ.isTubeFamily.boundaryTorus ()) (Prod.ext (hu t).symm ?_)
    show (g t).2 = u (Circle.exp (ℓ₁ t)) * Circle.exp (ℓ₂ t)
    rw [hu, hv]
    exact (mul_inv_cancel_left _ _).symm
  exact ⟨_, ⟨w, hw⟩, by rw [← β.target, hw 1, w.target]⟩

/-- A continuous real function on a circle whose exponential is the identity does not exist. -/
theorem not_exists_circle_angle {s : Circle → ℝ} (hs : Continuous s)
    (h : ∀ z, Circle.exp (s z) = z) : False := by
  have key := congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun t : ℝ => s (Circle.exp t)) (g₂ := fun t => t + s 1) (hs.comp (by fun_prop))
    (by fun_prop) (funext fun t => by simp [Circle.exp_add, h]) 0 (by simp)) (2 * π)
  simp only [Circle.exp_two_pi] at key
  linarith [Real.two_pi_pos]

/-- Loops in a surface with the curve of slope `m` as boundary: any homomorphism to `ℤ / 2` that
is made from an angle function which turns once along the boundary does not vanish on it. -/
theorem exists_hom_of_turns {Y : Type*} [TopologicalSpace Y] (f : C(Y, Circle)) {z : Y}
    (ℓ : Path z z) (L : C(I, ℝ)) (hL : ∀ t, Circle.exp (L t) = f (ℓ t))
    (hturn : L 1 - L 0 = 2 * π) :
    ∃ φ : FundamentalGroup Y z →* Multiplicative (ZMod 2),
      φ (FundamentalGroup.fromPath ⟦ℓ⟧) ≠ 1 := by
  classical
  have ha : Circle.exp (L 0) = f z := by rw [hL, ℓ.source]
  let ψ := circleTurns f z (L 0) ha
  have hint : ∀ γ : FundamentalGroup Y z,
      ∃ n : ℤ, ψ (Additive.ofMul (Abelianization.of γ)) = n * (2 * π) := by
    intro γ
    induction γ using Path.Homotopic.Quotient.ind with
    | mk q =>
    have hcov := Circle.isCoveringMap_exp
    have h0 : (⟨fun t => f (q t), by fun_prop⟩ : C(I, Circle)) 0 = Circle.exp (L 0) := by
      show f (q 0) = _
      rw [q.source, ha]
    obtain ⟨M, hM, hM0⟩ :
        ∃ M : C(I, ℝ), (∀ t, Circle.exp (M t) = f (q t)) ∧ M 0 = L 0 :=
      ⟨_, congr_fun (hcov.liftPath_lifts _ _ h0), hcov.liftPath_zero _ _ h0⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (M 1) = Circle.exp (L 0) by rw [hM, q.target, ha])
    exact ⟨n, (circleTurns_abelianizedClass f z (L 0) ha q M hM0 hM).trans (by rw [hn]; ring)⟩
  choose n hn using hint
  have hinj : ∀ k l : ℤ, (k : ℝ) * (2 * π) = l * (2 * π) → k = l := fun k l h => by
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h
  have hadd : ∀ γ δ, n (γ * δ) = n γ + n δ := fun γ δ => hinj _ _ (by
    rw [← hn, map_mul, ofMul_mul, map_add, hn, hn]
    push_cast
    ring)
  refine ⟨MonoidHom.mk' (fun γ => Multiplicative.ofAdd ((n γ : ℤ) : ZMod 2))
    fun γ δ => by rw [hadd, Int.cast_add]; rfl, fun h => ?_⟩
  have h1 : n (FundamentalGroup.fromPath ⟦ℓ⟧) = 1 := hinj _ _ (by
    rw [← hn]
    exact (circleTurns_abelianizedClass f z (L 0) ha ℓ L rfl hL).trans (by rw [hturn]; simp))
  rw [MonoidHom.mk'_apply, h1] at h
  exact absurd (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm)) (by decide)

variable [T2Space X] {S : Set (knotExterior τ)}

/-- The boundary of such a surface is the graph, run by the real line. -/
theorem manifoldBoundary_eq_graph (hX : manifoldInterior 3 X = univ)
    (hS : IsProperlyEmbeddedSurface S) (u : C(Circle, Circle))
    (hT : hτ.isTubeFamily.boundaryTorus () ⁻¹' S = {p | p.2 = u p.1}) :
    ∃ L : C(ℝ, S), (∀ s, (L s : knotExterior τ) = torusLift hτ u (s, 0)) ∧
      (∀ s (i : ℤ), L (s + i * (2 * π)) = L s) ∧ manifoldBoundary 2 S = range L := by
  set T := hτ.isTubeFamily.boundaryTorus ()
  have hM : manifoldBoundary 3 (knotExterior τ) = range T :=
    hτ.manifoldBoundary_knotExterior hX
  have hline : ∀ s : ℝ, torusLift hτ u (s, 0) ∈ S := fun s => by
    show T _ ∈ S
    rw [← mem_preimage, hT]
    simp
  let L : C(ℝ, S) := ⟨fun s => ⟨torusLift hτ u (s, 0), hline s⟩,
    ((torusLift hτ u).continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨L, fun _ => rfl, fun s i => Subtype.ext ?_, ?_⟩
  · have := torusLift_add_period hτ u (s, 0) i 0
    simp at this
    exact this
  · ext x
    constructor
    · intro hx
      have h := hS.boundary_eq.subset (mem_image_of_mem _ hx)
      rw [hM] at h
      obtain ⟨-, t, ht⟩ := h
      have hmem : t ∈ T ⁻¹' S := by
        show T t ∈ S
        rw [ht]; exact x.2
      rw [hT] at hmem
      obtain ⟨s, hs⟩ := Circle.exp_surjective t.1
      refine ⟨s, Subtype.ext (ht ▸ congrArg T (Prod.ext hs ?_))⟩
      simpa [hs] using hmem.symm
    · rintro ⟨s, rfl⟩
      have : (L s : knotExterior τ) ∈ Subtype.val '' manifoldBoundary 2 S := by
        rw [hS.boundary_eq]
        exact ⟨hline s, hM ▸ mem_range_self _⟩
      exact Subtype.val_injective.mem_set_image.1 this

/-- On such a surface every path, injective or not, with ends on the boundary that is homotopic
into the boundary torus is homotopic in the surface into its boundary. -/
theorem exists_homotopic_boundary (hX : manifoldInterior 3 X = univ)
    (hS : IsProperlyEmbeddedSurface S) (u : C(Circle, Circle))
    (hT : hτ.isTubeFamily.boundaryTorus () ⁻¹' S = {p | p.2 = u p.1})
    (hinj : IsPi1Injective S)
    (hmer : ∀ (j : ℤ) (z : S) (γ : Path z z) (δ : Path (z : knotExterior τ) z) (p : Torus),
      (∀ t, δ t = hτ.isTubeFamily.boundaryTorus () (p.1, p.2 * Circle.exp (2 * π * j * t))) →
      (γ.map continuous_subtype_val).Homotopic δ → j = 0)
    (a b : S) (ha : a ∈ manifoldBoundary 2 S) (hb : b ∈ manifoldBoundary 2 S) (α : Path a b)
    (hβ : ∃ β : Path (a : knotExterior τ) b, (∀ t, β t ∈ manifoldBoundary 3 (knotExterior τ)) ∧
      (α.map continuous_subtype_val).Homotopic β) :
    ∃ β : Path a b, (∀ t, β t ∈ manifoldBoundary 2 S) ∧ α.Homotopic β := by
  set T := hτ.isTubeFamily.boundaryTorus ()
  have hTe : IsEmbedding T := isEmbedding_boundaryTorus hτ
  have hM : manifoldBoundary 3 (knotExterior τ) = range T :=
    hτ.manifoldBoundary_knotExterior hX
  obtain ⟨L, hL, hLper, hbd⟩ := manifoldBoundary_eq_graph hτ hX hS u hT
  rw [hbd] at ha hb
  obtain ⟨sa, rfl⟩ := ha
  obtain ⟨sb, rfl⟩ := hb
  obtain ⟨β, hβT, hαβ⟩ := hβ
  obtain ⟨⟨s₁, v₁⟩, hlift, hend⟩ :=
    exists_liftsTo hτ u β (fun t => hM ▸ hβT t) (p := (sa, 0)) (hL sa).symm
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hTe.injective
    (show T (Circle.exp s₁, u (Circle.exp s₁) * Circle.exp v₁) =
      T (Circle.exp sb, u (Circle.exp sb) * Circle.exp 0) from hend.trans (hL sb)))
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 e1
  simp only at e1 e2
  rw [e1, mul_right_inj, Circle.exp_zero, Circle.exp_eq_one] at e2
  obtain ⟨j, rfl⟩ := e2
  have hLu : L s₁ = L sb := by rw [hi, hLper]
  let β' : Path (L sa) (L sb) := ((Path.segment sa s₁).map L.continuous).cast rfl hLu.symm
  refine ⟨β', fun _ => hbd ▸ mem_range_self _, ?_⟩
  have hseg : ∀ {s v : ℝ} (w : Path s v) {a b : knotExterior τ} (γ : Path a b),
      (∀ t, γ t = L (w t)) → LiftsTo hτ u γ (s, 0) (v, 0) := fun {s v} w {a b} γ h =>
    ⟨w.map (f := fun r : ℝ => ((r, 0) : ℝ × ℝ)) (by fun_prop), fun t => (h t).trans (hL _)⟩
  have hβ' := hseg (Path.segment sa s₁) (β'.map continuous_subtype_val) fun _ => rfl
  have hloop : LiftsTo hτ u (β.trans (β'.map continuous_subtype_val).symm) (sa, 0)
      (sa, (j : ℝ) * (2 * π)) := by
    have := hβ'.symm.shift 0 j
    simp at this
    exact hlift.trans this
  let δ : Path (L sa) (L sa) := α.trans β'.symm
  have hδ : (δ.map continuous_subtype_val).Homotopic
      (β.trans (β'.map continuous_subtype_val).symm) := by
    rw [show δ.map continuous_subtype_val = (α.map continuous_subtype_val).trans
      (β'.map continuous_subtype_val).symm from Path.map_trans _ _ _]
    exact hαβ.hcomp (.refl _)
  -- carried to the base point, it is a power of the meridian
  let c : Path (L 0) (L sa) := (Path.segment 0 sa).map L.continuous
  let cM := c.map continuous_subtype_val
  have hc : LiftsTo hτ u cM ((0 : ℝ), 0) (sa, 0) := hseg (Path.segment 0 sa) cM fun _ => rfl
  let mer : Path (L 0 : knotExterior τ) (L 0) :=
    ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, (j : ℝ) * (2 * π))).map
      (torusLift hτ u).continuous).cast (hL 0) (by
        have := torusLift_add_period hτ u (0, 0) 0 j
        simp at this
        exact (hL 0).trans this.symm)
  have hjm : LiftsTo hτ u mer ((0 : ℝ), 0) (0, (j : ℝ) * (2 * π)) := ⟨_, fun _ => rfl⟩
  have hj : j = 0 := by
    refine hmer j (L 0) (c.trans (δ.trans c.symm)) mer (1, u 1) (fun t => ?_) ?_
    · show torusLift hτ u _ = _
      refine congrArg T (Prod.ext ?_ ?_) <;>
        simp [Path.segment_apply, AffineMap.lineMap_apply_module, mul_comm, mul_left_comm]
    · rw [show (c.trans (δ.trans c.symm)).map continuous_subtype_val =
        cM.trans ((δ.map continuous_subtype_val).trans cM.symm) from by
          rw [Path.map_trans, Path.map_trans]; rfl]
      refine ((Path.Homotopic.refl _).hcomp (hδ.hcomp (.refl _))).trans ?_
      have := hc.symm.shift 0 j
      simp at this
      exact (hc.trans (hloop.trans this)).homotopic hjm
  subst hj
  -- so the loop is trivial in the surface
  have hnull : δ.Homotopic (Path.refl (L sa)) := by
    have h0 : LiftsTo hτ u (Path.refl (L sa : knotExterior τ)) (sa, 0) (sa, 0) :=
      liftsTo_refl (hL sa)
    simp only [Int.cast_zero, zero_mul] at hloop
    exact Path.Homotopic.Quotient.eq.1 (@hinj (L sa) (Path.Homotopic.Quotient.mk δ)
      (Path.Homotopic.Quotient.mk (Path.refl (L sa)))
      (Path.Homotopic.Quotient.eq.2 (hδ.trans (hloop.homotopic h0))))
  have step1 : α.Homotopic (α.trans (β'.symm.trans β')) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.transRefl α⟩).trans
      ((Path.Homotopic.refl α).hcomp ⟨Path.Homotopy.reflSymmTrans β'⟩)
  have step2 : (α.trans (β'.symm.trans β')).Homotopic (δ.trans β') :=
    Path.Homotopic.symm ⟨Path.Homotopy.transAssoc α β'.symm β'⟩
  exact step1.trans (step2.trans ((hnull.hcomp (.refl β')).trans ⟨Path.Homotopy.reflTrans β'⟩))

/-- A path connected, π₁-injective surface in a knot exterior whose boundary is the graph of a map
of the circle of degree `m` over the longitude has boundary slope `m`, if no non-zero power of
the meridian is homotopic to a loop in it and its boundary loop is killed by every homomorphism
to `ℤ / 2`. -/
theorem hasBoundarySlope_of_connected (hX : manifoldInterior 3 X = univ)
    (hS : IsProperlyEmbeddedSurface S) (hconn : IsPathConnected S)
    (hflat : ∀ p ∈ S, ∃ e : OpenPartialHomeomorph (knotExterior τ) (EuclideanHalfSpace 3),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0)
    {m : ℤ} {u : C(Circle, Circle)}
    (hu : (⟨fun z => z ^ m, by fun_prop⟩ : C(Circle, Circle)).Homotopic u)
    (hT : hτ.isTubeFamily.boundaryTorus () ⁻¹' S = {p | p.2 = u p.1})
    (hinj : IsPi1Injective S)
    (hmer : ∀ (j : ℤ) (z : S) (γ : Path z z) (δ : Path (z : knotExterior τ) z) (p : Torus),
      (∀ t, δ t = hτ.isTubeFamily.boundaryTorus () (p.1, p.2 * Circle.exp (2 * π * j * t))) →
      (γ.map continuous_subtype_val).Homotopic δ → j = 0)
    (heven : ∀ (z : S) (ℓ : Path z z),
      (∀ t, (ℓ t : knotExterior τ) = hτ.isTubeFamily.boundaryTorus ()
        (Circle.exp (2 * π * t), u (Circle.exp (2 * π * t)))) →
      ∀ φ : FundamentalGroup S z →* Multiplicative (ZMod 2),
        φ (FundamentalGroup.fromPath ⟦ℓ⟧) = 1) :
    HasBoundarySlope hτ S (Slope.ofRat (m : ℚ)) := by
  set T := hτ.isTubeFamily.boundaryTorus ()
  have hTe : IsEmbedding T := isEmbedding_boundaryTorus hτ
  have hM : manifoldBoundary 3 (knotExterior τ) = range T :=
    hτ.manifoldBoundary_knotExterior hX
  obtain ⟨L, hL, hLper, hbd⟩ := manifoldBoundary_eq_graph hτ hX hS u hT
  have hne : (manifoldBoundary 2 S).Nonempty := hbd ▸ range_nonempty _
  have hwhole : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
    (connectedComponentIn_subset _ _).antisymm
      (hconn.isConnected.isPreconnected.subset_connectedComponentIn hx subset_rfl)
  have hclosed : ∀ {Y : Type} [TopologicalSpace Y], IsClosedTopologicalManifold 2 Y →
      IsEmpty (S ≃ₜ Y) := fun {Y} _ hY => ⟨fun f => by
    have h := hne.image f
    rw [image_manifoldBoundary, manifoldBoundary_eq_empty_iff.2 hY.interior_eq_univ] at h
    exact not_nonempty_empty h⟩
  refine ⟨⟨hS, ⟨_, (L 0).2⟩, hinj, ⟨hS, fun a b ha hb α _ hβ =>
    exists_homotopic_boundary hτ hX hS u hT hinj hmer a b ha hb α hβ⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    ⟨(1, u 1), by rw [hT]; rfl⟩, ?_, hflat⟩
  · rw [hwhole x hx]
    exact hclosed RealProjectivePlane.isClosedTopologicalManifold
  · rw [hwhole x hx]
    exact fun ⟨f⟩ => ((hclosed (isClosedTopologicalManifold_sphere (n := 2))).false f).elim
  · -- a disc in the torus would make the angle of the longitude null homotopic
    rw [hwhole x hx]
    rintro - g hg hgb hrim -
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall 0 1).locallyPathConnectedSpace
    have hgT : ∀ p, g p ∈ range T := fun p => hM ▸ hgb (mem_range_self p)
    choose k hk using hgT
    have hkc : Continuous k := hTe.continuous_iff.2 (by
      rw [show T ∘ k = g from funext hk]
      exact hg.continuous)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨fun p => (k p).1, hkc.fst⟩ ⟨0, mem_closedBall_self zero_le_one⟩ _
      (Circle.exp_surjective _).choose_spec
    let R := {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}
    have hRclosed : IsClosed R := isClosed_eq (by fun_prop) continuous_const
    have : CompactSpace R := isCompact_iff_compactSpace.1 hRclosed.isCompact
    have hkR : ∀ p : R, (k p).2 = u (k p).1 := fun p => by
      show k p ∈ {q : Torus | q.2 = u q.1}
      rw [← hT, mem_preimage, hk]
      exact (hrim.subset (mem_image_of_mem g p.2)).1
    let e : R → Circle := fun p => (k p).1
    have hbij : Function.Bijective e := by
      constructor
      · intro p q hpq
        have hkpq : k p = k q := Prod.ext hpq (by rw [hkR, hkR, show (k p).1 = (k q).1 from hpq])
        exact Subtype.ext (hg.injective (by rw [← hk, ← hk, hkpq]))
      · intro z
        have hzS : T (z, u z) ∈ S ∩ manifoldBoundary 3 (knotExterior τ) :=
          ⟨hT.ge (show (z, u z).2 = u z from rfl), hM ▸ mem_range_self _⟩
        obtain ⟨p, hp, hpz⟩ := hrim.ge hzS
        refine ⟨⟨p, hp⟩, ?_⟩
        have := hTe.injective ((hk p).trans hpz)
        simp [e, this]
    let E : R ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hbij)
      (by exact (hkc.comp continuous_subtype_val).fst)
    refine not_exists_circle_angle (s := fun z => F (E.symm z).1) (by fun_prop) fun z => ?_
    exact (congr_fun hF (E.symm z).1).trans (E.apply_symm_apply z)
  · -- a push into the torus would turn once along the boundary
    rw [hwhole x hx]
    rintro - - ⟨h, hh, h0, h1, hb⟩
    let z₀ : S := L 0
    let ℓ : Path z₀ z₀ := ((Path.segment 0 (2 * π)).map L.continuous).cast rfl (by
      have := hLper 0 1
      simp at this
      exact this.symm)
    have hℓb : ∀ s, ℓ s ∈ manifoldBoundary 2 S := fun s => hbd ▸ mem_range_self _
    have hℓ : ∀ t, (ℓ t : knotExterior τ) =
        T (Circle.exp (2 * π * t), u (Circle.exp (2 * π * t))) := fun t => (hL _).trans
      (congrArg T (by simp [Path.segment_apply, AffineMap.lineMap_apply_module, mul_comm]))
    let Ψ := hTe.toHomeomorph.symm
    let f : C(S, Circle) := ⟨fun y => (Ψ ⟨h (y, 1), hM ▸ h1 y⟩).1,
      (Ψ.continuous.comp ((hh.continuous.comp (by fun_prop)).subtype_mk _)).fst⟩
    let G : C(I × I, Circle) := ⟨fun q => (Ψ ⟨h (ℓ q.2, q.1), hM ▸ hb _ (hℓb q.2) q.1⟩).1,
      (Ψ.continuous.comp ((hh.continuous.comp (by fun_prop)).subtype_mk _)).fst⟩
    let θ₀ : C(I, ℝ) := ⟨fun t => 2 * π * t, by fun_prop⟩
    have hG0 : ∀ s, G (0, s) = Circle.exp (θ₀ s) := fun s => by
      have e : (⟨h (ℓ s, 0), hM ▸ hb _ (hℓb s) 0⟩ : range T) =
          hTe.toHomeomorph (Circle.exp (θ₀ s), u (Circle.exp (θ₀ s))) :=
        Subtype.ext ((h0 _).trans (hℓ s))
      show (Ψ _).1 = _
      rw [e]
      simp [Ψ]
    let θ := Circle.isCoveringMap_exp.liftHomotopy G θ₀ hG0
    have hθ : ∀ q, Circle.exp (θ q) = G q :=
      congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts G θ₀ hG0)
    have hend : ∀ r, θ (r, 1) - θ (r, 0) = 2 * π := by
      refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun r => θ (r, 1) - θ (r, 0)) (g₂ := fun _ => 2 * π) (by fun_prop) (by fun_prop)
        (funext fun r => ?_) 0 ?_)
      · simp only [Function.comp_apply, Circle.exp_sub, hθ, Circle.exp_two_pi]
        rw [show G (r, 1) = G (r, 0) by
          simp only [G, ContinuousMap.coe_mk, ℓ.source, ℓ.target], div_self']
      · show θ (0, 1) - θ (0, 0) = 2 * π
        rw [Circle.isCoveringMap_exp.liftHomotopy_zero G θ₀ hG0,
          Circle.isCoveringMap_exp.liftHomotopy_zero G θ₀ hG0]
        simp [θ₀]
    obtain ⟨φ, hφ⟩ := exists_hom_of_turns f ℓ ⟨fun t => θ (1, t), by fun_prop⟩
      (fun t => hθ (1, t)) (hend 1)
    exact hφ (heven z₀ ℓ hℓ φ)
  · intro t ht
    rw [hT] at ht ⊢
    -- the graph is the image of the curve of slope `m` under an isotopy of the torus
    obtain ⟨H⟩ := hu
    let G : C(I × Circle, Circle) := ⟨fun q => (q.2 ^ m)⁻¹ * H q,
      ((continuous_snd.zpow m).inv).mul (map_continuous H)⟩
    let ω₀ : C(Circle, ℝ) := ContinuousMap.const _ 0
    have hG0 : ∀ z, G (0, z) = Circle.exp (ω₀ z) := fun z => by simp [G, ω₀]
    let ω := Circle.isCoveringMap_exp.liftHomotopy G ω₀ hG0
    have hω : ∀ z, u z = z ^ m * Circle.exp (ω (1, z)) := fun z => by
      rw [show Circle.exp (ω (1, z)) = G (1, z) from
        congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts G ω₀ hG0) (1, z)]
      simp [G]
    let shear : C(Circle, ℝ) → Torus ≃ₜ Torus := fun w =>
      { toFun := fun p => (p.1, p.2 * Circle.exp (w p.1))
        invFun := fun p => (p.1, p.2 * (Circle.exp (w p.1))⁻¹)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let w : C(Circle, ℝ) := ⟨fun z => ω (1, z), by fun_prop⟩
    have hiso : AreIsotopic (Homeomorph.refl Torus) (shear w) := ⟨{
        toFun := fun q => (q.1, (q.2.1, q.2.2 * Circle.exp ((q.1 : ℝ) * w q.2.1)))
        invFun := fun q => (q.1, (q.2.1, q.2.2 * (Circle.exp ((q.1 : ℝ) * w q.2.1))⁻¹))
        left_inv := fun q => by simp
        right_inv := fun q => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun _ => rfl, fun x => by simp,
          fun x => by simp [shear]⟩
    have himg : {p : Torus | p.2 = u p.1} = shear w '' range (torusCurve m 1) := by
      ext ⟨x, y⟩
      simp [shear, w, torusCurve, hω, eq_comm]
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    rw [himg] at ht ⊢
    rw [(connectedComponentIn_subset _ t).antisymm
      (((isPreconnected_range (torusCurve m 1).continuous).image _
        (shear w).continuous.continuousOn).subset_connectedComponentIn ht subset_rfl)]
    refine Slope.IsRepresentedBy.image ?_ hiso
    have hcop : IsCoprime m 1 := isCoprime_one_right
    refine ⟨isNontrivialSimpleClosedCurve_range_torusCurve hcop, ?_⟩
    show Slope.ofCoprime m 1 hcop =
      Slope.ofCoprime (m : ℚ).num (m : ℚ).den (Rat.isCoprime_num_den _)
    congr 1

end Canon.StateSurface

end
