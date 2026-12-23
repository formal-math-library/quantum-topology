import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Stabilisation
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureInsertion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Extended
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgeryMove

/-!
# When a closed braid presents a homology sphere

A braid with numbers at the positions presents a homology sphere exactly when the numbers are
constant on the components of the closure and the matrix of these numbers and of the linking
numbers is unimodular. A new strand that crosses no other closes to a round circle about the axis,
inside the rest of the closure, so with the number `±1` it is a blow-up and keeps the class.

## Main results

* `Canon.BraidGroup.exists_isClosureClass_iff`: the criterion.
* `Canon.BraidGroup.exists_isClosureClass_mul_iff`: commutators of pure braids keep it.
* `Canon.BraidGroup.isClosureClass_inclusion`: a split strand with the number `±1` keeps the class.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff commutatorElement

namespace Canon.BraidGroup

variable {n : ℕ} {β : BraidGroup n} {φ : Fin n → ℤ} {c : HomologySphereClass} {κ : Type*}
  {f : Fin n → κ}

/-- A function that a permutation keeps takes one value on each cycle. -/
private theorem apply_eq_of_sameCycle {σ : Equiv.Perm (Fin n)} {α : Sort*} {F : Fin n → α}
    (hF : ∀ p, F (σ p) = F p) {a b : Fin n} (h : σ.SameCycle a b) : F a = F b := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hF]
    exact ih ⟨i, by simp⟩

/-- The labels of the components tell the cycles apart. -/
theorem IsComponentLabelling.apply_eq_iff (h : IsComponentLabelling β f) (a b : Fin n) :
    f a = f b ↔ (toPerm β).SameCycle a b :=
  ⟨fun e => (h.mem_iff ((toPerm β).SameCycle a) (fun _ => Equiv.Perm.sameCycle_apply_right)
    a b e).1 (.refl _ a), apply_eq_of_sameCycle h.apply_toPerm⟩

/-- Labels of the components agree with the numbering of a closed link. -/
private theorem exists_componentEquiv {v : BraidWord n} (hf : IsComponentLabelling (ofWord v) f)
    (hs : Surjective f) :
    ∃ e : Fin v.closedLink.numComponents ≃ κ, ∀ p, e (v.componentAt p) = f p := by
  let r := surjInv v.componentAt_surjective
  have hr : ∀ p, f (r (v.componentAt p)) = f p := fun p => (hf.apply_eq_iff _ _).2
    ((v.componentAt_eq_iff _ _).1 (surjInv_eq v.componentAt_surjective _))
  refine ⟨Equiv.ofBijective (f ∘ r) ⟨fun i j hij => ?_, fun k => ?_⟩, hr⟩
  · have := (v.componentAt_eq_iff _ _).2 ((hf.apply_eq_iff _ _).1 hij)
    rwa [surjInv_eq v.componentAt_surjective, surjInv_eq v.componentAt_surjective] at this
  · obtain ⟨p, rfl⟩ := hs k
    exact ⟨_, hr p⟩

/-- The crossings between two labels count twice the linking number of their components. -/
private theorem crossingCount_eq_linkingNumber {v : BraidWord n}
    {e : Fin v.closedLink.numComponents ≃ κ} (he : ∀ p, e (v.componentAt p) = f p)
    {i j : Fin v.closedLink.numComponents} (hij : i ≠ j) :
    crossingCount (ofWord v) f s(e i, e j) = 2 * v.closedLink.linkingNumber hij := by
  obtain ⟨hg, hl⟩ := v.exists_isLabelledClosure_closedLink
  rw [← show ⇑e ∘ v.componentAt = f from funext he]
  refine (crossingCount_comp (ofWord v) v.componentAt e.injective s(i, j)).trans ?_
  exact (hl.crossingCount_eq hij).trans (congrArg _ (dif_neg hij))

/-- A framed link with unimodular linking matrix presents an oriented homology sphere. -/
private theorem exists_orientedHomologySphere (F : SpatialFramedLink)
    (h : IsUnit F.linkingMatrix.det) :
    ∃ M : OrientedHomologySphere, F.IsSurgeryPresentation M.orientation := by
  obtain ⟨τ, hτ⟩ := F.exists_hasTubeFramings
  obtain ⟨M, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  exact ⟨⟨M, F.isIntegralHomologySphere_of_isUnit_det hτ g h⟩, F,
    SpatialFramedLink.isIsotopicUnoriented_refl F, τ, ψ, σ, hτ, g⟩

/-- A braid with numbers at the positions presents a homology sphere exactly when the matrix with
the numbers on the diagonal and half the counts of crossings off it is unimodular. -/
theorem exists_isClosureClass_iff [Fintype κ] [DecidableEq κ] (hf : IsComponentLabelling β f)
    (hs : Surjective f) {A : Matrix κ κ ℤ} (hd : ∀ p, A (f p) (f p) = φ p)
    (ho : ∀ j k, j ≠ k → 2 * A j k = crossingCount β f s(j, k)) :
    (∃ c, IsClosureClass β φ c) ↔ IsUnit A.det := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨e, he⟩ := exists_componentEquiv hf hs
  obtain ⟨hg, hl⟩ := v.exists_isLabelledClosure_closedLink
  have key : ∀ (w : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hw : ∀ i, IsFraming (v.closedLink.curve i) (w i)),
      (∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, w, hw⟩ (v.componentAt p) = φ p)
        → SpatialFramedLink.linkingMatrix ⟨v.closedLink, w, hw⟩ = A.submatrix e e := by
    intro w hw hn
    ext i j
    rw [Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij
      obtain ⟨p, rfl⟩ := v.componentAt_surjective i
      rw [he, hd, ← hn p]
      exact dif_pos rfl
    · exact (dif_neg hij).trans (mul_left_cancel₀ two_ne_zero
        ((ho _ _ (e.injective.ne hij)).trans (crossingCount_eq_linkingNumber he hij))).symm
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨w, hw, M, hn, hM, -⟩ := h.exists_closedLink rfl
    have := ClosedOrientedManifold.IsPresentedBy.isUnit_det
      (M := M.toClosedOrientedManifold) ⟨_, hM, .refl _⟩ M.isIntegralHomologySphere
    rwa [key w hw hn, Matrix.det_submatrix_equiv_self] at this
  · intro hA
    obtain ⟨w, hw, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply v.closedLink
      fun i => A (e i) (e i)
    have hn' : ∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, w, hw⟩ (v.componentAt p) =
        φ p := fun p => by rw [hn, he, hd]
    obtain ⟨M, hM⟩ := exists_orientedHomologySphere ⟨v.closedLink, w, hw⟩
      (by rwa [key w hw hn', Matrix.det_submatrix_equiv_self])
    exact ⟨M.toClass, v.closedLink, _, _, w, hw, v.componentAt, M, hl, hn', hM, rfl⟩

/-- A commutator of pure braids does not change whether a braid with numbers presents a homology
sphere. -/
theorem exists_isClosureClass_mul_iff {g : BraidGroup n}
    (hg : g ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) :
    (∃ c, IsClosureClass (β * g) φ c) ↔ ∃ c, IsClosureClass β φ c := by
  have key : ∀ {γ q : BraidGroup n}, q ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ →
      (∃ c, IsClosureClass γ φ c) → ∃ c, IsClosureClass (γ * q) φ c := by
    rintro γ q hq ⟨c, h⟩
    obtain ⟨u, hu⟩ := ofWord_surjective γ
    obtain ⟨v, hv⟩ := ofWord_surjective (γ * q)
    obtain ⟨a, ha, M, hφ, -, -⟩ := h.exists_closedLink hu
    obtain ⟨-, -, N, -, -, hN, -⟩ := h.exists_mul_commutator hq hu hv ha hφ
    exact ⟨_, hN⟩
  refine ⟨fun h => ?_, key hg⟩
  simpa [mul_assoc] using key (inv_mem hg) h

/-- Links matched by an isotopy, with the same framing numbers on matched components, are
isotopic framed links. -/
private theorem isIsotopic_of_isIsotopicMatching {L L' : Link}
    {w : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hw : ∀ i, IsFraming (L.curve i) (w i)}
    {w' : Fin L'.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hw' : ∀ i, IsFraming (L'.curve i) (w' i)} {α : Type*} {x : α → Fin L.numComponents}
    {y : α → Fin L'.numComponents} (h : L.IsIsotopicMatching L' x y) (hx : Surjective x)
    (hn : ∀ a, SpatialFramedLink.framingNumber ⟨L, w, hw⟩ (x a) =
      SpatialFramedLink.framingNumber ⟨L', w', hw'⟩ (y a)) :
    SpatialFramedLink.IsIsotopic ⟨L, w, hw⟩ ⟨L', w', hw'⟩ := by
  obtain ⟨e, ψ, k, hk, he⟩ := h
  refine ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨L, w, hw⟩)
    (G := ⟨L', w', hw'⟩) e ψ k hk fun i => ?_⟩
  obtain ⟨a, rfl⟩ := hx i
  rw [he, hn]

/-- A word with one strand more: the old strands as before, the new one at rest innermost. -/
private theorem exists_splitWord (v : BraidWord n) : ∃ u : BraidWord (n + 1),
    ofWord u = inclusion n.le_succ (ofWord v) ∧ u.length = v.length ∧
      (∀ (p : Fin n) (t : ℝ),
        (BraidWord.track u).point p.castSucc t = (BraidWord.track v).point p t) ∧
      ∀ t, (BraidWord.track u).point (Fin.last n) t = ((n : ℝ) + 1, 0) := by
  obtain _ | k := n
  · obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun l _ => l.1.elim0
    exact ⟨[], by simp [ofWord], rfl, fun p => p.elim0,
      fun t => by simp [BraidWord.track, BraidWord.strandX, BraidWord.strandY]⟩
  · refine ⟨v.addInnermost, v.ofWord_addInnermost, List.length_map _, fun p t => ?_,
      fun t => ?_⟩
    · simp [BraidWord.track, (BraidWord.strand_addInnermost v t).1 p]
    · simp [BraidWord.track, (BraidWord.strand_addInnermost v t).2]
      ring

/-- The circle of radius `exp (-(n + 1))` about the axis. -/
private def innerCircle (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  StrandSystem.sweep t ((n : ℝ) + 1, 0)

/-- The flat disc inside that circle. -/
private def innerDisc (n : ℕ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight !₂[Real.exp (-((n : ℝ) + 1)), 0, 0] +
    Complex.imCLM.smulRight !₂[0, Real.exp (-((n : ℝ) + 1)), 0]

private theorem innerDisc_apply (z : ℂ) : innerDisc n z =
    !₂[Real.exp (-((n : ℝ) + 1)) * z.re, Real.exp (-((n : ℝ) + 1)) * z.im, 0] := by
  ext j
  fin_cases j <;> simp [innerDisc, mul_comm]

private theorem range_innerCircle : range (innerCircle n) = innerDisc n '' sphere 0 1 := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
    · rw [innerDisc_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz1
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    rw [innerDisc_apply, innerCircle, StrandSystem.sweep,
      mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.cos_arg hz0,
      Complex.sin_arg, hz1, div_one, div_one]

/-- The components of a closed link stay outside the innermost circle and its disc. -/
private theorem curve_ne_innerDisc (v : BraidWord n) (i : Fin v.closedLink.numComponents) (t : ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : v.closedLink.curve i t ≠ innerDisc n z := by
  intro h
  set θ : ℝ := (v.closedSystem.turnCount (v.closedSystem.componentEquiv.symm i) : ℝ) * t
  set p := (v.closedSystem.componentEquiv.symm i).out
  have hX : (v.closedSystem.point p θ).1 ≤ n := (BraidWord.strand_mem_box v _ _).1.2
  have hc : v.closedLink.curve i t =
      StrandSystem.sweep θ (v.closedSystem.point p θ) := rfl
  rw [hc, innerDisc_apply] at h
  have hlt : Real.exp (-((n : ℝ) + 1)) < Real.exp (-(v.closedSystem.point p θ).1) :=
    Real.exp_lt_exp.2 (by linarith)
  have hr := Real.exp_pos (-((n : ℝ) + 1))
  generalize Real.exp (-((n : ℝ) + 1)) = r at h hlt hr
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2) h
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    rw [show z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp [StrandSystem.sweep, mul_pow, ← mul_add] at h0
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hsq)]

/-- Points on one cycle have the same period. -/
private theorem minimalPeriod_eq_of_sameCycle {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : σ.SameCycle a b) : minimalPeriod σ a = minimalPeriod σ b := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  rw [← Equiv.Perm.iterate_eq_pow,
    minimalPeriod_apply_iterate (σ.injective.mem_periodicPts a)]

/-- A word with a split strand closes to the closed link with a round circle inside. -/
private theorem exists_splitClosure (v : BraidWord n) :
    ∃ (u : BraidWord (n + 1)) (hc : v.closedLink.IsExtraCurve (innerCircle n)),
      ofWord u = inclusion n.le_succ (ofWord v) ∧
        (v.closedLink.snoc hc).IsIsotopicMatching u.closedLink
          (Fin.lastCases (Fin.last v.closedLink.numComponents)
            fun p => (v.componentAt p).castSucc) u.componentAt := by
  obtain ⟨u, hu, hlen, hp, hl⟩ := exists_splitWord v
  set P := v.closedSystem with hP
  set Q := u.closedSystem with hQ
  have hσ : ∀ p, Q.perm p.castSucc = (P.perm p).castSucc := by
    intro p
    show (toPerm (ofWord u))⁻¹ p.castSucc = ((toPerm (ofWord v))⁻¹ p).castSucc
    rw [hu, Equiv.Perm.inv_eq_iff_eq, toPerm_inclusion_castSucc, Equiv.Perm.coe_inv,
      Equiv.apply_symm_apply]
  have hlast : Q.perm (Fin.last n) = Fin.last n := by
    show (toPerm (ofWord u))⁻¹ (Fin.last n) = Fin.last n
    rw [hu, Equiv.Perm.inv_eq_iff_eq, toPerm_inclusion_last]
  have hz : ∀ (i : ℤ) (p : Fin n), (Q.perm ^ i) p.castSucc = ((P.perm ^ i) p).castSucc := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro p
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ, ih]
    | pred i ih =>
      intro p
      obtain ⟨q, rfl⟩ := P.perm.surjective p
      rw [← hσ, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, zpow_sub_one, zpow_sub_one,
        inv_mul_cancel_right, inv_mul_cancel_right, ih]
  have hzl : ∀ i : ℤ, (Q.perm ^ i) (Fin.last n) = Fin.last n := fun i =>
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hlast i
  have hQp : ∀ p t, Q.point p.castSucc t = P.point p t := fun p t => by
    show (BraidWord.track u).point ((Q.perm ^ ⌊t⌋) p.castSucc) _ = _
    rw [hz, hp, hlen]
    rfl
  have hQl : ∀ t, Q.point (Fin.last n) t = ((n : ℝ) + 1, 0) := fun t => by
    show (BraidWord.track u).point ((Q.perm ^ ⌊t⌋) (Fin.last n)) _ = _
    rw [hzl, hl]
  have hcyc : ∀ a b : Fin n, Q.perm.SameCycle a.castSucc b.castSucc ↔ P.perm.SameCycle a b :=
    fun a b => exists_congr fun i => by rw [hz, Fin.castSucc_inj]
  have hcl : ∀ x, Q.perm.SameCycle (Fin.last n) x → x = Fin.last n := fun x ⟨i, hi⟩ => by
    rw [← hi, hzl]
  -- the circle is the component of the new strand
  have hc : v.closedLink.IsExtraCurve (innerCircle n) := by
    have hcurve : Q.sweptCurve (Quotient.mk _ (Fin.last n)) = innerCircle n := by
      funext t
      have hout : (Quotient.mk _ (Fin.last n) : Q.Component).out = Fin.last n :=
        hcl _ (Quotient.exact (Quotient.out_eq (Quotient.mk _ (Fin.last n) : Q.Component))).symm
      rw [StrandSystem.sweptCurve, StrandSystem.turnCount, hout,
        minimalPeriod_eq_one_iff_isFixedPt.2 hlast, Nat.cast_one, one_mul, hQl, innerCircle]
    refine ⟨hcurve ▸ Q.contDiff_sweptCurve _, hcurve ▸ Q.sweptCurve_periodic _,
      fun t => hcurve ▸ Q.deriv_sweptCurve_ne_zero _ t, fun s t h => ?_, fun k s t h => ?_⟩
    · rw [← hcurve] at h
      exact (Q.sweptCurve_eq h).2
    · obtain ⟨z, hz', e⟩ := range_innerCircle.subset (mem_range_self (f := innerCircle n) s)
      exact curve_ne_innerDisc v k t (z := z) (le_of_eq (by simpa using hz')) (by rw [e, h])
  refine ⟨u, hc, hu, ?_⟩
  let g₀ : Fin (v.closedLink.numComponents + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) fun i => (P.componentEquiv.symm i).out.castSucc
  let g : Fin (v.closedLink.numComponents + 1) → Q.Component := fun i => Quotient.mk _ (g₀ i)
  have hgp : ∀ p, g (v.componentAt p).castSucc = Quotient.mk _ p.castSucc := fun p => by
    refine Quotient.sound ?_
    show Q.perm.SameCycle (g₀ _) _
    rw [show g₀ (v.componentAt p).castSucc = _ from Fin.lastCases_castSucc _, hcyc]
    show P.perm.SameCycle (P.componentEquiv.symm (P.componentEquiv _)).out p
    rw [Equiv.symm_apply_apply]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk _ p : P.Component))
  have hgl : g (Fin.last _) = Quotient.mk _ (Fin.last n) :=
    congrArg (Quotient.mk _) Fin.lastCases_last
  have hg : Bijective g := by
    refine ⟨fun i j hij => ?_, fun d => ?_⟩
    · have h : Q.perm.SameCycle (g₀ i) (g₀ j) := Quotient.exact hij
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp only [g₀, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      · rfl
      · exact absurd (hcl _ h) (Fin.castSucc_ne_last _)
      · exact absurd (hcl _ h.symm) (Fin.castSucc_ne_last _)
      · rename_i i j
        refine congrArg Fin.castSucc (P.componentEquiv.symm.injective ?_)
        rw [← Quotient.out_eq (P.componentEquiv.symm i),
          ← Quotient.out_eq (P.componentEquiv.symm j)]
        exact Quotient.sound ((hcyc _ _).1 h)
    · induction d using Quotient.inductionOn with
      | h x =>
        induction x using Fin.lastCases with
        | last => exact ⟨_, hgl⟩
        | cast p => exact ⟨_, hgp p⟩
  let e : Q.Component ≃ Fin (v.closedLink.numComponents + 1) := (Equiv.ofBijective g hg).symm
  have hm := Q.isIsotopicMatching_toLink (L := v.closedLink.snoc hc) e (fun d => g₀ (e d))
    (fun d => Quotient.exact
      ((Quotient.out_eq d).trans ((Equiv.ofBijective g hg).apply_symm_apply d).symm))
    fun d t => by
      have hturn : Q.turnCount d = minimalPeriod Q.perm (g₀ (e d)) :=
        minimalPeriod_eq_of_sameCycle (Quotient.exact
          ((Quotient.out_eq d).trans ((Equiv.ofBijective g hg).apply_symm_apply d).symm))
      rw [hturn]
      generalize e d = i
      induction i using Fin.lastCases with
      | last =>
        simp only [g₀, Fin.lastCases_last, hQl, minimalPeriod_eq_one_iff_isFixedPt.2 hlast,
          Nat.cast_one, one_mul]
        exact congrFun (Fin.snoc_last (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) ..) t
      | cast i =>
        simp only [g₀, Fin.lastCases_castSucc]
        have hper : minimalPeriod Q.perm (P.componentEquiv.symm i).out.castSucc =
            P.turnCount (P.componentEquiv.symm i) := by
          refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
          simp only [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
          rw [← zpow_natCast, hz, Fin.castSucc_inj, zpow_natCast]
        rw [hper, hQp]
        exact congrFun (Fin.snoc_castSucc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) ..) t
  have key : (Fin.lastCases (motive := fun _ => Fin (v.closedLink.numComponents + 1))
      (Fin.last _) fun p => (v.componentAt p).castSucc) =
        fun x : Fin (n + 1) => e (Quotient.mk _ x) := by
    funext x
    symm
    induction x using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      exact (Equiv.symm_apply_eq _).2 hgl.symm
    | cast p =>
      rw [Fin.lastCases_castSucc]
      exact (Equiv.symm_apply_eq _).2 (hgp p).symm
  show (v.closedLink.snoc hc).IsIsotopicMatching Q.toLink _ Q.componentOf
  erw [key]
  exact hm.comp fun x : Fin (n + 1) => (Quotient.mk _ x : Q.Component)

/-- A framed link that, up to homeomorphism, presents the same manifold as one presenting a
homology sphere presents a homology sphere of the same class. -/
theorem exists_toClass_eq {F G : SpatialFramedLink} {M : OrientedHomologySphere}
    (hM : F.IsSurgeryPresentation M.orientation)
    (h : ∀ X : ClosedOrientedManifold 3, F.IsSurgeryPresentation M.orientation →
      G.IsSurgeryPresentation X.orientation →
      AreOrientedHomeomorphic M.orientation X.orientation) :
    ∃ N : OrientedHomologySphere,
      G.IsSurgeryPresentation N.orientation ∧ N.toClass = M.toClass := by
  obtain ⟨X, hX⟩ := G.exists_isSurgeryPresentation
  obtain ⟨N, hN⟩ := exists_orientedHomologySphere G
    (ClosedOrientedManifold.IsPresentedBy.isUnit_det
    (M := M.toClosedOrientedManifold) ⟨X, hX, (h X hM hX).symm⟩ M.isIntegralHomologySphere)
  exact ⟨N, hN, Quot.sound
    ((hN.areOrientedHomeomorphic hX).trans (h X hM hX).symm)⟩

/-- A split strand with the number `±1` keeps the class. -/
theorem isClosureClass_inclusion {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsClosureClass (inclusion n.le_succ β) (Fin.snoc φ ε) c ↔ IsClosureClass β φ c := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨u, hc, hu, hm⟩ := exists_splitClosure v
  rw [← hu]
  set x : Fin (n + 1) → Fin (v.closedLink.snoc hc).numComponents :=
    Fin.lastCases (Fin.last v.closedLink.numComponents) fun p => (v.componentAt p).castSucc
  have hxl : x (Fin.last n) = Fin.last v.closedLink.numComponents := Fin.lastCases_last
  have hxp : ∀ p, x (Fin.castSucc p) = (v.componentAt p).castSucc := fun p =>
    Fin.lastCases_castSucc p
  have hx : Surjective x := fun i => by
    induction i using Fin.lastCases with
    | last => exact ⟨Fin.last n, hxl⟩
    | cast i =>
      obtain ⟨p, rfl⟩ := v.componentAt_surjective i
      exact ⟨p.castSucc, hxp p⟩
  -- framings on the closed link and on the one with the circle
  have key : ∀ a : Fin v.closedLink.numComponents → ℤ, (∀ p, a (v.componentAt p) = φ p) →
      ∃ A B : SpatialFramedLink, A.IsBlowUp B ∧
        (∀ (w : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
          (hw : ∀ i, IsFraming (v.closedLink.curve i) (w i)),
          (∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, w, hw⟩ (v.componentAt p) = φ p)
            → A.IsIsotopic ⟨v.closedLink, w, hw⟩) ∧
        ∀ (w : Fin u.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
          (hw : ∀ i, IsFraming (u.closedLink.curve i) (w i)),
          (∀ p, SpatialFramedLink.framingNumber ⟨u.closedLink, w, hw⟩ (u.componentAt p) =
            Fin.snoc (α := fun _ => ℤ) φ ε p) → B.IsIsotopic ⟨u.closedLink, w, hw⟩ := by
    intro a ha
    obtain ⟨ξ, hξ, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (v.closedLink.snoc hc)
      (Fin.snoc (α := fun _ => ℤ) a ε)
    have hcur : ∀ k, (v.closedLink.snoc hc).curve k.castSucc = v.closedLink.curve k := fun k =>
      Fin.snoc_castSucc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) ..
    have hξ' : ∀ k, IsFraming (v.closedLink.curve k) (ξ k.castSucc) := fun k =>
      hcur k ▸ hξ k.castSucc
    set B : SpatialFramedLink := ⟨v.closedLink.snoc hc, ξ, hξ⟩
    set A : SpatialFramedLink := ⟨v.closedLink, fun k => ξ k.castSucc, hξ'⟩
    have hAn : ∀ k, A.framingNumber k = a k := fun k => by
      refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking A k ?_
      have := SpatialFramedLink.hasPushOffLinking_framingNumber B k.castSucc
      rwa [hcur, show B.framingNumber k.castSucc = a k from (hn _).trans (Fin.snoc_castSucc ..)]
        at this
    have hblow : A.IsBlowUp B := by
      refine SpatialFramedLink.isBlowUp_of_disc finSuccEquivLast.symm (fun k => ?_)
        (innerDisc n).contDiff (fun z _ => ?_) ?_ ?_
        (fun z hz k t => curve_ne_innerDisc v k t hz) ?_
      · erw [finSuccEquivLast_symm_some]
        exact ⟨hcur k, rfl⟩
      · rw [(innerDisc n).fderiv]
        intro a b h
        simp [innerDisc_apply, Real.exp_ne_zero] at h
        exact Complex.ext h.1 h.2
      · intro a _ b _ h
        simp [innerDisc_apply, Real.exp_ne_zero] at h
        exact Complex.ext h.1 h.2
      · erw [finSuccEquivLast_symm_none,
          show B.curve (Fin.last _) = innerCircle n from
            Fin.snoc_last (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) ..]
        exact range_innerCircle
      · erw [finSuccEquivLast_symm_none,
          show B.framingNumber (Fin.last _) = ε from (hn _).trans (Fin.snoc_last ..)]
        exact hε
    refine ⟨A, B, hblow, fun w hw hw' => isIsotopic_of_isIsotopicMatching
      (Link.isIsotopicMatching_refl _ v.componentAt) v.componentAt_surjective fun p => ?_,
      fun w hw hw' => isIsotopic_of_isIsotopicMatching hm hx fun p => ?_⟩
    · rw [hw', ← ha p]
      exact hAn _
    · rw [hw']
      refine (hn _).trans ?_
      induction p using Fin.lastCases <;> simp [hxl, hxp, ha]
  constructor
  · intro h
    obtain ⟨w, hw, M, hφ, hM, rfl⟩ := h.exists_closedLink rfl
    obtain ⟨e, -, -, -, he⟩ := hm
    obtain ⟨A, B, hblow, hA, hB⟩ := key
      (fun i => SpatialFramedLink.framingNumber ⟨u.closedLink, w, hw⟩ (e i.castSucc))
      fun p => by
        have := he p.castSucc
        rw [hxp] at this
        rw [this, hφ, Fin.snoc_castSucc]
    have hM' := hM.of_isIsotopicUnoriented (hB w hw hφ).isIsotopicUnoriented
    obtain ⟨N, hN, hNc⟩ := exists_toClass_eq (G := A) hM' fun X hM hX =>
      (hblow.areOrientedHomeomorphic hX hM).symm
    obtain ⟨w', hw', hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply v.closedLink
      fun i => SpatialFramedLink.framingNumber ⟨u.closedLink, w, hw⟩ (e i.castSucc)
    have hφ' : ∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, w', hw'⟩ (v.componentAt p) =
        φ p := fun p => by
      have := he p.castSucc
      rw [hxp] at this
      rw [hn, this, hφ, Fin.snoc_castSucc]
    obtain ⟨hg, hl⟩ := v.exists_isLabelledClosure_closedLink
    exact ⟨v.closedLink, _, _, w', hw', v.componentAt, N, hl, hφ',
      hN.of_isIsotopicUnoriented (hA w' hw' hφ').symm.isIsotopicUnoriented, hNc⟩
  · intro h
    obtain ⟨w, hw, M, hφ, hM, rfl⟩ := h.exists_closedLink rfl
    obtain ⟨A, B, hblow, hA, hB⟩ := key _ hφ
    obtain ⟨N, hN, hNc⟩ := exists_toClass_eq (G := B)
      (hM.of_isIsotopicUnoriented (hA w hw hφ).isIsotopicUnoriented) fun X hM hX =>
      hblow.areOrientedHomeomorphic hM hX
    obtain ⟨e, -, -, -, he⟩ := hm
    obtain ⟨w', hw', hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply u.closedLink fun j =>
      Fin.snoc (α := fun _ => ℤ) (SpatialFramedLink.framingNumber ⟨v.closedLink, w, hw⟩) ε
        (e.symm j)
    have hφ' : ∀ p, SpatialFramedLink.framingNumber ⟨u.closedLink, w', hw'⟩ (u.componentAt p) =
        Fin.snoc (α := fun _ => ℤ) φ ε p := fun p => by
      rw [hn, ← he, e.symm_apply_apply]
      induction p using Fin.lastCases <;> simp [hxl, hxp, hφ]
    obtain ⟨hg, hl⟩ := u.exists_isLabelledClosure_closedLink
    exact ⟨u.closedLink, _, _, w', hw', u.componentAt, N, hl, hφ',
      hN.of_isIsotopicUnoriented (hB w' hw' hφ').symm.isIsotopicUnoriented, hNc⟩

/-- A split strand with the number `±1` keeps the basis element. -/
theorem closureClass_inclusion (β : BraidGroup n) (φ : Fin n → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    closureClass (inclusion n.le_succ β) (Fin.snoc φ ε) = closureClass β φ :=
  closureClass_congr fun _ => isClosureClass_inclusion hε

end Canon.BraidGroup

end
