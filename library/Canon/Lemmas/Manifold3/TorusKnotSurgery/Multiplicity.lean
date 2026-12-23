/-
The three exceptional fibres of a surgery on a torus knot.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Fibration
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SphereTubes

/-!
# The exceptional fibres of a surgery on a torus knot

For a surgery on `T(p, q)` with coefficient `m / Q` in the invariant tube, `m ≠ 0`, the projection
of the surgered manifold onto the sphere has charts of multiplicity `|q|` and `|p|` at the images
of the two axes, of multiplicity `|m|` at the image of the knot, and of multiplicity `1` at every
other point.

## Main result

* `Manifold3.TorusKnotSurgery.exists_projCharts`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot Manifold3.WeightedAction

noncomputable section

namespace Manifold3.TorusKnotSurgery

variable {p q : ℤ}

/-- The point `(1, 0)` of the sphere. -/
def axisSnd : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ofCoord 1 0 (by simp)

/-- The point `(0, 1)` of the sphere. -/
def axisFst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ofCoord 0 1 (by simp)

/-- The first coordinate of `(0, 1)`. -/
@[simp] theorem fstCoord_axisFst : fstCoord axisFst = 0 := fstCoord_ofCoord ..

/-- The second coordinate of `(0, 1)`. -/
@[simp] theorem sndCoord_axisFst : sndCoord axisFst = 1 := sndCoord_ofCoord ..

/-- The first coordinate of `(1, 0)`. -/
@[simp] theorem fstCoord_axisSnd : fstCoord axisSnd = 1 := fstCoord_ofCoord ..

/-- The second coordinate of `(1, 0)`. -/
@[simp] theorem sndCoord_axisSnd : sndCoord axisSnd = 0 := sndCoord_ofCoord ..

/-- The centre of the tube around the circle `u = 0`. -/
theorem rayPoint_zero_one : rayPoint 0 1 = axisFst := by
  refine ext_coord ?_ ?_
  · rw [fstCoord_axisFst, rayPoint, fstCoord_ofCoord, zero_div]
  · rw [sndCoord_axisFst, rayPoint, sndCoord_ofCoord, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_one, Complex.ofReal_one, div_one, Circle.coe_one]

/-- The exchange of coordinates exchanges the two axis points. -/
theorem swapCoord_axisFst : swapCoord axisFst = axisSnd := by
  refine ext_coord ?_ ?_
  · rw [fstCoord_axisSnd, ← sndCoord_axisFst]
    exact fstCoord_ofCoord (sndCoord axisFst) (fstCoord axisFst)
      (by rw [add_comm, norm_sq_add_norm_sq])
  · rw [sndCoord_axisSnd, ← fstCoord_axisFst]
    exact sndCoord_ofCoord (sndCoord axisFst) (fstCoord axisFst)
      (by rw [add_comm, norm_sq_add_norm_sq])

/-- A point of the circle `u = 0` lies on the orbit of `(0, 1)`. -/
theorem orbitMap_eq_axisFst (hpq : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hu : fstCoord y = 0) :
    orbitMap q p y = orbitMap q p axisFst := by
  refine (orbitMap_eq_iff (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm hq hp).2 ?_
  have hv : ‖sndCoord y‖ = 1 := by
    have := norm_sq_add_norm_sq y
    rw [hu, norm_zero] at this
    nlinarith [norm_nonneg (sndCoord y)]
  obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = sndCoord y := ⟨⟨_, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩
  obtain ⟨θ, hθ⟩ := exists_zpow_eq hp c⁻¹
  refine ⟨θ, by rw [fstCoord_axisFst, hu, mul_zero], ?_⟩
  rw [sndCoord_axisFst, hθ, Circle.coe_inv, hc]
  exact (inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hv]; norm_num))).symm

/-- A point of the circle `v = 0` lies on the orbit of `(1, 0)`. -/
theorem orbitMap_eq_axisSnd (hpq : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hv : sndCoord y = 0) :
    orbitMap q p y = orbitMap q p axisSnd := by
  refine (orbitMap_eq_iff (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm hq hp).2 ?_
  have hu : ‖fstCoord y‖ = 1 := by
    have := norm_sq_add_norm_sq y
    rw [hv, norm_zero] at this
    nlinarith [norm_nonneg (fstCoord y)]
  obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = fstCoord y := ⟨⟨_, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
  obtain ⟨θ, hθ⟩ := exists_zpow_eq hq c⁻¹
  refine ⟨θ, ?_, by rw [sndCoord_axisSnd, hv, mul_zero]⟩
  rw [fstCoord_axisSnd, hθ, Circle.coe_inv, hc]
  exact (inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hu]; norm_num))).symm

/-- The two axis points lie on different orbits. -/
theorem orbitMap_axisSnd_ne_axisFst (hpq : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0) :
    orbitMap q p axisSnd ≠ orbitMap q p axisFst := by
  intro hEq
  obtain ⟨θ, h₁, -⟩ :=
    (orbitMap_eq_iff (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm hq hp).1 hEq
  rw [fstCoord_axisFst, fstCoord_axisSnd, mul_one] at h₁
  exact Circle.coe_ne_zero _ h₁.symm

/-- Both coordinates of a point of the torus knot are non-zero, so that the axes avoid it. -/
theorem coord_ne_zero_of_notMem (hpq : Int.gcd p q = 1)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ (torusKnot p q hpq).complement) : fstCoord y ≠ 0 ∧ sndCoord y ≠ 0 := by
  rw [Link.mem_complement] at hy
  push Not at hy
  obtain ⟨i, t, rfl⟩ := hy
  rw [Subsingleton.elim i 0, ← (TorusKnotTube.tube p q hpq 0).core 0 t, (coord_tube hpq t 0).1,
    (coord_tube hpq t 0).2]
  simp [TorusKnotTube.bend_zero, zpow_ne_zero, Complex.exp_ne_zero]

variable {hpq : Int.gcd p q = 1} {M : Type*} [TopologicalSpace M]

/-- A tube of the sphere avoiding the knot, carried into the surgered manifold. -/
theorem isTube_transfer {S₀ : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {S : SeifertFibration M} {e : (torusKnot p q hpq).complement → M}
    (he : Topology.IsOpenEmbedding e)
    (hrel : ∀ y y', S.fibres.r (e y) (e y') ↔ S₀.fibres.r y y')
    (hsat : ∀ y x, S.fibres.r (e y) x → x ∈ range e) {k : ℤ} {n : ℕ}
    {φ : ℂ × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hφ : S₀.IsTube k n φ)
    (hmem : ∀ a, φ a ∈ (torusKnot p q hpq).complement) :
    S.IsTube k n fun a => e ⟨φ a, hmem a⟩ := by
  refine ⟨he.comp ?_, hφ.isCoprime, hφ.ne_zero, fun a x => ?_⟩
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hφ.isOpenEmbedding.continuous.subtype_mk _)
      (fun a b hab => hφ.isOpenEmbedding.injective (congrArg Subtype.val hab)) fun V hV => ?_
    have : (fun a => (⟨φ a, hmem a⟩ : (torusKnot p q hpq).complement)) '' V =
        Subtype.val ⁻¹' (φ '' V) := by
      ext y
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, congrArg Subtype.val h⟩,
        fun ⟨a, ha, h⟩ => ⟨a, ha, Subtype.ext h⟩⟩
    rw [this]
    exact (hφ.isOpenEmbedding.isOpenMap V hV).preimage continuous_subtype_val
  · constructor
    · intro hx
      obtain ⟨y, rfl⟩ := hsat _ _ hx
      obtain ⟨θ, hθ⟩ := (hφ.rel_iff a y).1 ((hrel _ _).1 hx)
      exact ⟨θ, congrArg e (Subtype.ext hθ)⟩
    · rintro ⟨θ, rfl⟩
      exact (hrel _ _).2 ((hφ.rel_iff a _).2 ⟨θ, rfl⟩)

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : (torusKnot p q hpq).complement → M} {h : ℝ × ℂ → M} {m Q r s : ℤ}

/-- The new core is the centre of a tube of multiplicity `|m|`. -/
theorem exists_isTube_core (he : Topology.IsOpenEmbedding e)
    (hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h)
    (hbh : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) h x))
    (hcov : range e ∪ range h = univ) (hdet : s * m - Q * r = 1) (hg : IsGlued e h m Q r s)
    (hp : p ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0)
    {Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hΨ : IsFibreMap e h Ψ)
    {S : SeifertFibration M} (hS : ∀ x y, S.fibres.r x y ↔ Ψ x = Ψ y) :
    ∃ (k : ℤ) (φ : ℂ × Circle → M), S.IsTube k m.natAbs φ ∧ Ψ (φ (0, 1)) = discValue hpq 0 := by
  obtain ⟨g, hgo, hgh⟩ := exists_coreMap he hhs hbh hdet hg
  obtain ⟨k, hk, hkx⟩ := exists_nat_tubeAct (a := -r) (b := m) ⟨Q, s, by linarith⟩
  have hval := hΨ.apply_coreMap hg hp hq hgh
  have hinj := discValue_injective hpq hp hq
  have hrel : ∀ c c' : ℂ × Circle, Ψ (g c) = Ψ (g c') ↔
      ∃ θ, c' = tubeAct k m.natAbs θ c := by
    rintro ⟨w, a⟩ ⟨w', a'⟩
    rw [← hkx, hval, hval, hinj.eq_iff, discCoord_eq_iff hdet hm]
  refine ⟨k, g, ⟨hgo, hk, Int.natAbs_ne_zero.2 hm, fun c x => ?_⟩, ?_⟩
  · rw [hS]
    constructor
    · intro hx
      obtain ⟨c', rfl⟩ : ∃ c', g c' = x := by
        rcases eq_univ_iff_forall.1 hcov x with ⟨y, rfl⟩ | ⟨x', rfl⟩
        · rw [hΨ.1, hval c.1 c.2] at hx
          obtain ⟨t, ht⟩ := exists_tube_eq_of_orbitMap_eq hpq hp hq hx.symm
          obtain ⟨x', hx', -⟩ := SurgeryData.exists_apply_eq
            (T := TorusKnotTube.tube p q hpq 0) (h := fun _ => h) (p := fun _ => m)
            (q := fun _ => Q) (r := fun _ => r) (s := fun _ => s) (fun _ => hdet) hg.family 0 y ht
          exact ⟨(x'.2, Circle.exp x'.1), by rw [hgh, hx']⟩
        · exact ⟨(x'.2, Circle.exp x'.1), hgh _ _⟩
      obtain ⟨θ, hθ⟩ := (hrel c c').1 hx
      exact ⟨θ, by rw [hθ]⟩
    · rintro ⟨θ, rfl⟩
      exact (hrel _ _).2 ⟨θ, rfl⟩
  · rw [hval]
    simp

/-- **The exceptional fibres.** For `m ≠ 0` the surgered manifold projects onto the sphere with a
chart at every point, of multiplicity `|q|`, `|p|` and `|m|` at three points and `1` elsewhere. -/
theorem exists_projCharts [CompactSpace M] (oM : Manifold.Orientation (𝓡 3) M)
    (he : Topology.IsOpenEmbedding e) (hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h)
    (hbh : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) h x))
    (hcov : range e ∪ range h = univ) (hdet : s * m - Q * r = 1) (hg : IsGlued e h m Q r s)
    (hp : p ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0) :
    ∃ (Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Continuous Ψ ∧ Function.Surjective Ψ ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      IsProjChart Ψ a q.natAbs ∧ IsProjChart Ψ b p.natAbs ∧ IsProjChart Ψ c m.natAbs ∧
      ∀ x, x ≠ a → x ≠ b → x ≠ c → IsProjChart Ψ x 1 := by
  obtain ⟨Ψ, hΨ, hΨc, hΨs⟩ := exists_fibreMap he hhs hbh hcov hdet hg hp hq
  obtain ⟨S, hSker, -⟩ :=
    exists_seifertFibration_of_fibreMap he hhs hbh hcov hdet hg hp hq hm oM hΨ hΨc hΨs
  have hS : ∀ x y, S.fibres.r x y ↔ Ψ x = Ψ y := fun x y => by rw [hSker]; rfl
  let φ₀ : Quotient S.fibres → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Quotient.lift Ψ fun x y hxy => (hS x y).1 hxy
  have hφ₀ : Function.Bijective φ₀ :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y hxy => Quotient.sound ((hS x y).2 hxy),
      fun P => let ⟨x, hx⟩ := hΨs P; ⟨Quotient.mk _ x, hx⟩⟩
  let β : Quotient S.fibres ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ₀ hφ₀) (hΨc.quotient_lift _)
  have hchart : ∀ {k : ℤ} {n : ℕ} {φ : ℂ × Circle → M} {P}, S.IsTube k n φ →
      Ψ (φ (0, 1)) = P → IsProjChart Ψ P n := fun hφ hP => hP ▸ hφ.exists_isProjChart β
  -- the action on the sphere
  have hab : IsCoprime q p := (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm
  obtain ⟨S₀, hS₀⟩ := exists_seifertFibration_sphere hab hq hp
  have hS₀' : ∀ x y, S₀.fibres.r x y ↔ IsOrbit q p x y := hS₀
  have horb : ∀ x y, S₀.fibres.r x y ↔ orbitMap q p x = orbitMap q p y := fun x y =>
    (hS₀' x y).trans (orbitMap_eq_iff hab hq hp).symm
  have hrel : ∀ y y', S.fibres.r (e y) (e y') ↔ S₀.fibres.r y y' := fun y y' => by
    rw [hS, hΨ.1, hΨ.1, horb]
  have hcore : ∀ x, x ∉ range e → Ψ x = discValue hpq 0 := fun x hx => by
    obtain ⟨⟨t, w⟩, rfl⟩ := (eq_univ_iff_forall.1 hcov x).resolve_left hx
    rcases eq_or_ne w 0 with rfl | hw
    · exact hΨ.2 t
    · obtain ⟨y, t₁, w₁, hey, -⟩ := SurgeryData.exists_tube_eq
        (T := TorusKnotTube.tube p q hpq 0) (h := fun _ => h) (p := fun _ => m) (q := fun _ => Q)
        (r := fun _ => r) (s := fun _ => s) hg.family 0 (x := (t, w)) hw
      exact absurd ⟨y, hey.symm⟩ hx
  have hsat : ∀ y x, S.fibres.r (e y) x → x ∈ range e := fun y x hx => by
    by_contra hxe
    rw [hS, hΨ.1, hcore x hxe, orbitMap_eq_discValue_zero_iff hpq hp hq] at hx
    exact hx y.2
  set K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ((torusKnot p q hpq).complement : Set _)ᶜ
  have hK : IsClosed K := (torusKnot p q hpq).complement.isOpen.isClosed_compl
  have hKsat : ∀ a ∈ K, ∀ b, S₀.fibres.r a b → b ∈ K := fun a ha b hb =>
    (orbitMap_eq_discValue_zero_iff hpq hp hq b).1 (((horb a b).1 hb).symm.trans
      ((orbitMap_eq_discValue_zero_iff hpq hp hq a).2 ha))
  -- a chart at the image of a point off the knot that is the centre of a tube
  have hoff : ∀ {k : ℤ} {n : ℕ} {φ : ℂ × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      S₀.IsTube k n φ → φ (0, 1) ∈ (torusKnot p q hpq).complement →
      IsProjChart Ψ (orbitMap q p (φ (0, 1))) n := by
    intro k n φ hφ h0
    obtain ⟨ψ, hψ, hψ0, hψK⟩ := hφ.exists_shrink hK hKsat (not_not.2 h0)
    refine hchart (isTube_transfer he hrel hsat hψ fun a => not_not.1 (hψK a)) ?_
    rw [hΨ.1, ← hψ0]
  have hnotK : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fstCoord y = 0 ∨ sndCoord y = 0 →
      y ∈ (torusKnot p q hpq).complement := fun y hy => by
    by_contra hy'
    exact hy.elim (coord_ne_zero_of_notMem hpq hy').1 (coord_ne_zero_of_notMem hpq hy').2
  obtain ⟨k₁, hk₁⟩ := exists_isTube_fst hS₀' hab hp
  obtain ⟨k₂, hk₂⟩ := exists_isTube_snd hS₀' hab hq
  have hmemF : axisFst ∈ (torusKnot p q hpq).complement := hnotK _ (Or.inl fstCoord_axisFst)
  have hmemS : axisSnd ∈ (torusKnot p q hpq).complement := hnotK _ (Or.inr sndCoord_axisSnd)
  refine ⟨Ψ, orbitMap q p axisSnd, orbitMap q p axisFst, discValue hpq 0, hΨc, hΨs,
    orbitMap_axisSnd_ne_axisFst hpq hp hq,
    fun hEq => (orbitMap_eq_discValue_zero_iff hpq hp hq _).1 hEq hmemS,
    fun hEq => (orbitMap_eq_discValue_zero_iff hpq hp hq _).1 hEq hmemF, ?_, ?_, ?_,
    fun x hxa hxb hxc => ?_⟩
  · have h2 := hoff hk₂
    simp only [rayPoint_zero_one, swapCoord_axisFst] at h2
    exact h2 hmemS
  · have h1 := hoff hk₁
    simp only [rayPoint_zero_one] at h1
    exact h1 hmemF
  · obtain ⟨k, φ, hφ, hφ0⟩ :=
      exists_isTube_core he hhs hbh hcov hdet hg hp hq hm hΨ hS
    exact hchart hφ hφ0
  · obtain ⟨y, rfl⟩ := orbitMap_surjective hab x
    have hu : fstCoord y ≠ 0 := fun hu => hxb (orbitMap_eq_axisFst hpq hp hq hu)
    have hv : sndCoord y ≠ 0 := fun hv => hxa (orbitMap_eq_axisSnd hpq hp hq hv)
    obtain ⟨φ, hφ, hφy⟩ := SeifertFibration.exists_isTube_one_of_mem_regularPart
      (mem_regularPart hS₀' hab hp hu hv)
    have hval : orbitMap q p (φ (0, 1)) = orbitMap q p y :=
      (horb _ _).1 (S₀.fibreMk_eq_iff.1 hφy)
    rw [← hval]
    refine hoff hφ ?_
    by_contra h0
    exact hxc (hval ▸ (orbitMap_eq_discValue_zero_iff hpq hp hq _).2 h0)

end Manifold3.TorusKnotSurgery
