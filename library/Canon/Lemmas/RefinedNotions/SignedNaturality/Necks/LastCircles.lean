/-
Discs of families with another parameter of the last circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.JoinedFrames
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.LastCoordinate
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.LastSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.SameCircles.DiscRatios

/-!
# Another parameter of the last circles

All common points of the tori of two families of circles have one point on the last circles.  If the
last circles get other parameters, then the standard frames change in the last coordinate only.  So
the absolute orientations of the discs change by the signs of the last angles at the ends, before
and after.

## Main definitions

* `RefinedNotions.SignedNecks.HasLastPoint`: the point on the last circles.
* `RefinedNotions.SignedNecks.IsLastChange`: another parameter of the last circle.

## Main results

* `RefinedNotions.SignedNecks.exists_isLastScaled`: rigid frames that differ in the last coordinate.
* `RefinedNotions.SignedNecks.sign_discOrientation_lastChange`: **the orientations of discs**.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge FarFloer.Signs
open RefinedNotions.SignedNaturality
open Supplements.ContactIndependence (withAngle)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNecks

/-- Circles of a smooth family. -/
theorem isSmoothFamily_comp_injective {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d n : ℕ}
    {c : Fin d → Circle → S} (hc : IsSmoothFamily c) {ι : Fin n → Fin d}
    (hι : Function.Injective ι) : IsSmoothFamily fun k => c (ι k) :=
  ⟨⟨fun _ => hc.1.injective _, fun _ _ h => hc.1.disjoint (hι.ne h), fun _ => hc.1.contMDiff _,
    fun _ => hc.1.velocity_ne_zero _⟩, fun _ => hc.2 _⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin (d + 1) → Circle → S} {a₀ b₀ : Fin d → Circle → S} {α β : Fin 1 → Circle → S} {p : S}

/-- All common points of the tori have the point `p` on the last circles. -/
def HasLastPoint (a b : Fin (d + 1) → Circle → S) (p : S) : Prop :=
  ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), a (Fin.last d) (torusParam a x (Fin.last d)) = p ∧
    b (Fin.last d) (torusParam b x (Fin.last d)) = p

/-- **The common points without the last point.** -/
theorem exists_pair (ha : IsCurveFamily a) (hb : IsCurveFamily b) (ha₀ : IsCurveFamily a₀)
    (hb₀ : IsCurveFamily b₀) (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hA : IsJoinedFamily id id a₀ α a) (hB : IsJoinedFamily id id b₀ β b) (hp : HasLastPoint a b p)
    {x : SymmetricProductSpace S (d + 1)} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    ∃ x₀ ∈ torus (range ∘ a₀) ∩ torus (range ∘ b₀),
      (SymmetricProductSpace.mk fun _ => p) ∈ torus (range ∘ α) ∩ torus (range ∘ β) ∧
        torusParam a x = Fin.snoc (torusParam a₀ x₀)
          (torusParam α (SymmetricProductSpace.mk fun _ => p) 0) ∧
        torusParam b x = Fin.snoc (torusParam b₀ x₀)
          (torusParam β (SymmetricProductSpace.mk fun _ => p) 0) := by
  set σ := torusParam a x
  set τ := torusParam b x
  set π := crossingPerm a b x
  have hπ : ∀ j, b j (τ j) = a (π j) (σ (π j)) := crossingPerm_spec ha hb hx
  obtain ⟨h1, h2⟩ := hp x hx
  have hl : π (Fin.last d) = Fin.last d := by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) ⟨_, (hπ _).symm⟩ ⟨_, h1.trans h2.symm⟩
  have hf (j : Fin d) : ∃ k : Fin d, k.castSucc = π j.castSucc := Fin.exists_castSucc_eq.2
    fun h => j.castSucc_ne_last (π.injective (h.trans hl.symm))
  choose f hf using hf
  have hfi : Function.Injective f := fun i j h => Fin.castSucc_injective _ (π.injective
    ((hf i).symm.trans ((congrArg _ h).trans (hf j))))
  have e : (SymmetricProductSpace.mk fun k => a₀ k (σ k.castSucc)) =
      SymmetricProductSpace.mk fun k => b₀ k (τ k.castSucc) := by
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), funext fun j => ?_⟩
    have e1 := hπ j.castSucc
    rw [hB.castSucc, ← hf, hA.castSucc] at e1
    exact e1
  have e1 : (SymmetricProductSpace.mk fun _ : Fin 1 => p) =
      SymmetricProductSpace.mk fun k => α k (σ (Fin.last d)) := by
    rw [← h1]
    exact congrArg _ (funext fun k => by rw [hA.last, Subsingleton.elim k 0]; rfl)
  have e2 : (SymmetricProductSpace.mk fun _ : Fin 1 => p) =
      SymmetricProductSpace.mk fun k => β k (τ (Fin.last d)) := by
    rw [← h2]
    exact congrArg _ (funext fun k => by rw [hB.last, Subsingleton.elim k 0]; rfl)
  refine ⟨_, ⟨⟨_, fun k => mem_range_self (σ k.castSucc), rfl⟩,
    e ▸ ⟨_, fun k => mem_range_self (τ k.castSucc), rfl⟩⟩,
    ⟨e1 ▸ ⟨_, fun k => mem_range_self _, rfl⟩, e2 ▸ ⟨_, fun k => mem_range_self _, rfl⟩⟩, ?_, ?_⟩
  · rw [torusParam_apply ha₀, e1, torusParam_apply hα]
    exact (Fin.snoc_init_self σ).symm
  · rw [e, torusParam_apply hb₀, e2, torusParam_apply hβ]
    exact (Fin.snoc_init_self τ).symm

/-- **Rigid frames of the tori** from those of the tori of the first circles.  The last coordinate
has a factor of its own. -/
theorem exists_rigidFrames_last (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (ha₀ : IsCurveFamily a₀) (hb₀ : IsCurveFamily b₀) (hα : IsSmoothFamily α)
    (hβ : IsSmoothFamily β) (hαβ : Crosses α β) (hA : IsJoinedFamily id id a₀ α a)
    (hB : IsJoinedFamily id id b₀ β b) (hp : HasLastPoint a b p) (R₀ : RigidFrame a₀ ∅ {b₀})
    (T₀ : RigidFrame b₀ {a₀} ∅) :
    ∃ (R : RigidFrame a ∅ {b}) (T : RigidFrame b {a} ∅) (m n : Circle → ℝ), (∀ s, m s ≠ 0) ∧
      (∀ s, n s ≠ 0) ∧ (∀ σ, R.field.matrix σ = joinMatrix
        (R₀.field.matrix fun k => σ k.castSucc) (.of fun _ _ => m (σ (Fin.last d)))) ∧
      ∀ σ, T.field.matrix σ = joinMatrix
        (T₀.field.matrix fun k => σ k.castSucc) (.of fun _ _ => n (σ (Fin.last d))) := by
  obtain ⟨R₂⟩ := nonempty_lowerFrame hα hβ hαβ
  obtain ⟨T₂⟩ := nonempty_upperFrame hα hβ hαβ
  have h1 (A : Matrix (Fin 1) (Fin 1) ℝ) : A = .of fun _ _ => A 0 0 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.of_apply]
  refine ⟨R₀.join R₂ (by simp) ?_, T₀.join T₂ ?_ (by simp), fun s => R₂.path 1 (fun _ => s) 0 0,
    fun s => T₂.path 1 (fun _ => s) 0 0, fun s h => R₂.det_ne_zero 1 (fun _ => s) ?_,
    fun s h => T₂.det_ne_zero 1 (fun _ => s) ?_, fun σ => congrArg (joinMatrix _) (h1 _),
    fun σ => congrArg (joinMatrix _) (h1 _)⟩
  · rintro _ rfl x hx
    obtain ⟨x₀, hx₀, hq, e1, e2⟩ := exists_pair ha hb ha₀ hb₀ hα.1 hβ.1 hA hB hp hx
    exact ⟨b₀, rfl, β, rfl, x₀, hx₀, _, hq, e1,
      (crossingFrame_join ha₀ hb₀ hα.1 hβ.1 ha hA hB hx₀ hq e1 e2).2 0⟩
  · rintro _ rfl x hx
    obtain ⟨x₀, hx₀, hq, e1, e2⟩ := exists_pair ha hb ha₀ hb₀ hα.1 hβ.1 hA hB hp hx
    exact ⟨a₀, rfl, α, rfl, x₀, hx₀, _, hq, e2,
      (crossingFrame_join ha₀ hb₀ hα.1 hβ.1 ha hA hB hx₀ hq e1 e2).2 1⟩
  · simpa [Matrix.det_fin_one] using h
  · simpa [Matrix.det_fin_one] using h

/-- Equal combinations of velocities at equal points. -/
theorem torusVector_congr {n : ℕ} {c c' : Fin n → Circle → S} {σ σ' : Fin n → Circle}
    {v w : Fin n → ℂ} (h : ∀ j, c' j (σ' j) = c j (σ j))
    (hv : ∀ j, w j * velocity (c' j) (σ' j) = v j * velocity (c j) (σ j)) :
    torusVector SymmetricProductSpace.mk c' σ' w = torusVector SymmetricProductSpace.mk c σ v := by
  rw [torusVector, torusVector, show (fun j => c' j (σ' j)) = fun j => c j (σ j) from funext h]
  exact congrArg _ (funext hv)

/-- Two parametrisations of a circle have velocities that are real multiples of each other. -/
theorem exists_velocity_eq {α' : Fin 1 → Circle → S} (hα : IsSmoothFamily α)
    (hα' : IsSmoothFamily α') (h : range (α' 0) = range (α 0)) {s s' : Circle}
    (e : α' 0 s' = α 0 s) : ∃ r : ℝ, r ≠ 0 ∧ velocity (α' 0) s' = r * velocity (α 0) s := by
  have hT : torus (range ∘ α') = torus (range ∘ α) := congrArg _ (funext fun k => by
    rw [Subsingleton.elim k 0]
    exact h)
  have he : (SymmetricProductSpace.mk fun k => α k s) = SymmetricProductSpace.mk fun k => α' k s' :=
    congrArg _ (funext fun k => by rw [Subsingleton.elim k 0, e])
  set z := velocity (α' 0) s' / velocity (α 0) s
  have hz : velocity (α' 0) s' = z * velocity (α 0) s :=
    (div_mul_cancel₀ _ (hα.1.velocity_ne_zero 0 s)).symm
  obtain ⟨ρ, r, hr, hρ⟩ := isMonomial_of_torusVector hα.1 hα.2 hα'.1 hα'.2 hT (σ := fun _ => s)
    (σ' := fun _ => s') he (P := (z • ContinuousLinearMap.id ℂ _).restrictScalars ℝ) fun w =>
      (torusVector_congr (fun j => by rw [Subsingleton.elim j 0, e]) fun j => by
        rw [Subsingleton.elim j 0, hz]
        simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
          ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
        ring).symm
  refine ⟨r 0, hr 0, ?_⟩
  rw [hz, show z = r 0 by simpa using hρ 1 0]

/-- **The frames differ in the last coordinate.** -/
theorem frame_eq_lastScale {L U L' U' : Set (Fin (d + 1) → Circle → S)}
    {a' : Fin (d + 1) → Circle → S} (hc : ∀ k : Fin d, a' k.castSucc = a k.castSucc)
    (R : CrossingField a L U) (R' : CrossingField a' L' U')
    {A : (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ} {m m' : Circle → ℝ} (hm : ∀ s, m s ≠ 0)
    (hR : ∀ σ, R.matrix σ =
      joinMatrix (A fun k => σ k.castSucc) (.of fun _ _ => m (σ (Fin.last d))))
    (hR' : ∀ σ, R'.matrix σ =
      joinMatrix (A fun k => σ k.castSucc) (.of fun _ _ => m' (σ (Fin.last d))))
    {x : SymmetricProductSpace S (d + 1)} {s' : Circle} {r : ℝ}
    (hx : torusParam a' x = Fin.snoc (fun k : Fin d => torusParam a x k.castSucc) s')
    (hs : a' (Fin.last d) s' = a (Fin.last d) (torusParam a x (Fin.last d)))
    (hv : velocity (a' (Fin.last d)) s' =
      r * velocity (a (Fin.last d)) (torusParam a x (Fin.last d))) (v : Fin (d + 1) → ℂ) :
    R'.frame x v = R.frame x
      (lastScale d (r * m' s' / m (torusParam a x (Fin.last d))) v) := by
  rw [CrossingField.frame, CrossingField.frame, torusFrame_apply, torusFrame_apply, hR, hR', hx]
  refine torusVector_congr (fun j => ?_) fun j => ?_
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.snoc_last, hs]
    · rw [Fin.snoc_castSucc, hc]
  · have h1 (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ) (i j : Fin d) :
        joinMatrix A B i.castSucc j.castSucc = A i j := joinMatrix_castAdd A B i j
    have h2 (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ) (i : Fin d) :
        joinMatrix A B i.castSucc (Fin.last d) = 0 := joinMatrix_castAdd_natAdd A B i 0
    have h3 (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ) (i : Fin d) :
        joinMatrix A B (Fin.last d) i.castSucc = 0 := joinMatrix_natAdd_castAdd A B 0 i
    have h4 (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ) :
        joinMatrix A B (Fin.last d) (Fin.last d) = B 0 0 := joinMatrix_natAdd A B 0 0
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc, h3, h4,
        Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc, lastScale_apply_last, hv]
      have h0 : (m (torusParam a x (Fin.last d)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hm _)
      simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
      push_cast
      field_simp
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc, h1, h2,
        Fin.snoc_last, Fin.snoc_castSucc, lastScale_apply_castSucc, hc]
      rw [Complex.ofReal_zero, zero_mul, zero_mul]

section Change

variable {a' b' : Fin (d + 1) → Circle → S}

/-- The circles `a'` are those of `a` with another parameter of the last one. -/
structure IsLastChange (a a' : Fin (d + 1) → Circle → S) : Prop where
  castSucc : ∀ k : Fin d, a' k.castSucc = a k.castSucc
  range_last : range (a' (Fin.last d)) = range (a (Fin.last d))

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The torus is the same. -/
theorem IsLastChange.torus_eq (h : IsLastChange a a') : torus (range ∘ a') = torus (range ∘ a) :=
  congrArg _ (funext fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · exact h.range_last
    · exact congrArg range (h.castSucc k))

omit [RiemannSurface S] [Nonempty S] in
/-- The first circles and the last one. -/
theorem IsLastChange.isJoinedFamily (h : IsLastChange a a') :
    IsJoinedFamily id id (fun k : Fin d => a k.castSucc) (fun _ : Fin 1 => a' (Fin.last d)) a' :=
  ⟨fun k s => congrFun (h.castSucc k) s, fun _ => rfl, fun _ _ => mdifferentiableAt_id,
    fun _ => mdifferentiableAt_id⟩

/-- **The parameters and velocities** of the last circles. -/
theorem IsLastChange.exists_param (h : IsLastChange a a') (ha : IsSmoothFamily a)
    (ha' : IsSmoothFamily a') :
    ∃ (g : Circle → Circle) (r : Circle → ℝ), (∀ s, r s ≠ 0) ∧
      (∀ s, a' (Fin.last d) (g s) = a (Fin.last d) s) ∧
      (∀ s, velocity (a' (Fin.last d)) (g s) = r s * velocity (a (Fin.last d)) s) ∧
      ∀ x ∈ torus (range ∘ a), torusParam a' x = Fin.snoc
        (fun k : Fin d => torusParam a x k.castSucc) (g (torusParam a x (Fin.last d))) := by
  have hex (s : Circle) : ∃ s' : Circle, a' (Fin.last d) s' = a (Fin.last d) s :=
    h.range_last.ge (mem_range_self s)
  choose g hg using hex
  have hι (n : ℕ) : Function.Injective fun _ : Fin 1 => Fin.last n :=
    Function.injective_of_subsingleton _
  choose r hr hv using fun s => exists_velocity_eq (isSmoothFamily_comp_injective ha (hι d))
    (isSmoothFamily_comp_injective ha' (hι d)) h.range_last (hg s)
  refine ⟨g, r, hr, hg, hv, fun x hx => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  have e : (SymmetricProductSpace.mk fun k => a k (σ k)) = SymmetricProductSpace.mk fun k =>
      a' k ((Fin.snoc (fun k : Fin d => σ k.castSucc) (g (σ (Fin.last d))) :
        Fin (d + 1) → Circle) k) :=
    congrArg _ (funext fun k => by
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last, hg]
      · rw [Fin.snoc_castSucc, h.castSucc])
  rw [torusParam_apply ha.1, e, torusParam_apply ha'.1]

/-- The last point is the same. -/
theorem HasLastPoint.change (hp : HasLastPoint a b p) (h : IsLastChange a a')
    (k : IsLastChange b b') (ha : IsSmoothFamily a) (ha' : IsSmoothFamily a')
    (hb : IsSmoothFamily b) (hb' : IsSmoothFamily b') : HasLastPoint a' b' p := fun x hx => by
  rw [h.torus_eq, k.torus_eq] at hx
  obtain ⟨g, -, -, hg, -, e⟩ := h.exists_param ha ha'
  obtain ⟨g', -, -, hg', -, e'⟩ := k.exists_param hb hb'
  rw [e x hx.1, e' x hx.2, Fin.snoc_last, Fin.snoc_last, hg, hg']
  exact hp x hx

/-- **The frames differ in the last coordinate.** -/
theorem IsLastChange.exists_frame_eq (h : IsLastChange a a') (ha : IsSmoothFamily a)
    (ha' : IsSmoothFamily a') {L U L' U' : Set (Fin (d + 1) → Circle → S)}
    (R : CrossingField a L U) (R' : CrossingField a' L' U')
    {A : (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ} {m m' : Circle → ℝ} (hm : ∀ s, m s ≠ 0)
    (hm' : ∀ s, m' s ≠ 0) (hR : ∀ σ, R.matrix σ =
      joinMatrix (A fun k => σ k.castSucc) (.of fun _ _ => m (σ (Fin.last d))))
    (hR' : ∀ σ, R'.matrix σ =
      joinMatrix (A fun k => σ k.castSucc) (.of fun _ _ => m' (σ (Fin.last d)))) :
    ∃ ν : Circle → ℝ, (∀ s, ν s ≠ 0) ∧ ∀ x ∈ torus (range ∘ a), ∀ v,
      R'.frame x v = R.frame x (lastScale d (ν (torusParam a x (Fin.last d))) v) := by
  obtain ⟨g, r, hr, hg, hv, e⟩ := h.exists_param ha ha'
  exact ⟨fun s => r s * m' (g s) / m s, fun s => div_ne_zero (mul_ne_zero (hr s) (hm' _)) (hm s),
    fun x hx => frame_eq_lastScale h.castSucc R R' hm hR hR' (e x hx) (hg _) (hv _)⟩

variable (h : IsLastChange a a') (k : IsLastChange b b') (ha : IsSmoothFamily a)
  (hb : IsSmoothFamily b) (ha' : IsSmoothFamily a') (hb' : IsSmoothFamily b')
  (hp : HasLastPoint a b p)
include h k ha hb ha' hb' hp

/-- **Only the last angles differ.** -/
theorem exists_angles : ∃ θ θ' : ℝ, ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), ∃ φ,
    (crossingFrame a b x).1 = withAngle θ φ ∧ (crossingFrame a' b' x).1 = withAngle θ' φ := by
  have hι := Fin.castSucc_injective d
  have hl : Function.Injective fun _ : Fin 1 => Fin.last d := Function.injective_of_subsingleton _
  have ha₀ := isSmoothFamily_comp_injective ha hι
  have hb₀ := isSmoothFamily_comp_injective hb hι
  have hA : IsLastChange a a := ⟨fun _ => rfl, rfl⟩
  have hB : IsLastChange b b := ⟨fun _ => rfl, rfl⟩
  obtain ⟨g, -, -, -, -, e⟩ := h.exists_param ha ha'
  let t (a b : Fin (d + 1) → Circle → S) : ℝ := (crossingFrame (fun _ : Fin 1 => a (Fin.last d))
    (fun _ => b (Fin.last d)) (SymmetricProductSpace.mk fun _ => p)).1 0
  refine ⟨t a b, t a' b', fun x hx => ?_⟩
  have hx' : x ∈ torus (range ∘ a') ∩ torus (range ∘ b') := by rwa [h.torus_eq, k.torus_eq]
  obtain ⟨x₀, hx₀, hq, e1, e2⟩ := exists_pair ha.1 hb.1 ha₀.1 hb₀.1
    (isSmoothFamily_comp_injective ha hl).1 (isSmoothFamily_comp_injective hb hl).1
      hA.isJoinedFamily hB.isJoinedFamily hp hx
  obtain ⟨x₁, hx₁, hq', e1', e2'⟩ := exists_pair ha'.1 hb'.1 ha₀.1 hb₀.1
    (isSmoothFamily_comp_injective ha' hl).1 (isSmoothFamily_comp_injective hb' hl).1
      h.isJoinedFamily k.isJoinedFamily (hp.change h k ha ha' hb hb') hx'
  obtain rfl : x₁ = x₀ := by
    obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx₀.1
    obtain ⟨τ, rfl⟩ := exists_param_of_mem_torus hx₁.1
    refine congrArg _ (funext fun j => congrArg _ ?_)
    have h1 := congrFun e1 j.castSucc
    have h2 := congrFun e1' j.castSucc
    rw [torusParam_apply ha₀.1, Fin.snoc_castSucc] at h1 h2
    rw [← h1, ← h2, e x hx.1, Fin.snoc_castSucc]
  exact ⟨_, (crossingFrame_join ha₀.1 hb₀.1 (isSmoothFamily_comp_injective ha hl).1
    (isSmoothFamily_comp_injective hb hl).1 ha.1 hA.isJoinedFamily hB.isJoinedFamily hx₀ hq e1
      e2).1, (crossingFrame_join ha₀.1 hb₀.1 (isSmoothFamily_comp_injective ha' hl).1
        (isSmoothFamily_comp_injective hb' hl).1 ha'.1 h.isJoinedFamily k.isJoinedFamily hx₁ hq' e1'
          e2').1⟩

/-- **Rigid frames that differ in the last coordinate.** -/
theorem exists_isLastScaled (hab : Crosses a b) (hab' : Crosses a' b') {θ θ' : ℝ} :
    ∃ (R : RigidFrame a ∅ {b}) (T : RigidFrame b {a} ∅) (R' : RigidFrame a' ∅ {b'})
      (T' : RigidFrame b' {a'} ∅) (να νβ : SymmetricProductSpace S (d + 1) → ℝ),
      ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), ∀ y ∈ torus (range ∘ a) ∩ torus (range ∘ b),
        ∀ φ ψ, (crossingFrame a b x).1 = withAngle θ φ →
          (crossingFrame a' b' x).1 = withAngle θ' φ → (crossingFrame a b y).1 = withAngle θ ψ →
            (crossingFrame a' b' y).1 = withAngle θ' ψ →
              IsLastScaled (R.field.tori T.field ha hb hab rfl rfl)
                (R'.field.tori T'.field ha' hb' hab' rfl rfl) να νβ x y θ θ' φ ψ := by
  have hι := Fin.castSucc_injective d
  have hl : Function.Injective fun _ : Fin 1 => Fin.last d := Function.injective_of_subsingleton _
  have ha₀ := isSmoothFamily_comp_injective ha hι
  have hb₀ := isSmoothFamily_comp_injective hb hι
  obtain ⟨R₀⟩ := nonempty_lowerFrame ha₀ hb₀ fun _ _ _ _ e => hab _ _ _ _ e
  obtain ⟨T₀⟩ := nonempty_upperFrame ha₀ hb₀ fun _ _ _ _ e => hab _ _ _ _ e
  have hp' := hp.change h k ha ha' hb hb'
  have hA : IsLastChange a a := ⟨fun _ => rfl, rfl⟩
  have hB : IsLastChange b b := ⟨fun _ => rfl, rfl⟩
  obtain ⟨R, T, m, n, hm, hn, hR, hT⟩ := exists_rigidFrames_last ha.1 hb.1 ha₀.1 hb₀.1
    (isSmoothFamily_comp_injective ha hl) (isSmoothFamily_comp_injective hb hl)
    (fun _ _ _ _ e => hab _ _ _ _ e) hA.isJoinedFamily hB.isJoinedFamily hp R₀ T₀
  obtain ⟨R', T', m', n', hm', hn', hR', hT'⟩ := exists_rigidFrames_last ha'.1 hb'.1 ha₀.1 hb₀.1
    (isSmoothFamily_comp_injective ha' hl) (isSmoothFamily_comp_injective hb' hl)
    (fun _ _ _ _ e => hab' _ _ _ _ e) h.isJoinedFamily k.isJoinedFamily hp' R₀ T₀
  obtain ⟨να, h1, hα⟩ := h.exists_frame_eq ha ha' R.field R'.field hm hm' hR hR'
  obtain ⟨νβ, h2, hβ⟩ := k.exists_frame_eq hb hb' T.field T'.field hn hn' hT hT'
  refine ⟨R, T, R', T', _, _, fun x hx y hy φ ψ e1 e2 e3 e4 => ⟨h.torus_eq, k.torus_eq,
    fun _ _ => h1 _, fun _ _ => h2 _, hα, hβ, congrArg να (ha.1.injective (Fin.last d) ?_),
    congrArg νβ (hb.1.injective (Fin.last d) ?_), e1, e3, e2, e4⟩⟩
  · exact (hp y hy).1.trans (hp x hx).1.symm
  · exact (hp y hy).2.trans (hp x hx).2.symm

end Change

/-- A representative is one over the same class between other names of the tori. -/
theorem exists_isOver_of_eq {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X] {A B A' B' : Set X} (hA : A' = A) (hB : B' = B) {x y : X}
    {φ : WhitneyClass A B x y} {r : StripRep n X} (hr : r.IsOver φ) :
    ∃ φ' : WhitneyClass A' B' x y, r.IsOver φ' := by
  subst hA hB
  exact ⟨φ, hr⟩

/-- **Another parameter of the last circles.**  If the tori have one last point at all their common
points, then the absolute orientations of the discs change by the signs of the last angles. -/
theorem sign_discOrientation_lastChange {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b a' b' : Fin (d + 1) → Circle → S} {p : S}
    (h : IsLastChange a a') (k : IsLastChange b b') (hp : HasLastPoint a b p)
    (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b) (ha' : IsSmoothFamily a')
    (hb' : IsSmoothFamily b') (hab' : Crosses a' b')
    {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S (d + 1)) y)
    {x' y' : ↥(torus (range ∘ a') ∩ torus (range ∘ b'))}
    (φ' : WhitneyClass (torus (range ∘ a')) (torus (range ∘ b'))
      (x' : SymmetricProductSpace S (d + 1)) y')
    {J : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S (d + 1))}
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    {r : StripRep (d + 1) (SymmetricProductSpace S (d + 1))} (hr : r.IsOver φ) (hr' : r.IsOver φ')
    {β : StripBorder (d + 1)} (hβ : β.IsFraming (r.operator J) (stripSections (d + 1))
      (stripTargets (d + 1)) (stripForms (d + 1))) :
    (discOrientation ha' hb' hab').sign φ' J r β =
      lastSign (crossingFrame a b x).1 * lastSign (crossingFrame a' b' x).1 *
        (lastSign (crossingFrame a b y).1 * lastSign (crossingFrame a' b' y).1) *
          (discOrientation ha hb hab).sign φ J r β := by
  have hJ' : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J := by
    rwa [h.torus_eq, k.torus_eq]
  obtain ⟨ε, hε⟩ := exists_sign_eq_of_isCoordinateSystem ha hb hab h.torus_eq k.torus_eq
    (isCoordinateSystem_discOrientation ha' hb' hab')
  rw [hε φ φ' J r β hJ' hr hr' hβ]
  suffices e : ε x * ε y = lastSign (crossingFrame a b x).1 * lastSign (crossingFrame a' b' x).1 *
      (lastSign (crossingFrame a b y).1 * lastSign (crossingFrame a' b' y).1) by
    rw [← Units.val_mul, e]
    push_cast
    rfl
  obtain rfl | hd := d.eq_zero_or_pos
  · have e : (x : SymmetricProductSpace S 1) = y := by
      obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus x.2.1
      obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus y.2.1
      have e := (hp x x.2).1.trans (hp y y.2).1.symm
      rw [← hσ, ← hτ, torusParam_apply ha.1, torusParam_apply ha.1] at e
      rw [← hσ, ← hτ]
      exact congrArg _ (funext fun j => by
        rw [show j = Fin.last 0 from Subsingleton.elim (α := Fin 1) _ _, e])
    rw [e, Int.units_mul_self, Int.units_mul_self]
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨θ, θ', hang⟩ := exists_angles h k ha hb ha' hb' hp
  obtain ⟨φx, e1, e2⟩ := hang x x.2
  obtain ⟨φy, e3, e4⟩ := hang y y.2
  obtain ⟨R, T, R', T', να, νβ, hls⟩ := exists_isLastScaled h k ha hb ha' hb' hp hab hab'
  have hL := hls x x.2 y y.2 φx φy e1 e2 e3 e4
  have hF := R.field.extendsLocally_tori T.field ha hb hab rfl rfl
  have hF' := R'.field.extendsLocally_tori T'.field ha' hb' hab' rfl rfl
  obtain ⟨n, ρ, r₀, hr₀, hrF⟩ := exists_isFramedRep
    (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2) hF x.2 y.2 φ
  obtain ⟨φ₀, hr₀'⟩ := exists_isOver_of_eq h.torus_eq k.torus_eq hr₀
  obtain ⟨f, hf⟩ := hJ.complex.exists_framing hF hr₀
  have hx' : (x : SymmetricProductSpace S (d + 1)) ∈ torus (range ∘ a') ∩ torus (range ∘ b') := by
    rw [h.torus_eq, k.torus_eq]
    exact x.2
  have hy' : (y : SymmetricProductSpace S (d + 1)) ∈ torus (range ∘ a') ∩ torus (range ∘ b') := by
    rw [h.torus_eq, k.torus_eq]
    exact y.2
  have key := hε φ (x' := ⟨x, hx'⟩) (y' := ⟨y, hy'⟩) φ₀ _ r₀ f hJ'.complex hr₀ hr₀' hf
  have hg : IsGeneric (withAngle θ φx) := e1 ▸ (isCrossingFrame ha.1 hb.1 hab x.2).isGeneric
  have hg' : IsGeneric (withAngle θ' φx) := e2 ▸ (isCrossingFrame ha'.1 hb'.1 hab' hx').isGeneric
  have hθ : IsGeneric fun _ : Fin 1 => θ := fun _ => by simpa [withAngle] using hg (Fin.last d)
  have hθ' : IsGeneric fun _ : Fin 1 => θ' := fun _ => by simpa [withAngle] using hg' (Fin.last d)
  refine units_eq_of_mul_eq
    ((discOrientation ha hb hab).sign_eq_one_or φ _ r₀ f hJ.complex hr₀ hf) ?_
  rw [Units.val_mul, ← key, sign_discOrientation ha' hb' hab' R' T' rfl rfl hr₀' hJ'.complex f,
    sign_discOrientation ha hb hab R T rfl rfl hr₀ hJ.complex f,
    hL.orientationSign_eq hJ.complex hF hF' (isSignSystem_stripSigns d).isModelSign
      (isSignSystem_stripSigns (d + 1)).isModelSign (isSystemSign_cornerSign d hθ)
      (isSystemSign_cornerSign d hθ') hr₀ hrF hf, e1, e2, e3, e4, lastSign_withAngle,
    lastSign_withAngle, lastSign_withAngle, lastSign_withAngle]
  push_cast
  rfl

end RefinedNotions.SignedNecks

end
