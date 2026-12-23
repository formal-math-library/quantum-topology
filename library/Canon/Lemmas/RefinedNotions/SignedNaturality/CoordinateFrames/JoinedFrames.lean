/-
Standard frames of families with one more circle.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledSigns
import Canon.Lemmas.FloerApplications.ContactIndependence.BorderDomains
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.CrossingFields

/-!
# One more circle

Two families of circles of a surface and one circle of another surface for each of them are carried
holomorphically to a third surface.  At a common point the standard frames of the images are those
of the two families and, in the last coordinate, that of the two circles.  So rigid frames of a
family and of a circle together are a rigid frame of the images.

## Main definitions

* `RefinedNotions.SignedNaturality.IsJoinedFamily`: the images of a family and of one more circle.
* `RefinedNotions.SignedNaturality.RigidFrame.join`: rigid frames together.

## Main results

* `RefinedNotions.SignedNaturality.crossingFrame_join`: the frames at the common points.
-/

open Set Filter HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open Supplements.ContactIndependence (velocity_comp withAngle)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S E S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E] [Nonempty E]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {e : S → S'} {e₂ : E → S'}

/-- The circles of `c'` are the images of those of `c` under `e` and, last, that of the circle `δ`
under `e₂`, and these maps are holomorphic there. -/
structure IsJoinedFamily (e : S → S') (e₂ : E → S') (c : Fin d → Circle → S)
    (δ : Fin 1 → Circle → E) (c' : Fin (d + 1) → Circle → S') : Prop where
  castSucc : ∀ k s, c' k.castSucc s = e (c k s)
  last : ∀ s, c' (Fin.last d) s = e₂ (δ 0 s)
  mdifferentiableAt : ∀ k s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (c k s)
  mdifferentiableAt_last : ∀ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₂ (δ 0 s)

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- Where two circles cross, the ratio of their velocities is that of their images. -/
theorem velocity_div_velocity {f : S → S'} {γ η : Circle → S} {s t : Circle} (hγ : Continuous γ)
    (hη : Continuous η) (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (γ s)) (h : η t = γ s)
    (hs : velocity γ s ≠ 0) (ht : velocity η t ≠ 0) (h0 : velocity (f ∘ γ) s ≠ 0) :
    velocity (f ∘ γ) s / velocity (f ∘ η) t = velocity γ s / velocity η t := by
  rw [velocity_comp hγ hf hs] at h0 ⊢
  rw [velocity_comp hη (h ▸ hf) ht, h]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul h0)

omit [RiemannSurface S] [Nonempty S] in
/-- The permutation is the one by which the circles cross. -/
theorem crossingPerm_eq {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    {x : SymmetricProductSpace S d} {π : Equiv.Perm (Fin d)}
    (h : ∀ j, b j (torusParam b x j) = a (π j) (torusParam a x (π j))) :
    crossingPerm a b x = π := by
  have hs := Classical.epsilon_spec (p := fun π : Equiv.Perm (Fin d) =>
    ∀ j, b j (torusParam b x j) = a (π j) (torusParam a x (π j))) ⟨π, h⟩
  refine Equiv.ext fun j => by_contra fun hne => ?_
  exact disjoint_left.1 (ha.disjoint hne) ⟨_, (hs j).symm⟩ ⟨_, (h j).symm⟩

/-- The path of a permutation of one coordinate stands still. -/
theorem turnPath_fin_one (π : Equiv.Perm (Fin 1)) (t : ℝ) : turnPath π t = 1 := by
  have h := turnPath_joinPerm (1 : Equiv.Perm (Fin 0)) t
  rw [Subsingleton.elim (turnPath (1 : Equiv.Perm (Fin 0)) t) 1, joinMatrix_one] at h
  exact Subsingleton.elim π _ ▸ h

/-- **Standard frames with one more circle.** -/
theorem standardFrame_join (π : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin 1)) (ρ : Fin d → ℂ)
    (r : Fin 1 → ℂ) :
    (standardFrame (joinPerm π (1 : Equiv.Perm (Fin 1))) (Fin.snoc ρ (r 0))).1 =
        withAngle ((standardFrame τ r).1 0) (standardFrame π ρ).1 ∧
      ∀ i t, (standardFrame (joinPerm π (1 : Equiv.Perm (Fin 1))) (Fin.snoc ρ (r 0))).2 i t =
        joinMatrix ((standardFrame π ρ).2 i t) ((standardFrame τ r).2 i t) := by
  constructor
  · funext k
    simp only [standardFrame, evenSign_joinPerm, withAngle]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [evenSign, Subsingleton.elim τ 1]
    · simp
  · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · simp only [standardFrame, Matrix.cons_val_zero, joinMatrix_diagonal]
      congr 1
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [Fin.append_left]
        exact congrArg (fun z : ℂ => Real.exp (-(t * Real.log ‖z‖))) (Fin.snoc_castSucc _ _ _)
      · rw [Fin.append_right, Subsingleton.elim k 0]
        exact congrArg (fun z : ℂ => Real.exp (-(t * Real.log ‖z‖))) (Fin.snoc_last _ _)
    · exact (turnPath_joinPerm π t).trans (congrArg _ (turnPath_fin_one τ t).symm)

variable {a b : Fin d → Circle → S} {α β : Fin 1 → Circle → E} {a' b' : Fin (d + 1) → Circle → S'}
  {x : SymmetricProductSpace S d} {p : SymmetricProductSpace E 1}
  {x' : SymmetricProductSpace S' (d + 1)}

section Crossing

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hα : IsCurveFamily α)
  (hβ : IsCurveFamily β) (ha' : IsCurveFamily a') (hA : IsJoinedFamily e e₂ a α a')
  (hB : IsJoinedFamily e e₂ b β b') (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
  (hp : p ∈ torus (range ∘ α) ∩ torus (range ∘ β))
  (hxa : torusParam a' x' = Fin.snoc (torusParam a x) (torusParam α p 0))
  (hxb : torusParam b' x' = Fin.snoc (torusParam b x) (torusParam β p 0))

include ha hb hα hβ ha' hA hB hx hp hxa hxb

omit [RiemannSurface S'] [Nonempty S'] in
/-- The new circles cross last. -/
theorem crossingPerm_join : crossingPerm a' b' x' = joinPerm (crossingPerm a b x) 1 := by
  refine crossingPerm_eq ha' fun j => ?_
  rw [hxa, hxb]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have h := crossingPerm_spec hα hβ hp 0
    rw [Subsingleton.elim (crossingPerm α β p 0) 0] at h
    have e1 : joinPerm (crossingPerm a b x) (1 : Equiv.Perm (Fin 1)) (Fin.last d) = Fin.last d :=
      joinPerm_natAdd _ _ 0
    rw [e1, Fin.snoc_last, Fin.snoc_last, hA.last, hB.last, h]
  · have e1 : joinPerm (crossingPerm a b x) (1 : Equiv.Perm (Fin 1)) j.castSucc =
        (crossingPerm a b x j).castSucc := joinPerm_castAdd _ _ j
    rw [e1, Fin.snoc_castSucc, Fin.snoc_castSucc, hA.castSucc, hB.castSucc,
      crossingPerm_spec ha hb hx j]

omit [RiemannSurface S'] [Nonempty S'] in
/-- The last ratio is that of the new circles. -/
theorem crossingRatio_join :
    crossingRatio a' b' x' = Fin.snoc (crossingRatio a b x) (crossingRatio α β p 0) := by
  have hπ := crossingPerm_join ha hb hα hβ ha' hA hB hx hp hxa hxb
  funext k
  rw [crossingRatio, hxa, hxb, hπ]
  refine Fin.lastCases ?_ (fun k => ?_) k
  · have e1 : (joinPerm (crossingPerm a b x) (1 : Equiv.Perm (Fin 1))).symm (Fin.last d) =
        Fin.last d := by
      rw [Equiv.symm_apply_eq]
      exact (joinPerm_natAdd (crossingPerm a b x) (1 : Equiv.Perm (Fin 1)) 0).symm
    have h := crossingPerm_spec hα hβ hp 0
    rw [Subsingleton.elim (crossingPerm α β p 0) 0] at h
    have h0 := ha'.velocity_ne_zero (Fin.last d) (torusParam α p 0)
    rw [e1, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last, crossingRatio,
      Subsingleton.elim ((crossingPerm α β p).symm 0) (0 : Fin 1),
      show b' (Fin.last d) = e₂ ∘ β 0 from funext hB.last]
    rw [show a' (Fin.last d) = e₂ ∘ α 0 from funext hA.last] at h0 ⊢
    exact velocity_div_velocity (hα.continuous 0) (hβ.continuous 0) (hA.mdifferentiableAt_last _) h
      (hα.velocity_ne_zero 0 _) (hβ.velocity_ne_zero 0 _) h0
  · have e1 : (joinPerm (crossingPerm a b x) (1 : Equiv.Perm (Fin 1))).symm k.castSucc =
        ((crossingPerm a b x).symm k).castSucc := by
      rw [Equiv.symm_apply_eq]
      exact ((joinPerm_castAdd _ _ _).trans (by rw [Equiv.apply_symm_apply]; rfl)).symm
    have h := crossingPerm_spec ha hb hx ((crossingPerm a b x).symm k)
    rw [Equiv.apply_symm_apply] at h
    have h0 := ha'.velocity_ne_zero k.castSucc (torusParam a x k)
    rw [e1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, crossingRatio,
      show b' ((crossingPerm a b x).symm k).castSucc = e ∘ b ((crossingPerm a b x).symm k) from
        funext (hB.castSucc _)]
    rw [show a' k.castSucc = e ∘ a k from funext (hA.castSucc k)] at h0 ⊢
    exact velocity_div_velocity (ha.continuous k) (hb.continuous _) (hA.mdifferentiableAt k _) h
      (ha.velocity_ne_zero k _) (hb.velocity_ne_zero _ _) h0

omit [RiemannSurface S'] [Nonempty S'] in
/-- **The frames at the common points** are those of the families and of the new circles. -/
theorem crossingFrame_join :
    (crossingFrame a' b' x').1 = withAngle ((crossingFrame α β p).1 0) (crossingFrame a b x).1 ∧
      ∀ i t, (crossingFrame a' b' x').2 i t =
        joinMatrix ((crossingFrame a b x).2 i t) ((crossingFrame α β p).2 i t) := by
  rw [crossingFrame, crossingFrame, crossingFrame,
    crossingPerm_join ha hb hα hβ ha' hA hB hx hp hxa hxb,
    crossingRatio_join ha hb hα hβ ha' hA hB hx hp hxa hxb]
  exact standardFrame_join _ _ _ _

end Crossing

section Rigid

variable {c : Fin d → Circle → S} {δ : Fin 1 → Circle → E} {c' : Fin (d + 1) → Circle → S'}
  {L U : Set (Fin d → Circle → S)} {L₂ U₂ : Set (Fin 1 → Circle → E)}
  {L' U' : Set (Fin (d + 1) → Circle → S')}

/-- Parameters near those of a common point. -/
theorem eventually_join {P : (Fin d → Circle) → Prop} {Q : (Fin 1 → Circle) → Prop}
    {σ : Fin d → Circle} {τ : Fin 1 → Circle} (hP : ∀ᶠ σ in 𝓝 σ, P σ) (hQ : ∀ᶠ τ in 𝓝 τ, Q τ) :
    ∀ᶠ ρ : Fin (d + 1) → Circle in 𝓝 (Fin.snoc σ (τ 0)),
      P (fun k => ρ k.castSucc) ∧ Q fun _ => ρ (Fin.last d) := by
  have h1 : Continuous fun (ρ : Fin (d + 1) → Circle) (k : Fin d) => ρ k.castSucc := by fun_prop
  have h2 : Continuous fun (ρ : Fin (d + 1) → Circle) (_ : Fin 1) => ρ (Fin.last d) := by fun_prop
  refine (h1.continuousAt.eventually ?_).and (h2.continuousAt.eventually ?_)
  · simpa using hP
  · have e : (fun _ : Fin 1 => (Fin.snoc σ (τ 0) : Fin (d + 1) → Circle) (Fin.last d)) = τ :=
      funext fun k => by rw [Fin.snoc_last, Subsingleton.elim k 0]
    exact hQ.filter_mono (congrArg 𝓝 e).le

/-- **Rigid frames together**: a rigid frame of a family and one of a circle are a rigid frame of
the images, if at the common points the standard frames are those of the families and the circles
together. -/
def RigidFrame.join (R : RigidFrame c L U) (R₂ : RigidFrame δ L₂ U₂)
    (hL : ∀ a' ∈ L', ∀ x' ∈ torus (range ∘ a') ∩ torus (range ∘ c'), ∃ a ∈ L, ∃ α ∈ L₂,
      ∃ x ∈ torus (range ∘ a) ∩ torus (range ∘ c), ∃ p ∈ torus (range ∘ α) ∩ torus (range ∘ δ),
        torusParam c' x' = Fin.snoc (torusParam c x) (torusParam δ p 0) ∧
          ∀ t, (crossingFrame a' c' x').2 1 t =
            joinMatrix ((crossingFrame a c x).2 1 t) ((crossingFrame α δ p).2 1 t))
    (hU : ∀ b' ∈ U', ∀ x' ∈ torus (range ∘ c') ∩ torus (range ∘ b'), ∃ b ∈ U, ∃ β ∈ U₂,
      ∃ x ∈ torus (range ∘ c) ∩ torus (range ∘ b), ∃ p ∈ torus (range ∘ δ) ∩ torus (range ∘ β),
        torusParam c' x' = Fin.snoc (torusParam c x) (torusParam δ p 0) ∧
          ∀ t, (crossingFrame c' b' x').2 0 t =
            joinMatrix ((crossingFrame c b x).2 0 t) ((crossingFrame δ β p).2 0 t)) :
    RigidFrame c' L' U' where
  path t σ := joinMatrix (R.path t fun k => σ k.castSucc) (R₂.path t fun _ => σ (Fin.last d))
  contDiff i j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have h := (R.contDiff i j).comp (contDiff_fst.prodMk (contDiff_pi.2 fun k =>
        (contDiff_apply ℝ ℝ k.castSucc).comp (contDiff_snd (E := ℝ) (F := Fin (d + 1) → ℝ))))
      simpa [Function.comp_def] using h
    · simpa using contDiff_const
    · simpa using contDiff_const
    · have h := (R₂.contDiff i j).comp (contDiff_fst.prodMk (contDiff_pi.2 fun _ =>
        (contDiff_apply ℝ ℝ (Fin.last d)).comp (contDiff_snd (E := ℝ) (F := Fin (d + 1) → ℝ))))
      simpa [Function.comp_def] using h
  det_ne_zero t σ := by
    rw [det_joinMatrix]
    exact mul_ne_zero (R.det_ne_zero _ _) (R₂.det_ne_zero _ _)
  start σ := by rw [R.start, R₂.start, joinMatrix_one]
  lower a' ha' x' hx' := by
    obtain ⟨a, ha, α, hα, x, hx, p, hp, hσ, hm⟩ := hL a' ha' x' hx'
    rw [hσ]
    filter_upwards [eventually_join (R.lower a ha x hx) (R₂.lower α hα p hp)] with σ h t
    rw [h.1, h.2, hm]
  upper b' hb' x' hx' := by
    obtain ⟨b, hb, β, hβ, x, hx, p, hp, hσ, hm⟩ := hU b' hb' x' hx'
    rw [hσ]
    filter_upwards [eventually_join (R.upper b hb x hx) (R₂.upper β hβ p hp)] with σ h t
    rw [h.1, h.2, hm]

end Rigid

end RefinedNotions.SignedNaturality

end
