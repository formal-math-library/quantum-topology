import Canon.Lemmas.CobordismProgram.LongManifold.Extension
import Canon.Lemmas.StableMappingClass.PositiveBoundary.Category

/-!
# Moving cylinders, and positivity under changes of the height

A structured family invariant under changes of the height is kept by every pullback along a map of
heights.  The slices of a pullback are the preimages of the slices, and reaching is kept by maps
that change the height monotonically.

## Main results

* `StableMappingClass.TimeBounded.mem_graphMove_invariant`
* `StableMappingClass.TimeBounded.mem_slice_graphMove`
* `StableMappingClass.TimeBounded.reaches_of_monotone`
-/

open Bundle HigherBord CobordismProgram CobordismProgram.LongManifold Set

noncomputable section

namespace StableMappingClass.TimeBounded

variable {X : Type} {F : Type} {E : X → Type} {d l : ℕ}
variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
variable {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)} {G : Set (GraphInf F E 1 l)}
  {φ φ' φ'' : ℝ → (Fin (l + 1) → ℝ) → ℝ} {z : GraphInf F E 1 l}

/-- On an invariant family the slope of a pullback is irrelevant. -/
theorem graphMove_slope_irrelevant (hG : IsStructuredFamily F E d Ω G)
    (hinv : ∀ c, ∀ z, z ∈ G ↔ setTime c z ∈ G) (h : z ∈ graphMove φ φ' G) :
    z ∈ graphMove φ φ'' G := by
  obtain ⟨U, -, hsU, r, M, f, -, -, hfG⟩ := hG.exists_local z.1.1.2.2
  suffices hloc : z ∈ graphMove φ φ'' (bundleGraph f) by
    rw [hfG, graphMove_inter] at hloc
    exact hloc.1
  obtain ⟨w, hw, _, ⟨q, rfl⟩, e, e₁, hv, hl, horth⟩ :
      z ∈ graphMove φ φ' (bundleGraph f) := by
    rw [hfG, graphMove_inter]
    exact ⟨h, hsU⟩
  have hcyl : IsCylindricalAt (bundleGraph f) (fun _ => q.1.1.2.1 0) :=
    hfG ▸ (IsCylindricalAt.inter
      ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun z _ => hinv _ z⟩ U)
  let t : ℝ := φ'' (z.1.1.2.1 0) z.1.1.2.2.1 - φ' (z.1.1.2.1 0) z.1.1.2.2.1
  let v : (Fin r → ℝ) × (Fin 1 → ℝ) :=
    q.1.2 + (t * z.1.2.2 0) • ((0, 1) : (Fin r → ℝ) × (Fin 1 → ℝ))
  have hmem : v ∈ verticalSpace M q.1.1 :=
    Submodule.add_mem _ q.2.2
      (Submodule.smul_mem _ _ (upright_mem_verticalSpace hcyl q.2.1 rfl))
  refine ⟨w, hw, _, ⟨⟨(q.1.1, v), q.2.1, hmem⟩, rfl⟩, e, e₁, ?_, hl, horth⟩
  have hv1 : extendZero r q.1.2.1 = z.1.2.1 := congrArg Prod.fst hv
  have hv2 : q.1.2.2 = φ' (z.1.1.2.1 0) z.1.1.2.2.1 • z.1.2.2 := congrArg Prod.snd hv
  refine Prod.ext ?_ (funext fun i => ?_)
  · simpa [v] using hv1
  · simp [v, t, hv2, Subsingleton.elim i 0]
    ring

/-- An invariant family is kept by every pullback along a map of heights. -/
theorem mem_graphMove_invariant (hG : IsStructuredFamily F E d Ω G)
    (hinv : ∀ c, ∀ z, z ∈ G ↔ setTime c z ∈ G) :
    z ∈ graphMove φ φ' G ↔ z ∈ G := by
  have key : z ∈ graphMove φ φ' G ↔ z ∈ graphMove φ (fun _ _ => 1) G :=
    ⟨graphMove_slope_irrelevant hG hinv, graphMove_slope_irrelevant hG hinv⟩
  rw [key, mem_graphMove_congr (φ := φ) (φ' := fun _ _ => 1) (ψ := fun u _ => u)
      (ψ' := fun _ _ => 1) (z := z) (z' := setTime (φ (graphTime z) (graphParam z).1) z)
      (G' := G) rfl rfl rfl rfl
      fun _ _ => Iff.rfl,
    graphMove_id hG (fun _ _ => rfl) (fun _ _ => rfl)]
  exact (hinv _ z).symm

/-- The slices of a pullback are preimages of slices. -/
theorem mem_slice_graphMove (hG : IsStructuredFamily F E d Ω G) {s : ExtSimplex l}
    {p : (ℕ → ℝ) × ℝ} :
    p ∈ PositiveBoundary.slice (graphMove φ φ' G) s ↔
      (p.1, φ p.2 s.1) ∈ PositiveBoundary.slice G s := by
  simp only [PositiveBoundary.mem_slice_iff]
  constructor
  · rintro ⟨z, ⟨w, hw, -, -, e, -⟩, h₁, h₂, h₃⟩
    refine ⟨w, hw, (congrArg Prod.fst e).trans h₁, ?_,
      (congrArg (fun y : TotalInf 1 l => y.2.2) e :).trans h₃⟩
    rw [← h₂, ← h₃]
    exact congrFun (congrArg (fun y : TotalInf 1 l => y.2.1) e :) 0
  · obtain ⟨U, -, hsU, r, M, f, -, -, hfG⟩ := hG.exists_local s
    rintro ⟨z₀, hz₀, h₁, h₂, h₃⟩
    obtain ⟨q, rfl⟩ : z₀ ∈ bundleGraph f := hfG ▸ ⟨hz₀, show graphParam z₀ ∈ U from h₃.symm ▸ hsU⟩
    let w : GraphInf F E 1 l := ((q.1.1.toInf, (extendZero r 0, (0 : Fin 1 → ℝ))),
      f ⟨(q.1.1, 0), q.2.1, Submodule.zero_mem _⟩)
    have hw : w ∈ G :=
      ((Set.ext_iff.1 hfG w).1 ⟨⟨(q.1.1, 0), q.2.1, Submodule.zero_mem _⟩, rfl⟩).1
    have he : w.1.1 = movePoint φ ((p.1, (fun _ => p.2), s) : TotalInf 1 l) :=
      Prod.ext h₁ (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h₂) h₃)
    let z' : GraphInf F E 1 l := ((((p.1, (fun _ => p.2), s) : TotalInf 1 l), w.1.2), w.2)
    refine ⟨z', ⟨w, hw, w, hw, he, he, Prod.ext rfl ?_, rfl, fun w₂ _ _ => ?_⟩, rfl, rfl, rfl⟩
    · simp [z', w]
    · simp [z', w, dotInf]

/-- Reaching is kept by a map that changes the height monotonically and covers the upper part. -/
theorem reaches_of_monotone {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    {S : Set Y} {h : Y → ℝ} {T : Set Y'} {h' : Y' → ℝ} {a b a' b' : ℝ} {g : Y → Y'}
    (hg : Continuous g) (hsub : ∀ x ∈ S, a ≤ h x → g x ∈ T ∧ a' ≤ h' (g x))
    (hcov : ∀ x' ∈ T, a' ≤ h' x' → ∃ x ∈ S, a ≤ h x ∧ g x = x')
    (htop : ∀ x ∈ S, b ≤ h x → b' ≤ h' (g x)) (hS : PositiveBoundary.Reaches S h a b) :
    PositiveBoundary.Reaches T h' a' b' := by
  intro y' hy' hay'
  obtain ⟨y, hy, hay, rfl⟩ := hcov y' hy' hay'
  obtain ⟨z, hz, hbz⟩ := hS y hy hay
  have hgo : ContinuousOn g (S ∩ {x | a ≤ h x}) := hg.continuousOn
  refine ⟨g z, connectedComponentIn_mono _ ?_
    (hgo.image_connectedComponentIn_subset ⟨hy, hay⟩ ⟨z, hz, rfl⟩),
    htop z (connectedComponentIn_subset _ _ hz).1 hbz⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hsub x hx.1 hx.2

end StableMappingClass.TimeBounded
