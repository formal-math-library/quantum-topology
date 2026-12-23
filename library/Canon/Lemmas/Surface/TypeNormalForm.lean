/-
The normal form of a surface with marked boundary circles: a homeomorphism onto the complement
of a prescribed system of discs which parametrises the marked circles in the standard way.
-/
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.TorusUntwist
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.FinitePieces

/-!
# Normal form of a surface with marked boundary circles

A surface of type `(g, n, 0)` is homeomorphic to the complement of `n` open discs of the standard
surface of genus `g`.  This file makes the homeomorphism precise along the boundary: the discs
may be prescribed, in any space homeomorphic to the standard surface, and some of the boundary
circles of the surface may be marked by parametrisations, which the homeomorphism then carries
to the standard parametrisations of the boundary circles of the discs, up to a sign.

## Main statements

* `Surface.IsOfType.exists_homeomorph_compl_discs_of_circles`: the normal form.
* `Circle.exists_homeomorph_untwist`: a homeomorphism of the circle of degree `1` is undone by a
  homeomorphism of the cylinder `Circle × [0, 1]` that is the identity on the bottom circle.
* `Surface.exists_homeomorph_of_collar`: a homeomorphism of the cylinder that is the identity on
  the bottom circle acts on every compact Hausdorff space in which the cylinder is a collar.
* `Surface.exists_homeomorph_twist_compl_discs`: in the complement of a system of discs, a
  boundary circle can be reparametrised by any homeomorphism of the circle of degree `1`.
* `Surface.exists_homeomorph_circlePlane`: an embedded circle inside the boundary circle of a
  disc is that circle, reparametrised.

The proof of the normal form labels the marked circles by the boundary circles of a system of
discs presenting the surface, moves these discs onto the prescribed ones by the disc theorem
(`Surface.exists_homeomorph_discs`), and then corrects the parametrisation of each marked circle
by a twist in a collar; the twist exists when the correction has degree `1`, which is arranged
by the sign.
-/

open Topology Set Metric Function

namespace Circle

/-- **Untwisting across the compact cylinder.**  A homeomorphism `θ` of the circle of degree `1`
is undone by a homeomorphism of the cylinder `Circle × [0, 1]` that is the identity on the bottom
circle: it sends `(θ ζ, 1)` to `(ζ, 1)`. -/
theorem exists_homeomorph_untwist (θ : Circle ≃ₜ Circle)
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ Θ : Circle × unitInterval ≃ₜ Circle × unitInterval,
      (∀ ζ, Θ (ζ, 0) = (ζ, 0)) ∧ ∀ ζ, Θ (θ ζ, 1) = (ζ, 1) := by
  obtain ⟨Θ₀, hc, hinj, himg, h0, h1⟩ := Circle.exists_untwist θ hθ
  have hmem : ∀ p : Circle × unitInterval,
      ((p.1, (p.2 : ℝ)) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
    fun p => ⟨mem_univ _, p.2.2⟩
  have hmaps : ∀ p : Circle × unitInterval, (Θ₀ (p.1, (p.2 : ℝ))).2 ∈ Icc (0 : ℝ) 1 := by
    intro p
    have h : Θ₀ (p.1, (p.2 : ℝ)) ∈ Θ₀ '' ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) :=
      mem_image_of_mem _ (hmem p)
    rw [himg] at h
    exact h.2
  let f : Circle × unitInterval → Circle × unitInterval := fun p =>
    ((Θ₀ (p.1, (p.2 : ℝ))).1, ⟨(Θ₀ (p.1, (p.2 : ℝ))).2, hmaps p⟩)
  have hι : Continuous fun p : Circle × unitInterval => ((p.1, (p.2 : ℝ)) : Circle × ℝ) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hcomp : Continuous fun p : Circle × unitInterval => Θ₀ (p.1, (p.2 : ℝ)) :=
    hc.comp_continuous hι hmem
  have hf : Continuous f :=
    (continuous_fst.comp hcomp).prodMk ((continuous_snd.comp hcomp).subtype_mk _)
  have hfinj : Injective f := by
    intro p q hpq
    have h : Θ₀ (p.1, (p.2 : ℝ)) = Θ₀ (q.1, (q.2 : ℝ)) :=
      Prod.ext (congrArg (fun x : Circle × unitInterval => x.1) hpq)
        (congrArg (fun x : Circle × unitInterval => (x.2 : ℝ)) hpq)
    have h' := hinj (hmem p) (hmem q) h
    exact Prod.ext (congrArg (fun x : Circle × ℝ => x.1) h')
      (Subtype.ext (congrArg (fun x : Circle × ℝ => x.2) h'))
  have hfsurj : Surjective f := by
    intro q
    have hq : ((q.1, (q.2 : ℝ)) : Circle × ℝ) ∈ Θ₀ '' ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) := by
      rw [himg]
      exact hmem q
    obtain ⟨p, hp, hpq⟩ := hq
    refine ⟨(p.1, ⟨p.2, hp.2⟩), ?_⟩
    exact Prod.ext (congrArg (fun x : Circle × ℝ => x.1) hpq)
      (Subtype.ext (congrArg (fun x : Circle × ℝ => x.2) hpq))
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfinj, hfsurj⟩) hf,
    fun ζ => ?_, fun ζ => ?_⟩
  · have h := h0 ζ
    exact Prod.ext (congrArg (fun x : Circle × ℝ => x.1) h)
      (Subtype.ext (congrArg (fun x : Circle × ℝ => x.2) h))
  · have h := h1 ζ
    exact Prod.ext (congrArg (fun x : Circle × ℝ => x.1) h)
      (Subtype.ext (congrArg (fun x : Circle × ℝ => x.2) h))

end Circle

namespace Surface

/-- **Twisting along a collar.**  Let `a` be an embedding of the cylinder `Circle × [0, 1]` into
a compact Hausdorff space `X` and `F` a closed set which, together with the image of the
cylinder, covers `X` and meets that image only along the bottom circle.  Then a homeomorphism
`Θ` of the cylinder that is the identity on the bottom circle acts on `X`: some homeomorphism of
`X` is `Θ` on the cylinder, read through `a`, and the identity on `F`. -/
theorem exists_homeomorph_of_collar {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {a : Circle × unitInterval → X} (ha : Continuous a) (hinj : Injective a)
    {F : Set X} (hF : IsClosed F) (hcover : F ∪ range a = univ)
    (hmeet : ∀ p, a p ∈ F → p.2 = 0) (Θ : Circle × unitInterval ≃ₜ Circle × unitInterval)
    (hΘ : ∀ ζ, Θ (ζ, 0) = (ζ, 0)) :
    ∃ Ψ : X ≃ₜ X, (∀ p, Ψ (a p) = a (Θ p)) ∧ ∀ x ∈ F, Ψ x = x := by
  classical
  let ψ : X → X := fun x => if h : x ∈ range a then a (Θ h.choose) else x
  have hψa : ∀ p, ψ (a p) = a (Θ p) := by
    intro p
    have h : a p ∈ range a := mem_range_self p
    show (if h : a p ∈ range a then a (Θ h.choose) else a p) = a (Θ p)
    rw [dif_pos h, hinj h.choose_spec]
  have hψF : ∀ x ∈ F, ψ x = x := by
    intro x hx
    by_cases h : x ∈ range a
    · obtain ⟨p, rfl⟩ := h
      rw [hψa]
      have hp : p.2 = 0 := hmeet p hx
      have hp' : p = (p.1, 0) := Prod.ext rfl hp
      rw [hp', hΘ]
    · show (if h : x ∈ range a then a (Θ h.choose) else x) = x
      rw [dif_neg h]
  have hemb : IsClosedEmbedding a := ha.isClosedEmbedding hinj
  have hcont : Continuous ψ := by
    have h1 : ContinuousOn ψ (range a) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h2 : (range a).domRestrict ψ =
          (fun q => a (Θ q)) ∘ hemb.isEmbedding.toHomeomorph.symm := by
        funext x
        obtain ⟨p, hp⟩ := x.2
        have hx : x = hemb.isEmbedding.toHomeomorph p := Subtype.ext hp.symm
        rw [hx, Function.comp_apply, Homeomorph.symm_apply_apply]
        exact hψa p
      rw [h2]
      exact (ha.comp Θ.continuous).comp (Homeomorph.continuous _)
    have h2 : ContinuousOn ψ F := continuousOn_id.congr fun x hx => hψF x hx
    have h3 : ContinuousOn ψ (F ∪ range a) := h2.union_of_isClosed h1 hF hemb.isClosed_range
    rw [hcover] at h3
    exact continuousOn_univ.1 h3
  have hψinj : Injective ψ := by
    intro x y hxy
    by_cases hx : x ∈ range a
    · obtain ⟨p, rfl⟩ := hx
      by_cases hy : y ∈ range a
      · obtain ⟨q, rfl⟩ := hy
        rw [hψa, hψa] at hxy
        rw [Θ.injective (hinj hxy)]
      · have hyF : y ∈ F := by
          have := (hcover ▸ mem_univ y : y ∈ F ∪ range a)
          exact this.resolve_right hy
        rw [hψa, hψF y hyF] at hxy
        exact absurd ⟨Θ p, hxy⟩ hy
    · have hxF : x ∈ F := by
        have := (hcover ▸ mem_univ x : x ∈ F ∪ range a)
        exact this.resolve_right hx
      by_cases hy : y ∈ range a
      · obtain ⟨q, rfl⟩ := hy
        rw [hψF x hxF, hψa] at hxy
        exact absurd ⟨Θ q, hxy.symm⟩ hx
      · have hyF : y ∈ F := by
          have := (hcover ▸ mem_univ y : y ∈ F ∪ range a)
          exact this.resolve_right hy
        rwa [hψF x hxF, hψF y hyF] at hxy
  have hψsurj : Surjective ψ := by
    intro y
    by_cases hy : y ∈ range a
    · obtain ⟨q, rfl⟩ := hy
      exact ⟨a (Θ.symm q), by rw [hψa, Homeomorph.apply_symm_apply]⟩
    · have hyF : y ∈ F := by
        have := (hcover ▸ mem_univ y : y ∈ F ∪ range a)
        exact this.resolve_right hy
      exact ⟨y, hψF y hyF⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψinj, hψsurj⟩) hcont,
    hψa, hψF⟩

/-- The unit circle of the plane is the image of the circle. -/
theorem range_circlePlane : range circlePlane = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_circlePlane]
  · intro hv
    rw [mem_sphere_zero_iff_norm] at hv
    have h2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      rw [← norm_sq_fin_two, hv, one_pow]
    have hz : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by
      have h3 : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        nlinarith
      have h0 : 0 ≤ ‖(⟨v 0, v 1⟩ : ℂ)‖ := norm_nonneg _
      nlinarith
    refine ⟨⟨⟨v 0, v 1⟩, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
    ext i
    fin_cases i <;> rfl

/-- A continuous injective map of the circle into the image of the unit circle under an
embedding `F` of the plane is the standard parametrisation `z ↦ F (circlePlane z)` of that
image, read through a homeomorphism of the circle. -/
theorem exists_homeomorph_circlePlane {M : Type*} [TopologicalSpace M]
    {F : EuclideanSpace ℝ (Fin 2) → M} (hF : IsEmbedding F) {c : Circle → M} (hc : Continuous c)
    (hinj : Injective c) (hsub : range c ⊆ F '' sphere 0 1) :
    ∃ β : Circle ≃ₜ Circle, ∀ z, c z = F (circlePlane (β z)) := by
  have hcp : IsEmbedding circlePlane :=
    (continuous_circlePlane.isClosedEmbedding injective_circlePlane).isEmbedding
  have hf : IsEmbedding fun w : Circle => F (circlePlane w) := hF.comp hcp
  have hex : ∀ z, ∃ w, F (circlePlane w) = c z := by
    intro z
    obtain ⟨v, hv, hvz⟩ := hsub (mem_range_self z)
    rw [← range_circlePlane] at hv
    obtain ⟨w, rfl⟩ := hv
    exact ⟨w, hvz⟩
  choose β₀ hβ₀ using hex
  have hβc : Continuous β₀ := by
    rw [hf.continuous_iff]
    exact hc.congr fun z => (hβ₀ z).symm
  have hβi : Injective β₀ := by
    intro z w hzw
    apply hinj
    rw [← hβ₀ z, ← hβ₀ w, hzw]
  have hβs : Surjective β₀ := Circle.surjective_of_continuous_of_injective hβc hβi
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective β₀ ⟨hβi, hβs⟩) hβc,
    fun z => (hβ₀ z).symm⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The image of the closed unit disc under a continuous map of the plane into a Hausdorff space
is the closure of the image of the open unit disc. -/
theorem image_closedBall_eq_closure {D : EuclideanSpace ℝ (Fin 2) → M} (hD : Continuous D) :
    D '' closedBall 0 1 = closure (D '' ball 0 1) := by
  apply Subset.antisymm
  · rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact image_closure_subset_closure_image hD
  · exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 1).image hD).isClosed

/-- The unit circle is the closed unit disc minus the open unit disc. -/
theorem sphere_eq_closedBall_diff_ball :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = closedBall 0 1 \ ball 0 1 := by
  ext v
  simp only [mem_sphere_iff_norm, sub_zero, mem_sdiff, mem_closedBall_zero_iff,
    mem_ball_zero_iff, not_lt]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- A homeomorphism that carries one embedded open disc onto another carries the boundary
circle of the first onto the boundary circle of the second. -/
theorem image_image_sphere_eq {D D' : EuclideanSpace ℝ (Fin 2) → M} (hD : IsOpenEmbedding D)
    (hD' : IsOpenEmbedding D') (h : M ≃ₜ M) (hb : h '' (D '' ball 0 1) = D' '' ball 0 1) :
    h '' (D '' sphere 0 1) = D' '' sphere 0 1 := by
  rw [sphere_eq_closedBall_diff_ball, image_sdiff hD.injective, image_sdiff hD'.injective,
    image_sdiff h.injective, hb, image_closedBall_eq_closure hD.continuous,
    image_closedBall_eq_closure hD'.continuous, h.image_closure, hb]

/-- **Twisting a boundary circle.**  Let `E j` be finitely many open embeddings of the plane
into a compact Hausdorff space whose closed unit discs are pairwise disjoint, and `α` a
homeomorphism of the circle of degree `1`.  Then some homeomorphism of the complement of the open
discs acts by `α` on the boundary circle of the disc `a`, in its parametrisation by the unit
circle, and fixes every point of the other closed discs. -/
theorem exists_homeomorph_twist_compl_discs [CompactSpace M] {n : ℕ}
    {E : Fin n → EuclideanSpace ℝ (Fin 2) → M} (hE : ∀ j, IsOpenEmbedding (E j))
    (hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1))
    (a : Fin n) (α : Circle ≃ₜ Circle) (hα : Circle.degree (α : C(Circle, Circle)) = 1) :
    ∃ Ψ : ↥(⋃ j, E j '' ball 0 1)ᶜ ≃ₜ ↥(⋃ j, E j '' ball 0 1)ᶜ,
      (∀ (x : ↥(⋃ j, E j '' ball 0 1)ᶜ) (w : Circle), (x : M) = E a (circlePlane w) →
        (Ψ x : M) = E a (circlePlane (α w))) ∧
      ∀ (x : ↥(⋃ j, E j '' ball 0 1)ᶜ) (j : Fin n), j ≠ a → (x : M) ∈ E j '' closedBall 0 1 →
        Ψ x = x := by
  classical
  -- the other closed discs stay off a slightly larger closed disc
  obtain ⟨δ, hδ, hδQ⟩ : ∃ δ : ℝ, 0 < δ ∧ Disjoint (E a '' closedBall 0 (1 + δ))
      (⋃ j ∈ {j : Fin n | j ≠ a}, E j '' closedBall 0 1) := by
    have hQ : IsClosed (⋃ j ∈ {j : Fin n | j ≠ a}, E j '' closedBall 0 1) :=
      (Set.toFinite _).isClosed_biUnion fun j _ =>
        ((isCompact_closedBall 0 1).image (hE j).continuous).isClosed
    have hU : IsOpen (E a ⁻¹' (⋃ j ∈ {j : Fin n | j ≠ a}, E j '' closedBall 0 1)ᶜ) :=
      hQ.isOpen_compl.preimage (hE a).continuous
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        E a ⁻¹' (⋃ j ∈ {j : Fin n | j ≠ a}, E j '' closedBall 0 1)ᶜ := by
      intro v hv hq
      obtain ⟨j, hj, hjv⟩ := mem_iUnion₂.1 hq
      exact disjoint_left.1 (hEd (show a ≠ j from fun h => hj h.symm)) ⟨v, hv, rfl⟩ hjv
    obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall 0 1).exists_cthickening_subset_open hU hsub
    rw [cthickening_closedBall hδ.le zero_le_one, add_comm] at hδsub
    refine ⟨δ, hδ, disjoint_left.2 ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hq
    exact hδsub hv hq
  have hδj : ∀ j, j ≠ a → Disjoint (E a '' closedBall 0 (1 + δ)) (E j '' closedBall 0 1) :=
    fun j hj => hδQ.mono_right (subset_biUnion_of_mem (u := fun j => E j '' closedBall 0 1)
      (show j ∈ {j : Fin n | j ≠ a} from hj))
  have : CompactSpace ↥(⋃ j, E j '' ball 0 1)ᶜ :=
    isCompact_iff_compactSpace.1
      (isOpen_iUnion fun j => (hE j).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  -- the radius of the collar at the height `s`
  have hrad : ∀ s : unitInterval, 1 ≤ 1 + δ * (1 - (s : ℝ)) ∧ 1 + δ * (1 - (s : ℝ)) ≤ 1 + δ := by
    intro s
    have h0 := s.2.1
    have h1 := s.2.2
    constructor <;> nlinarith
  have hnorm : ∀ (ζ : Circle) (s : unitInterval),
      ‖(1 + δ * (1 - (s : ℝ))) • circlePlane ζ‖ = 1 + δ * (1 - (s : ℝ)) := by
    intro ζ s
    rw [norm_smul, norm_circlePlane, mul_one, Real.norm_of_nonneg (by linarith [(hrad s).1])]
  have hmem : ∀ p : Circle × unitInterval,
      E a ((1 + δ * (1 - (p.2 : ℝ))) • circlePlane p.1) ∈ (⋃ j, E j '' ball 0 1)ᶜ := by
    intro p hp
    obtain ⟨j, u, hu, huv⟩ := mem_iUnion.1 hp
    by_cases hj : j = a
    · subst hj
      have h1 := (hE j).injective huv
      rw [h1, mem_ball_zero_iff, hnorm] at hu
      linarith [(hrad p.2).1]
    · refine disjoint_left.1 (hδj j hj) ⟨_, ?_, rfl⟩ ⟨u, ball_subset_closedBall hu, huv⟩
      rw [mem_closedBall_zero_iff, hnorm]
      exact (hrad p.2).2
  let c : Circle × unitInterval → ↥(⋃ j, E j '' ball 0 1)ᶜ := fun p =>
    ⟨E a ((1 + δ * (1 - (p.2 : ℝ))) • circlePlane p.1), hmem p⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ((hE a).continuous.comp ?_) _
    exact (continuous_const.add (continuous_const.mul (continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)))).smul
      (continuous_circlePlane.comp continuous_fst)
  have hcinj : Injective c := by
    intro p q hpq
    have h1 : (1 + δ * (1 - (p.2 : ℝ))) • circlePlane p.1 =
        (1 + δ * (1 - (q.2 : ℝ))) • circlePlane q.1 :=
      (hE a).injective (congrArg Subtype.val hpq)
    have h2 : 1 + δ * (1 - (p.2 : ℝ)) = 1 + δ * (1 - (q.2 : ℝ)) := by
      rw [← hnorm p.1 p.2, ← hnorm q.1 q.2, h1]
    have h3 : (p.2 : ℝ) = q.2 := by
      have := mul_left_cancel₀ hδ.ne' (add_left_cancel h2)
      linarith
    rw [h2] at h1
    have h4 : circlePlane p.1 = circlePlane q.1 :=
      smul_right_injective _ (by linarith [(hrad q.2).1] : 1 + δ * (1 - (q.2 : ℝ)) ≠ 0) h1
    exact Prod.ext (injective_circlePlane h4) (Subtype.ext h3)
  let F : Set ↥(⋃ j, E j '' ball 0 1)ᶜ := {x | (x : M) ∉ E a '' ball 0 (1 + δ)}
  have hF : IsClosed F :=
    ((hE a).isOpenMap _ isOpen_ball).isClosed_compl.preimage continuous_subtype_val
  have hcover : F ∪ range c = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : (x : M) ∈ E a '' ball 0 (1 + δ)
    · right
      obtain ⟨v, hv, hvx⟩ := hx
      rw [mem_ball_zero_iff] at hv
      have hv1 : 1 ≤ ‖v‖ := by
        by_contra hlt
        exact x.2 (mem_iUnion.2 ⟨a, v, mem_ball_zero_iff.2 (not_le.1 hlt), hvx⟩)
      have hv0 : ‖v‖ ≠ 0 := by linarith
      obtain ⟨ζ, hζ⟩ : ‖v‖⁻¹ • v ∈ range circlePlane := by
        rw [range_circlePlane, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hv0]
      have hs : 1 - (‖v‖ - 1) / δ ∈ unitInterval := by
        constructor
        · rw [sub_nonneg, div_le_one hδ]
          linarith
        · have : 0 ≤ (‖v‖ - 1) / δ := div_nonneg (by linarith) hδ.le
          linarith
      refine ⟨(ζ, ⟨1 - (‖v‖ - 1) / δ, hs⟩), Subtype.ext ?_⟩
      show E a ((1 + δ * (1 - (1 - (‖v‖ - 1) / δ))) • circlePlane ζ) = x
      have h5 : 1 + δ * (1 - (1 - (‖v‖ - 1) / δ)) = ‖v‖ := by
        field_simp
        ring
      rw [h5, hζ, smul_smul, mul_inv_cancel₀ hv0, one_smul, hvx]
    · exact Or.inl hx
  have hmeet : ∀ p, c p ∈ F → p.2 = 0 := by
    intro p hp
    have h1 : ¬ ‖(1 + δ * (1 - (p.2 : ℝ))) • circlePlane p.1‖ < 1 + δ := fun h =>
      hp ⟨_, mem_ball_zero_iff.2 h, rfl⟩
    rw [hnorm, not_lt] at h1
    have h2 : (p.2 : ℝ) ≤ 0 := by nlinarith
    exact Subtype.ext (le_antisymm h2 p.2.2.1)
  have hαs : Circle.degree (α.symm : C(Circle, Circle)) = 1 := by
    have h : Circle.degree (α : C(Circle, Circle)) *
        Circle.degree (α.symm : C(Circle, Circle)) = 1 := by
      rw [← Circle.degree_comp]
      have e : (α : C(Circle, Circle)).comp (α.symm : C(Circle, Circle)) =
          ContinuousMap.id Circle := by
        ext z
        simp
      rw [e, Circle.degree_id]
    rwa [hα, one_mul] at h
  obtain ⟨Θ, hΘ0, hΘ1⟩ := Circle.exists_homeomorph_untwist α.symm hαs
  obtain ⟨Ψ, hΨc, hΨF⟩ := exists_homeomorph_of_collar hc hcinj hF hcover hmeet Θ hΘ0
  refine ⟨Ψ, fun x w hx => ?_, fun x j hj hxj => ?_⟩
  · have hx' : x = c (w, 1) := by
      apply Subtype.ext
      show (x : M) = E a ((1 + δ * (1 - ((1 : unitInterval) : ℝ))) • circlePlane w)
      rw [hx]
      simp
    have hΘw : Θ (w, 1) = (α w, 1) := by
      have := hΘ1 (α w)
      rwa [Homeomorph.symm_apply_apply] at this
    rw [hx', hΨc, hΘw]
    show E a ((1 + δ * (1 - ((1 : unitInterval) : ℝ))) • circlePlane (α w)) = _
    simp
  · apply hΨF
    intro hxa
    exact disjoint_left.1 (hδj j hj)
      (image_mono (ball_subset_closedBall) hxa) hxj

omit [T2Space M] in
/-- In the complement of finitely many open discs of a Hausdorff space all of whose points are
planar, the points that are not planar are the points of the boundary circles of the discs. -/
theorem not_isPlanarAt_compl_iUnion_iff [T2Space M] (hM : ∀ x : M, IsPlanarAt x) {n : ℕ}
    {D : Fin n → EuclideanSpace ℝ (Fin 2) → M} (hD : ∀ j, Continuous (D j))
    (x : ↥(⋃ j, D j '' ball 0 1)ᶜ) :
    ¬ IsPlanarAt x ↔ (x : M) ∈ ⋃ j, D j '' sphere 0 1 := by
  have hset : (⋃ j, D j '' ball 0 1)ᶜ = ((⋃ j, D j '' ball 0 1) ∪ (∅ : Set M))ᶜ := by
    rw [union_empty]
  rw [← isPlanarAt_homeomorph_iff (Homeomorph.setCongr hset)]
  exact not_isPlanarAt_compl_discs_iff D ∅ hM hD finite_empty _

/-- The homeomorphism `z ↦ z ^ ε` of the circle, for a sign `ε`. -/
noncomputable def signPow (ε : ℤˣ) : Circle ≃ₜ Circle where
  toFun z := z ^ (ε : ℤ)
  invFun z := z ^ (ε : ℤ)
  left_inv z := by
    show (z ^ (ε : ℤ)) ^ (ε : ℤ) = z
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  right_inv z := by
    show (z ^ (ε : ℤ)) ^ (ε : ℤ) = z
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  continuous_toFun := continuous_zpow _
  continuous_invFun := continuous_zpow _

/-- The homeomorphism `z ↦ z ^ ε` has degree `ε`. -/
theorem degree_signPow (ε : ℤˣ) : Circle.degree (signPow ε : C(Circle, Circle)) = ε :=
  Circle.degree_zpow (ε : ℤ)

/-- **Normal form with marked boundary circles.**  Let `S` be a surface of type `(g, k + m, 0)`
and `γ i`, `i < k`, pairwise disjoint embedded circles of `S` made of points that are not planar
(so `k` of its boundary circles, parametrised).  Let `M` be a space homeomorphic to the standard
surface of genus `g` and `E j`, `j < k + m`, open embeddings of the plane into `M` with pairwise
disjoint closed unit discs.  Then some homeomorphism of `S` onto the complement of the open discs
of `M` carries the circle `γ i` onto the boundary circle of the disc `E i`, and in the
parametrisations it is `z ↦ z` or `z ↦ z⁻¹`: the point `γ i z` goes to `E i (z ^ ε i)` for a
sign `ε i`.  The sign cannot be prescribed in general. -/
theorem IsOfType.exists_homeomorph_compl_discs_of_circles {S : Type*} [TopologicalSpace S]
    {g k m : ℕ} (hS : IsOfType S g (k + m) 0) {γ : Fin k → Circle → S}
    (hγc : ∀ i, Continuous (γ i)) (hγi : ∀ i, Injective (γ i))
    (hγb : ∀ i z, ¬ IsPlanarAt (γ i z))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    {M : Type*} [TopologicalSpace M] (hM : Nonempty (M ≃ₜ standard g))
    {E : Fin (k + m) → EuclideanSpace ℝ (Fin 2) → M} (hE : ∀ j, IsOpenEmbedding (E j))
    (hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) :
    ∃ (H : S ≃ₜ ↥(⋃ j, E j '' ball 0 1)ᶜ) (ε : Fin k → ℤˣ),
      ∀ i z, (H (γ i z) : M) = E (Fin.castAdd m i) (circlePlane (z ^ ((ε i : ℤˣ) : ℤ))) := by
  classical
  obtain ⟨Φ⟩ := hM
  have : T2Space M := Φ.symm.t2Space
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have : CompactSpace M := Φ.symm.compactSpace
  have : ConnectedSpace (standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  have : ConnectedSpace M := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have hMp : ∀ x : M, IsPlanarAt x := fun x =>
    (isPlanarAt_homeomorph_iff Φ).1 (StandardModel.exists_chart g (Φ x))
  -- the surface as the complement of some system of discs of `M`
  obtain ⟨D₀, P, hD₀, hdisj₀, -, hcard, ⟨e₀⟩⟩ := hS
  have hP : P = ∅ := Finset.card_eq_zero.1 hcard
  subst hP
  set D : Fin (k + m) → EuclideanSpace ℝ (Fin 2) → M := fun j v => Φ.symm (D₀ j v) with hDdef
  have hD : ∀ j, IsOpenEmbedding (D j) := fun j => Φ.symm.isOpenEmbedding.comp (hD₀ j)
  have himg : ∀ (j : Fin (k + m)) (K : Set (EuclideanSpace ℝ (Fin 2))),
      D j '' K = Φ.symm '' (D₀ j '' K) := fun j K => (image_image _ _ _).symm
  have hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1) := by
    intro i j hij
    rw [himg, himg]
    exact disjoint_image_of_injective Φ.symm.injective (hdisj₀ hij)
  have hcompl : ∀ x : standard g,
      x ∈ ((⋃ j, D₀ j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ ↔
        Φ.symm x ∈ (⋃ j, D j '' ball 0 1)ᶜ := by
    intro x
    rw [Finset.coe_empty, union_empty, mem_compl_iff, mem_compl_iff, not_iff_not]
    simp only [mem_iUnion, himg]
    exact exists_congr fun j => (Φ.symm.injective.mem_set_image).symm
  let e₁ : S ≃ₜ ↥(⋃ j, D j '' ball 0 1)ᶜ := e₀.trans (Φ.symm.subtype hcompl)
  -- the marked circles, read in `M`
  have hcc : ∀ i, Continuous fun z => ((e₁ (γ i z) : ↥(⋃ j, D j '' ball 0 1)ᶜ) : M) := fun i =>
    continuous_subtype_val.comp (e₁.continuous.comp (hγc i))
  have hci : ∀ i, Injective fun z => ((e₁ (γ i z) : ↥(⋃ j, D j '' ball 0 1)ᶜ) : M) := fun i =>
    Subtype.val_injective.comp (e₁.injective.comp (hγi i))
  have hsub : ∀ i, range (fun z => ((e₁ (γ i z) : ↥(⋃ j, D j '' ball 0 1)ᶜ) : M)) ⊆
      ⋃ j, D j '' sphere 0 1 := by
    rintro i _ ⟨z, rfl⟩
    refine (not_isPlanarAt_compl_iUnion_iff hMp (fun j => (hD j).continuous) _).1 ?_
    rw [isPlanarAt_homeomorph_iff e₁]
    exact hγb i z
  have hcl : ∀ j, IsClosed (D j '' sphere 0 1) := fun j =>
    ((isCompact_sphere 0 1).image (hD j).continuous).isClosed
  have hsd : Pairwise (Disjoint on fun j => D j '' sphere 0 1) := fun i j hij =>
    (hdisj hij).mono (image_mono sphere_subset_closedBall) (image_mono sphere_subset_closedBall)
  have hex : ∀ i, ∃ j, range (fun z => ((e₁ (γ i z) : ↥(⋃ j, D j '' ball 0 1)ᶜ) : M)) ⊆
      D j '' sphere 0 1 := fun i =>
    FinitePieces.exists_subset hcl hsd (isConnected_range (hcc i)) (hsub i)
  choose π hπ using hex
  have hβ₁ : ∀ i, ∃ β : Circle ≃ₜ Circle, ∀ z,
      ((e₁ (γ i z) : ↥(⋃ j, D j '' ball 0 1)ᶜ) : M) = D (π i) (circlePlane (β z)) := fun i =>
    exists_homeomorph_circlePlane (hD (π i)).isEmbedding (hcc i) (hci i) (hπ i)
  choose β₁ hβ₁ using hβ₁
  have hπinj : Injective π := by
    intro i i' hii
    by_contra hne
    have h1 := hβ₁ i 1
    have h2 := hβ₁ i' ((β₁ i').symm (β₁ i 1))
    rw [Homeomorph.apply_symm_apply, ← hii, ← h1] at h2
    have h3 : γ i' ((β₁ i').symm (β₁ i 1)) = γ i 1 := e₁.injective (Subtype.ext h2)
    exact disjoint_left.1 (hγd hne) (mem_range_self 1) ⟨_, h3⟩
  -- a permutation of the labels matching the marked circles
  let eσ : {x : Fin (k + m) // x ∈ range (Fin.castAdd m : Fin k → Fin (k + m))} ≃
      {x : Fin (k + m) // x ∈ range π} :=
    (Equiv.ofInjective _ (Fin.castAdd_injective k m)).symm.trans (Equiv.ofInjective π hπinj)
  let σ : Equiv.Perm (Fin (k + m)) := eσ.extendSubtype
  have hσ : ∀ i, σ (Fin.castAdd m i) = π i := by
    intro i
    have h := eσ.extendSubtype_apply_of_mem (Fin.castAdd m i) (mem_range_self i)
    have h' : eσ ⟨Fin.castAdd m i, mem_range_self i⟩ = ⟨π i, mem_range_self i⟩ := by
      show Equiv.ofInjective π hπinj ((Equiv.ofInjective _ (Fin.castAdd_injective k m)).symm
        ⟨Fin.castAdd m i, mem_range_self i⟩) = _
      have h0 : (⟨Fin.castAdd m i, mem_range_self i⟩ :
          {x : Fin (k + m) // x ∈ range (Fin.castAdd m : Fin k → Fin (k + m))}) =
          Equiv.ofInjective _ (Fin.castAdd_injective k m) i := rfl
      rw [h0, Equiv.symm_apply_apply]
      rfl
    show (σ (Fin.castAdd m i) : Fin (k + m)) = π i
    rw [show σ (Fin.castAdd m i) = _ from h, h']
  -- the disc theorem
  obtain ⟨h, hh, -⟩ := exists_homeomorph_discs hMp (D := fun j => D (σ j)) (D' := E)
    (fun j => hD (σ j)) hE (fun i j hij => hdisj (σ.injective.ne hij)) hEd
    (P := ∅) (P' := ∅) (fun j => by simp) (fun j => by simp) rfl
  have hunion : (⋃ j, D j '' ball 0 1) = ⋃ j, D (σ j) '' ball 0 1 :=
    (σ.surjective.iUnion_comp fun j => D j '' ball 0 1).symm
  have hcompl₂ : ∀ x : M, x ∈ (⋃ j, D j '' ball 0 1)ᶜ ↔ h x ∈ (⋃ j, E j '' ball 0 1)ᶜ := by
    intro x
    rw [mem_compl_iff, mem_compl_iff, not_iff_not, hunion]
    have himg₂ : h '' (⋃ j, D (σ j) '' ball 0 1) = ⋃ j, E j '' ball 0 1 := by
      rw [image_iUnion, iUnion_congr hh]
    rw [← himg₂, h.injective.mem_set_image]
  let H₁ : S ≃ₜ ↥(⋃ j, E j '' ball 0 1)ᶜ := e₁.trans (h.subtype hcompl₂)
  have hH₁ : ∀ i, ∃ β : Circle ≃ₜ Circle, ∀ z,
      ((H₁ (γ i z) : ↥(⋃ j, E j '' ball 0 1)ᶜ) : M) =
        E (Fin.castAdd m i) (circlePlane (β z)) := by
    intro i
    refine exists_homeomorph_circlePlane (hE _).isEmbedding
      (continuous_subtype_val.comp (H₁.continuous.comp (hγc i)))
      (Subtype.val_injective.comp (H₁.injective.comp (hγi i))) ?_
    rintro _ ⟨z, rfl⟩
    rw [← image_image_sphere_eq (hD (σ (Fin.castAdd m i))) (hE _) h (hh _), hσ]
    exact mem_image_of_mem h (hπ i (mem_range_self z))
  -- untwist the marked circles one by one
  have key : ∀ s : Finset (Fin k), ∃ H : S ≃ₜ ↥(⋃ j, E j '' ball 0 1)ᶜ,
      (∀ i ∈ s, ∃ ε : ℤˣ, ∀ z, ((H (γ i z) : ↥(⋃ j, E j '' ball 0 1)ᶜ) : M) =
        E (Fin.castAdd m i) (circlePlane (z ^ ((ε : ℤˣ) : ℤ)))) ∧
      ∀ i, i ∉ s → ∃ β : Circle ≃ₜ Circle, ∀ z,
        ((H (γ i z) : ↥(⋃ j, E j '' ball 0 1)ᶜ) : M) =
          E (Fin.castAdd m i) (circlePlane (β z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨H₁, fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => hH₁ i⟩
    | insert a s ha ih =>
      obtain ⟨H, hHs, hHn⟩ := ih
      obtain ⟨β, hβ⟩ := hHn a ha
      -- the sign of the parametrisation of the circle `a`
      obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, Circle.degree (β : C(Circle, Circle)) = ε := by
        rcases Circle.degree_homeomorph β with h1 | h1
        · exact ⟨1, by rw [h1]; rfl⟩
        · exact ⟨-1, by rw [h1]; rfl⟩
      have hβs : Circle.degree (β.symm : C(Circle, Circle)) = ε := by
        have h1 : Circle.degree (β : C(Circle, Circle)) *
            Circle.degree (β.symm : C(Circle, Circle)) = 1 := by
          rw [← Circle.degree_comp]
          have e : (β : C(Circle, Circle)).comp (β.symm : C(Circle, Circle)) =
              ContinuousMap.id Circle := by
            ext z
            simp
          rw [e, Circle.degree_id]
        rw [hε] at h1
        have h2 : ((ε : ℤ)) * (ε : ℤ) = 1 := by
          rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
        calc Circle.degree (β.symm : C(Circle, Circle))
            = ((ε : ℤ) * (ε : ℤ)) * Circle.degree (β.symm : C(Circle, Circle)) := by
              rw [h2, one_mul]
          _ = (ε : ℤ) * ((ε : ℤ) * Circle.degree (β.symm : C(Circle, Circle))) := by ring
          _ = ε := by rw [h1, mul_one]
      have hα : Circle.degree ((β.symm.trans (signPow ε) : Circle ≃ₜ Circle) :
          C(Circle, Circle)) = 1 := by
        have e : ((β.symm.trans (signPow ε) : Circle ≃ₜ Circle) : C(Circle, Circle)) =
            (signPow ε : C(Circle, Circle)).comp (β.symm : C(Circle, Circle)) := by
          ext z
          rfl
        rw [e, Circle.degree_comp, degree_signPow, hβs, ← Units.val_mul, Int.units_mul_self,
          Units.val_one]
      obtain ⟨Ψ, hΨa, hΨfix⟩ := exists_homeomorph_twist_compl_discs hE hEd (Fin.castAdd m a)
        (β.symm.trans (signPow ε)) hα
      have hfix : ∀ i, i ≠ a → ∀ (w : Circle) (z : Circle),
          ((H (γ i z) : ↥(⋃ j, E j '' ball 0 1)ᶜ) : M) = E (Fin.castAdd m i) (circlePlane w) →
          Ψ (H (γ i z)) = H (γ i z) := by
        intro i hi w z hz
        refine hΨfix _ (Fin.castAdd m i) (fun hc => hi (Fin.castAdd_injective k m hc)) ?_
        rw [hz]
        exact mem_image_of_mem _ (by rw [mem_closedBall_zero_iff, norm_circlePlane])
      refine ⟨H.trans Ψ, fun i hi => ?_, fun i hi => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | his
        · refine ⟨ε, fun z => ?_⟩
          have h1 := hΨa (H (γ i z)) (β z) (hβ z)
          rw [Homeomorph.trans_apply, h1]
          show E (Fin.castAdd m i) (circlePlane ((β.symm (β z)) ^ (ε : ℤ))) = _
          rw [Homeomorph.symm_apply_apply]
        · obtain ⟨ε', hε'⟩ := hHs i his
          refine ⟨ε', fun z => ?_⟩
          rw [Homeomorph.trans_apply, hfix i (fun hia => ha (hia ▸ his)) _ z (hε' z)]
          exact hε' z
      · rw [Finset.mem_insert, not_or] at hi
        obtain ⟨β', hβ'⟩ := hHn i hi.2
        refine ⟨β', fun z => ?_⟩
        rw [Homeomorph.trans_apply, hfix i hi.1 _ z (hβ' z)]
        exact hβ' z
  obtain ⟨H, hH, -⟩ := key Finset.univ
  choose ε hε using fun i => hH i (Finset.mem_univ i)
  exact ⟨H, ε, hε⟩

end Surface
