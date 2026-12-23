/-
Zero surgeries under maps of the sphere that carry one tube to another.
-/
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeComplement

/-!
# The open exterior in the zero surgery

The complement of the closed solid torus of a tube is an open preconnected part of the sphere that
is openly embedded in the zero surgery.  A homeomorphism of the sphere that carries the closed
solid torus of one tube to that of another, reparametrised by isometries of the two coordinates,
extends to the surgeries.

## Main results

* `FarTopology.Rank.exists_surgery_homeomorph`: the extension.
* `FarTopology.Rank.isOpenEmbedding_openSurgery`, `FarTopology.Rank.isPreconnected_openExterior`.
-/

open Set Metric Topology Manifold3 Knot
open Knot.CappedTube (Sphere₃)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank

variable {K K' : Link (𝓡 3) Sphere₃ 1} (T : Tube K) (T' : Tube K')

/-- The complement of the closed solid torus of a tube. -/
def openExterior : Set Sphere₃ := T.closedTubeᶜ

/-- The open exterior lies in the exterior. -/
theorem openExterior_subset : openExterior T ⊆ T.exterior := fun _ hx hx' =>
  hx (T.closedTube_eq ▸ Or.inl hx')

/-- The open exterior is open. -/
theorem isOpen_openExterior : IsOpen (openExterior T) := T.isClosed_closedTube.isOpen_compl

/-- The open exterior in the zero surgery. -/
def openSurgery : C(openExterior T, T.ZeroSurgerySpace) :=
  T.toSurgery.comp ⟨inclusion (openExterior_subset T), continuous_inclusion _⟩

/-- The open exterior is openly embedded in the zero surgery. -/
theorem isOpenEmbedding_openSurgery : IsOpenEmbedding (openSurgery T) := by
  refine ⟨T.isClosedEmbedding_toSurgery.isEmbedding.comp
    (IsEmbedding.inclusion (openExterior_subset T)), ?_⟩
  have hinl : ∀ x : T.exterior, GluedSpace.inl _ _ x ∈ range (openSurgery T) ↔
      (x : Sphere₃) ∈ openExterior T := fun x =>
    ⟨fun ⟨y, hy⟩ => by rw [← T.isClosedEmbedding_toSurgery.injective hy]; exact y.2,
      fun h => ⟨⟨x, h⟩, rfl⟩⟩
  refine GluedSpace.isOpen_iff.2 ⟨?_, ?_⟩
  · rw [show GluedSpace.inl T.framingTorus torusToSolidTorus ⁻¹' range (openSurgery T) =
      Subtype.val ⁻¹' openExterior T from Set.ext hinl]
    exact (isOpen_openExterior T).preimage continuous_subtype_val
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem fun p ⟨y, hy⟩ => ?_
    obtain ⟨q, hq, -⟩ := (GluedSpace.inl_eq_inr_iff T.isClosedEmbedding_framingTorus.injective
      Tube.isClosedEmbedding_torusToSolidTorus.injective).1 hy
    have hb : inclusion (openExterior_subset T) y ∈ range T.framingTorus := ⟨q, hq.symm⟩
    rw [T.range_framingTorus] at hb
    exact y.2 (T.closedTube_eq ▸ Or.inr (mem_iUnion.2 ⟨0, hb⟩))

/-- The open exterior is preconnected. -/
theorem isPreconnected_openExterior : IsPreconnected (openExterior T) := by
  have : PreconnectedSpace Sphere₃ := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin];
                               exact_mod_cast (by norm_num : 1 < 4)) 0 1)
  set S := T.scale 2 two_ne_zero
  have e : (⋃ i, S i '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)))ᶜ = openExterior T := by
    refine congrArg compl (iUnion_congr fun i => Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(t, (2 : ℂ) * w), ⟨trivial, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(t, (1 / 2 : ℂ) * w), ⟨trivial, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff] at hw ⊢
        rw [norm_mul]
        norm_num
        linarith
      · show T i (t, ((2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * w)) = _
        congr 2
        push_cast
        ring
  rw [← e]
  exact S.isPreconnected_compl_tubes (by norm_num) (by norm_num)
    ⟨_, S.boundaryTorus_subset_exterior 0 ⟨(0, 1), ⟨trivial, by simp⟩, rfl⟩⟩

/-- An isometry of the plane on the circle. -/
def circleMap (L : ℂ ≃ₗᵢ[ℝ] ℂ) : C(Circle, Circle) where
  toFun u := ⟨L u, mem_sphere_zero_iff_norm.2 (by rw [L.norm_map, Circle.norm_coe])⟩
  continuous_toFun := by fun_prop

/-- An isometry of the plane on the disc. -/
def discMap (L : ℂ ≃ₗᵢ[ℝ] ℂ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun u := ⟨L u, mem_closedBall_zero_iff.2 (by
    rw [L.norm_map]; exact mem_closedBall_zero_iff.1 u.2)⟩
  continuous_toFun := by fun_prop

/-- **The extension to the surgeries.**  A homeomorphism `h` of the sphere that carries the
closed solid torus of `T` onto that of `T'`, by `L₁` on the circle and `L₂` on the discs, gives a
homeomorphism of the zero surgeries that is `h` on the open exterior. -/
theorem exists_surgery_homeomorph (h : Sphere₃ ≃ₜ Sphere₃) (σ : ℝ → ℝ) (hσ : Function.Surjective σ)
    (L₁ L₂ : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hL₁ : ∀ t : ℝ, L₁ (Complex.exp (t * Complex.I)) = Complex.exp (σ t * Complex.I))
    (happ : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → h (T 0 (t, w)) = T' 0 (σ t, L₂ w)) :
    ∃ (H : T.ZeroSurgerySpace ≃ₜ T'.ZeroSurgerySpace)
      (hh : MapsTo h (openExterior T) (openExterior T')),
      ∀ x : openExterior T, H (openSurgery T x) = openSurgery T' ⟨h x, hh x.2⟩ := by
  have himage : ∀ (D D' : Set ℂ), (∀ w ∈ D, ‖w‖ ≤ 1) → (∀ w, L₂ w ∈ D' ↔ w ∈ D) →
      ∀ x, h x ∈ T' 0 '' (univ ×ˢ D') ↔ x ∈ T 0 '' (univ ×ˢ D) := by
    intro D D' hD hDD x
    constructor
    · rintro ⟨⟨s, v⟩, ⟨-, hv⟩, e⟩
      obtain ⟨t, rfl⟩ := hσ s
      have hw : L₂.symm v ∈ D := (hDD _).1 (by rwa [L₂.apply_symm_apply])
      refine ⟨(t, L₂.symm v), ⟨trivial, hw⟩, h.injective ?_⟩
      rw [happ _ _ (hD _ hw), L₂.apply_symm_apply, e]
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(σ t, L₂ w), ⟨trivial, (hDD w).2 hw⟩, (happ t w (hD w hw)).symm⟩
  have hopen : ∀ x, h x ∈ T'.exterior ↔ x ∈ T.exterior := fun x => by
    simp only [Tube.exterior, Tube.openTube, mem_compl_iff, mem_iUnion, Fin.exists_fin_one]
    refine not_congr (himage _ _ (fun w hw => (mem_ball_zero_iff.1 hw).le) (fun w => ?_) x)
    rw [mem_ball_zero_iff, mem_ball_zero_iff, L₂.norm_map]
  have hclosed : ∀ x, h x ∈ openExterior T' ↔ x ∈ openExterior T := fun x => by
    simp only [openExterior, Tube.closedTube, mem_compl_iff, mem_iUnion, Fin.exists_fin_one]
    refine not_congr (himage _ _ (fun w hw => mem_closedBall_zero_iff.1 hw) (fun w => ?_) x)
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, L₂.norm_map]
  let e : C(T.exterior, T'.exterior) := ⟨fun x => ⟨h x, (hopen x).2 x.2⟩, by fun_prop⟩
  let Θ : C(closedBall (0 : ℂ) 1 × Circle, closedBall (0 : ℂ) 1 × Circle) :=
    (discMap L₁).prodMap (circleMap L₂)
  have hseam : ∀ y, GluedSpace.inl T'.framingTorus torusToSolidTorus (e (T.framingTorus y)) =
      GluedSpace.inr _ _ (Θ (torusToSolidTorus y)) := by
    rintro ⟨a, b⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = a := ⟨_, Circle.exp_arg a⟩
    have hb : e (T.framingTorus (Circle.exp t, b)) =
        T'.framingTorus (Circle.exp (σ t), circleMap L₂ b) := Subtype.ext (by
      show h _ = _
      rw [T.framingTorus_exp, T'.framingTorus_exp, happ _ _ (Circle.norm_coe b).le]
      rfl)
    rw [hb, GluedSpace.inl_seam]
    refine congrArg _ (Prod.ext (Subtype.ext ?_) rfl)
    show Complex.exp _ = L₁ (Complex.exp _)
    rw [hL₁]
  set H := GluedSpace.desc (fun x => GluedSpace.inl T'.framingTorus torusToSolidTorus (e x))
    (fun p => GluedSpace.inr _ _ (Θ p)) hseam with hH
  have hHc : Continuous H := GluedSpace.continuous_desc (a := T.framingTorus)
    (b := torusToSolidTorus) (f := fun x => GluedSpace.inl T'.framingTorus torusToSolidTorus (e x))
    (g := fun p => GluedSpace.inr _ _ (Θ p)) hseam
    (T'.toSurgery.comp e).continuous (T'.newTorus.comp Θ).continuous
  have hHsurj : Function.Surjective H := fun m => by
    obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := T'.surgery_cases m
    · exact ⟨T.toSurgery ⟨h.symm x, (hopen _).1 (by rw [h.apply_symm_apply]; exact x.2)⟩,
        congrArg T'.toSurgery (Subtype.ext (h.apply_symm_apply _))⟩
    · refine ⟨T.newTorus (discMap L₁.symm p.1, circleMap L₂.symm p.2),
        congrArg T'.newTorus (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
      · exact L₁.apply_symm_apply _
      · exact L₂.apply_symm_apply _
  have hHinj : Function.Injective H := by
    have hseam' : ∀ x p, H (T.toSurgery x) = H (T.newTorus p) →
        T.toSurgery x = T.newTorus p := by
      intro x p hxp
      obtain ⟨y, hy, hy'⟩ := (GluedSpace.inl_eq_inr_iff T'.isClosedEmbedding_framingTorus.injective
        Tube.isClosedEmbedding_torusToSolidTorus.injective).1 hxp
      have hp : ‖(p.1 : ℂ)‖ = 1 := by
        have := congrArg (fun q => ‖(q.1 : ℂ)‖) hy'
        simpa [Θ, discMap, torusToSolidTorus, SolidTorusExtension.circleToDisc,
          Circle.norm_coe] using this
      obtain ⟨q, rfl⟩ : ∃ q, torusToSolidTorus q = p :=
        ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, p.2), Prod.ext (Subtype.ext rfl) rfl⟩
      refine Eq.trans (congrArg T.toSurgery ?_) (GluedSpace.inl_seam q)
      have hxq : e x = e (T.framingTorus q) :=
        T'.isClosedEmbedding_toSurgery.injective (hxp.trans (hseam q).symm)
      exact Subtype.ext (h.injective (congrArg Subtype.val hxq))
    intro a b hab
    obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := T.surgery_cases a <;>
      obtain ⟨x', rfl⟩ | ⟨p', rfl⟩ := T.surgery_cases b
    · exact congrArg T.toSurgery (Subtype.ext (h.injective (congrArg Subtype.val
        (T'.isClosedEmbedding_toSurgery.injective hab))))
    · exact hseam' x p' hab
    · exact (hseam' x' p hab.symm).symm
    · have hpp := T'.isClosedEmbedding_newTorus.injective hab
      refine congrArg T.newTorus (Prod.ext (Subtype.ext (L₁.injective ?_))
        (Subtype.ext (L₂.injective ?_)))
      · exact congrArg (fun q => (q.1 : ℂ)) hpp
      · exact congrArg (fun q => (q.2 : ℂ)) hpp
  refine ⟨hHc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H ⟨hHinj, hHsurj⟩),
    fun x hx => (hclosed x).2 hx, fun x => rfl⟩

end FarTopology.Rank
