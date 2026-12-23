import Canon.Lemmas.Port.Manifold.Slope
import Canon.Lemmas.Port.Knot.StandardTube
import Canon.Lemmas.Port.Notions.Manifold.Tube

/-!
# Exteriors of tubes

A tube and its exterior are glued along the boundary torus; the exterior of the standard tube in
the 3-sphere is the complementary solid torus.
-/

noncomputable section

open Topology

namespace Port

open SolidTorus

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

theorem meridian_eq_range_torusCurve : SolidTorus.meridian = Set.range (torusCurve 1 0) := by
  ext ⟨a, b⟩
  simp [torusCurve, SolidTorus.meridian, eq_comm]

theorem Slope.ofCoprime_isRepresentedBy {p q : ℤ} (h : IsCoprime p q) {C : Set Torus}
    (hC : C = Set.range (torusCurve p q)) : (Slope.ofCoprime p q h).IsRepresentedBy C := by
  subst hC
  exact ⟨_, rfl⟩

theorem openPart_union_range_boundaryMap :
    SolidTorus.openPart ∪ Set.range boundaryMap = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  rcases (mem_closedBall_zero_iff.1 p.2.2).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h⟩), rfl⟩

/-- The open part of the closed solid torus maps onto the image of the open unit tube. -/
theorem image_openPart_eq {Y : Type*} (f : Circle × ℂ → Y) :
    (fun p : SolidTorus => f (p.1, p.2)) '' SolidTorus.openPart =
      f '' (Set.univ ×ˢ Metric.ball 0 1) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨Set.mem_univ _, mem_ball_zero_iff.2 (show ‖(p.2 : ℂ)‖ < 1 from hp)⟩, rfl⟩
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨(p.1, ⟨p.2, Metric.ball_subset_closedBall hp⟩), (mem_ball_zero_iff.1 hp : ‖p.2‖ < 1),
      rfl⟩

/-- A tube meets its exterior in its boundary torus. -/
theorem IsTube.knotExterior_inter_range (h : IsTube τ) :
    knotExterior τ ∩ Set.range τ = τ '' SolidTorus.boundary := by
  ext x
  simp only [tubeExterior, Set.iUnion_const, SolidTorus.boundary]
  constructor
  · rintro ⟨hx, p, rfl⟩
    rcases (openPart_union_range_boundaryMap ▸ Set.mem_univ p :
      p ∈ SolidTorus.openPart ∪ Set.range boundaryMap) with hp | hp
    · exact absurd ⟨p, hp, rfl⟩ hx
    · exact ⟨p, hp, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨?_, Set.mem_range_self _⟩
    rintro ⟨q, hq, e⟩
    exact boundaryMap_notMem_openPart t (h.isEmbedding.injective e ▸ hq)

theorem IsTube.knotExterior_union_range (h : IsTube τ) :
    knotExterior τ ∪ Set.range τ = Set.univ := by
  refine Set.eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
  simp only [tubeExterior, Set.iUnion_const, Set.mem_compl_iff, not_not] at hx
  obtain ⟨p, -, rfl⟩ := hx
  exact Set.mem_range_self p

theorem IsTube.isClosed_knotExterior (h : IsTube τ) : IsClosed (knotExterior τ) := by
  obtain ⟨f, hf, hτ⟩ := h
  have : τ '' SolidTorus.openPart = f '' {p | ‖p.2‖ < 1} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨(q.1, q.2), hq, (hτ q).symm⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩), hw, hτ _⟩
  simp only [tubeExterior, Set.iUnion_const, isClosed_compl_iff, this]
  exact hf.isOpenMap _ (isOpen_lt (by fun_prop) (by fun_prop))

theorem IsTube.notMem_tubeCore_of_mem_knotExterior {x : X} (hx : x ∈ knotExterior τ) :
    x ∉ tubeCore τ := by
  rintro ⟨z, rfl⟩
  simp only [tubeExterior, Set.iUnion_const, Set.mem_compl_iff] at hx
  exact hx ⟨core z, by simp [SolidTorus.openPart, core], rfl⟩

/-- The inclusion of the exterior in the complement of the core. -/
def knotExteriorToCompl (τ : SolidTorus → X) : C(knotExterior τ, ↥(tubeCore τ)ᶜ) :=
  ⟨fun x => ⟨x, IsTube.notMem_tubeCore_of_mem_knotExterior x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem IsTube.continuous_boundaryTorus (h : IsTube τ) :
    Continuous (h.isTubeFamily.boundaryTorus ()) :=
  (h.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _

/-- The boundary torus of a tube, in the complement of its core. -/
def IsTube.torusInCompl (h : IsTube τ) : C(Torus, ↥(tubeCore τ)ᶜ) :=
  (knotExteriorToCompl τ).comp ⟨_, h.continuous_boundaryTorus⟩

end Port
