import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs

/-!
# Two balls meeting in a disc

A disc in the boundary sphere of a closed ball is, by the Jordan–Schoenflies theorem, the bottom
of a solid cylinder which is the ball. So two closed balls which meet just in such a disc of both
form a closed ball, two cylinders stacked on each other.

## Main results

* `Canon.exists_cylinder_of_disc`: the ball as a cylinder over the disc;
* `Canon.exists_isEmbedding_union_of_disc`: the union is a ball.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed ball in space. -/
private abbrev Ball3 : Type := closedBall (0 : E3) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [TopologicalSpace X] [T2Space X] in
/-- A disc lies in any disc with the same rim that contains its inside. -/
private theorem range_subset_of_interior {f u : planeDisc → X}
    (hu : u '' {p | ‖p.1‖ = 1} = f '' {p | ‖p.1‖ = 1})
    (h : f '' {p | ‖p.1‖ < 1} ⊆ range u) : range f ⊆ range u := by
  rintro _ ⟨p, rfl⟩
  rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with hp | hp
  exacts [h (mem_image_of_mem f hp),
    image_subset_range _ _ (hu.symm ▸ mem_image_of_mem f hp : f p ∈ _)]

/-- The sphere of an embedded ball is the union of a disc in it and a disc with the same rim. -/
theorem exists_disc_complement {φ : Ball3 → X} (hφ : IsEmbedding φ) {f : planeDisc → X}
    (hf : IsEmbedding f) (hfφ : range f ⊆ φ '' {p | ‖p.1‖ = 1}) :
    ∃ g : planeDisc → X, IsEmbedding g ∧ f '' {p | ‖p.1‖ = 1} = g '' {p | ‖p.1‖ = 1} ∧
      range f ∩ range g ⊆ f '' {p | ‖p.1‖ = 1} ∧ range f ∪ range g = φ '' {p | ‖p.1‖ = 1} := by
  set Z := φ '' {p | ‖p.1‖ = 1}
  set ι : sphere (0 : E3) 1 → Ball3 := inclusion sphere_subset_closedBall
  have hZr : range (φ ∘ ι) = Z := by
    rw [range_comp]
    exact congrArg _ (Set.ext fun p => ⟨fun ⟨u, hu⟩ => hu ▸ mem_sphere_zero_iff_norm.1 u.2,
      fun hp => ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩⟩)
  let e : Z ≃ₜ Sphere2 := ((hφ.comp (IsEmbedding.inclusion
    sphere_subset_closedBall)).toHomeomorph.trans (Homeomorph.setCongr hZr)).symm
  let κ := Complex.orthonormalBasisOneI.repr
  let rim : Circle → planeDisc := fun z => ⟨κ z, by
    rw [mem_closedBall_zero_iff, κ.norm_map, Circle.norm_coe]⟩
  have hrim : range rim = {p | ‖p.1‖ = 1} := by
    ext p
    refine ⟨?_, fun hp => ⟨⟨κ.symm p.1, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩⟩
    · rintro ⟨z, rfl⟩
      exact (κ.norm_map _).trans (Circle.norm_coe z)
    · exact (κ.symm.norm_map p.1).trans hp
    · exact κ.apply_symm_apply p.1
  have hγr : range (f ∘ rim) = f '' {p | ‖p.1‖ = 1} := by rw [range_comp, hrim]
  obtain ⟨a, b, ha, hb, har, hbr, hab, hun⟩ := exists_discs_of_homeomorph_sphere e
    (γ := f ∘ rim) (hf.continuous.comp (by fun_prop)) (hf.injective.comp fun z w h =>
      Subtype.ext (κ.injective (congrArg Subtype.val h :)))
      ((range_comp_subset_range _ _).trans hfφ)
  rw [hγr] at har hbr hab
  wlog h : range f ⊆ range a generalizing a b
  · refine this b a hb ha hbr har (by rwa [inter_comm]) (by rwa [union_comm]) ?_
    have hin : IsPreconnected {p : planeDisc | ‖p.1‖ < 1} := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected using 1
      ext v
      exact ⟨fun ⟨p, hp, e'⟩ => e' ▸ mem_ball_zero_iff.2 hp,
        fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hin.image f hf.continuous.continuousOn)
      (range a) (range b) (isCompact_range ha.continuous).isClosed
      (isCompact_range hb.continuous).isClosed
      (hun.symm ▸ (image_subset_range _ _).trans hfφ)
      (eq_empty_of_forall_notMem fun x ⟨⟨p, hp, hpx⟩, hxa, hxb⟩ => by
        obtain ⟨q, hq, hqx⟩ := hab ⟨hxa, hxb⟩
        exact (hp : ‖p.1‖ < 1).ne (hf.injective (hqx.trans hpx.symm) ▸ hq)) with h' | h'
    · exact absurd (range_subset_of_interior har h') h
    · exact range_subset_of_interior hbr h'
  have hint : range f ∩ range b ⊆ f '' {p | ‖p.1‖ = 1} := (inter_subset_inter_left _ h).trans hab
  refine ⟨b, hb, hbr.symm, hint, ?_⟩
  have hsub : range f ∪ range b ⊆ Z := union_subset hfφ (hun ▸ subset_union_right)
  obtain ⟨s⟩ := nonempty_homeomorph_sphere_of_discs hf hb hbr.symm hint
  refine hsub.antisymm fun y hy => ?_
  obtain ⟨x, hx⟩ := surjective_of_injective_sphere2
    (j := e ∘ inclusion hsub ∘ s.symm)
    (e.continuous.comp ((continuous_inclusion hsub).comp s.symm.continuous))
    (e.injective.comp ((inclusion_injective hsub).comp s.symm.injective)) (e ⟨y, hy⟩)
  have hxy : (s.symm x : X) = y := congrArg Subtype.val (e.injective hx :)
  exact hxy ▸ (s.symm x).2

/-- A ball with a disc in its sphere is a solid cylinder with the disc as bottom. -/
theorem exists_cylinder_of_disc {φ : Ball3 → X} (hφ : IsEmbedding φ) {f : planeDisc → X}
    (hf : IsEmbedding f) (hfφ : range f ⊆ φ '' {p | ‖p.1‖ = 1}) :
    ∃ H : planeDisc × I → X, IsEmbedding H ∧ range H = range φ ∧ (∀ x, H (x, 0) = f x) ∧
      φ '' {p | ‖p.1‖ = 1} ⊆ H '' cylinderFrontier := by
  obtain ⟨g, hg, hrim, hint, hun⟩ := exists_disc_complement hφ hf hfφ
  obtain ⟨g', hg', hgr, hfg⟩ := exists_disc_eq_on_rim hf hg hrim
  rw [← hgr] at hint hun
  obtain ⟨θ, hθc, hθi, hθr, hθ0, -⟩ := exists_cylinderFrontier_map hf hg' hfg hint
  obtain ⟨H, hH, hHr, hHθ⟩ :=
    exists_embedding_cylinder_of_ball hθc hθi hφ (hun.symm.trans hθr.symm)
  refine ⟨H, hH, hHr, fun x => (hHθ _ (.inr (.inl rfl))).trans (hθ0 x), ?_⟩
  rw [← hun, ← hθr]
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp, hHθ p hp⟩

/-- Two balls meeting just in a disc of both spheres form a ball, whose sphere contains both
spheres off the disc. -/
theorem exists_isEmbedding_union_of_disc {φ ψ : Ball3 → X} (hφ : IsEmbedding φ)
    (hψ : IsEmbedding ψ) {f : planeDisc → X} (hf : IsEmbedding f)
    (hfφ : range f ⊆ φ '' {p | ‖p.1‖ = 1}) (hfψ : range f ⊆ ψ '' {p | ‖p.1‖ = 1})
    (hint : range φ ∩ range ψ ⊆ range f) :
    ∃ χ : Ball3 → X, IsEmbedding χ ∧ range χ = range φ ∪ range ψ ∧
      (φ '' {p | ‖p.1‖ = 1} ∪ ψ '' {p | ‖p.1‖ = 1}) \ range f ⊆ χ '' {p | ‖p.1‖ = 1} := by
  classical
  obtain ⟨H, hH, hHr, hH0, hHS⟩ := exists_cylinder_of_disc hφ hf hfφ
  obtain ⟨K, hK, hKr, hK0, hKS⟩ := exists_cylinder_of_disc hψ hf hfψ
  let up : planeDisc × I → planeDisc × I := fun p =>
    (p.1, projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1))
  let down : planeDisc × I → planeDisc × I := fun p =>
    (p.1, projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (p.2 : ℝ)))
  let G : planeDisc × I → X := fun p => if (1 / 2 : ℝ) ≤ p.2 then H (up p) else K (down p)
  have hup : ∀ {p : planeDisc × I}, (1 / 2 : ℝ) ≤ p.2 →
      ((up p).2 : ℝ) = 2 * p.2 - 1 := fun {p} hp =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [p.2.2.2]⟩)
  have hdown : ∀ {p : planeDisc × I}, (p.2 : ℝ) ≤ 1 / 2 →
      ((down p).2 : ℝ) = 1 - 2 * p.2 := fun {p} hp =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [p.2.2.1]⟩)
  have hGup : ∀ {p}, (1 / 2 : ℝ) ≤ p.2 → G p = H (up p) := fun {p} hp => if_pos hp
  have hGdown : ∀ {p}, (p.2 : ℝ) ≤ 1 / 2 → G p = K (down p) := fun {p} hp => by
    rcases hp.lt_or_eq with hlt | he
    · exact if_neg hlt.not_ge
    rw [hGup he.ge, show up p = (p.1, 0) from Prod.ext rfl
      (Subtype.ext ((hup he.ge).trans (by rw [he]; norm_num))), hH0,
      show down p = (p.1, 0) from Prod.ext rfl
      (Subtype.ext ((hdown he.le).trans (by rw [he]; norm_num))), hK0]
  have hGc : Continuous G := continuous_if_le continuous_const (by fun_prop)
    (hH.continuous.comp (by fun_prop)).continuousOn (hK.continuous.comp (by fun_prop)).continuousOn
    fun p hp => by rw [← hGup hp.le, hGdown hp.ge]
  have hmix : ∀ {p q}, (1 / 2 : ℝ) ≤ p.2 → (q.2 : ℝ) ≤ 1 / 2 → G p = G q → p = q := by
    intro p q hp hq h
    obtain ⟨x, hx⟩ : G p ∈ range f := hint ⟨by rw [← hHr, hGup hp]; exact mem_range_self _,
      by rw [h, ← hKr, hGdown hq]; exact mem_range_self _⟩
    have h1 : up p = (x, 0) := hH.injective (((hGup hp).symm.trans hx.symm).trans (hH0 x).symm)
    have h2 : down q = (x, 0) :=
      hK.injective (((hGdown hq).symm.trans (h.symm.trans hx.symm)).trans (hK0 x).symm)
    have h1' := congrArg (fun a : planeDisc × I => (a.2 : ℝ)) h1
    have h2' := congrArg (fun a : planeDisc × I => (a.2 : ℝ)) h2
    simp only [hup hp, hdown hq, Icc.coe_zero] at h1' h2'
    exact Prod.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm :)
      (Subtype.ext (by linarith))
  have hGi : Function.Injective G := fun p q h => by
    rcases le_total (1 / 2 : ℝ) p.2 with hp | hp <;> rcases le_total (1 / 2 : ℝ) q.2 with hq | hq
    · rw [hGup hp, hGup hq] at h
      have h' := congrArg (fun a : planeDisc × I => (a.2 : ℝ)) (hH.injective h)
      simp only [hup hp, hup hq] at h'
      exact Prod.ext (congrArg Prod.fst (hH.injective h) :) (Subtype.ext (by linarith))
    · exact hmix hp hq h
    · exact (hmix hq hp h.symm).symm
    · rw [hGdown hp, hGdown hq] at h
      have h' := congrArg (fun a : planeDisc × I => (a.2 : ℝ)) (hK.injective h)
      simp only [hdown hp, hdown hq] at h'
      exact Prod.ext (congrArg Prod.fst (hK.injective h) :) (Subtype.ext (by linarith))
  have hupper : ∀ q : planeDisc × I, ∃ p : planeDisc × I,
      (1 / 2 : ℝ) ≤ p.2 ∧ up p = q ∧ (q.2 = 1 → p.2 = 1) := fun q => by
    refine ⟨(q.1, ⟨(1 + q.2) / 2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
      by linarith [q.2.2.1], Prod.ext rfl ?_, fun h => Subtype.ext (by rw [h]; norm_num)⟩
    refine Subtype.ext ((hup (by linarith [q.2.2.1])).trans ?_)
    ring
  have hlower : ∀ q : planeDisc × I, ∃ p : planeDisc × I,
      (p.2 : ℝ) ≤ 1 / 2 ∧ down p = q ∧ (q.2 = 1 → p.2 = 0) := fun q => by
    refine ⟨(q.1, ⟨(1 - q.2) / 2, by linarith [q.2.2.2], by linarith [q.2.2.1]⟩),
      by linarith [q.2.2.1], Prod.ext rfl ?_, fun h => Subtype.ext (by rw [h]; norm_num)⟩
    refine Subtype.ext ((hdown (by linarith [q.2.2.1])).trans ?_)
    ring
  have hGr : range G = range φ ∪ range ψ := by
    rw [← hHr, ← hKr]
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      rcases le_total (1 / 2 : ℝ) p.2 with hp | hp
      exacts [.inl ⟨_, (hGup hp).symm⟩, .inr ⟨_, (hGdown hp).symm⟩]
    · rintro _ ⟨q, rfl⟩
      obtain ⟨p, hp, rfl, -⟩ := hupper q
      exact ⟨p, hGup hp⟩
    · rintro _ ⟨q, rfl⟩
      obtain ⟨p, hp, rfl, -⟩ := hlower q
      exact ⟨p, hGdown hp⟩
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_cylinder_closedBall
  refine ⟨G ∘ Θ.symm, ((hGc.isClosedEmbedding hGi).isEmbedding).comp Θ.symm.isEmbedding,
    (Θ.symm.surjective.range_comp G).trans hGr, ?_⟩
  have hfront : G '' cylinderFrontier ⊆ G ∘ Θ.symm '' {p | ‖p.1‖ = 1} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨Θ p, (hΘ p).2 hp, congrArg G (Θ.symm_apply_apply p)⟩
  refine subset_trans ?_ hfront
  rintro y ⟨hy | hy, hne⟩
  · obtain ⟨q, hq, rfl⟩ := hHS hy
    obtain ⟨p, hp, rfl, h1⟩ := hupper q
    refine ⟨p, ?_, hGup hp⟩
    rcases hq with h | h | h
    · exact .inl h
    · refine absurd ⟨(up p).1, (hH0 _).symm.trans ?_⟩ hne
      rw [← h]
    · exact .inr (.inr (h1 h))
  · obtain ⟨q, hq, rfl⟩ := hKS hy
    obtain ⟨p, hp, rfl, h1⟩ := hlower q
    refine ⟨p, ?_, hGdown hp⟩
    rcases hq with h | h | h
    · exact .inl h
    · refine absurd ⟨(down p).1, (hK0 _).symm.trans ?_⟩ hne
      rw [← h]
    · exact .inr (.inl (h1 h))

end Canon
