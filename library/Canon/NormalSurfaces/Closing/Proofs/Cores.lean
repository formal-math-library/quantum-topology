/-
The cut cores of a closed growth are a union of balls.
-/
import Canon.Lemmas.NormalSurfaces.Closing.CoreTrees
import Canon.NormalSurfaces.BallJoins.Proofs.BallUnion
import Canon.NormalSurfaces.Closing.Proofs.Plates

/-!
# Cut cores

A cut core is a convex ball, and two meet only in hexagons on the faces not cut.  Listed along
trees, each is attached to the union of the earlier ones along at most one disc.  Where cut cores
meet the body, points outside the body are arbitrarily near.

## Main results

* `NormalSurfaces.isBallUnion_cutCores`: the union of balls.
* `NormalSurfaces.grownBody_inter_cutCores_subset_closure`: the body is thin at the cut cores.
-/

open Set Metric Topology TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {F : Finset (Fin n × Fin 4)}

/-- Cut cores are closed. -/
theorem isClosed_cutCores (D : Set (Fin n)) : IsClosed (cutCores g F D) := by
  refine isClosed_glueImage g (isClosed_sigma_iff.2 fun t => ?_)
  by_cases ht : t ∈ D
  · have h : Sigma.mk t ⁻¹' corePart F D =
        boxBody (cutFloor (Finset.univ.filter fun a => (t, a) ∈ F)) fun _ => 3 / 4 := by
      ext y
      rw [mem_cutBox_iff]
      simp [corePart, ht]
    rw [h]
    exact (isBallPair_cutBox _).isClosed
  · convert isClosed_empty (X := stdSimplex ℝ (Fin 4))
    ext y
    simp [corePart, ht]

/-- The cut cores of one tetrahedron. -/
private theorem cutCores_singleton (t : Fin n) :
    cutCores g F {t} = (fun y => Quot.mk g.Glued ⟨t, y⟩) ''
      boxBody (cutFloor (Finset.univ.filter fun a => (t, a) ∈ F)) (fun _ => 3 / 4) := by
  ext z
  constructor
  · rintro ⟨⟨s, y⟩, ⟨hs, hy, hF⟩, rfl⟩
    obtain rfl : s = t := hs
    exact ⟨y, mem_cutBox_iff.2 ⟨hy, fun a ha => hF a (Finset.mem_filter.1 ha).2⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := mem_cutBox_iff.1 hy
    exact ⟨⟨t, y⟩, ⟨rfl, h1, fun a ha => h2 a (by simp [ha])⟩, rfl⟩

/-- The cut cores of a set and of one more tetrahedron. -/
private theorem cutCores_insert (S : Finset (Fin n)) (t : Fin n) :
    cutCores g F (insert t S : Finset (Fin n)) = cutCores g F S ∪ cutCores g F {t} := by
  unfold cutCores glueImage
  rw [← image_union]
  refine congrArg (Quot.mk g.Glued '' ·) ?_
  ext q
  simp only [corePart, Finset.coe_insert, mem_insert_iff, mem_union, mem_singleton_iff,
    mem_ofPred_eq, Finset.mem_coe]
  tauto

/-- **Along trees the cut cores form a union of balls.** -/
theorem isBallUnion_cutCores (hM : TopManifold.IsClosedManifold 3 g.space) {K : Set g.EndPair}
    (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K) (hF : ∀ f ∈ F, g.partner f ∈ F)
    (hcount : F.card = 2 * n + 2 * vertexClassCount g K)
    (hconn : ∀ D : Set (Fin n), (∀ f : Fin n × Fin 4, f.1 ∈ D → f ∉ F → (g.partner f).1 ∈ D) →
      ∀ t ∈ D, ∀ u, tetClass g K u = tetClass g K t → u ∈ D) :
    IsBallUnion (cutCores g F univ) := by
  have := hM.2.1
  rw [← Finset.coe_univ]
  refine induction_of_coreTrees (P := fun S => IsBallUnion (cutCores g F ↑S)) hK hF hcount hconn
    (by simpa [cutCores, glueImage, corePart] using isBallUnion_empty (M := g.space)) ?_
  intro S t ht hloop huniq hS
  rw [cutCores_insert]
  set lo := cutFloor (Finset.univ.filter fun a => (t, a) ∈ F) with hlo
  set q : stdSimplex ℝ (Fin 4) → g.space := fun y => Quot.mk g.Glued ⟨t, y⟩
  have hq : Continuous q :=
    continuous_quot_mk.comp (@continuous_sigmaMk (Fin n) (fun _ => stdSimplex ℝ (Fin 4)) _ t)
  have hcut : ∀ {y : stdSimplex ℝ (Fin 4)}, y ∈ boxBody lo (fun _ => 3 / 4) →
      y ∈ crushedCore ∧ ∀ a, (t, a) ∈ F → 1 / 64 ≤ (y : Fin 4 → ℝ) a := fun hy =>
    ⟨(mem_cutBox_iff.1 hy).1, fun a ha => (mem_cutBox_iff.1 hy).2 a (by simp [ha])⟩
  have hfree : ∀ {y : stdSimplex ℝ (Fin 4)} {a : Fin 4}, y ∈ boxBody lo (fun _ => 3 / 4) →
      (y : Fin 4 → ℝ) a = 0 → (t, a) ∉ F := fun {y a} hy ha hm => by
    linarith [(hcut hy).2 a hm]
  have hinj : InjOn q (boxBody lo fun _ => 3 / 4) := by
    intro y hy y' hy' e
    rcases eq_or_mate_of_mem_crushedCore g (hcut hy).1 e with ⟨-, e⟩ | ⟨a, ha, hp, -⟩
    · exact e.symm
    · exact absurd hp (hloop a (hfree hy ha))
  have hball := isBallPair_image_of_injOn (isBallPair_cutBox _) hq.continuousOn hinj
  rw [cutCores_singleton]
  by_cases hex : ∃ a, (t, a) ∉ F ∧ (g.partner (t, a)).1 ∈ S
  · obtain ⟨a, ha, haS⟩ := hex
    have hhex : hexagon a 0 ⊆ boxBody lo fun _ => 3 / 4 := fun y hy =>
      mem_cutBox_iff.2 ⟨hy.1, fun b hb => by
        have hba : b ≠ a := fun e => ha (e ▸ (Finset.mem_filter.1 hb).2)
        linarith [(mem_crushedCore_iff.1 hy.1).2 b a hba, hy.2]⟩
    refine hS.union_disc hM hball (isBallPair_image_of_injOn
      (isBallPair_hexagon a le_rfl (by norm_num)) hq.continuousOn (hinj.mono hhex)) ?_ ?_
    · ext z
      constructor
      · rintro ⟨⟨⟨s, w⟩, ⟨hs, hw, -⟩, rfl⟩, y, hy, e⟩
        rcases eq_or_mate_of_mem_crushedCore g (hcut hy).1 e with ⟨rfl, -⟩ | ⟨b, hb, hp, -⟩
        · exact absurd hs ht
        · obtain rfl : b = a := huniq b a (hfree hy hb) (hp ▸ hs) ha haS
          exact ⟨y, ⟨(hcut hy).1, hb⟩, e⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, y, hhex hy, rfl⟩
        have hbox := hcut (hhex hy)
        obtain ⟨-, h2, h3⟩ := glued_mem_corePart g (D := univ) hF (fun _ _ _ => trivial) ⟨t, y⟩
          ⟨trivial, hbox.1, hbox.2⟩ _ (glued_acrossFace g (a := a) (y := ⟨t, y⟩) hy.2)
        exact ⟨_, ⟨haS, h2, h3⟩, (Quot.sound (glued_acrossFace g (y := ⟨t, y⟩) hy.2)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, ⟨hhex hy, mem_boxWalls_iff.2 (.inl ⟨a, ?_⟩)⟩, rfl⟩
      rw [hy.2]
      simp [cutFloor, ha]
  · refine hS.union_disjoint hball (disjoint_left.2 ?_)
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw, -⟩, rfl⟩ ⟨y, hy, e⟩
    rcases eq_or_mate_of_mem_crushedCore g (hcut hy).1 e with ⟨rfl, -⟩ | ⟨b, hb, hp, -⟩
    · exact ht hs
    · exact hex ⟨b, hfree hy hb, hp ▸ hs⟩

/-- **Where cut cores meet the body, the outside of the body is near.** -/
theorem grownBody_inter_cutCores_subset_closure {K : Set g.EndPair}
    (hF : ∀ f ∈ F, g.partner f ∈ F) :
    grownBody g K F ∩ cutCores g F univ ⊆ closure (grownBody g K F)ᶜ := by
  rintro _ ⟨-, ⟨⟨t, y⟩, ⟨-, hy, hyF⟩, rfl⟩⟩
  obtain ⟨h1, h2⟩ := mem_crushedCore_iff.1 hy
  dsimp only at hy hyF h1 h2
  let γ : unitInterval → g.space := fun s => Quot.mk g.Glued ⟨t,
    ⟨fun c => (1 - (s : ℝ)) * (y : Fin 4 → ℝ) c + (s : ℝ) / 4, fun c => by
      have h0 : (0 : ℝ) ≤ (y : Fin 4 → ℝ) c := y.2.1 c
      nlinarith [s.2.1, s.2.2], by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one y]
      simp
      ring⟩⟩
  have hγ : Continuous γ := by
    refine continuous_quot_mk.comp
      ((@continuous_sigmaMk (Fin n) (fun _ => stdSimplex ℝ (Fin 4)) _ t).comp ?_)
    refine (continuous_pi fun c => ?_).subtype_mk _
    fun_prop
  have h0 : γ 0 = Quot.mk g.Glued ⟨t, y⟩ := by
    refine congrArg (fun w => Quot.mk g.Glued ⟨t, w⟩) ?_
    ext c
    simp
    rfl
  rw [← h0]
  refine map_mem_closure hγ (s := {0}ᶜ) (by rw [closure_compl_singleton]; trivial) fun s hs => ?_
  have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun e => hs (Subtype.ext e.symm)
  have hs1 : 0 ≤ 1 - (s : ℝ) := by linarith [s.2.2]
  intro hmem
  obtain ⟨a, ha⟩ | ⟨u, v, huv, -, hsum⟩ | ⟨a, ha, -, hle⟩ :=
    (mk_mem_glueImage_iff g (glued_mem_grownPart g hF)).1 hmem
  · change 3 / 4 ≤ (1 - (s : ℝ)) * (y : Fin 4 → ℝ) a + (s : ℝ) / 4 at ha
    have := mul_le_mul_of_nonneg_left (h1 a) hs1
    linarith
  · change 15 / 16 ≤ ((1 - (s : ℝ)) * (y : Fin 4 → ℝ) u + (s : ℝ) / 4) +
      ((1 - (s : ℝ)) * (y : Fin 4 → ℝ) v + (s : ℝ) / 4) at hsum
    obtain ⟨c, d, huc, hud, hvc, hvd, hcd, -⟩ := exists_others u v huv
    have htot := congrArg ((1 - (s : ℝ)) * ·) (add_four_eq_one y huv huc hud hvc hvd hcd)
    have := mul_le_mul_of_nonneg_left (h2 c d hcd) hs1
    simp only [mul_add, mul_one] at htot this
    linarith
  · change (1 - (s : ℝ)) * (y : Fin 4 → ℝ) a + (s : ℝ) / 4 ≤ 1 / 64 at hle
    have := mul_le_mul_of_nonneg_left (hyF a ha) hs1
    linarith

end NormalSurfaces
