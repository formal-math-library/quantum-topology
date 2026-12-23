import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Insert
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrowFor

/-!
# Surgery on the grown tree, out of the coordinates of the leaf

A chain of systems of arcs in the coordinates of the leaf that ends at tracks, read through the
chart, says what surgery on the grown tree does to the knot with the bent lines, up to isotopy
near the image of the slab.

## Main results

* `Canon.Clasper.RouteData.exists_grown_surgery`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Clasper.RouteData

open UnknotTube (V)
open PlaneMotion (shadow point chartArcs slabConj toSlab ofSlab toSlab_ofSlab ofSlab_toSlab
  shadow_toSlab SameType MeetsInLines IsTracks)

variable {M : LeafModel} (D : RouteData M)

lemma Lo_lt_Hi : D.Lo < D.Hi := by linarith [D.Lo_lt_zt, D.zt_le_ztop, D.ztop_lt]

/-- In the slab, the knot with bent arcs is the bent lines. -/
theorem mem_replace_bentArcs {K : Knot} (hK : MeetsInLines K D.C' D.points)
    (hA : PlaneMotion.IsArcs D.C' D.points (chartArcs D.Lo D.Hi D.bentArcs)) {p : V}
    (hp : shadow p ∈ D.C' ∧ p 2 ∈ Ioo D.Lo D.Hi) :
    ofSlab D.Lo D.Hi p ∈ range (hK.replace hA).curve ↔ p ∈ D.bentLines := by
  have hLH := D.Lo_lt_Hi
  have hw := sub_pos.2 hLH
  rw [hK.range_replace]
  have hin : ofSlab D.Lo D.Hi p ∈ PlaneMotion.slab D.C' := by
    refine ⟨by simpa using hp.1, ?_⟩
    simp only [PlaneMotion.ofSlab_apply_two, mem_Icc, le_div_iff₀ hw, div_le_iff₀ hw]
    constructor <;> linarith [hp.2.1, hp.2.2]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact absurd hin h
    · obtain ⟨q, hq, z, -, e⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨q, hq, _, PlaneMotion.injective_ofSlab hLH e⟩
  · intro h
    obtain ⟨q, hq, u, rfl⟩ := mem_iUnion₂.1 h
    right
    have hu : D.Lo + (D.Hi - D.Lo) * ((u - D.Lo) / (D.Hi - D.Lo)) = u := by
      rw [mul_div_cancel₀ _ hw.ne']; ring
    refine mem_iUnion₂.2 ⟨q, hq, (u - D.Lo) / (D.Hi - D.Lo), ?_, by simp [chartArcs, hu]⟩
    by_contra hz
    have e := hA.ends q hq _ fun hm => hz (Ioo_subset_Icc_self hm)
    simp only [chartArcs, hu] at e
    have e' := congrArg (fun v : V => v 2) e
    simp only [PlaneMotion.ofSlab_apply_two, PlaneMotion.point_two] at e'
    refine hz ⟨?_, ?_⟩
    · rw [← e']; exact div_nonneg (by linarith [hp.2.1]) hw.le
    · rw [← e', div_le_one hw]; linarith [hp.2.2]

variable {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents} {P : V → V}

/-- Surgery on the grown tree on the knot with the bent lines gives the knot with the tracks to
which the bent arcs lead in the coordinates of the leaf. -/
theorem exists_grown_surgery (h : T.GrowRoom v M.δ)
    (hchart : T.growChart v M.δ = P ∘ boxSqueeze M.δ) (hinj : Injective P)
    (hregion : ∀ x ∈ T.region, ∃ q ∈ M.region, P q = x)
    {Θ : AmbientIsotopy} (hP : ∀ y, Θ.toFun 1 y = P (toSlab D.Lo D.Hi y))
    {γ₀ : Set V} (hγ₀ : ∀ q ∈ M.region, P q ∈ γ₀ ↔ shadow q ∈ M.S) (hfor : T.IsFor γ₀)
    (hone : ∀ w ≠ v, T.kind w = .diskLeaf → ∃ Q, T.DiskLeafMeets γ₀ w Q ∧ Q.card = 1)
    {φ χ : V → V} (hφ : ∀ p, φ (P p) = P (M.grownMap χ p))
    {τ : ℂ → ℝ → ℂ} (hτ : IsTracks D.C' D.points τ)
    (hst : SameType D.C' D.points (slabConj D.Lo D.Hi (M.grownMap χ)) id
      (chartArcs D.Lo D.Hi D.bentArcs) fun q z => point (τ q z) z)
    {K : Knot} (hK : MeetsInLines K D.C' D.points) :
    ∃ K₀ L₀ : Knot, K₀.curve = P ∘ toSlab D.Lo D.Hi ∘ (hK.replace hst.left).curve ∧
      ((GraphClasper.grow h).IsFor (range K₀.curve) ∧
        ∀ w ≠ Fin.natAdd T.numConstituents (1 : Fin 2),
          (GraphClasper.grow h).kind w = .diskLeaf →
            ∃ Q, (GraphClasper.grow h).DiskLeafMeets (range K₀.curve) w Q ∧ Q.card = 1) ∧
      L₀.curve = φ ∘ K₀.curve ∧ L₀.IsotopicNear
        (Θ.toFun 1 '' PlaneMotion.slab D.C') ((hK.insert hτ).move Θ) := by
  have hLH := D.Lo_lt_Hi
  have hmove : ∀ K : Knot, (K.move Θ).curve = P ∘ toSlab D.Lo D.Hi ∘ K.curve := fun K =>
    funext fun _ => hP _
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Knot, K₀.curve = P ∘ toSlab D.Lo D.Hi ∘ (hK.replace hst.left).curve :=
    ⟨_, hmove _⟩
  obtain ⟨L, L', hL, hL', he⟩ := hst.isotopicNear K hK
  obtain ⟨L₀, hL₀, ht⟩ : ∃ L₀ : Knot, L₀.curve = P ∘ toSlab D.Lo D.Hi ∘ L.curve ∧ L₀ = L.move Θ :=
    ⟨_, hmove _, rfl⟩
  refine ⟨K₀, L₀, hK₀, D.isFor_grow h hchart hregion (fun q hq => ?_) hγ₀ hfor hone, ?_, ?_⟩
  · have hbox : shadow q ∈ D.C' ∧ q 2 ∈ Ioo D.Lo D.Hi := by
      rcases hq with hq | ⟨p, rfl⟩
      · obtain ⟨h1, h2⟩ := M.region_subset q hq
        exact ⟨D.C_subset h1, by linarith [h2.1, D.Lo_lt],
          by linarith [h2.2, D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
      · have hδ := M.delta_mem
        obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := ((boxSqueeze_props hδ.1).2.1 p).2
        refine ⟨interior_subset (D.rect_subset
          ⟨⟨by simp [shadow]; linarith [hδ.2], by simp [shadow]; linarith [hδ.2]⟩,
            ⟨by simp [shadow]; linarith [hδ.2, D.L_lt], by simp [shadow]; linarith [hδ.2]⟩⟩),
          by linarith [D.Lo_lt, M.lo_lt], by
            linarith [M.lt_hi, D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
    rw [hK₀, range_comp P, hinj.mem_set_image, range_comp]
    refine Iff.trans ⟨fun ⟨r, hr, e⟩ => ?_, fun hr => ⟨_, hr, toSlab_ofSlab hLH q⟩⟩
      (D.mem_replace_bentArcs hK hst.left hbox)
    rw [← e, ofSlab_toSlab hLH]
    exact hr
  · funext t
    rw [hL₀, hK₀, hL]
    simp [slabConj, hφ, toSlab_ofSlab hLH]
  · rw [ht]
    exact (he.trans (.of_curve_eq (by rw [hL']; rfl))).move Θ (fun _ => rfl) (fun _ => rfl)
      subset_rfl

end Canon.Clasper.RouteData
