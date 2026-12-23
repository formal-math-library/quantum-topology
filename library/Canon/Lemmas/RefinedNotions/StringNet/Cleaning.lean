import Canon.Lemmas.BordismPresentation.StringNet.Marked.Cut
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation
import Canon.Lemmas.RefinedNotions.StringNet.FillingShift
import Canon.Lemmas.RefinedNotions.StringNet.Trim

/-!
# Coloured graphs lifted out of the glued discs

A change of the height that lifts the deep parts of the collars above the boundary circles moves
every closed set off the marked points out of the glued discs. Of a graph that leaves the marked
points only the straight beginnings of the edges there remain in the discs.

## Main results

* `RefinedNotions.StringNet.exists_lift`: such changes of the height.
* `RefinedNotions.StringNet.IsFilling.exists_disjoint`: closed sets off the marked points.
* `RefinedNotions.StringNet.IsFilling.exists_isClean`: graphs that leave the marked points.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t v u

/-- **A change of the height upwards** that lifts a given height above zero and moves nothing above
the height one and far down. -/
theorem exists_lift (m : ℝ) : ∃ f : ℝ ≃o ℝ, IsCollarChange f ∧
    (∃ s t, ∀ y ∉ Icc s t, f y = y) ∧ (∀ y, y ≤ f y) ∧ 0 < f m := by
  rcases lt_or_ge 0 m with hm | hm
  · exact ⟨OrderIso.refl ℝ, ⟨hasPieces_refl, fun _ _ => rfl⟩, ⟨0, 0, fun _ _ => rfl⟩,
      fun _ => le_rfl, hm⟩
  have h1 : 0 < 3 / 2 - m := by linarith
  have h2 : 0 < 2 * (1 - m) := by linarith
  set g₁ := affineIso h1 (m - 1 - (3 / 2 - m) * (m - 1))
  set g₂ := affineIso (inv_pos.2 h2) (1 - (2 * (1 - m))⁻¹)
  have e : ∀ y, maxIso (OrderIso.refl ℝ) (minIso g₁ g₂) y = max y (min (g₁ y) (g₂ y)) :=
    fun _ => rfl
  have e₁ : ∀ y, g₁ y = y + (1 / 2 - m) * (y - (m - 1)) := fun y => by
    rw [affineIso_apply]
    ring
  have e₂ : ∀ y, g₂ y = 1 + (2 * (1 - m))⁻¹ * (y - 1) := fun y => by
    rw [affineIso_apply]
    ring
  have hi : (2 * (1 - m))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hu : ∀ y, 1 ≤ y → maxIso (OrderIso.refl ℝ) (minIso g₁ g₂) y = y := fun y hy =>
    (e y).trans (max_eq_left (min_le_of_right_le (by rw [e₂]; nlinarith)))
  refine ⟨maxIso (OrderIso.refl ℝ) (minIso g₁ g₂),
    ⟨hasPieces_refl.max ((hasPieces_affineIso _ _).min (hasPieces_affineIso _ _)), hu⟩,
    ⟨m - 1, 1, fun y hy => ?_⟩, fun y => le_max_left _ _, ?_⟩
  · rcases lt_or_ge y (m - 1) with h | h
    · exact (e y).trans (max_eq_left (min_le_of_left_le (by rw [e₁]; nlinarith)))
    · exact hu y (not_lt.1 fun h' => hy ⟨h, h'.le⟩)
  · rw [e]
    refine lt_max_of_lt_right (lt_min ?_ ?_)
    · rw [e₁]
      linarith
    · rw [e₂, inv_mul_eq_div, show (m - 1) / (2 * (1 - m)) = -(1 / 2) by
        rw [div_eq_iff h2.ne']
        ring]
      norm_num

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}
  {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}

namespace IsFilling

/-- The points that a change of the height moves into a disc are its centre or lie deep in its
collar. -/
theorem eq_or_of_fill_eq (H : IsFilling c τ ι h) {f : ℝ ≃o ℝ} {m : ℝ} (hf : 0 < f m) {x : T}
    {a : A} {z : ℂ} (hz : z ∈ unitSquare) (e : fill ι (c.shift f) x = h a z) :
    (x = h a squareCentre ∧ z = squareCentre) ∨
      ∃ y : Cylinder, y.2 < m ∧ x = ι (c.map a y) ∧ z = polar (heightMap f y) := by
  by_cases hx : x ∈ range ι
  · obtain ⟨x, rfl⟩ := hx
    rw [fill_apply H.isSurfaceEmbedding.injective] at e
    rcases H.eq_or_exists a hz with rfl | ⟨w, hw, hwz⟩
    · exact (H.apply_ne _ a e).elim
    refine .inr ⟨heightMap f.symm w, f.symm_apply_lt.2 (hw.trans_lt hf), congrArg ι
      (c.shift_eq_map_iff.1 (H.isSurfaceEmbedding.injective (e.trans hwz.symm))), ?_⟩
    rw [show heightMap f (heightMap f.symm w) = w from Prod.ext rfl (f.apply_symm_apply w.2)]
    exact (H.disc a).injOn hz (polar_mem hw) (hwz.symm.trans (H.collar a w hw))
  · rw [fill_of_notMem _ hx] at e
    rw [H.range_eq, mem_compl_iff, not_not] at hx
    obtain ⟨b, rfl⟩ := hx
    have hc := openUnitSquare_subset squareCentre_mem
    obtain rfl : b = a := by_contra fun hab =>
      disjoint_left.1 (H.disjoint_disc hab) ⟨_, hc, rfl⟩ ⟨z, hz, e.symm⟩
    exact .inl ⟨rfl, (H.disc b).injOn hz hc e.symm⟩

variable [Finite A]

/-- A closed set off the marked points lies above some height of all collars. -/
theorem exists_height_forall (H : IsFilling c τ ι h) {K : Set T} (hK : IsClosed K)
    (hP : ∀ a, h a squareCentre ∉ K) :
    ∃ m ≤ (0 : ℝ), ∀ a, ∀ x : Cylinder, x.2 < m → ι (c.map a x) ∉ K := by
  choose m hm using fun a => H.exists_height hK (hP a)
  obtain ⟨l, hl⟩ := (finite_range m).bddBelow
  exact ⟨min 0 l, min_le_left _ _, fun a x hx =>
    hm a x ((hx.le.trans (min_le_right _ _)).trans (hl ⟨a, rfl⟩))⟩

/-- **A closed set off the marked points is moved out of the discs** by every change of the height
that lifts a certain height above zero. -/
theorem exists_disjoint (H : IsFilling c τ ι h) {K : Set T} (hK : IsClosed K)
    (hP : Disjoint K (range fun a => h a squareCentre)) : ∃ m : ℝ, ∀ f : ℝ ≃o ℝ, 0 < f m → ∀ a,
      Disjoint (fill ι (c.shift f) '' K) (h a '' unitSquare) := by
  obtain ⟨m, -, hm⟩ := H.exists_height_forall hK fun a ha => disjoint_left.1 hP ha ⟨a, rfl⟩
  refine ⟨m, fun f hf a => disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, e⟩
  rcases H.eq_or_of_fill_eq hf hz e.symm with ⟨rfl, -⟩ | ⟨y, hy, rfl, -⟩
  · exact disjoint_left.1 hP hx ⟨a, rfl⟩
  · exact hm a y hy hx

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] {V : A → C}

/-- **Of a graph that leaves the marked points** only straight pieces of the edges there remain in
the discs after every change of the height that lifts a certain height above zero. -/
theorem exists_isClean (H : IsFilling c τ ι h)
    (G : MarkedGraph τ (range fun a => h a squareCentre) (ray h) V) :
    ∃ m : ℝ, ∀ f : ℝ ≃o ℝ, 0 < f m → IsClean h (mapData (fill ι (c.shift f)) G.1.toGraphData) := by
  have := τ.t2Space
  obtain ⟨G', K, hK, hKa, hag, -⟩ := G.2.exists_cut (finite_range _) one_pos
  have hV : (range G.1.vertex \ range fun a => h a squareCentre).Finite := (finite_range _).sdiff
  obtain ⟨m, h0, hm⟩ := H.exists_height_forall ((isClosed_support G').union hV.isClosed) fun a ha =>
    ha.elim (fun ha => support_subset_part G' ha ⟨a, rfl⟩) fun ha => ha.2 ⟨a, rfl⟩
  refine ⟨m, fun f hf => ⟨fun a z hz hx => ?_, fun a w hw => ?_⟩⟩
  · rw [support_mapData] at hx
    obtain ⟨x, hx, e⟩ := hx
    rcases H.eq_or_of_fill_eq hf hz e with ⟨-, rfl⟩ | ⟨y, hy, rfl, rfl⟩
    · norm_num [squareCentre]
    obtain ⟨b, t, ht, e'⟩ := mem_iUnion.1 (hKa (by_contra fun hxK =>
      hm a y hy (.inl (support_sdiff_subset hK hag.1 ⟨hx, hxK⟩))))
    have hy0 : y.2 ≤ 0 := (hy.trans_le h0).le
    rw [ray_apply, H.collar a y hy0] at e'
    have ht' := mem_unitSquare_half (s := 1 / 2 + t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain rfl : b = a := by_contra fun hab =>
      disjoint_left.1 (H.disjoint_disc hab) ⟨_, ht', rfl⟩ ⟨_, polar_mem hy0, e'.symm⟩
    replace e' := (H.disc b).injOn ht' (polar_mem hy0) e'
    obtain ⟨r, rfl⟩ := exists_radius_eq (r := t) (ht.1.lt_of_ne fun h0 => polar_ne y (by
      rw [← e', ← h0]
      simp [squareCentre]))
    obtain rfl : y = proj ⟨1 / 2, r⟩ := injective_polar (by rw [polar_half, lineMap_rim, e'])
    rw [show heightMap f (proj ⟨1 / 2, r⟩) = proj ⟨1 / 2, f r⟩ from rfl, polar_half, lineMap_rim]
    exact ⟨rfl, le_add_of_nonneg_right (half_pos (radius_pos _)).le⟩
  · obtain ⟨z, hz, e⟩ := hw
    rcases H.eq_or_of_fill_eq hf hz e.symm with ⟨-, rfl⟩ | ⟨y, hy, e', -⟩
    · exact e.symm
    · exact (hm a y hy (.inr ⟨⟨w, e'⟩, fun ⟨b, hb⟩ => H.apply_ne _ b hb.symm⟩)).elim

end IsFilling

end RefinedNotions.StringNet
