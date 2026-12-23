import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFieldGraph
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFlatten
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabGapGraphs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Horizontal fields near a face

Near a face the fields of a slab band can be made horizontal by one map of framed points, which
keeps the horizontal ones and is also a homotopy of each band whose other framed points are among
those of the first.

## Main results

* `Canon.IsSlabBand.exists_flatFace_bottom`, `Canon.IsSlabBand.exists_flatFace_top`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l k : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- Bands all whose framed points that are not horizontal are among those of `S` are homotopic to
their images under `Φ`. -/
def IsFlattening (Φ : E × E → E × E) (S : Set (E × E)) : Prop :=
  (∀ x, (Φ x).1 = x.1) ∧ (∀ x, x.2 2 = 0 → Φ x = x) ∧
  ∀ ⦃n m a l : ℕ⦄ ⦃e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m⦄ ⦃γ W : Fin a ⊕ Fin l → ℝ → E⦄,
    IsSlabBand e γ W → (∀ x ∈ slabFramedPoints γ W, x.2 2 = 0 ∨ x ∈ S) →
    ∃ W', IsSlabBand e γ W' ∧ SlabHomotopic e (γ, W) (γ, W') ∧
      slabFramedPoints γ W' = Φ '' slabFramedPoints γ W

/-- Near a level of graphs ordered there, with horizontal fields in the half plane of the ends
there, the fields can be made horizontal. -/
theorem exists_flat_level {S : Set (E × E)} {c η : ℝ} (hη : 0 < η) {q V : Fin k → ℝ → E}
    (hq : ∀ j, ContDiff ℝ ∞ (q j)) (hV : ∀ j, ContDiff ℝ ∞ (V j)) (hq2 : ∀ j z, q j z 2 = z)
    (hord : StrictMono fun j => q j c 0) (hend : ∀ j, V j c 2 = 0 ∧ V j c 1 < V j c 0)
    (hS : ∀ x ∈ S, |x.1 2 - c| ≤ η → ∃ j, x = (q j (x.1 2), V j (x.1 2))) :
    ∃ w > (0 : ℝ), w ≤ η ∧ ∃ (V' : Fin k → ℝ → E) (Φ : E × E → E × E),
      IsFlattening Φ S ∧ (∀ j, ContDiff ℝ ∞ (V' j)) ∧ (V' · c) = (V · c) ∧
      (∀ j z, Φ (q j z, V j z) = (q j z, V' j z)) ∧ ∀ j z, |z - c| ≤ w → V' j z 2 = 0 := by
  obtain ⟨A, hA⟩ : ∃ A, ∀ j, A < q j c 0 := by
    obtain ⟨B, hB⟩ := (finite_range fun j => q j c 0).bddBelow
    exact ⟨B - 1, fun j => (sub_one_lt B).trans_le (hB (mem_range_self j))⟩
  set V₀ : Fin k → ℝ → E := fun j z => !₂[V j z 0, V j z 1, 0]
  have hV₀ : ∀ j, ContDiff ℝ ∞ (V₀ j) := fun j => (contDiff_piLp 2).2 fun r => by
    fin_cases r <;> simp [V₀]
    exacts [(EuclideanSpace.proj (0 : Fin 3)).contDiff.comp (hV j),
      (EuclideanSpace.proj (1 : Fin 3)).contDiff.comp (hV j), contDiff_const]
  obtain ⟨η₁, ⟨⟨hG, hG₀⟩, hη₁η⟩, hη₁⟩ :=
    ((((eventually_isGapGraphs (i := (0 : Fin (k + 1))) hq hV hq2 hord (u := A) (w := A)
      (fun j hj => absurd hj (by simp)) (fun j _ => hA j) hend).and
      (eventually_isGapGraphs (i := (0 : Fin (k + 1))) hq hV₀ hq2 hord (u := A) (w := A)
        (fun j hj => absurd hj (by simp)) (fun j _ => hA j)
        fun j => ⟨by simp [V₀], by simpa [V₀] using (hend j).2⟩)).and
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ η from
        nhdsWithin_le_nhds (eventually_le_nhds hη))).and eventually_mem_nhdsWithin).exists
  have hη₁' : (0 : ℝ) < η₁ := hη₁
  let χ : ContDiffBump c := ⟨η₁ / 2, η₁, half_pos hη₁', half_lt_self hη₁'⟩
  have hsupp : ∀ z, χ z ≠ 0 → z ∈ Icc (c - η₁) (c + η₁) := fun z hz => by
    by_contra hne
    refine hz (χ.zero_of_le_dist ?_)
    rw [Real.dist_eq]
    by_contra hlt
    exact hne ⟨by linarith [(abs_lt.1 (not_le.1 hlt)).1], by linarith [(abs_lt.1 (not_le.1 hlt)).2]⟩
  refine ⟨η₁ / 2, half_pos hη₁', (half_le_self hη₁'.le).trans hη₁η,
    fun j z => (flattenField χ (q j z, V j z)).2, flattenField χ,
    ⟨fun _ => rfl, fun x hx => flattenField_eq_self (.inl hx),
      fun n m a l e γ W hb hpts => ?_⟩, fun j => ?_, funext fun j => ?_, fun j z => rfl,
      fun j z hz => ?_⟩
  · refine hb.exists_flattened (s := Icc (c - η₁) (c + η₁)) hq hq2
      (fun z hz => (hG.strictMono z hz).injective) (fun z hz => hG.half_plane z hz)
      (fun z hz j => by simpa [V₀] using hG₀.half_plane z hz j) (fun x hx hz => ?_) χ.contDiff
      (fun z => ⟨χ.nonneg, χ.le_one⟩) hsupp
    refine (hpts x hx).imp_right fun hxS => hS x hxS ((abs_le.2 ⟨?_, ?_⟩).trans hη₁η)
    · linarith [hz.1]
    · linarith [hz.2]
  · refine (contDiff_piLp 2).2 fun r => ?_
    have hr := fun r : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp (hV j)
    fin_cases r <;> simp [flattenField, hq2]
    exacts [hr 0, hr 1, (contDiff_const.sub χ.contDiff).mul (hr 2)]
  · exact congrArg Prod.snd (flattenField_eq_self (x := (q j c, V j c)) (.inl (hend j).1))
  · have h1 : χ z = 1 :=
      χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hz)
    simp [flattenField, hq2, h1]

/-- The framed points of a flattened band on a set of levels. -/
lemma IsFlattening.image_inter {Φ : E × E → E × E} {S : Set (E × E)} (h : IsFlattening Φ S)
    (T : Set (E × E)) (s : Set ℝ) :
    Φ '' T ∩ {x | x.1 2 ∈ s} = Φ '' (T ∩ {x | x.1 2 ∈ s}) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, by simpa [h.1] using hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by simpa [h.1] using hs⟩

/-- Near the bottom the fields of a band can be made horizontal. -/
theorem IsSlabBand.exists_flatFace_bottom (h : IsSlabBand e γ W) :
    ∃ w > (0 : ℝ), ∃ (q V : Fin n → ℝ → E) (Φ : E × E → E × E),
      IsFlattening Φ (slabFramedPoints γ W) ∧ (∀ j, ContDiff ℝ ∞ (q j)) ∧
      (∀ j, ContDiff ℝ ∞ (V j)) ∧ (∀ j z, q j z 2 = z) ∧
      (∀ j, q j 0 = γ (.inl (e.symm (.inl j)).1) (((e.symm (.inl j)).2 : ℕ) : ℝ)) ∧
      (∀ j, V j 0 1 < V j 0 0) ∧ (∀ j, ∀ z ∈ Icc 0 w, V j z 2 = 0) ∧
      ∀ δ ≤ w, Φ '' slabFramedPoints γ W ∩ {x | x.1 2 ∈ Icc 0 δ} =
        ⋃ j, (fun z => (q j z, V j z)) '' Icc 0 δ := by
  obtain ⟨η, hη, q, V, hq, hV, hq2, hend, hpts⟩ := h.exists_fieldGraph_bottom
  have hmem : ∀ x ∈ slabFramedPoints γ W, x.1 2 ≤ η →
      ∃ j, x.1 2 ∈ Icc 0 η ∧ x = (q j (x.1 2), V j (x.1 2)) := fun x hx hz => by
    have hx' : x ∈ ⋃ j, (fun z => (q j z, V j z)) '' Icc 0 η := hpts ▸ ⟨hx, hz⟩
    obtain ⟨j, z, hz', rfl⟩ := mem_iUnion.1 hx'
    exact ⟨j, by rw [hq2]; exact hz', by rw [hq2]⟩
  have hend' : ∀ j, V j 0 2 = 0 ∧ V j 0 1 < V j 0 0 := fun j => by
    rw [(hend j).2]; exact h.end_field _ _
  obtain ⟨w, hw, hwη, V', Φ, hΦ, hV', hV0, hΦq, hflat⟩ :=
      exists_flat_level (S := slabFramedPoints γ W)
    (c := 0) hη hq hV hq2
    (fun i j hij => by simpa [(hend _).1] using h.bottom_strictMono hij) hend' fun x hx hz =>
      (hmem x hx (by linarith [(abs_le.1 hz).2])).imp fun _ => And.right
  refine ⟨w, hw, q, V', Φ, hΦ, hq, hV', hq2, fun j => (hend j).1, fun j => ?_,
    fun j z hz => hflat j z (by rw [sub_zero, abs_of_nonneg hz.1]; exact hz.2), fun δ hδ => ?_⟩
  · rw [show V' j 0 = V j 0 from congrFun hV0 j]
    exact (hend' j).2
  rw [hΦ.image_inter]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
    obtain ⟨j, -, he⟩ := hmem x hx (hz.2.trans (hδ.trans hwη))
    exact mem_iUnion.2 ⟨j, _, hz, by conv_rhs => rw [he, hΦq]⟩
  · rintro _ hy
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hy
    have hmem' : (q j z, V j z) ∈ slabFramedPoints γ W ∩ {x | x.1 2 ≤ η} := hpts ▸
      mem_iUnion.2 ⟨j, z, ⟨hz.1, hz.2.trans (hδ.trans hwη)⟩, rfl⟩
    exact ⟨(q j z, V j z), ⟨hmem'.1, by simpa [hq2] using hz⟩, hΦq j z⟩

/-- Near the top the fields of a band can be made horizontal. -/
theorem IsSlabBand.exists_flatFace_top (h : IsSlabBand e γ W) :
    ∃ w > (0 : ℝ), ∃ (q V : Fin m → ℝ → E) (Φ : E × E → E × E),
      IsFlattening Φ (slabFramedPoints γ W) ∧ (∀ j, ContDiff ℝ ∞ (q j)) ∧
      (∀ j, ContDiff ℝ ∞ (V j)) ∧ (∀ j z, q j z 2 = z) ∧
      (∀ j, q j 1 = γ (.inl (e.symm (.inr j)).1) (((e.symm (.inr j)).2 : ℕ) : ℝ)) ∧
      (∀ j, V j 1 1 < V j 1 0) ∧ (∀ j, ∀ z ∈ Icc (1 - w) 1, V j z 2 = 0) ∧
      ∀ δ ≤ w, Φ '' slabFramedPoints γ W ∩ {x | x.1 2 ∈ Icc (1 - δ) 1} =
        ⋃ j, (fun z => (q j z, V j z)) '' Icc (1 - δ) 1 := by
  obtain ⟨η, hη, q, V, hq, hV, hq2, hend, hpts⟩ := h.exists_fieldGraph_top
  have hmem : ∀ x ∈ slabFramedPoints γ W, 1 - η ≤ x.1 2 →
      ∃ j, x = (q j (x.1 2), V j (x.1 2)) := fun x hx hz => by
    have hx' : x ∈ ⋃ j, (fun z => (q j z, V j z)) '' Icc (1 - η) 1 := hpts ▸ ⟨hx, hz⟩
    obtain ⟨j, z, -, rfl⟩ := mem_iUnion.1 hx'
    exact ⟨j, by rw [hq2]⟩
  have hend' : ∀ j, V j 1 2 = 0 ∧ V j 1 1 < V j 1 0 := fun j => by
    rw [(hend j).2]; exact h.end_field _ _
  obtain ⟨w, hw, hwη, V', Φ, hΦ, hV', hV0, hΦq, hflat⟩ :=
      exists_flat_level (S := slabFramedPoints γ W)
    (c := 1) hη hq hV hq2
    (fun i j hij => by simpa [(hend _).1] using h.top_strictMono hij) hend' fun x hx hz =>
      hmem x hx (by linarith [(abs_le.1 hz).1])
  refine ⟨w, hw, q, V', Φ, hΦ, hq, hV', hq2, fun j => (hend j).1, fun j => ?_, fun j z hz =>
    hflat j z (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz.2)]; linarith [hz.1]),
    fun δ hδ => ?_⟩
  · rw [show V' j 1 = V j 1 from congrFun hV0 j]
    exact (hend' j).2
  rw [hΦ.image_inter]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
    obtain ⟨j, he⟩ := hmem x hx (by linarith [hz.1])
    exact mem_iUnion.2 ⟨j, _, hz, by conv_rhs => rw [he, hΦq]⟩
  · rintro _ hy
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hy
    have hmem' : (q j z, V j z) ∈ slabFramedPoints γ W ∩ {x | 1 - η ≤ x.1 2} := hpts ▸
      mem_iUnion.2 ⟨j, z, ⟨by linarith [hz.1], hz.2⟩, rfl⟩
    exact ⟨(q j z, V j z), ⟨hmem'.1, by simpa [hq2] using hz⟩, hΦq j z⟩

end Canon
