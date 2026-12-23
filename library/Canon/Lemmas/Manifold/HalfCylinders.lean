/-
Half-cylinders attached to oriented cobordisms.
-/
import Canon.Lemmas.Manifold.CylindricalEnd
import Canon.Manifold.OrientedCobordism

/-!
# Oriented cobordisms with half-cylinders

A compact oriented cobordism is completed by a half-cylinder at negative times over its incoming
end and one at positive times over its outgoing end.

## Main definitions

* `Manifold.HalfCylinders oM oM' oW j`: the completed cobordism.

## Main results

* `Manifold.IsOrientedCobordism.nonempty_halfCylinders`: every compact cobordism can be completed.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Manifold

variable {m : ℕ} {M M' W : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M'] [IsManifold (𝓡 m) ∞ M']
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- The manifold `W`, whose boundary is parametrised by the disjoint union of `M` and `M'`, with
half-cylinders attached: a manifold without boundary with an end over `M` at negative times and one
over `M'` at positive times, in which `W` is what lies between the times `-1` and `1`. The cylinders
are continued to all times by collars of the ends. -/
structure HalfCylinders (oM : Orientation (𝓡 m) M) (oM' : Orientation (𝓡 m) M')
    (oW : Orientation (𝓡∂ (m + 1)) W) (j : M ⊕ M' → W) where
  /-- The points. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) carrier]
  [isManifold : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ carrier]
  [t2Space : T2Space carrier]
  /-- The orientation. -/
  orientation : Orientation (𝓘(ℝ, ℝ).prod (𝓡 m)) carrier
  /-- The half-cylinder at negative times. -/
  incoming : ℝ × M → carrier
  /-- The half-cylinder at positive times. -/
  outgoing : ℝ × M' → carrier
  /-- The manifold between them. -/
  body : W → carrier
  /-- The map to the manifold which projects the half-cylinders onto the boundary. -/
  collapse : carrier → W
  contMDiff_incoming : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ incoming
  contMDiff_outgoing : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ outgoing
  injective_incoming : Injective incoming
  injective_outgoing : Injective outgoing
  preserves_incoming : (lineOrientation.prod oM).Preserves orientation incoming
  preserves_outgoing : (lineOrientation.prod oM').Preserves orientation outgoing
  disjoint : Disjoint (range incoming) (range outgoing)
  isClosed_incoming (a : ℝ) : IsClosed (incoming '' {p | p.1 ≤ a})
  isClosed_outgoing (a : ℝ) : IsClosed (outgoing '' {p | a ≤ p.1})
  isCompact (r : ℝ) : IsCompact (incoming '' {p | p.1 < -r} ∪ outgoing '' {p | r < p.1})ᶜ
  contMDiff_body : ContMDiff (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ body
  injective_body : Injective body
  preserves_body : oW.Preserves orientation body
  body_inl (y : M) : body (j (.inl y)) = incoming (-1, y)
  body_inr (y : M') : body (j (.inr y)) = outgoing (1, y)
  range_body : range body = (incoming '' {p | p.1 < -1} ∪ outgoing '' {p | 1 < p.1})ᶜ
  contMDiff_collapse : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ collapse
  collapse_incoming (t : ℝ) (y : M) : t ≤ 1 → collapse (incoming (t, y)) = j (.inl y)
  collapse_outgoing (t : ℝ) (y : M') : -1 ≤ t → collapse (outgoing (t, y)) = j (.inr y)
  exists_homotopy : ∃ G : unitInterval × W → W, Continuous G ∧
    (∀ t, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ fun w => G (t, w)) ∧
      (∀ w, G (0, w) = w) ∧ ∀ w, G (1, w) = collapse (body w)

variable {oM : Orientation (𝓡 m) M} {oM' : Orientation (𝓡 m) M'}
  {oW : Orientation (𝓡∂ (m + 1)) W} {j : M ⊕ M' → W}

/-- **Half-cylinders can be attached** to a compact oriented cobordism. -/
theorem IsOrientedCobordism.nonempty_halfCylinders [T2Space W] [CompactSpace W] [CompactSpace M]
    [CompactSpace M'] (h : IsOrientedCobordism oM oM' oW j) :
    Nonempty (HalfCylinders oM oM' oW j) := by
  obtain ⟨V, _, _, _, _, oV, e, f, r, hes, hei, heo, hcl, hcp, hfs, hfi, hfo, hfj, hfr, hr, hre,
    hG⟩ := h.2.exists_cylindricalEnd h.1
  let a : ℝ × M → ℝ × (M ⊕ M') := Prod.map (fun s => -1 - s) Sum.inl
  let b : ℝ × M' → ℝ × (M ⊕ M') := Prod.map (fun s => s - 1) Sum.inr
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ a :=
    (contDiff_const.sub contDiff_id).contMDiff.prodMap .inl
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ b :=
    (contDiff_id.sub contDiff_const).contMDiff.prodMap .inr
  have hda : ∀ t, HasDerivAt (fun s : ℝ => -1 - s) (-1) t := fun t => (hasDerivAt_id t).const_sub _
  have hdb : ∀ t, HasDerivAt (fun s : ℝ => s - 1) 1 t := fun t => (hasDerivAt_id t).sub_const _
  have hao : (lineOrientation.prod oM).Preserves (lineOrientation.prod ((-oM).sum oM')) a := by
    rw [← Orientation.neg_prod_neg lineOrientation ((-oM).sum oM'), Orientation.neg_sum,
      Orientation.neg_neg]
    exact Orientation.Preserves.prodMap
      (fun t => Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hda t) (by norm_num) _)
      (Orientation.preserves_inl oM (-oM'))
      (fun t => (hda t).differentiableAt.mdifferentiableAt)
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp))
  have hbo : (lineOrientation.prod oM').Preserves (lineOrientation.prod ((-oM).sum oM')) b :=
    Orientation.Preserves.prodMap
      (fun t => Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hdb t) one_pos _)
      (Orientation.preserves_inr (-oM) oM')
      (fun t => (hdb t).differentiableAt.mdifferentiableAt)
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))
  have hai : Injective a := sub_right_injective.prodMap Sum.inl_injective
  have hbi : Injective b := sub_left_injective.prodMap Sum.inr_injective
  have hfar : ∀ r : ℝ, (e ∘ a) '' {p | p.1 < -r} ∪ (e ∘ b) '' {p | r < p.1} =
      e '' {p | r - 1 < p.1} := fun r => by
    rw [image_comp, image_comp, ← image_union]
    congr 1
    ext ⟨t, y | y⟩
    · constructor
      · rintro (⟨p, hp, h⟩ | ⟨p, -, h⟩)
        · have h1 : -1 - p.1 = t := congrArg Prod.fst h
          have h2 : p.1 < -r := hp
          show r - 1 < t
          linarith
        · exact (Sum.inr_ne_inl (congrArg Prod.snd h)).elim
      · intro hp
        have h2 : r - 1 < t := hp
        exact .inl ⟨(-1 - t, y), by show -1 - t < -r; linarith,
          Prod.ext (by show -1 - (-1 - t) = t; ring) rfl⟩
    · constructor
      · rintro (⟨p, -, h⟩ | ⟨p, hp, h⟩)
        · exact (Sum.inl_ne_inr (congrArg Prod.snd h)).elim
        · have h1 : p.1 - 1 = t := congrArg Prod.fst h
          have h2 : r < p.1 := hp
          show r - 1 < t
          linarith
      · intro hp
        have h2 : r - 1 < t := hp
        exact .inr ⟨(t + 1, y), by show r < t + 1; linarith,
          Prod.ext (by show t + 1 - 1 = t; ring) rfl⟩
  refine ⟨{
    carrier := V
    orientation := oV
    incoming := e ∘ a
    outgoing := e ∘ b
    body := f
    collapse := r
    contMDiff_incoming := hes.comp ha
    contMDiff_outgoing := hes.comp hb
    injective_incoming := hei.comp hai
    injective_outgoing := hei.comp hbi
    preserves_incoming := fun p => (heo _).comp (hao p) (hes.mdifferentiable (by simp) _)
      (ha.mdifferentiable (by simp) _)
    preserves_outgoing := fun p => (heo _).comp (hbo p) (hes.mdifferentiable (by simp) _)
      (hb.mdifferentiable (by simp) _)
    disjoint := ?_
    isClosed_incoming := fun s => ?_
    isClosed_outgoing := fun s => ?_
    isCompact := fun s => by rw [hfar]; exact hcp _
    contMDiff_body := hfs
    injective_body := hfi
    preserves_body := hfo
    body_inl := fun y => (hfj _).trans
      (congrArg e (Prod.ext (by show (0 : ℝ) = -1 - -1; norm_num) rfl))
    body_inr := fun y => (hfj _).trans
      (congrArg e (Prod.ext (by show (0 : ℝ) = 1 - 1; norm_num) rfl))
    range_body := by rw [hfar, hfr, sub_self]
    contMDiff_collapse := hr
    collapse_incoming := fun t y ht => hre _ _ (by show -2 ≤ -1 - t; linarith)
    collapse_outgoing := fun t y ht => hre _ _ (by show -2 ≤ t - 1; linarith)
    exists_homotopy := hG }⟩
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Sum.inr_ne_inl (congrArg Prod.snd (hei hq))
  · rw [image_comp]
    convert hcl (-1 - s) (range Sum.inl) isClosed_range_inl using 2
    ext ⟨t, z⟩
    constructor
    · rintro ⟨p, hp, h⟩
      have h1 : -1 - p.1 = t := congrArg Prod.fst h
      have h2 : p.1 ≤ s := hp
      exact ⟨by show -1 - s ≤ t; linarith, _, congrArg Prod.snd h⟩
    · rintro ⟨ht, y, rfl⟩
      have h2 : -1 - s ≤ t := ht
      exact ⟨(-1 - t, y), by show -1 - t ≤ s; linarith,
        Prod.ext (by show -1 - (-1 - t) = t; ring) rfl⟩
  · rw [image_comp]
    convert hcl (s - 1) (range Sum.inr) isClosed_range_inr using 2
    ext ⟨t, z⟩
    constructor
    · rintro ⟨p, hp, h⟩
      have h1 : p.1 - 1 = t := congrArg Prod.fst h
      have h2 : s ≤ p.1 := hp
      exact ⟨by show s - 1 ≤ t; linarith, _, congrArg Prod.snd h⟩
    · rintro ⟨ht, y, rfl⟩
      have h2 : s - 1 ≤ t := ht
      exact ⟨(t + 1, y), by show s ≤ t + 1; linarith,
        Prod.ext (by show t + 1 - 1 = t; ring) rfl⟩

namespace HalfCylinders

variable (X : HalfCylinders oM oM' oW j)

instance : TopologicalSpace X.carrier := X.topologicalSpace

instance : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) X.carrier := X.chartedSpace

instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ X.carrier := X.isManifold

instance : T2Space X.carrier := X.t2Space

/-- The completed cobordism is the union of the parts within finite times. -/
instance : SigmaCompactSpace X.carrier := by
  refine ⟨fun n : ℕ => _, fun n => X.isCompact n, eq_univ_of_forall fun x => ?_⟩
  rw [mem_iUnion]
  by_cases hx : x ∈ range X.incoming
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨n, hn⟩ := exists_nat_ge (-p.1)
    refine ⟨n, ?_⟩
    rintro (⟨q, hq, h⟩ | ⟨q, -, h⟩)
    · rw [X.injective_incoming h] at hq
      exact absurd (show p.1 < -n from hq) (by linarith)
    · exact disjoint_left.1 X.disjoint (mem_range_self p) ⟨q, h⟩
  · by_cases hx' : x ∈ range X.outgoing
    · obtain ⟨p, rfl⟩ := hx'
      obtain ⟨n, hn⟩ := exists_nat_ge p.1
      refine ⟨n, ?_⟩
      rintro (⟨q, -, h⟩ | ⟨q, hq, h⟩)
      · exact hx ⟨q, h⟩
      · rw [X.injective_outgoing h] at hq
        exact absurd (show (n : ℝ) < p.1 from hq) (by linarith)
    · refine ⟨0, ?_⟩
      rintro (⟨q, -, h⟩ | ⟨q, -, h⟩)
      · exact hx ⟨q, h⟩
      · exact hx' ⟨q, h⟩

/-- If each component of the cobordism has a boundary, then each component has an end. -/
theorem exists_mem_end (h : ∀ w, ∃ z, j z ∈ connectedComponent w) (x : X.carrier) :
    ∃ y ∈ connectedComponent x,
      y ∈ X.incoming '' {p | p.1 < 0} ∨ y ∈ X.outgoing '' {p | 0 < p.1} := by
  by_cases hx : x ∈ range X.body
  · obtain ⟨w, rfl⟩ := hx
    obtain ⟨z, hz⟩ := h w
    refine ⟨X.body (j z), X.contMDiff_body.continuous.image_connectedComponent_subset w
      (mem_image_of_mem _ hz), ?_⟩
    rcases z with y | y
    · exact .inl ⟨(-1, y), neg_one_lt_zero (R := ℝ), (X.body_inl y).symm⟩
    · exact .inr ⟨(1, y), one_pos (α := ℝ), (X.body_inr y).symm⟩
  · rw [X.range_body, notMem_compl_iff] at hx
    refine ⟨x, mem_connectedComponent, hx.imp ?_ ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, (show p.1 < -1 from hp).trans neg_one_lt_zero, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, one_pos.trans (show 1 < p.1 from hp), rfl⟩

end HalfCylinders

end Manifold
