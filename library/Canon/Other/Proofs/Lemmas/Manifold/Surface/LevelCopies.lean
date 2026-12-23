import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.DiscreteProduct
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Copies of a two-sided surface at the levels of its bicollar

Finitely many levels of a bicollar of a compact surface are disjoint parallel copies of it. With
any locally constant choice of normals they form a two-sided properly embedded surface, each of
whose components is a component of the surface at one level. A two-sided surface is locally flat.

## Main results

* `Canon.IsTwoSided.exists_flat_chart`
* `Canon.isProperlyEmbeddedSurface_levelCopies`, `Canon.exists_bicollar_levelCopies`
* `Canon.connectedComponentIn_levelCopies`
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A two-sided surface is cut out of a chart of the 3-manifold by the last coordinate. -/
theorem IsTwoSided.exists_flat_chart (h : IsTwoSided S)
    (hS : IsTopologicalManifoldWithBoundary 2 S) {p : M} (hp : p ∈ S) :
    ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0 := by
  obtain ⟨w, hw, hw₀⟩ := h
  obtain ⟨c, hc⟩ := hS.exists_chart ⟨p, hp⟩
  have : Nonempty (S × Ioo (-1 : ℝ) 1) := ⟨(⟨p, hp⟩, ⟨0, by simp⟩)⟩
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  set W := hw.toOpenPartialHomeomorph w
  set j := isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ)
  refine ⟨W.symm.trans ((c.prod j).trans halfSpaceProdLine.toOpenPartialHomeomorph),
    ⟨⟨_, mem_univ _, hw₀ ⟨p, hp⟩⟩, ?_⟩, fun x hx => ?_⟩
  · show W.symm p ∈ ((c.prod j).trans halfSpaceProdLine.toOpenPartialHomeomorph).source
    have hp₀ : w (⟨p, hp⟩, ⟨0, by simp⟩) = p := hw₀ ⟨p, hp⟩
    rw [show W.symm p = (⟨p, hp⟩, ⟨0, by simp⟩) by
      conv_lhs => rw [← hp₀]
      exact hw.toOpenPartialHomeomorph_left_inv]
    exact ⟨⟨hc, mem_univ _⟩, mem_univ _⟩
  · obtain ⟨⟨z, -, rfl⟩, -⟩ := hx
    show _ ↔ (halfSpaceProdLine (c (W.symm (w z)).1, ((W.symm (w z)).2 : ℝ))).1 2 = 0
    rw [show W.symm (w z) = z from hw.toOpenPartialHomeomorph_left_inv,
      show (halfSpaceProdLine (c z.1, (z.2 : ℝ))).1 2 = z.2 from
        Fin.snoc_last (α := fun _ : Fin 3 => ℝ) (z.2 : ℝ) (WithLp.ofLp (c z.1).1)]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (congrArg (fun y => (y.2 : ℝ)) (hw.injective (hw₀ ⟨_, h⟩))).symm
    · rw [show z = (z.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h), hw₀]
      exact z.1.2

/-- The copies of a bicollared subset at some levels of its bicollar. -/
def levelCopies (e : S × Ioo (-1 : ℝ) 1 → M) (L : Set (Ioo (-1 : ℝ) 1)) : Set M :=
  e '' (univ ×ˢ L)

variable {e : S × Ioo (-1 : ℝ) 1 → M} {L : Set (Ioo (-1 : ℝ) 1)}

/-- The copies are the surface times the levels. -/
def levelCopiesHomeomorph (he : IsOpenEmbedding e) (L : Set (Ioo (-1 : ℝ) 1)) :
    S × L ≃ₜ levelCopies e L :=
  ((he.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).toHomeomorph).trans
    (Homeomorph.setCongr (by
      rw [levelCopies, range_comp, range_prodMap, range_id, Subtype.range_coe]))

/-- A copy sends a point of the surface and a level to the point of the bicollar there. -/
@[simp]
lemma levelCopiesHomeomorph_apply (he : IsOpenEmbedding e) (p : S × L) :
    (levelCopiesHomeomorph he L p : M) = e (p.1, p.2.1) := rfl

/-- Finitely many levels of an open interval are separated by some positive gap. -/
lemma exists_levelGap (hL : L.Finite) : ∃ r > 0, (∀ l ∈ L, |(l : ℝ)| + r < 1) ∧
    ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → 2 * r < |(l : ℝ) - l'| := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (∀ l ∈ L, |(l : ℝ)| + r < 1) ∧
      ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → 2 * r < |(l : ℝ) - l'| := by
    refine (hL.eventually_all.2 fun l _ => ?_).and
      (hL.eventually_all.2 fun l _ => hL.eventually_all.2 fun l' _ => ?_)
    · refine ((Filter.Tendsto.eventually_lt_const (v := |(l : ℝ)| + 0) ?_
        ((continuous_const_add |(l : ℝ)|).tendsto 0))).filter_mono nhdsWithin_le_nhds
      simpa using abs_lt.2 l.2
    · rcases eq_or_ne l l' with rfl | hne
      · exact Eventually.of_forall fun r h => absurd rfl h
      · refine ((Filter.Tendsto.eventually_lt_const (v := (2 : ℝ) * 0) ?_
          ((continuous_const_mul (2 : ℝ)).tendsto 0)).filter_mono
            nhdsWithin_le_nhds).mono fun r hr _ => hr
        simpa [sub_eq_zero] using fun h => hne (Subtype.ext h)
  obtain ⟨r, hr, hr0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  exact ⟨r, hr0, hr⟩

/-- The copies at finitely many levels have a bicollar inside that of the surface, with normals
pointing up or down as a locally constant sign prescribes. -/
theorem exists_bicollar_levelCopies (he : IsOpenEmbedding e) (hL : L.Finite) (σ : S × L → ℝ)
    (hσ : IsLocallyConstant σ) (hσ' : ∀ p, |σ p| = 1) :
    ∃ (r : ℝ) (c : levelCopies e L × Ioo (-1 : ℝ) 1 → M), 0 < r ∧ IsOpenEmbedding c ∧
      (∀ x, c (x, ⟨0, by simp⟩) = x) ∧
      ∀ (p : S × L) (t : Ioo (-1 : ℝ) 1), ∃ h : (p.2.1 : ℝ) + σ p * (r * t) ∈ Ioo (-1 : ℝ) 1,
        c (levelCopiesHomeomorph he L p, t) = e (p.1, ⟨_, h⟩) := by
  obtain ⟨r, hr, hin, hgap⟩ := exists_levelGap hL
  have : Finite L := hL.to_subtype
  have hlt : ∀ (p : S × L) (t : Ioo (-1 : ℝ) 1), |σ p * (r * t)| < r := fun p t => by
    rw [abs_mul, hσ', one_mul, abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (abs_lt.2 t.2)
  have hmem : ∀ (p : S × L) (t : Ioo (-1 : ℝ) 1),
      (p.2.1 : ℝ) + σ p * (r * t) ∈ Ioo (-1 : ℝ) 1 := fun p t =>
    abs_lt.1 ((abs_add_le _ _).trans_lt (by linarith [hlt p t, hin _ p.2.2]))
  let Φ : (S × L) × Ioo (-1 : ℝ) 1 → S × Ioo (-1 : ℝ) 1 := fun q =>
    (q.1.1, ⟨_, hmem q.1 q.2⟩)
  have hΦc : Continuous Φ := by
    have := hσ.continuous
    fun_prop
  have hΦi : Function.Injective Φ := by
    rintro ⟨⟨x, l⟩, t⟩ ⟨⟨x', l'⟩, t'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
    have h2 : (l.1 : ℝ) + σ (x, l) * (r * t) = l'.1 + σ (x, l') * (r * t') :=
      congrArg Subtype.val h2
    obtain rfl : l = l' := by
      by_contra hne
      have := hgap _ l.2 _ l'.2 fun e => hne (Subtype.ext e)
      rw [show (l.1 : ℝ) - l'.1 = σ (x, l') * (r * t') - σ (x, l) * (r * t) by linarith] at this
      linarith [abs_sub (σ (x, l') * (r * t')) (σ (x, l) * (r * t)), hlt (x, l) t, hlt (x, l') t']
    have h0 : σ (x, l) ≠ 0 := fun e => by simpa [e] using hσ' (x, l)
    have : (t : ℝ) = t' := mul_left_cancel₀ hr.ne' (mul_left_cancel₀ h0 (by linarith))
    rw [Subtype.ext this]
  have hΦo : IsOpenMap Φ := by
    refine isOpenMap_iff_nhds_le.2 ?_
    rintro ⟨⟨x, l⟩, t⟩ s hs
    rw [mem_map, nhds_prod_eq, mem_prod_iff] at hs
    obtain ⟨A, hA, B, hB, hAB⟩ := hs
    have h0 : σ (x, l) ≠ 0 := fun e => by simpa [e] using hσ' (x, l)
    have hA' : {y : S | σ (y, l) = σ (x, l) ∧ (y, l) ∈ A} ∈ 𝓝 x :=
      Filter.inter_mem
        ((hσ.isOpen_fiber _).preimage (by fun_prop : Continuous fun y : S => (y, l))
          |>.mem_nhds rfl)
        ((by fun_prop : Continuous fun y : S => (y, l)).continuousAt hA)
    let g : Ioo (-1 : ℝ) 1 → ℝ := fun s' => ((s' : ℝ) - l.1) / (σ (x, l) * r)
    have hgc : Continuous g := by fun_prop
    have hgt : g ⟨_, hmem (x, l) t⟩ = t := by
      simp only [g]; field_simp; ring
    obtain ⟨B', hB', rfl⟩ : ∃ B' ∈ 𝓝 (t : ℝ), Subtype.val ⁻¹' B' = B := by
      rw [nhds_subtype_eq_comap, mem_comap] at hB
      obtain ⟨B', hB', hsub⟩ := hB
      exact ⟨B' ∪ Subtype.val '' B, mem_of_superset hB' subset_union_left, by
        rw [preimage_union, preimage_image_eq _ Subtype.val_injective, union_eq_right.2 hsub]⟩
    have hB'' : g ⁻¹' (B' ∩ Ioo (-1) 1) ∈ 𝓝 (⟨_, hmem (x, l) t⟩ : Ioo (-1 : ℝ) 1) :=
      hgc.continuousAt (by rw [hgt]; exact Filter.inter_mem hB' (isOpen_Ioo.mem_nhds t.2))
    refine mem_of_superset (prod_mem_nhds hA' hB'') ?_
    rintro ⟨y, s'⟩ ⟨⟨hy, hyA⟩, hsB, hs1⟩
    have e : Φ ((y, l), ⟨g s', hs1⟩) = (y, s') := by
      refine Prod.ext rfl (Subtype.ext ?_)
      show (l.1 : ℝ) + σ (y, l) * (r * g s') = s'
      rw [hy]; simp only [g]; field_simp; ring
    rw [← e]
    exact hAB (show ((y, l), (⟨g s', hs1⟩ : Ioo (-1 : ℝ) 1)) ∈ A ×ˢ _ from ⟨hyA, hsB⟩)
  set ψ := levelCopiesHomeomorph he L
  refine ⟨r, fun q => e (Φ (ψ.symm q.1, q.2)), hr,
    he.comp ((IsOpenEmbedding.of_continuous_injective_isOpenMap hΦc hΦi hΦo).comp
      (ψ.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding), fun x => ?_,
    fun p t => ⟨hmem p t, by simp [Φ]⟩⟩
  obtain ⟨p, rfl⟩ := ψ.surjective x
  simp only [ψ, Homeomorph.symm_apply_apply, levelCopiesHomeomorph_apply, Φ]
  congr 2
  exact Subtype.ext (by simp)

/-- The copies at finitely many levels are two-sided. -/
theorem isTwoSided_levelCopies (he : IsOpenEmbedding e) (hL : L.Finite) :
    IsTwoSided (levelCopies e L) := by
  obtain ⟨-, c, -, hc, hc₀, -⟩ := exists_bicollar_levelCopies he hL (fun _ => 1)
    (IsLocallyConstant.const 1) (fun _ => abs_one)
  exact ⟨c, hc, hc₀⟩

/-- The copies of a compact surface at finitely many levels are properly embedded. -/
theorem isProperlyEmbeddedSurface_levelCopies [T2Space M] (he : IsOpenEmbedding e)
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hSc : IsCompact S) (hL : L.Finite) :
    IsProperlyEmbeddedSurface (levelCopies e L) := by
  have : Finite L := hL.to_subtype
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  have hT := (hS.prod_discrete (D := L)).of_homeomorph (levelCopiesHomeomorph he L)
  have hb := (isTwoSided_levelCopies he hL).isLocallyBicollared
  exact ⟨((isCompact_univ.prod hL.isCompact).image he.continuous).isClosed, hT,
    hb.image_manifoldBoundary_eq hT, hb⟩

/-- The component of a point of a copy is the component of the surface at that level. -/
theorem connectedComponentIn_levelCopies (he : IsOpenEmbedding e) (hL : L.Finite) (p : S × L) :
    connectedComponentIn (levelCopies e L) (e (p.1, p.2.1)) =
      e '' (connectedComponent p.1 ×ˢ {p.2.1}) := by
  have : Finite L := hL.to_subtype
  set ψ := levelCopiesHomeomorph he L
  rw [connectedComponentIn_eq_image (x := e (p.1, p.2.1)) (ψ p).2,
    show (⟨e (p.1, p.2.1), (ψ p).2⟩ : levelCopies e L) = ψ p from rfl]
  have h1 : connectedComponent (ψ p) = ψ '' connectedComponent p := by
    have := ψ.image_connectedComponentIn (mem_univ p)
    rwa [connectedComponentIn_univ, image_univ, ψ.range_coe, connectedComponentIn_univ,
      eq_comm] at this
  have h2 : connectedComponent p = connectedComponent p.1 ×ˢ {p.2} := by
    refine Subset.antisymm (fun q hq => ⟨?_, ?_⟩) ?_
    · exact continuous_fst.image_connectedComponent_subset p (mem_image_of_mem _ hq)
    · have := continuous_snd.image_connectedComponent_subset p (mem_image_of_mem Prod.snd hq)
      rwa [connectedComponent_eq_singleton] at this
    · exact
        (isPreconnected_connectedComponent.prod isPreconnected_singleton).subset_connectedComponent
        ⟨mem_connectedComponent, rfl⟩
  rw [h1, h2, image_image]
  ext y
  constructor
  · rintro ⟨q, ⟨hq, hq2⟩, rfl⟩
    exact ⟨(q.1, q.2.1), ⟨hq, congrArg Subtype.val (mem_singleton_iff.1 hq2)⟩, rfl⟩
  · rintro ⟨⟨x, l⟩, ⟨hx, rfl⟩, rfl⟩
    exact ⟨(x, p.2), ⟨hx, rfl⟩, rfl⟩

end Canon

end
