import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Classes off the filled sutures on a filling

A class of a piece that vanishes on the filled sutures vanishes on the closed bands about them, the
only places where handles meet the piece, so it extends over the handles.

## Main results

* `Canon.Sutured.exists_lift_of_homotopy`, `Canon.Sutured.hasLiftOn_of_homotopy`
* `Canon.Sutured.IsFilling.exists_extension`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

/-- A map to the circle at the end of a homotopy has a lift when the one at its start has. -/
theorem exists_lift_of_homotopy {A : Type*} [TopologicalSpace A] (H : C(I × A, Circle))
    (θ : C(A, ℝ)) (h : ∀ a, Circle.exp (θ a) = H (0, a)) :
    ∃ θ' : C(A, ℝ), ∀ a, Circle.exp (θ' a) = H (1, a) :=
  let L := Circle.isCoveringMap_exp.liftHomotopy H θ fun a => (h a).symm
  ⟨⟨fun a => L (1, a), L.continuous.comp (Continuous.prodMk_right _)⟩, fun a =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H θ fun a => (h a).symm) (1, a)⟩

/-- A map to the circle at the end of a homotopy on a set has a lift when that at its start has. -/
theorem hasLiftOn_of_homotopy {N : Type*} [TopologicalSpace N] {S : Set N}
    {H : ℝ × N → Circle} (hH : ContinuousOn H (Icc 0 1 ×ˢ S))
    (h0 : HasLiftOn (fun x => H (0, x)) S) : HasLiftOn (fun x => H (1, x)) S := by
  classical
  obtain ⟨θ, hθ, hθe⟩ := h0
  obtain ⟨θ', hθ'⟩ := exists_lift_of_homotopy
    ⟨fun q : I × S => H (q.1, q.2), hH.comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩⟩
    ⟨fun x : S => θ x, continuousOn_iff_continuous_domRestrict.1 hθ⟩ fun x => hθe x x.2
  refine ⟨fun x => if hx : x ∈ S then θ' ⟨x, hx⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact θ'.continuous.congr fun x => by simp
  · simp only [dif_pos hx]
    exact hθ' ⟨x, hx⟩

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A map to the circle with a lift on the filled suture of a band has one on the band. -/
private theorem exists_lift_band {c : Circle × ℝ → N} {g : N → Circle}
    (hc : ContinuousOn c (univ ×ˢ Icc (-2 : ℝ) 2))
    (hg : ContinuousOn g P.side) (hmaps : MapsTo c (univ ×ˢ Icc (-2 : ℝ) 2) P.edge)
    {θ : N → ℝ} (hθ : ContinuousOn θ P.filled) (hθg : ∀ y ∈ P.filled, Circle.exp (θ y) = g y)
    (h0 : ∀ z, c (z, 0) ∈ P.filled) :
    ∃ u : C(Circle × Icc (-1 : ℝ) 1, ℝ), ∀ p, Circle.exp (u p) = g (c (p.1, p.2)) := by
  have hside : MapsTo c (univ ×ˢ Icc (-2 : ℝ) 2) P.side := fun p hp => (hmaps hp).ge
  let m : I × (Circle × Icc (-1 : ℝ) 1) → Circle × ℝ := fun q => (q.2.1, (q.1 : ℝ) * q.2.2)
  have hm : ∀ q, m q ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 2 := fun ⟨s, z, t⟩ =>
    ⟨trivial, by constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩
  obtain ⟨u, hu⟩ := exists_lift_of_homotopy
    ⟨fun q => g (c (m q)), (hg.comp hc hside).comp_continuous (by fun_prop) hm⟩
    ⟨fun p => θ (c (p.1, 0)), hθ.comp_continuous
      (hc.comp_continuous (by fun_prop) fun p => ⟨trivial, by norm_num⟩) fun p => h0 p.1⟩
    fun p => by simp [m, hθg _ (h0 p.1)]
  exact ⟨u, fun p => by simpa [m] using hu p⟩

/-- A map to the circle on a piece with a lift on the filled sutures extends to the filling. -/
theorem IsFilling.exists_extension (hQ : IsFilling ι γ P Q) {g : N → Circle}
    (hg : ContinuousOn g P.side) (hl : HasLiftOn g P.filled) :
    ∃ G : M → Circle, ContinuousOn G Q.side ∧ ∀ x ∈ P.side, G (ι x) = g x := by
  classical
  obtain ⟨e, η, c, fp, fm, k, hloc, hconst, hdisj, hcover, -⟩ := hQ.exists_handles
  obtain ⟨θ, hθ, hθg⟩ := hl
  -- one suture in each component
  have hfin : (connectedComponentIn P.filled '' P.filled).Finite := by
    refine P.finite_sutures_components.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, P.filled_subset hx, Subset.antisymm
      (connectedComponentIn_mono x P.filled_subset) ?_⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (P.filled_subset hx)) (P.filled_components x hx)
  have := hfin.to_subtype
  choose r hr hrC using fun C : connectedComponentIn P.filled '' P.filled => C.2
  let B : connectedComponentIn P.filled '' P.filled → Set N :=
    fun C => c (r C) '' (univ ×ˢ Icc (-1) 1)
  have hB2 : ∀ C, B C ⊆ c (r C) '' (univ ×ˢ Icc (-2) 2) := fun C =>
    image_mono (prod_mono_right (Icc_subset_Icc (by norm_num) one_le_two))
  have hBd : Pairwise (Disjoint on B) := fun C D hCD =>
    ((hdisj _ (hr C) _ (hr D) fun hm => hCD (Subtype.ext (by
      rw [← hrC C, ← hrC D]; exact connectedComponentIn_eq hm))).2.1).mono (hB2 C) (hB2 D)
  have hBside : ∀ C, B C ⊆ P.side := fun C y hy => by
    obtain ⟨p, hp, rfl⟩ := hB2 C hy
    exact ((hloc _ (hr C)).2.1.mapsTo hp).ge
  have hBc : ∀ C, IsCompact (B C) := fun C =>
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    ((hloc _ (hr C)).2.1.continuousOn.mono
      (prod_mono_right (Icc_subset_Icc (by norm_num) one_le_two)))
  -- a lift on the bands
  have hband : ∀ C, ∃ v : N → ℝ, ContinuousOn v (B C) ∧ ∀ y ∈ B C, Circle.exp (v y) = g y := by
    intro C
    have hc := (hloc _ (hr C)).2.1
    obtain ⟨u, hu⟩ := exists_lift_band (P := P) hc.continuousOn hg hc.mapsTo hθ hθg fun z =>
      connectedComponentIn_subset _ _ (hc.zero.subset ⟨(z, 0), ⟨trivial, rfl⟩, rfl⟩)
    let c' : Circle × Icc (-1 : ℝ) 1 → N := fun p => c (r C) (p.1, p.2)
    have hm : ∀ p : Circle × Icc (-1 : ℝ) 1,
        ((p.1, (p.2 : ℝ)) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 2 := fun p =>
      ⟨trivial, Icc_subset_Icc (by norm_num) one_le_two p.2.2⟩
    have hi : Injective c' := fun p q hpq => by
      have := Prod.ext_iff.1 (hc.injOn (hm p) (hm q) hpq)
      exact Prod.ext this.1 (Subtype.ext this.2)
    have he : IsClosedEmbedding c' :=
      (hc.continuousOn.comp_continuous (by fun_prop) hm).isClosedEmbedding hi
    have hB : B C = range c' := by
      ext y
      exact ⟨fun ⟨⟨z, t⟩, ht, hy⟩ => ⟨(z, ⟨t, ht.2⟩), hy⟩,
        fun ⟨p, hp⟩ => ⟨(p.1, p.2), ⟨trivial, p.2.2⟩, hp⟩⟩
    refine ⟨extend c' u 0, ?_, ?_⟩
    · rw [hB, continuousOn_iff_continuous_domRestrict,
        ← he.isEmbedding.toHomeomorph.comp_continuous_iff']
      exact u.continuous.congr fun p => (hi.extend_apply u 0 p).symm
    · rw [hB]
      rintro _ ⟨p, rfl⟩
      rw [hi.extend_apply]
      exact hu p
  choose v hv hvg using hband
  let w : N → ℝ := fun y => if h : ∃ C, y ∈ B C then v h.choose y else 0
  have hw : ∀ C, EqOn w (v C) (B C) := fun C y hy => by
    have h : ∃ C, y ∈ B C := ⟨C, hy⟩
    have : h.choose = C := by_contra fun hne => disjoint_left.1 (hBd hne) h.choose_spec hy
    simp only [w, dif_pos h, this]
  have hwc : ContinuousOn w (⋃ C, B C) :=
    (locallyFinite_of_finite B).continuousOn_iUnion (fun C => (hBc C).isClosed)
      fun C => (hv C).congr (hw C)
  -- the piece in the filling
  obtain ⟨U, -, hPU, hιe, -, -⟩ := hQ.exists_nhds
  have hιc : ContinuousOn ι P.side :=
    (continuousOn_iff_continuous_domRestrict.2 hιe.continuous).mono hPU
  have hιi : InjOn ι P.side := fun a ha b hb hab =>
    congrArg Subtype.val (hιe.injective (a₁ := ⟨a, hPU ha⟩) (a₂ := ⟨b, hPU hb⟩) hab)
  have := isCompact_iff_compactSpace.1 P.isCompact_side
  set X := ι '' P.side
  have hX : IsClosed X := (P.isCompact_side.image_of_continuousOn hιc).isClosed
  rcases P.side.eq_empty_or_nonempty with hne | ⟨x₀, -⟩
  · exact ⟨fun _ => 1, continuousOn_const, fun x hx => absurd hx (hne ▸ notMem_empty x)⟩
  have : Nonempty N := ⟨x₀⟩
  set inv := invFunOn ι P.side
  have hinv : ∀ x ∈ P.side, inv (ι x) = x := fun x hx => hιi.leftInvOn_invFunOn hx
  have hinvc : ContinuousOn inv X := by
    let j : P.side → M := fun x => ι x
    have hj : IsClosedEmbedding j :=
      (continuousOn_iff_continuous_domRestrict.1 hιc).isClosedEmbedding
      fun a b hab => Subtype.ext (hιi a.2 b.2 hab)
    rw [show X = range j from image_eq_range ι P.side, continuousOn_iff_continuous_domRestrict,
      ← hj.isEmbedding.toHomeomorph.comp_continuous_iff']
    exact continuous_subtype_val.congr fun x => (hinv x x.2).symm
  -- the handle regions
  set R := closure (Q.side \ X)
  have hRQ : R ⊆ Q.side := closure_minimal sdiff_subset Q.isCompact_side.isClosed
  have hmeet : ∀ y ∈ R ∩ X, inv y ∈ ⋃ C, B C := by
    rintro y ⟨hyR, x, hx, rfl⟩
    rw [hinv x hx]
    have : R ⊆ ⋃ C, closure (connectedComponentIn (Q.side \ X) (e (r C) (0, 0))) := by
      rw [← closure_iUnion_of_finite]
      refine closure_mono fun z hz => ?_
      obtain ⟨x, hxf, hzx⟩ := hcover z hz
      let C : connectedComponentIn P.filled '' P.filled := ⟨_, mem_image_of_mem _ hxf⟩
      refine mem_iUnion.2 ⟨C, ?_⟩
      rwa [← (hconst _ (hr C) x (hrC C ▸ mem_connectedComponentIn hxf)).1]
    obtain ⟨C, hC⟩ := mem_iUnion.1 (this hyR)
    obtain ⟨x', hx', he'⟩ := (hloc _ (hr C)).2.2.2 ⟨hC, mem_image_of_mem ι hx⟩
    exact mem_iUnion.2 ⟨C, hιi (hBside C hx') hx he' ▸ hx'⟩
  have := isCompact_iff_compactSpace.1 (Q.isCompact_side.of_isClosed_subset isClosed_closure hRQ)
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (hX.preimage continuous_subtype_val :
      IsClosed ((↑) ⁻¹' X : Set R))
    ⟨fun y => w (inv y.1.1), hwc.comp_continuous
      (hinvc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2)
      fun y => hmeet _ ⟨y.1.2, y.2⟩⟩
  let G : M → Circle := fun y =>
    if y ∈ X then g (inv y) else if h : y ∈ R then Circle.exp (F ⟨y, h⟩) else 1
  have hGX : EqOn G (g ∘ inv) X := fun y hy => if_pos hy
  have hGR : ∀ y : R, G y = Circle.exp (F y) := fun y => by
    by_cases hy : (y : M) ∈ X
    · rw [hGX hy, show F y = w (inv y) from DFunLike.congr_fun hF ⟨y, hy⟩]
      obtain ⟨C, hC⟩ := mem_iUnion.1 (hmeet y ⟨y.2, hy⟩)
      rw [hw C hC]
      exact (hvg C _ hC).symm
    · simp only [G, if_neg hy, dif_pos y.2]
  refine ⟨G, ?_, fun x hx => (hGX (mem_image_of_mem ι hx)).trans (by simp [hinv x hx])⟩
  refine (ContinuousOn.union_of_isClosed (s := X) (t := R) ?_ ?_ hX isClosed_closure).mono
    (fun y hy => (em (y ∈ X)).imp id fun h => subset_closure (show y ∈ Q.side \ X from ⟨hy, h⟩))
  · exact (hg.comp hinvc (by rintro _ ⟨x, hx, rfl⟩; exact (hinv x hx).symm ▸ hx)).congr hGX
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (Circle.exp.continuous.comp F.continuous).congr fun y => (hGR y).symm

end Canon.Sutured

end
