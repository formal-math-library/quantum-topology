/-
Configuration integrals on a glued manifold split over the pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.OuterIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SinglePiece

/-!
# Configuration integrals on a glued manifold

The folding map on the interiors of the pieces and the boundary map of a gluing give coordinates of
configurations of the glued manifold.  A form of top degree which lives over configurations with
given points in given pieces, and factors there into forms of the pieces which vanish on the seam,
has the product of their integrals as integral.

## Main definitions

* `QuantisationTheory.BVBFV.gluedBulk`, `QuantisationTheory.BVBFV.gluedBoundary`: the two pairs of maps.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_gluing`: **the integral over a glued manifold.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Preserves

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {f : A → B}

/-- A map preserving the orientation at a point keeps the signs of frames there. -/
theorem frameSign_mfderiv_of_preservesAt {x : A} (h : oA.PreservesAt oB f x) :
    Bijective (mfderiv I I f x) ∧ ∀ v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      TangentSpace I x, Manifold.frameSign (oB.toFun (f x)) (fun i => mfderiv I I f x (v i)) =
        Manifold.frameSign (oA.toFun x) v := by
  obtain ⟨L, hL, ho⟩ := h
  refine ⟨by rw [show ⇑(mfderiv I I f x) = ⇑L from funext fun v => (hL v).symm]; exact L.bijective,
    fun v => ?_⟩
  have ho' : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) L (oA.toFun x) =
      oB.toFun (f x) :=
    (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ) (M := _)) _).symm.trans
      ((congrArg (fun e => _root_.Orientation.reindex ℝ _ e _)
        (Equiv.ext fun i => Fin.ext rfl : Equiv.refl _ = finCongr L.finrank_eq)).trans ho)
  rw [← ho', show (fun i => mfderiv I I f x (v i)) = ⇑L ∘ v from funext fun i => (hL (v i)).symm]
  exact Manifold.frameSign_map L _ v

/-- A map preserving orientations, injective on an open set, is a map of points there. -/
theorem isPointMap_of_preservesAt {U : Set A} (hU : IsOpen U) (hf : ContMDiff I I ∞ f)
    (hinj : InjOn f U) (h : ∀ x ∈ U, oA.PreservesAt oB f x) : IsPointMap oA oB f U 1 where
  isOpen := hU
  smooth := hf
  injOn := hinj
  bijective x hx := (frameSign_mfderiv_of_preservesAt (h x hx)).1
  mul_self := one_mul 1
  frameSign c x hx := by rw [(frameSign_mfderiv_of_preservesAt (h x hx.2)).2, one_mul]

/-- The identity of an open set is a map of points. -/
theorem isPointMap_id (oA : Manifold.Orientation I A) {U : Set A} (hU : IsOpen U) :
    IsPointMap oA oA id U 1 where
  isOpen := hU
  smooth := contMDiff_id
  injOn := injOn_id U
  bijective x _ := by rw [mfderiv_id]; exact bijective_id
  mul_self := one_mul 1
  frameSign c x _ := by simp [mfderiv_id]

/-- The inclusion of the left summand is a map of points. -/
theorem isPointMap_inl (oA : Manifold.Orientation I A) (oB : Manifold.Orientation I B) {U : Set A}
    (hU : IsOpen U) : IsPointMap oA (oA.sum oB) Sum.inl U 1 where
  isOpen := hU
  smooth := ContMDiff.inl
  injOn := Sum.inl_injective.injOn
  bijective x _ := by
    rw [mfderiv_sumInl (I := I) (M := A) (M' := B) (p := Sum.inl x)]
    exact bijective_id
  mul_self := one_mul 1
  frameSign c x _ := by
    rw [one_mul, mfderiv_sumInl (I := I) (M := A) (M' := B) (p := Sum.inl x)]
    rfl

/-- The inclusion of the right summand is a map of points. -/
theorem isPointMap_inr (oA : Manifold.Orientation I A) (oB : Manifold.Orientation I B) {U : Set B}
    (hU : IsOpen U) : IsPointMap oB (oA.sum oB) Sum.inr U 1 where
  isOpen := hU
  smooth := ContMDiff.inr
  injOn := Sum.inr_injective.injOn
  bijective x _ := by
    rw [mfderiv_sumInr (I := I) (M := A) (M' := B) (q' := x)]
    exact bijective_id
  mul_self := one_mul 1
  frameSign c x _ := by
    rw [one_mul, mfderiv_sumInr (I := I) (M := A) (M' := B) (q' := x)]
    rfl

end Preserves

/-- Two injective families with disjoint ranges give an injective family. -/
theorem splitFamily_injective {ι₁ ι₂ ι X : Type*} (τ : ι₁ ⊕ ι₂ ≃ ι) {p : ι₁ → X} {q : ι₂ → X}
    (hp : Injective p) (hq : Injective q) (h : ∀ i j, p i ≠ q j) :
    Injective (splitFamily τ p q) :=
  (hp.sumElim hq h).comp τ.symm.injective

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- Interior points of the pieces lie over interior points off the seam. -/
theorem fold_interior {z : P₁.M ⊕ P₂.M} (hz : (𝓡∂ (n + 1)).IsInteriorPoint z) :
    z ∈ (G.fold ⁻¹' range G.seam)ᶜ ∧ (𝓡∂ (n + 1)).IsInteriorPoint (G.fold z) := by
  obtain ⟨-, -, -, -, -, -, ⟨-, -, hpre, -⟩, hbd⟩ := G.isCutAlong
  have hnb := (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hz
  refine ⟨fun h => hnb (hbd.symm.subset (Or.inr (hpre.subset h))),
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      hnb (hbd.symm.subset (Or.inl h))⟩

/-- The folding map is injective on interior points. -/
theorem injOn_fold_interior : InjOn G.fold ((𝓡∂ (n + 1)).interior (P₁.M ⊕ P₂.M)) := by
  obtain ⟨-, -, -, -, -, -, ⟨-, -, -, hinj⟩, -⟩ := G.isCutAlong
  exact hinj.mono fun z hz => (fold_interior G hz).1

/-- The folding map on the interior of the first piece is a map of points. -/
theorem isPointMap_fold_inl : IsPointMap P₁.orientation P.orientation (G.fold ∘ Sum.inl)
    ((𝓡∂ (n + 1)).interior P₁.M) 1 :=
  isPointMap_of_preservesAt (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
    G.contMDiff_fold_inl
    (fun x hx y hy h => Sum.inl_injective
      (injOn_fold_interior G (ModelWithCorners.interiorPoint_inl x hx)
        (ModelWithCorners.interiorPoint_inl y hy) h))
    fun x _ => (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ x).2
      (G.preserves_fold (Sum.inl x))

/-- The folding map on the interior of the second piece is a map of points. -/
theorem isPointMap_fold_inr : IsPointMap P₂.orientation P.orientation (G.fold ∘ Sum.inr)
    ((𝓡∂ (n + 1)).interior P₂.M) 1 :=
  isPointMap_of_preservesAt (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
    G.contMDiff_fold_inr
    (fun x hx y hy h => Sum.inr_injective
      (injOn_fold_interior G (ModelWithCorners.interiorPoint_inr x hx)
        (ModelWithCorners.interiorPoint_inr y hy) h))
    fun x _ => (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ x).2
      (G.preserves_fold (Sum.inr x))

/-- The interiors of the pieces in the glued manifold. -/
def gluedBulk : PieceMaps (𝓡∂ (n + 1)) P₁.orientation P₂.orientation P.orientation where
  fst := G.fold ∘ Sum.inl
  snd := G.fold ∘ Sum.inr
  domFst := (𝓡∂ (n + 1)).interior P₁.M
  domSnd := (𝓡∂ (n + 1)).interior P₂.M
  isPointMap_fst := isPointMap_fold_inl G
  isPointMap_snd := isPointMap_fold_inr G
  ne x hx y hy h := Sum.inl_ne_inr (injOn_fold_interior G
    (ModelWithCorners.interiorPoint_inl x hx) (ModelWithCorners.interiorPoint_inr y hy) h)

/-- The parts of the glued boundary in the boundaries of the pieces. -/
def gluedBoundary :
    PieceMaps (𝓡 n) P.boundaryOrientation P.boundaryOrientation P.boundaryOrientation where
  fst := id
  snd := id
  domFst := G.outer ⁻¹' range Sum.inl
  domSnd := G.outer ⁻¹' range Sum.inr
  isPointMap_fst := isPointMap_id _ (isOpen_range_inl.preimage G.outer_spec.1.continuous)
  isPointMap_snd := isPointMap_id _ (isOpen_range_inr.preimage G.outer_spec.1.continuous)
  ne x hx y hy h := by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    rw [show x = y from h] at ha
    exact Sum.inl_ne_inr (ha.trans hb.symm)

/-- The boundary map on the part in the boundary of the first piece is a map of points. -/
theorem isPointMap_outer {U : Set P.N} (hU : IsOpen U) :
    IsPointMap P.boundaryOrientation (P₁.boundaryOrientation.sum P₂.boundaryOrientation) G.outer
      U 1 :=
  isPointMap_of_preservesAt hU G.outer_spec.1 G.outer_spec.2.1.injOn fun x _ => G.preserves_outer x

section Pieces

variable {K m : ℕ}

open Classical in
/-- The form of a piece read on the glued boundary is integrable with it, with equal integral:
`j` is the inclusion of the boundary of the piece into the two, `Sb` the seam in it. -/
theorem exists_transfer {Q : PolarisedManifold n} {j : Q.N → P₁.N ⊕ P₂.N} (hj : Injective j)
    {Sb : Set Q.N}
    (hjmap : IsPointMap Q.boundaryOrientation
      (P₁.boundaryOrientation.sum P₂.boundaryOrientation) j Sbᶜ 1)
    (hjd : ∀ z v, mfderiv (𝓡 n) (𝓡 n) j z v = v) (hjopen : IsOpen (G.outer ⁻¹' range j))
    (hrange : j '' Sbᶜ = range G.outer ∩ range j)
    {F₁ : (Fin K → Q.M) → (Fin m → Q.N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ}
    (hF₁ : IsTopForm F₁) (hi : IsConfigurationIntegrable Q.orientation Q.boundaryOrientation F₁)
    (hseam : ∀ x y w, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      F₁ x y w ≠ 0 → ∀ v, y v ∉ Sb) :
    ∃ H : (Fin K → Q.M) → (Fin m → P.N) →
        (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ,
      IsTopForm H ∧ IsConfigurationIntegrable Q.orientation P.boundaryOrientation H ∧
      configurationIntegral Q.orientation P.boundaryOrientation H =
        configurationIntegral Q.orientation Q.boundaryOrientation F₁ ∧
      (∀ x z w, H x z w ≠ 0 → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) ∧
        ∀ v, G.outer (z v) ∈ range j) ∧
      ∀ x z (y : Fin m → Q.N), Injective x → Injective z →
        (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) → (∀ v, G.outer (z v) = j (y v)) →
        ∀ w, H x z w = F₁ x y (pointsTangent id G.outer x z ∘ w) := by
  let B : (Fin K → Q.M) → (Fin m → P₁.N ⊕ P₂.N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ := fun x y w =>
    if h : (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) ∧ Injective x ∧ Injective y ∧
        ∀ v, y v ∈ j '' Sbᶜ then
      F₁ x (fun v => (h.2.2.2 v).choose) w else 0
  have hB : IsTopForm B := fun x y => by
    by_cases h : (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) ∧ Injective x ∧ Injective y ∧
        ∀ v, y v ∈ j '' Sbᶜ
    · obtain ⟨Ω, hΩ⟩ := hF₁ x (fun v => (h.2.2.2 v).choose)
      exact ⟨Ω, fun w => by simp only [B]; rw [dif_pos h]; exact hΩ w⟩
    · exact ⟨0, fun w => by simp only [B, dif_neg h]; rfl⟩
  have hne : ∀ x y w, B x y w ≠ 0 → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) ∧
      ∀ v, y v ∈ j '' Sbᶜ := fun x y w h => by
    by_contra hn
    refine h ?_
    simp only [B]
    rw [dif_neg fun hh => hn ⟨hh.1, hh.2.2.2⟩]
  have hidQ := isPointMap_id Q.orientation (ModelWithCorners.isOpen_interior
    (I := 𝓡∂ (n + 1)) (M := Q.M) (n := ∞) (by simp))
  have houter := isPointMap_outer G hjopen
  obtain ⟨hiff₁, heq₁⟩ := configurationIntegral_piecePullback hidQ hjmap hB
    (fun x y w h => ⟨fun v => ⟨x v, (hne x y w h).1 v, rfl⟩, (hne x y w h).2⟩)
    fun x y w h => ⟨(hne _ _ _ h).1, fun v => by
      obtain ⟨z, hz, hzy⟩ := (hne _ _ _ h).2 v
      exact hj hzy ▸ hz⟩
  obtain ⟨hiff₂, heq₂⟩ := configurationIntegral_piecePullback hidQ houter hB
    (fun x y w h => ⟨fun v => ⟨x v, (hne x y w h).1 v, rfl⟩, fun v => by
      obtain ⟨⟨z, hz⟩, hl⟩ := hrange.subset ((hne x y w h).2 v)
      exact ⟨z, by rw [mem_preimage, hz]; exact hl, hz⟩⟩)
    fun x z w h => ⟨(hne _ _ _ h).1, fun v => (hrange.subset ((hne _ _ _ h).2 v)).2⟩
  have hcongr : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      ∀ w, piecePullback id j B x y w = F₁ x y w := fun x y hx hy hint w => by
    have hw : (pointsTangent id j x y ∘ w) = w := funext fun i => by
      refine Prod.ext (funext fun v => ?_) (funext fun v => hjd _ _)
      simp [pointsTangent, mfderiv_id]
      rfl
    by_cases hmem : ∀ v, y v ∈ Sbᶜ
    · have hh : (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint ((id ∘ x) v)) ∧ Injective (id ∘ x) ∧
          Injective (j ∘ y) ∧ ∀ v, (j ∘ y) v ∈ j '' Sbᶜ :=
        ⟨hint, hx, hj.comp hy, fun v => mem_image_of_mem j (hmem v)⟩
      simp only [piecePullback, B]
      rw [dif_pos hh, hw]
      exact congrArg (fun p => F₁ x p w) (funext fun v => hj (hh.2.2.2 v).choose_spec.2)
    · have h0 : F₁ x y w = 0 := by_contra fun h => hmem (hseam x y w hx hy hint h)
      simp only [piecePullback, B]
      rw [h0, dif_neg]
      exact fun hh => hmem fun v => by
        obtain ⟨z, hz, hzy⟩ := hh.2.2.2 v
        exact hj hzy ▸ hz
  obtain ⟨hiff₀, heq₀⟩ := configurationIntegral_congr (oM := Q.orientation)
    (oN := Q.boundaryOrientation) hcongr
  have hiB := hiff₁.1 (hiff₀.2 hi)
  refine ⟨piecePullback id G.outer B, fun x y => ?_, hiff₂.2 hiB, ?_, fun x z w h => ?_,
    fun x z y hx hz hint hy w => ?_⟩
  · obtain ⟨Ω, hΩ⟩ := hB (id ∘ x) (G.outer ∘ y)
    exact ⟨Ω.compLinearMap (pointsTangent id G.outer x y).toLinearMap, fun w => hΩ _⟩
  · rw [← heq₂ hiB, heq₁ hiB, heq₀]
  · obtain ⟨h1, h2⟩ := hne _ _ _ h
    exact ⟨h1, fun v => (hrange.subset (h2 v)).2⟩
  · have hh : (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint ((id ∘ x) v)) ∧ Injective (id ∘ x) ∧
        Injective (G.outer ∘ z) ∧ ∀ v, (G.outer ∘ z) v ∈ j '' Sbᶜ :=
      ⟨hint, hx, G.outer_spec.2.1.comp hz,
        fun v => hrange.symm.subset ⟨mem_range_self _, y v, (hy v).symm⟩⟩
    simp only [piecePullback, B]
    rw [dif_pos hh]
    exact congrArg (fun p => F₁ x p _)
      (funext fun v => hj ((hh.2.2.2 v).choose_spec.2.trans (hy v)))

end Pieces

/-- The glued boundary meets the boundary of the first piece off the seam. -/
theorem image_inl_compl_seam :
    Sum.inl '' (range G.seam₁)ᶜ = range G.outer ∩ range (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) := by
  rw [G.outer_spec.2.2.1]
  ext z
  constructor
  · exact fun ⟨p, hp, hz⟩ => ⟨Or.inl ⟨p, hp, hz⟩, p, hz⟩
  · rintro ⟨⟨p, hp, hz⟩ | ⟨p, hp, hz⟩, q, hq⟩
    · exact ⟨p, hp, hz⟩
    · exact absurd (hq.trans hz.symm) Sum.inl_ne_inr

/-- The glued boundary meets the boundary of the second piece off the seam. -/
theorem image_inr_compl_seam :
    Sum.inr '' (range G.seam₂)ᶜ = range G.outer ∩ range (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) := by
  rw [G.outer_spec.2.2.1]
  ext z
  constructor
  · exact fun ⟨p, hp, hz⟩ => ⟨Or.inr ⟨p, hp, hz⟩, p, hz⟩
  · rintro ⟨⟨p, hp, hz⟩ | ⟨p, hp, hz⟩, q, hq⟩
    · exact absurd (hz.trans hq.symm) Sum.inl_ne_inr
    · exact ⟨p, hp, hz⟩

section Gluing

variable {K₁ K₂ K m₁ m₂ m : ℕ} (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K) (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m)

/-- **The integral over a glued manifold of a form which factors over the pieces**: only
configurations of distinct interior points matter. -/
theorem configurationIntegral_gluing
    {F : (Fin K → P.M) → (Fin m → P.N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ}
    {F₁ : (Fin K₁ → P₁.M) → (Fin m₁ → P₁.N) →
      (Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁) → ℂ}
    {F₂ : (Fin K₂ → P₂.M) → (Fin m₂ → P₂.N) →
      (Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) → ℂ}
    (hF : IsTopForm F) (hF₁ : IsTopForm F₁) (hF₂ : IsTopForm F₂)
    (hi₁ : IsConfigurationIntegrable P₁.orientation P₁.boundaryOrientation F₁)
    (hi₂ : IsConfigurationIntegrable P₂.orientation P₂.boundaryOrientation F₂)
    (hseam₁ : ∀ x y w, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      F₁ x y w ≠ 0 → ∀ v, y v ∉ range G.seam₁)
    (hseam₂ : ∀ x y w, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      F₂ x y w ≠ 0 → ∀ v, y v ∉ range G.seam₂)
    (hsupp : ∀ x y w, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      F x y w ≠ 0 →
        ((∀ j, x (σ (Sum.inl j)) ∈ (G.fold ∘ Sum.inl) '' (𝓡∂ (n + 1)).interior P₁.M) ∧
          ∀ j, x (σ (Sum.inr j)) ∈ (G.fold ∘ Sum.inr) '' (𝓡∂ (n + 1)).interior P₂.M) ∧
        (∀ j, G.outer (y (ρ (Sum.inl j))) ∈ range Sum.inl) ∧
          ∀ j, G.outer (y (ρ (Sum.inr j))) ∈ range Sum.inr)
    (hfac : ∀ (x₁ : Fin K₁ → P₁.M) (z₁ : Fin m₁ → P.N) (y₁ : Fin m₁ → P₁.N)
      (x₂ : Fin K₂ → P₂.M) (z₂ : Fin m₂ → P.N) (y₂ : Fin m₂ → P₂.N),
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x₁ v)) → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x₂ v)) →
      Injective x₁ → Injective z₁ → Injective x₂ → Injective z₂ →
      (∀ v, G.outer (z₁ v) = Sum.inl (y₁ v)) → (∀ v, G.outer (z₂ v) = Sum.inr (y₂ v)) →
      ∀ w₁ w₂, F (splitFamily σ (G.fold ∘ Sum.inl ∘ x₁) (G.fold ∘ Sum.inr ∘ x₂))
          (splitFamily ρ z₁ z₂) (splitVector n σ ρ ∘ pairedFrame n σ ρ
            (pointsTangent (G.fold ∘ Sum.inl) id x₁ z₁ ∘ w₁)
            (pointsTangent (G.fold ∘ Sum.inr) id x₂ z₂ ∘ w₂)) =
        F₁ x₁ y₁ (pointsTangent id G.outer x₁ z₁ ∘ w₁) *
          F₂ x₂ y₂ (pointsTangent id G.outer x₂ z₂ ∘ w₂)) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation F ∧
      configurationIntegral P.orientation P.boundaryOrientation F = (splitSign n σ ρ : ℂ) *
        (configurationIntegral P₁.orientation P₁.boundaryOrientation F₁ *
          configurationIntegral P₂.orientation P₂.boundaryOrientation F₂) := by
  classical
  obtain ⟨H₁, -, hH₁, hI₁, hne₁, hval₁⟩ := exists_transfer G (j := Sum.inl) Sum.inl_injective
    (isPointMap_inl _ _ (isCompact_range G.seam₁_spec.1.continuous).isClosed.isOpen_compl)
    (fun z v => DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N)
      (p := Sum.inl z)) v)
    (isOpen_range_inl.preimage G.outer_spec.1.continuous) (image_inl_compl_seam G) hF₁ hi₁ hseam₁
  obtain ⟨H₂, -, hH₂, hI₂, hne₂, hval₂⟩ := exists_transfer G (j := Sum.inr) Sum.inr_injective
    (isPointMap_inr _ _ (isCompact_range G.seam₂_spec.1.continuous).isClosed.isOpen_compl)
    (fun z v => DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N)
      (q' := z)) v)
    (isOpen_range_inr.preimage G.outer_spec.1.continuous) (image_inr_compl_seam G) hF₂ hi₂ hseam₂
  let good := fun (x : Fin K → P.M) (y : Fin m → P.N) => Injective x ∧ Injective y ∧
    (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) ∧
    ((∀ j, x (σ (Sum.inl j)) ∈ (G.fold ∘ Sum.inl) '' (𝓡∂ (n + 1)).interior P₁.M) ∧
      ∀ j, x (σ (Sum.inr j)) ∈ (G.fold ∘ Sum.inr) '' (𝓡∂ (n + 1)).interior P₂.M) ∧
    (∀ j, G.outer (y (ρ (Sum.inl j))) ∈ range Sum.inl) ∧
      ∀ j, G.outer (y (ρ (Sum.inr j))) ∈ range Sum.inr
  let F' : (Fin K → P.M) → (Fin m → P.N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ :=
    fun x y w => if good x y then F x y w else 0
  have hF' : IsTopForm F' := fun x y => by
    obtain ⟨Ω, hΩ⟩ := hF x y
    by_cases h : good x y
    · exact ⟨Ω, fun w => by simp [F', h, hΩ]⟩
    · exact ⟨0, fun w => by simp only [F', if_neg h]; rfl⟩
  have hgood : ∀ x y w, F' x y w ≠ 0 → good x y := fun x y w h =>
    by_contra fun hn => h (if_neg hn)
  obtain ⟨hiff, heq⟩ := configurationIntegral_congr (oM := P.orientation)
    (oN := P.boundaryOrientation) (F := F) (F' := F') fun x y hx hy hint w => by
      by_cases h : good x y
      · exact (if_pos h).symm
      · rw [show F' x y w = 0 from if_neg h]
        exact by_contra fun hne => h ⟨hx, hy, hint, hsupp x y w hx hy hint hne⟩
  have hover : PieceMaps.IsOverPieces (gluedBulk G) (gluedBoundary G) σ ρ F' := fun x y w hne => by
    obtain ⟨-, -, -, hb, hl, hr⟩ := hgood x y w hne
    exact ⟨hb, fun j => ⟨_, hl j, rfl⟩, fun j => ⟨_, hr j, rfl⟩⟩
  have hfac' : PieceMaps.FactorsOverPieces (gluedBulk G) (gluedBoundary G) σ ρ F' H₁ H₂ := by
    intro x₁ z₁ x₂ z₂ h₁ h₂ hx₁ hz₁ hx₂ hz₂ w₁ w₂
    choose y₁ hy₁ using h₁.2
    choose y₂ hy₂ using h₂.2
    have hb : Injective (splitFamily σ (G.fold ∘ Sum.inl ∘ x₁) (G.fold ∘ Sum.inr ∘ x₂)) :=
      splitFamily_injective σ
        (fun i j h => hx₁ ((isPointMap_fold_inl G).injOn (h₁.1 i) (h₁.1 j) h))
        (fun i j h => hx₂ ((isPointMap_fold_inr G).injOn (h₂.1 i) (h₂.1 j) h))
        fun i j => (gluedBulk G).ne _ (h₁.1 i) _ (h₂.1 j)
    have hd : Injective (splitFamily ρ z₁ z₂) := splitFamily_injective ρ hz₁ hz₂ fun i j =>
      (gluedBoundary G).ne _ (h₁.2 i) _ (h₂.2 j)
    have hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint
        (splitFamily σ (G.fold ∘ Sum.inl ∘ x₁) (G.fold ∘ Sum.inr ∘ x₂) v) := fun v => by
      obtain ⟨i | i, rfl⟩ := σ.surjective v
      · rw [splitFamily_inl]
        exact (fold_interior G (ModelWithCorners.interiorPoint_inl _ (h₁.1 i))).2
      · rw [splitFamily_inr]
        exact (fold_interior G (ModelWithCorners.interiorPoint_inr _ (h₂.1 i))).2
    have hg : good (splitFamily σ (G.fold ∘ Sum.inl ∘ x₁) (G.fold ∘ Sum.inr ∘ x₂))
        (splitFamily ρ z₁ z₂) :=
      ⟨hb, hd, hint, ⟨fun j => ⟨x₁ j, h₁.1 j, by rw [splitFamily_inl]; rfl⟩,
        fun j => ⟨x₂ j, h₂.1 j, by rw [splitFamily_inr]; rfl⟩⟩,
        fun j => by rw [splitFamily_inl]; exact h₁.2 j,
        fun j => by rw [splitFamily_inr]; exact h₂.2 j⟩
    rw [hval₁ x₁ z₁ y₁ hx₁ hz₁ h₁.1 (fun v => (hy₁ v).symm) w₁,
      hval₂ x₂ z₂ y₂ hx₂ hz₂ h₂.1 (fun v => (hy₂ v).symm) w₂]
    exact (if_pos hg).trans (hfac x₁ z₁ y₁ x₂ z₂ y₂ h₁.1 h₂.1 hx₁ hz₁ hx₂ hz₂
      (fun v => (hy₁ v).symm) (fun v => (hy₂ v).symm) w₁ w₂)
  have hi : IsConfigurationIntegrable P.orientation P.boundaryOrientation F' := by
    first
      | exact PieceMaps.isConfigurationIntegrable_pieces hF' hover hfac'
          (fun x z w h => hne₁ x z w h) (fun x z w h => hne₂ x z w h) hH₁ hH₂
      | exact (PieceMaps.configurationIntegral_pieces hF' hover hfac'
          (fun x z w h => hne₁ x z w h) (fun x z w h => hne₂ x z w h) hH₁ hH₂).1
      | exact (PieceMaps.configurationIntegral_pieces_of_mixed hF' hover hfac'
          (fun x z w h => hne₁ x z w h) (fun x z w h => hne₂ x z w h) fun a =>
            (PieceMaps.setIntegral_mixedCoefficient_split (a := a) hF' hfac'
              (fun x z w h => hne₁ x z w h) (fun x z w h => hne₂ x z w h)).1
              (hH₁.2 a.1.1 a.1.2) (hH₂.2 a.2.1 a.2.2)).1
  have hval : configurationIntegral P.orientation P.boundaryOrientation F' =
      (splitSign n σ ρ : ℂ) * (configurationIntegral P₁.orientation P.boundaryOrientation H₁ *
        configurationIntegral P₂.orientation P.boundaryOrientation H₂) := by
    first
      | exact PieceMaps.configurationIntegral_pieces hF' hover hfac'
          (fun x z w h => hne₁ x z w h) (fun x z w h => hne₂ x z w h) hH₁ hH₂
      | exact (PieceMaps.configurationIntegral_pieces hF' hover hfac'
          (fun x z w h => hne₁ x z w h) (fun x z w h => hne₂ x z w h) hH₁ hH₂).2
      | exact PieceMaps.configurationIntegral_pieces hF' hover hfac'
          (fun x z w h => hne₁ x z w h) (fun x z w h => hne₂ x z w h) hi
  exact ⟨hiff.2 hi, by rw [heq, hval, hI₁, hI₂]⟩

end Gluing

end QuantisationTheory.BVBFV
