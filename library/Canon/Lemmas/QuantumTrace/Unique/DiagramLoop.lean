/-
Removing a closed curve from a diagram without crossings: the class of the tangle over the
diagram is `-(A² + A⁻²)` times the class of the tangle over the diagram without the curve.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel
import Canon.Lemmas.QuantumTrace.Unique.DiagramIsotopy
import Canon.Lemmas.QuantumTrace.Unique.FaceChart
import Canon.Lemmas.Skein.TangleBands
import Canon.Lemmas.Skein.VerticalAnnulusClass
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Removing a closed curve from a diagram without crossings

Let a diagram of a triangulated surface have no crossings, and let its last closed curve be
removed.  The remaining curves form a diagram without crossings, the heights stay admissible,
and the class of the tangle over the diagram, in the coarse stated skein module, is
`-(A² + A⁻²)` times the class of the tangle over the smaller diagram.

The proof follows the peeling of the top arc of an arc system.

1. The height of the last closed curve is replaced by a constant above all the other bands;
   this is an isotopy, as there are no crossings (`Skein.isotopicB_faceDiagramTangle`).
2. A change of heights moves the lifted annulus to the positive heights and the other bands to
   the negative heights: the class is the product of the class of the annulus alone and the
   class of the rest.
3. The closed curve is the image of a regular closed curve of the plane under a chart of its
   open face (`Skein.exists_faceChart`), so the class of the annulus alone is `-(A² + A⁻²)`
   (`Skein.mk_ofParam_verticalAnnulus`).

## Main statements

* `Skein.IsTangleDiagram.castSucc`, `Skein.IsDiagramParam.castSucc`: a diagram without its last
  closed curve, and admissible heights for it.
* `Skein.bandSet_succ`: the closed bands of a family are the last one and the others.
* `Skein.mk_faceDiagramTangle_loop`: removing a closed curve.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

section Diagram

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}

/-- The curves of a diagram without its last closed curve, as curves of the diagram. -/
def diagramCastSucc (n m : ℕ) : Fin n ⊕ Fin m → Fin (n + 1) ⊕ Fin m :=
  Sum.map Fin.castSucc id

/-- The inclusion of the curves of a diagram without its last closed curve into the curves of the
diagram is injective. -/
theorem diagramCastSucc_injective : Function.Injective (diagramCastSucc n m) :=
  Sum.map_injective.2 ⟨Fin.castSucc_injective n, Function.injective_id⟩

/-- Two pairs of a curve of the smaller diagram and a time are equal when their images among the
curves of the diagram are. -/
theorem diagramCastSucc_pair_eq {a b : Fin n ⊕ Fin m} {s t : ℝ}
    (h : (diagramCastSucc n m a, s) = (diagramCastSucc n m b, t)) : (a, s) = (b, t) :=
  Prod.ext (diagramCastSucc_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- A curve of the smaller diagram has the same times as the corresponding curve of the diagram. -/
theorem diagramDom_castSucc (k : Fin n ⊕ Fin m) :
    diagramDom (n + 1) m (diagramCastSucc n m k) = diagramDom n m k := by
  cases k <;> rfl

/-- A curve of the smaller diagram has the same face as the corresponding curve of the diagram. -/
theorem diagramFace_castSucc (g : Fin (n + 1) → F) (f : Fin m → F) (k : Fin n ⊕ Fin m) :
    diagramFace g f (diagramCastSucc n m k) = diagramFace (fun i : Fin n => g i.castSucc) f k := by
  cases k <;> rfl

/-- A curve of the smaller diagram has the same barycentric coordinates as the corresponding curve
of the diagram. -/
theorem diagramCurve_castSucc (y : Fin (n + 1) → ℝ → Fin 3 → ℝ) (x : Fin m → ℝ → Fin 3 → ℝ)
    (k : Fin n ⊕ Fin m) :
    diagramCurve y x (diagramCastSucc n m k) =
      diagramCurve (fun i : Fin n => y i.castSucc) x k := by
  cases k <;> rfl

/-- The crossings of a diagram without its last closed curve are crossings of the diagram. -/
theorem diagramCrossings_castSucc_subset (g : Fin (n + 1) → F)
    (y : Fin (n + 1) → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ) :
    diagramCrossings (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc) f x ⊆
      diagramCrossings g y f x := by
  rintro P ⟨k, k', τ, τ', hτ, hτ', hne, hP, hP'⟩
  refine ⟨diagramCastSucc n m k, diagramCastSucc n m k', τ, τ', ?_, ?_, ?_, ?_, ?_⟩
  · rwa [diagramDom_castSucc]
  · rwa [diagramDom_castSucc]
  · exact fun h => hne (diagramCastSucc_pair_eq h)
  · rwa [diagramFace_castSucc, diagramCurve_castSucc]
  · rwa [diagramFace_castSucc, diagramCurve_castSucc]

/-- A diagram without its last closed curve is a diagram. -/
theorem IsTangleDiagram.castSucc {lam : Surface.IdealTriangulation S F E} {g : Fin (n + 1) → F}
    {y : Fin (n + 1) → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
    (hd : IsTangleDiagram lam g y f x) :
    IsTangleDiagram lam (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc) f x where
  isFaceLoop i := hd.isFaceLoop i.castSucc
  isFaceStrand := hd.isFaceStrand
  collar := hd.collar
  finite := hd.finite.subset (diagramCrossings_castSucc_subset g y f x)
  transverse k k' τ τ' hτ hτ' hne hf hx := by
    have h := hd.transverse (diagramCastSucc n m k) (diagramCastSucc n m k') τ τ'
      (by rwa [diagramDom_castSucc]) (by rwa [diagramDom_castSucc])
      (fun h => hne (diagramCastSucc_pair_eq h))
      (by rwa [diagramFace_castSucc, diagramFace_castSucc])
      (by rwa [diagramCurve_castSucc, diagramCurve_castSucc])
    rwa [diagramCurve_castSucc, diagramCurve_castSucc] at h
  double k k' k'' τ τ' τ'' hτ hτ' hτ'' hf hf' hx hx' := by
    have h := hd.double (diagramCastSucc n m k) (diagramCastSucc n m k')
      (diagramCastSucc n m k'') τ τ' τ''
      (by rwa [diagramDom_castSucc]) (by rwa [diagramDom_castSucc])
      (by rwa [diagramDom_castSucc])
      (by rwa [diagramFace_castSucc, diagramFace_castSucc])
      (by rwa [diagramFace_castSucc, diagramFace_castSucc])
      (by rwa [diagramCurve_castSucc, diagramCurve_castSucc])
      (by rwa [diagramCurve_castSucc, diagramCurve_castSucc])
    rcases h with h | h | h
    · exact Or.inl (diagramCastSucc_pair_eq h)
    · exact Or.inr (Or.inl (diagramCastSucc_pair_eq h))
    · exact Or.inr (Or.inr (diagramCastSucc_pair_eq h))

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Admissible heights stay admissible for the diagram without its last closed curve. -/
theorem IsDiagramParam.castSucc {lam : Surface.IdealTriangulation S F E} {g : Fin (n + 1) → F}
    {y : Fin (n + 1) → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
    {ηc : Fin (n + 1) → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ} {r : ℝ}
    (hp : IsDiagramParam lam g y f x ηc ηa r) :
    IsDiagramParam lam (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc) f x
      (fun i => ηc i.castSucc) ηa r :=
  ⟨fun i => hp.1 i.castSucc, fun i => hp.2.1 i.castSucc, hp.2.2.1, hp.2.2.2.1,
    hp.2.2.2.2.reindex (Fin.castSucc_injective n) (e' := id) Function.injective_id⟩

end Diagram

section Peel

/-- The closed bands of a family are the last one and the others. -/
theorem bandSet_succ {M : Type*} {n : ℕ} (c : Fin (n + 1) → ℝ × ℝ → M) :
    bandSet c = bandSet (fun _ : Fin 1 => c (Fin.last n)) ∪
      bandSet fun i : Fin n => c i.castSucc := by
  ext p
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl ⟨0, s, t, ht, rfl⟩
    | cast i => exact Or.inr ⟨i, s, t, ht, rfl⟩
  · rintro (⟨-, s, t, ht, rfl⟩ | ⟨i, s, t, ht, rfl⟩)
    · exact ⟨Fin.last n, s, t, ht, rfl⟩
    · exact ⟨i.castSucc, s, t, ht, rfl⟩

variable {R : Type*} [CommRing R]
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}

/-- **Removing a closed curve.**  Let `lam` be a smooth ideal triangulation all of whose edges
are boundary edges.  The class of the tangle over a diagram without crossings is `-(A² + A⁻²)`
times the class of the tangle over the diagram without its last closed curve, with the same
heights. -/
theorem mk_faceDiagramTangle_loop (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ)
    {g : Fin (n + 1) → F} {y : Fin (n + 1) → ℝ → Fin 3 → ℝ} {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} (hd : IsTangleDiagram lam g y f x)
    {ηc : Fin (n + 1) → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ} {r : ℝ}
    (hp : IsDiagramParam lam g y f x ηc ηa r) (h0 : diagramCrossings g y f x = ∅) :
    ∃ (_ : IsTangleDiagram lam (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc) f x)
      (hp' : IsDiagramParam lam (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc) f x
        (fun i => ηc i.castSucc) ηa r),
      diagramCrossings (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc) f x = ∅ ∧
      ∀ σ : Fin m → Bool → ℤˣ, CoarseStatedSkein.mk o R A (faceDiagramTangle hp σ) =
        -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          CoarseStatedSkein.mk o R A (faceDiagramTangle hp' σ) := by
  have hr : 0 < r := hp.2.2.2.1
  have := lam.t2Space
  refine ⟨hd.castSucc, hp.castSucc, ?_, fun σ => ?_⟩
  · exact subset_empty_iff.1 (h0 ▸ diagramCrossings_castSucc_subset g y f x)
  -- there are no crossings: the conditions at the crossings are empty
  have hno : ∀ (k k' : Fin (n + 1) ⊕ Fin m) (τ τ' : ℝ), τ ∈ diagramDom (n + 1) m k →
      τ' ∈ diagramDom (n + 1) m k' → (k, τ) ≠ (k', τ') →
      diagramFace g f k = diagramFace g f k' →
      diagramCurve y x k τ = diagramCurve y x k' τ' → False := by
    intro k k' τ τ' hτ hτ' hne hf hx
    have hmem : (diagramFace g f k, diagramCurve y x k τ) ∈ diagramCrossings g y f x :=
      ⟨k, k', τ, τ', hτ, hτ', hne, rfl, (Prod.ext hf hx).symm⟩
    rw [h0] at hmem
    exact hmem
  -- a level above the other bands
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ p ∈ bandSystemSet
      (loopBands lam (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc)
        (fun i => ηc i.castSucc) r) (arcBands lam f x ηa r), p.2 ≤ a := by
    obtain ⟨a, ha⟩ := ((IsBandSystem.isCompact hp.castSucc.2.2.2.2.1).image
      continuous_snd).bddAbove
    exact ⟨a, fun p hp => ha (mem_image_of_mem _ hp)⟩
  -- the last closed curve is lifted to a constant height above that level
  set c₀ : ℝ := a + r + 1 with hc₀
  set ηc₂ : Fin (n + 1) → ℝ → ℝ := Function.update ηc (Fin.last n) fun _ => c₀ with hηc₂
  have hlast : ηc₂ (Fin.last n) = fun _ => c₀ := Function.update_self _ _ _
  have hcast : ∀ i : Fin n, ηc₂ i.castSucc = ηc i.castSucc := fun i =>
    Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  have hp₂ : IsDiagramParam lam g y f x ηc₂ ηa r := by
    refine hd.isDiagramParam h hside (fun i => ?_) (fun i τ => ?_) hp.2.2.1 hr
      (fun k k' τ τ' hτ hτ' hne hf hx => (hno k k' τ τ' hτ hτ' hne hf hx).elim)
      (fun p q e hpq hpe hqe => hp.two_mul_lt_abs_arcEndHeight_sub hside hd hpq hpe hqe)
    · induction i using Fin.lastCases with
      | last =>
        rw [hlast]
        exact contDiff_const
      | cast i =>
        rw [hcast]
        exact hp.1 i.castSucc
    · induction i using Fin.lastCases with
      | last => rw [hlast]
      | cast i =>
        rw [hcast]
        exact hp.2.1 i.castSucc τ
  have hiso : (faceDiagramTangle hp σ).IsotopicB (faceDiagramTangle hp₂ σ) :=
    isotopicB_faceDiagramTangle h hside hd hp hp₂
      (fun k k' τ τ' hτ hτ' hne hf hx => (hno k k' τ τ' hτ hτ' hne hf hx).elim)
      (fun _ _ _ _ _ => Iff.rfl) σ
  -- a chart of the open face of the last closed curve
  have hf : Function.Injective (lam.side (g (Fin.last n))) := fun a b hab => by
    simpa using (Prod.mk.inj (hside (a₁ := (g (Fin.last n), a)) (a₂ := (g (Fin.last n), b))
      hab)).2
  obtain ⟨ψ, hψ, hψinj, hψo, hψγ⟩ := exists_faceChart h (g (Fin.last n)) hf
  obtain ⟨γ, hγ, hγper, hγ', hγψ⟩ := hψγ (y (Fin.last n)) (hd.isFaceLoop (Fin.last n))
  -- the three families of bands
  have hbl : (fun _ : Fin 1 => loopBands lam g y ηc₂ r (Fin.last n)) =
      fun _ : Fin 1 => verticalBand (fun τ => ψ (γ τ)) (fun _ => c₀) r := by
    funext _
    change verticalBand (lam.arcCurve (g (Fin.last n)) (y (Fin.last n))) (ηc₂ (Fin.last n)) r = _
    rw [hlast, show lam.arcCurve (g (Fin.last n)) (y (Fin.last n)) = fun τ => ψ (γ τ) from
      funext fun τ => (hγψ τ).symm]
  have hbc : (fun i : Fin n => loopBands lam g y ηc₂ r i.castSucc) =
      loopBands lam (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc)
        (fun i => ηc i.castSucc) r := by
    funext i
    change verticalBand (lam.arcCurve (g i.castSucc) (y i.castSucc)) (ηc₂ i.castSucc) r = _
    rw [hcast]
    rfl
  have hsplit : bandSystemSet (loopBands lam g y ηc₂ r) (arcBands lam f x ηa r) =
      bandSet (fun _ : Fin 1 => verticalBand (fun τ => ψ (γ τ)) (fun _ => c₀) r) ∪
        bandSystemSet (loopBands lam (fun i : Fin n => g i.castSucc) (fun i => y i.castSucc)
          (fun i => ηc i.castSucc) r) (arcBands lam f x ηa r) := by
    rw [bandSystemSet, bandSet_succ, hbl, hbc, union_assoc]
    rfl
  -- the lifted annulus alone
  have hloop : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
      (fun _ : Fin 1 => verticalBand (fun τ => ψ (γ τ)) (fun _ => c₀) r)
      (fun j : Fin 0 => arcBands lam f x ηa r j.elim0) := by
    have h1 := hp₂.2.2.2.2.reindex (e := fun _ : Fin 1 => Fin.last n)
      (fun i j _ => Subsingleton.elim i j) (e' := fun j : Fin 0 => j.elim0) fun j => j.elim0
    rwa [hbl] at h1
  have hann := mk_ofParam_verticalAnnulus (R := R) (o := o) ((𝓡∂ 2).boundary S) ℤˣ A hψ hψinj
    hψo hγ hγper hγ' hr hloop fun j => j.elim0
  -- a change of heights: up above the level `a + 1`, down below the level `a`
  obtain ⟨χ, hχ, hdχ, hχdown, hχup⟩ :=
    Height.exists_contDiff_down_up (show a < a + 1 by linarith)
  have hup : ∀ B ⊆ bandSet (fun _ : Fin 1 => verticalBand (fun τ => ψ (γ τ)) (fun _ => c₀) r),
      Prod.map (id : S → S) χ '' B = Prod.map (id : S → S) Height.up '' B := by
    refine fun B hB => image_congr fun p hp => Prod.ext rfl (hχup p.2 ?_)
    obtain ⟨-, s, t, ht, rfl⟩ := hB hp
    have h1 : -r ≤ r * t := by nlinarith [(abs_le.1 ht).1]
    change a + 1 ≤ c₀ + r * t
    linarith
  have hdown : ∀ B ⊆ bandSystemSet (loopBands lam (fun i : Fin n => g i.castSucc)
      (fun i => y i.castSucc) (fun i => ηc i.castSucc) r) (arcBands lam f x ηa r),
      Prod.map (id : S → S) χ '' B = Prod.map (id : S → S) Height.down '' B := fun B hB =>
    image_congr fun p hp => Prod.ext rfl (hχdown p.2 (ha p (hB hp)))
  have key : (faceDiagramTangle hp₂ σ).IsotopicB
      ((StatedTangle.ofParam hloop fun j => j.elim0).stack (faceDiagramTangle hp.castSucc σ)) := by
    refine StatedTangle.isotopicB_of_heightChange hχ hdχ (Prod.ext ?_ (funext fun l => ?_))
    · change Prod.map id Height.up '' bandSystemSet _ _ ∪
        Prod.map id Height.down '' bandSystemSet _ _ = Prod.map id χ '' bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right, hsplit, image_union, hup _ subset_rfl,
        hdown _ subset_rfl]
    · change Prod.map id Height.up '' bandEnds _ _ l ∪
        Prod.map id Height.down '' bandEnds _ _ l = Prod.map id χ '' bandEnds _ _ l
      rw [bandEnds_fin_zero, image_empty, empty_union,
        hdown _ ((bandEnds_subset_arcBandSet _ _ l).trans subset_union_right)]
  calc CoarseStatedSkein.mk o R A (faceDiagramTangle hp σ)
      = CoarseStatedSkein.mk o R A (faceDiagramTangle hp₂ σ) :=
        TangleSkein.mk_eq_of_isotopicB o _ _ R A hiso
    _ = TangleSkein.mk o _ _ R A ((StatedTangle.ofParam hloop fun j => j.elim0).stack
          (faceDiagramTangle hp.castSucc σ)) := TangleSkein.mk_eq_of_isotopicB o _ _ R A key
    _ = TangleSkein.mk o _ _ R A (StatedTangle.ofParam hloop fun j => j.elim0) *
          TangleSkein.mk o _ _ R A (faceDiagramTangle hp.castSucc σ) :=
        (TangleSkein.mk_mul_mk ..).symm
    _ = -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          CoarseStatedSkein.mk o R A (faceDiagramTangle hp.castSucc σ) := by
        rw [hann, ← TangleSkein.one_def, neg_mul, smul_mul_assoc, one_mul, neg_smul]

end Peel

end Skein
