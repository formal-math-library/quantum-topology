/-
The pictures of a preimage under a cut map in the two lifted half-charts of a wall chart.
-/
import Canon.Lemmas.Skein.Wall.Moves

/-!
# Pictures in the two lifted halves of a wall chart

Let `ψ : ℝ² → S` be a chart of a surface `S` in which a wall `W` is the line `x₀ = 0`
(`Skein.IsOrientedWallDisc`), let `j : S₁ → S` be a map, and let `ψp`, `ψm` be maps of the
half-plane to `S₁` which lift the two halves of `ψ`: `j (ψp x) = ψ x` and `j (ψm x) = ψ (-x)`,
every point of `S₁` over a point `ψ x` being `ψp x` (and then `x₀ ≥ 0`) or `ψm (-x)` (and then
`x₀ ≤ 0`).  These are the lifts of `Skein.IsCutMap.exists_halfDisc_lifts` for a cut map `j`.

This file transports exact pictures.  Heights are read through an injective function `f`.

## Main statements

* `Skein.preimage_image_prodMap_of_lifts`: the preimage of the image under `ψ` of any set of the
  thickened plane consists of its copies in the two lifted half-charts.
* `Skein.IsOrientedWallDisc.preimage_inter_image_halfDisc_lifts`: if a set `A` of the thickened
  surface is the picture `P` in the box of `ψ`, its preimage is the half `x₀ ≥ 0` of `P` in the
  half-box of `ψp`, the half `x₀ ≤ 0` of `P`, turned, in the half-box of `ψm`, and outside the
  two half-boxes it is the preimage of the part of `A` outside the box.
* `Skein.IsOrientedWallDisc.wall_inter_image_wallBall`: the points of `A` over the wall are, in
  the box, the points of `P` over the line `x₀ = 0`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {S₁ S : Type*} {j : S₁ → S} {ψ : EuclideanSpace ℝ (Fin 2) → S}
  {ψp ψm : EuclideanHalfSpace 2 → S₁} {f : ℝ → ℝ}

/-- **The two copies of a picture.**  Let `ψp` and `ψm` lift the two halves of a map `ψ` of the
plane through `j`, every point over the image of `ψ` lying on one of the two lifts.  Then the
preimage of the image under `ψ` of a set `E₀` of the thickened plane is the union of the copies
of `E₀` in the two lifts, the second one turned by `x ↦ -x`. -/
theorem preimage_image_prodMap_of_lifts (hp : ∀ x, j (ψp x) = ψ x.1)
    (hm : ∀ x, j (ψm x) = ψ (-x.1))
    (hcov : ∀ (w : S₁) (x : EuclideanSpace ℝ (Fin 2)), j w = ψ x →
      (∃ hx : 0 ≤ x 0, w = ψp ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, w = ψm ⟨-x, hx⟩)
    (f : ℝ → ℝ) (E₀ : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Prod.map j (id : ℝ → ℝ) ⁻¹' (Prod.map ψ f '' E₀) =
      Prod.map ψp f '' {p | (p.1.1, p.2) ∈ E₀} ∪ Prod.map ψm f '' {p | (-p.1.1, p.2) ∈ E₀} := by
  ext ⟨w, t⟩
  constructor
  · rintro ⟨⟨y, s⟩, hys, he⟩
    have h1 : ψ y = j w := congrArg Prod.fst he
    have h2 : f s = t := congrArg Prod.snd he
    rcases hcov w y h1.symm with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · exact Or.inl ⟨(⟨y, hy⟩, s), hys, Prod.ext rfl h2⟩
    · refine Or.inr ⟨(⟨-y, hy⟩, s), ?_, Prod.ext rfl h2⟩
      change (- -y, s) ∈ E₀
      rwa [neg_neg]
  · rintro (⟨p, hpE, he⟩ | ⟨p, hpE, he⟩)
    · refine ⟨(p.1.1, p.2), hpE, ?_⟩
      rw [← he]
      exact Prod.ext (hp p.1).symm rfl
    · refine ⟨(-p.1.1, p.2), hpE, ?_⟩
      rw [← he]
      exact Prod.ext (hm p.1).symm rfl

/-- The picture of a preimage in a lifted half-chart: if the set `A` is the picture `P` in the
box of `ψ`, which is injective on the standard square, and `ψ'` lifts `ψ ∘ τ` on the half-plane
for a map `τ` of the plane which preserves the standard square, then the preimage of `A` is the
picture `P`, read through `τ`, in the half-box of `ψ'`. -/
theorem preimage_inter_image_standardHalfBall_of_lift (hψ : InjOn ψ wallDisc)
    {ψ' : EuclideanHalfSpace 2 → S₁}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hτ : ∀ x ∈ wallDisc, τ x ∈ wallDisc) (h' : ∀ x, j (ψ' x) = ψ (τ x.1))
    (hf : Function.Injective f) {A : Set (S × ℝ)} {P : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hA : A ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (P ∩ wallBall)) :
    Prod.map j (id : ℝ → ℝ) ⁻¹' A ∩ Prod.map ψ' f '' standardHalfBall =
      Prod.map ψ' f '' ({p | (τ p.1.1, p.2) ∈ P} ∩ standardHalfBall) := by
  have hbox : ∀ p ∈ standardHalfBall, (τ p.1.1, p.2) ∈ wallBall := fun p hpB =>
    ⟨hτ _ hpB.1, hpB.2⟩
  have himg : ∀ p : EuclideanHalfSpace 2 × ℝ,
      Prod.map j (id : ℝ → ℝ) (Prod.map ψ' f p) = Prod.map ψ f (τ p.1.1, p.2) := fun p =>
    Prod.ext (h' p.1) rfl
  ext q
  constructor
  · rintro ⟨hqA, p, hpB, rfl⟩
    have hmem : Prod.map ψ f (τ p.1.1, p.2) ∈ A ∩ Prod.map ψ f '' wallBall :=
      ⟨by rw [← himg]; exact hqA, _, hbox p hpB, rfl⟩
    rw [hA] at hmem
    obtain ⟨p', ⟨hp'P, hp'B⟩, he⟩ := hmem
    have h1 : p'.1 = τ p.1.1 := hψ hp'B.1 (hbox p hpB).1 (congrArg Prod.fst he)
    have h2 : p'.2 = p.2 := hf (congrArg Prod.snd he)
    refine ⟨p, ⟨?_, hpB⟩, rfl⟩
    change (τ p.1.1, p.2) ∈ P
    rw [← h1, ← h2]
    exact hp'P
  · rintro ⟨p, ⟨hpP, hpB⟩, rfl⟩
    refine ⟨?_, p, hpB, rfl⟩
    have hmem : Prod.map ψ f (τ p.1.1, p.2) ∈ A ∩ Prod.map ψ f '' wallBall := by
      rw [hA]
      exact ⟨_, ⟨hpP, hbox p hpB⟩, rfl⟩
    change Prod.map j (id : ℝ → ℝ) (Prod.map ψ' f p) ∈ A
    rw [himg]
    exact hmem.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}

/-- **The pictures of a preimage in the two lifted half-charts.**  Let `ψ` be a wall chart, `ψp`
and `ψm` lifts of its two halves (as in `Skein.IsCutMap.exists_halfDisc_lifts`) and `A` a set of
the thickened surface which is the picture `P` in the box of `ψ`.  Then the preimage of `A` is
the half `x₀ ≥ 0` of `P` in the half-box of `ψp`, the half `x₀ ≤ 0` of `P`, turned, in the
half-box of `ψm`, and outside the two half-boxes it is the preimage of the part of `A` outside
the box. -/
theorem IsOrientedWallDisc.preimage_inter_image_halfDisc_lifts
    (hψ : IsOrientedWallDisc o W ψ) (hp : ∀ x, j (ψp x) = ψ x.1)
    (hm : ∀ x, j (ψm x) = ψ (-x.1))
    (hcov : ∀ (w : S₁) (x : EuclideanSpace ℝ (Fin 2)), j w = ψ x →
      (∃ hx : 0 ≤ x 0, w = ψp ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, w = ψm ⟨-x, hx⟩)
    (hf : Function.Injective f) {A : Set (S × ℝ)}
    {P : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hA : A ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (P ∩ wallBall)) :
    Prod.map j (id : ℝ → ℝ) ⁻¹' A ∩ Prod.map ψp f '' standardHalfBall =
        Prod.map ψp f '' ({p | (p.1.1, p.2) ∈ P} ∩ standardHalfBall) ∧
      Prod.map j (id : ℝ → ℝ) ⁻¹' A ∩ Prod.map ψm f '' standardHalfBall =
        Prod.map ψm f '' ({p | (-p.1.1, p.2) ∈ P} ∩ standardHalfBall) ∧
      Prod.map j (id : ℝ → ℝ) ⁻¹' A \
          (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) =
        Prod.map j (id : ℝ → ℝ) ⁻¹' (A \ Prod.map ψ f '' wallBall) := by
  refine ⟨preimage_inter_image_standardHalfBall_of_lift hψ.2.2.1 (τ := fun x => x)
      (fun x hx => hx) hp hf hA,
    preimage_inter_image_standardHalfBall_of_lift hψ.2.2.1 (τ := fun x => -x)
      (fun x hx k => by simpa using hx k) hm hf hA, ?_⟩
  ext ⟨w, t⟩
  constructor
  · rintro ⟨hA', hnot⟩
    refine ⟨hA', ?_⟩
    rintro ⟨⟨y, s⟩, hys, he⟩
    have h1 : ψ y = j w := congrArg Prod.fst he
    have h2 : f s = t := congrArg Prod.snd he
    apply hnot
    rcases hcov w y h1.symm with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · exact Or.inl ⟨(⟨y, hy⟩, s), ⟨hys.1, hys.2⟩, Prod.ext rfl h2⟩
    · exact Or.inr ⟨(⟨-y, hy⟩, s), ⟨fun k => by simpa using hys.1 k, hys.2⟩, Prod.ext rfl h2⟩
  · rintro ⟨hA', hnot⟩
    refine ⟨hA', ?_⟩
    rintro (⟨p, hpB, he⟩ | ⟨p, hpB, he⟩)
    · refine hnot ⟨(p.1.1, p.2), ⟨hpB.1, hpB.2⟩, ?_⟩
      rw [← he]
      exact Prod.ext (hp p.1).symm rfl
    · refine hnot ⟨(-p.1.1, p.2), ⟨fun k => by simpa using hpB.1 k, hpB.2⟩, ?_⟩
      rw [← he]
      exact Prod.ext (hm p.1).symm rfl

/-- **The wall ends of a picture.**  The points over the wall of a set which is the picture `P`
in the box of a wall chart are, in the box, the points of `P` over the line `x₀ = 0`. -/
theorem IsOrientedWallDisc.wall_inter_image_wallBall (hψ : IsOrientedWallDisc o W ψ)
    {A : Set (S × ℝ)} {P : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hA : A ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (P ∩ wallBall)) :
    {q | q ∈ A ∧ q.1 ∈ W} ∩ Prod.map ψ f '' wallBall =
      Prod.map ψ f '' ({p | p ∈ P ∧ p.1 0 = 0} ∩ wallBall) := by
  ext q
  constructor
  · rintro ⟨⟨hqA, hqW⟩, hq⟩
    have hmem : q ∈ A ∩ Prod.map ψ f '' wallBall := ⟨hqA, hq⟩
    rw [hA] at hmem
    obtain ⟨p, ⟨hpP, hpB⟩, rfl⟩ := hmem
    exact ⟨p, ⟨⟨hpP, (hψ.2.2.2 p.1).1 hqW⟩, hpB⟩, rfl⟩
  · rintro ⟨p, ⟨⟨hpP, hp0⟩, hpB⟩, rfl⟩
    have hmem : Prod.map ψ f p ∈ A ∩ Prod.map ψ f '' wallBall := by
      rw [hA]
      exact ⟨p, ⟨hpP, hpB⟩, rfl⟩
    exact ⟨⟨hmem.1, (hψ.2.2.2 p.1).2 hp0⟩, hmem.2⟩

end Skein
