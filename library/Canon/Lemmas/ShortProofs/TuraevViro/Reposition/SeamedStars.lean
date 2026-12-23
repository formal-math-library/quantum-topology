/-
Stars of paths on the two seamed trees, compared along the regrouping.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.StarTransport
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeModel

/-!
# Stars on the seamed trees

The regrouping of the seamed trees carries the circles to the circles and keeps the closed lower
half.  So two stars of paths from the mark, with the same ends and labels, which isotopies fixed on
the circles lower on the two trees, differ by the regrouping followed by such an isotopy.

## Main results

* `regroupSeamed_image_rimPoints`: the circles go to the circles.
* `exists_isotopy_seamed_stars`: the stars.
-/

open Set Function Manifold CategoryTheory BordismB Oriented Oriented.CobBicat
open AbstractSimplicialComplex BordismPresentation.Model PlanarDomain
open scoped ComplexConjugate unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))}

/-- The regrouping carries the circles to the circles. -/
theorem regroupSeamed_image_rimPoints (hM : IsTreeModels m ι ιC ιL ιR) :
    (regroupSeamed P).toDiffeomorph ''
        rimPoints (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) =
      rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144 := by
  obtain ⟨δ, hδ, hd⟩ := (regroupSeamed P).inCollar
  obtain ⟨η, hη, he⟩ := (regroupSeamed P).outCollar
  have hd₀ := fun y => hd (halfLineMk 0, y)
    (show halfLineCoord (halfLineMk 0) < δ by simpa using hδ)
  have he₀ := fun y => he (halfLineMk 0, y)
    (show halfLineCoord (halfLineMk 0) < η by simpa using hη)
  ext z
  rw [mem_rimPoints_seamedRight_iff hM]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_rimPoints_seamedLeft_iff hM x).1 hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [Or.inl ⟨y, hd₀ y⟩, Or.inr ⟨y, he₀ y⟩]
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    exacts [⟨_, (mem_rimPoints_seamedLeft_iff hM _).2 (Or.inl ⟨y, rfl⟩), hd₀ y⟩,
      ⟨_, (mem_rimPoints_seamedLeft_iff hM _).2 (Or.inr ⟨y, rfl⟩), he₀ y⟩]

/-- **Stars on the seamed trees.**  An isotopy of the right tree fixed on its ends carries the
regrouped star of the left tree onto the star of the right tree with the same labels, point by
point, and so every edge in `E` along the stars or kept on the ends. -/
theorem exists_isotopy_seamed_stars (hM : IsTreeModels m ι ιC ιL ιR) {F : ℂ → ℂ}
    (hF : ∀ z, F (conj z) = conj (F z)) (hP : ∀ z, ιR (P z) = F (ιL z))
    {V : Type*} [DecidableEq V] {n n₂ N : ℕ}
    {K : AbstractSimplicialComplex (Fin n)} {K₂ : AbstractSimplicialComplex (Fin n₂)}
    (hK : K.stdRealization ≃ₜ (seamedLeft m).carrier)
    (hK₂ : K₂.stdRealization ≃ₜ (seamedRight m).carrier) {ρ : Fin n → V} {ρ₂ : Fin n₂ → V}
    (hρ : Injective ρ) (hρ₂ : Injective ρ₂) {o : (seamedLeft m).carrier}
    {x : Fin N → (seamedLeft m).carrier} {a : Fin N → ℝ}
    (ho : (ιR ∘ seamedRightMap m) (regroupSeamed P o) = 1)
    (ha : ∀ i, (ιR ∘ seamedRightMap m) (regroupSeamed P (x i)) = a i)
    (hax : ∀ i, x i ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144)
    (hxo : ∀ i, x i ≠ o) (hxi : Injective x) {len : Fin N → ℕ}
    {v : ∀ i, Fin (len i + 1) → Fin n} {v₂ : ∀ i, Fin (len i + 1) → Fin n₂}
    {α : Fin N → ℝ → (seamedLeft m).carrier} {β : Fin N → ℝ → (seamedRight m).carrier}
    (hαv : ∀ i, IsPathCurve hK (v i) (α i)) (hβv : ∀ i, IsPathCurve hK₂ (v₂ i) (β i))
    (hlab : ∀ i l, ρ (v i l) = ρ₂ (v₂ i l))
    {A : I → (seamedLeft m).carrier → (seamedLeft m).carrier}
    {B : I → (seamedRight m).carrier → (seamedRight m).carrier}
    (hA : IsIsotopyFixing (rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144) A)
    (hB : IsIsotopyFixing (rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144) B)
    (hα : ∀ i, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) o (x i)
      (A 1 ∘ α i))
    (hβ : ∀ i, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      (regroupSeamed P o) (regroupSeamed P (x i)) (B 1 ∘ β i))
    (hα' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hβ' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t)
    {E : Set (Finset V)}
    (hE : ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' → ({ρ i, ρ j} : Finset V) ∈ E →
      (∃ l, ∃ e : Fin (len l), ρ i = ρ (v l e.castSucc) ∧ ρ j = ρ (v l e.succ) ∨
        ρ i = ρ (v l e.succ) ∧ ρ j = ρ (v l e.castSucc)) ∨
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ K.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ K₂.stdRealization),
        regroupSeamed P (hK ⟨_, hz⟩) = hK₂ ⟨_, hz'⟩ ∧
          hK₂ ⟨_, hz'⟩ ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144) :
    ∃ G, IsIsotopyFixing (rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144) G ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, G 1 (regroupSeamed P (α i s)) = β i s) ∧
      ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' → ({ρ i, ρ j} : Finset V) ∈ E →
        ∀ (z : stdSimplex ℝ (Fin 2))
          (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ K.stdRealization)
          (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ K₂.stdRealization),
          G 1 (regroupSeamed P (hK ⟨_, hz⟩)) = hK₂ ⟨_, hz'⟩ :=
  (isHoledDisc_seamedRight hM).exists_isotopy_transported_spine
    (regroupSeamed P).toDiffeomorph.toHomeomorph (regroupSeamed_image_rimPoints hM)
    (fun _ hz him => (regroupSeamed_lower hM hF hP hz him).2) hK hK₂ hρ hρ₂ ho ha hax hxo hxi hαv
    hβv hlab hA hB hα hβ hα' hβ' hE

end ShortProofs.TuraevViroExtended

end
