import Canon.Lemmas.Supplements.CobordismAction.Fill
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BaseChangeLevel

/-!
# Filling the strands and beads of a base change

The base change of a family with strands and beads over the strand region can be filled before or
after the base change, and the picture on the filling is the one on the filled family over the image
of the picture of the bordism.

## Main definitions

* `Supplements.pictureChange`: the picture on a base change that comes from one on the family.

## Main results

* `Supplements.fillGraph_baseChange`: filling a base change.
* `Supplements.fillPicture_baseChange`: the picture on the filling.
-/

open Bundle Function HigherBord HigherFusion CobordismSingularities CobordismSingularities.Collar

noncomputable section

namespace Supplements

variable {l j q c : ℕ} {A V E F X : Type} {W : X → Type} {ι : ℕ → ℕ} {C : Set (Fin 3 → ℝ)}
  {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}

/-- The base changes of families that agree over the images of the picture are equal. -/
theorem baseChange_congr {U U' : Set (GraphInf F W 3 l)}
    (h : ∀ zM ∈ G, ∀ zU : GraphInf F W 3 l, IsImageOutside P C zM.1.1 zU.1.1.2.1 →
      (zU ∈ U ↔ zU ∈ U')) : baseChange ι C U G P = baseChange ι C U' G P := by
  ext z
  constructor
  · rintro ⟨zM, hM, zU, hU, h₁, h'⟩
    exact ⟨zM, hM, zU, (h zM hM zU h₁).1 hU, h₁, h'⟩
  · rintro ⟨zM, hM, zU, hU, h₁, h'⟩
    exact ⟨zM, hM, zU, (h zM hM zU h₁).2 hU, h₁, h'⟩

/-- The base change of a union of two families. -/
theorem baseChange_union (U U' : Set (GraphInf F W 3 l)) :
    baseChange ι C (U ∪ U') G P = baseChange ι C U G P ∪ baseChange ι C U' G P := by
  ext z
  constructor
  · rintro ⟨zM, hM, zU, hU | hU, h⟩
    exacts [Or.inl ⟨zM, hM, zU, hU, h⟩, Or.inr ⟨zM, hM, zU, hU, h⟩]
  · rintro (⟨zM, hM, zU, hU, h⟩ | ⟨zM, hM, zU, hU, h⟩)
    exacts [⟨zM, hM, zU, Or.inl hU, h⟩, ⟨zM, hM, zU, Or.inr hU, h⟩]

/-- The base change keeps the coordinates which the bordism does not use. -/
theorem baseChange_coordinate {p : ℕ} (hp : ∀ i, ι i ≠ p) (U : Set (GraphInf F W 3 l)) (B : Set ℝ) :
    baseChange ι C {z | z ∈ U ∧ z.1.1.1 p ∈ B} G P =
      {z | z ∈ baseChange ι C U G P ∧ z.1.1.1 p ∈ B} := by
  have key : ∀ x y : ℕ → ℝ, (push ι x + y) p = y p := fun x y => by
    rw [Pi.add_apply, push, extend_apply' _ _ _ fun ⟨i, hi⟩ => hp i hi, Pi.zero_apply, zero_add]
  ext z
  constructor
  · rintro ⟨zM, hM, zU, ⟨hU, hB⟩, h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅⟩, ?_⟩
    rw [h₄]
    exact Set.mem_of_eq_of_mem (key _ _) hB
  · rintro ⟨⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅⟩, hB⟩
    rw [h₄] at hB
    exact ⟨zM, hM, zU, ⟨hU, Set.mem_of_eq_of_mem (key _ _).symm hB⟩, h₁, h₂, h₃, h₄, h₅⟩

/-- **A base change can be filled before or after the base change.** -/
theorem fillGraph_baseChange (hι : ∀ i, 2 ≤ ι i) (U₀ : Set (StratumGraph 3 0 PUnit l))
    (U₂ : Set (StratumGraph 3 2 V l)) (U₃ : Set (StratumGraph 3 3 E l)) :
    fillGraph (baseChange ι C U₀ G P) (baseChange ι C U₂ G P) (baseChange ι C U₃ G P) =
      baseChange ι C (fillGraph U₀ U₂ U₃) G P := by
  rw [fillGraph, fillGraph, baseChange_union, baseChange_union, ← levelProduct_point,
    ← levelProduct_point, levelProduct_baseChange, levelProduct_baseChange, levelProduct_baseChange]
  exact congrArg₂ _ (congrArg _ (baseChange_coordinate (fun i h => by have := hι i; omega) _
    (Set.Iic 0)).symm) (baseChange_coordinate (fun i h => by have := hι i; omega) _
      (Set.Iic 0)).symm

/-- The picture on a base change that comes from the picture `R` on the family: the points of `R`
over the image of the picture `P` of the bordism, added to the points of the bordism. -/
def pictureChange (ι : ℕ → ℕ) (R P : Set (PicturePoint l)) : Set (PicturePoint l) :=
  {z | ∃ y ∈ P, ∃ w ∈ R, w.1.2.1 = y.2.1 ∧ w.1.2.2 = y.1.2.2 ∧
    z.1 = (push ι y.1.1 + w.1.1, y.1.2) ∧ z.2 = w.2}

/-- The picture on the product with a level set over the core. -/
theorem levelPicture_baseChange {L : Fin q → ℕ} {H : (Fin q → ℝ) → Fin c → ℝ} {O : Set (Fin q → ℝ)}
    {ψ δ : A → (Fin q → ℝ) → Fin 3 → ℝ} {U : Set (StratumGraph 3 j A l)}
    (hU : ∀ z ∈ U, z.1.1.2.1 ∈ C)
    (hG : ∀ z ∈ P, ∀ w, ∃ zM ∈ G, zM.1.1 = z.1 ∧ frameValue zM = w) :
    levelPicture L H O ψ δ (baseChange ι C U G P) =
      pictureChange ι (levelPicture L H O ψ δ U) P := by
  ext z
  constructor
  · rintro ⟨zS, ⟨zM, hM, zU, hzU, h₁, h₂, h₃, h₄, h₅, h₆⟩, s, hs, hs₀, e₁, e₂⟩
    obtain ⟨B, hB⟩ := h₁.resolve_right fun h => h.2 (hU zU hzU)
    refine ⟨_, hB, ((zU.1.1.1 + extend L s 0, zU.1.1.2), ψ zU.2.proj.ofTopology s,
      scalePath (δ zU.2.proj.ofTopology s)), ⟨zU, hzU, s, hs, hs₀, rfl, rfl⟩, rfl, h₂, ?_, ?_⟩
    · rw [e₁, h₄]
      exact Prod.ext (add_assoc _ _ _) rfl
    · rw [e₂, h₆]
  · rintro ⟨y, hy, w, ⟨zU, hzU, s, hs, hs₀, e₁, e₂⟩, h₁, h₂, h₃, h₄⟩
    obtain ⟨zM, hM, hMy, hMU⟩ := hG y hy zU.1.2.2
    have e₃ : w.1.2 = zU.1.1.2 := (congrArg Prod.snd e₁ :)
    refine ⟨(((push ι zM.1.1.1 + zU.1.1.1, zM.1.1.2), (push ι zM.1.2.1 + zU.1.2.1, zM.1.2.2)),
      zU.2), ⟨zM, hM, zU, hzU, Or.inl ⟨y.2.2, ?_⟩, ?_, hMU.symm, rfl, rfl, rfl⟩, s, hs, hs₀, ?_,
      h₄.trans e₂⟩
    · rw [hMy, ← e₃, h₁]
      exact hy
    · rw [← e₃, h₂, hMy]
    · rw [h₃, hMy, e₁]
      exact Prod.ext (add_assoc _ _ _).symm rfl

/-- **The picture on the filling of a base change** of a family whose strands and beads lie over the
core. -/
theorem fillPicture_baseChange {len : Fin 3 → ℕ} (hι : ∀ i, ι i ≠ 0)
    {U₂ : Set (StratumGraph 3 2 (GapStrand len) l)} (h₂ : ∀ z ∈ U₂, z.1.1.2.1 ∈ C)
    {U₃ : Set (StratumGraph 3 3 (GapBead len) l)} (h₃ : ∀ z ∈ U₃, z.1.1.2.1 ∈ C)
    (hG : ∀ z ∈ P, ∀ w, ∃ zM ∈ G, zM.1.1 = z.1 ∧ frameValue zM = w) :
    fillPicture (baseChange ι C U₂ G P) (baseChange ι C U₃ G P) =
      pictureChange ι (fillPicture U₂ U₃) P := by
  have key : ∀ x y : ℕ → ℝ, (push ι x + y) 0 = y 0 := fun x y => by
    rw [Pi.add_apply, push, extend_apply' _ _ _ fun ⟨i, hi⟩ => hι i hi, Pi.zero_apply, zero_add]
  rw [fillPicture, levelPicture_baseChange h₂ hG, levelPicture_baseChange h₃ hG]
  ext z
  constructor
  · rintro (⟨y, hy, w, hw, h⟩ | ⟨⟨y, hy, w, hw, e₁, e₂, e₃, e₄⟩, h₀⟩)
    · exact ⟨y, hy, w, Or.inl hw, h⟩
    · rw [e₃] at h₀
      exact ⟨y, hy, w, Or.inr ⟨hw, (key _ _).symm.trans_le h₀⟩, e₁, e₂, e₃, e₄⟩
  · rintro ⟨y, hy, w, hw | ⟨hw, h₀⟩, e₁, e₂, e₃, e₄⟩
    · exact Or.inl ⟨y, hy, w, hw, e₁, e₂, e₃, e₄⟩
    · refine Or.inr ⟨⟨y, hy, w, hw, e₁, e₂, e₃, e₄⟩, ?_⟩
      rw [e₃]
      exact (key _ _).trans_le h₀

/-- Over every point of a framed bordism the framing takes all values. -/
theorem exists_frameValue_eq_of_support {m : ℕ} {k : Fin 3 → ℕ} (p : FramedTuple m k l) {β : Fin m}
    {x : TotalInf 3 l} (hx : x ∈ FramedGraph.support (p.1.2 β)) (w : Fin 3 → ℝ) :
    ∃ z ∈ p.1.2 β, z.1.1 = x ∧ frameValue z = w := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, -, hσ⟩ := hr β
  rw [← hσ] at hx ⊢
  obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hx
  obtain ⟨v, hv⟩ := IsPictureRelation.exists_framedValue_eq ⟨q.1.1, q.2.1⟩ w
  exact ⟨_, ⟨⟨(q.1.1, v.1), q.2.1, v.2⟩, rfl⟩, rfl, hv⟩

end Supplements
