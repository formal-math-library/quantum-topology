import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ElbowForm
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CoevPath
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.OutsideFar

/-!
# Interchanges at the head from those with elbows at the head

An elbow at the head is interchanged with a layer by interchanging it with an elbow at the head and
exchanges. Hence these interchanges are compatible with reduction as soon as those of two elbows at
the head are.

## Main results

* `PairNormal.compatible_natEv_of_heads`, `PairNormal.compatible_natCoev_of_heads`.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

variable {L L' L'' : List O}

/-- The interchange of a removal with a path is compatible if those with its layers are. -/
theorem compatible_evHeadPathIso_cons (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {d : ElbowIsos obj a b e c} {f : Layer (ElbowLayer a b) L L'}
    {p : Layers (ElbowLayer a b) L' L''} (h : Compatible φ ((ElbowMove.natEv f).eval d))
    (h' : Compatible φ (evHeadPathIso obj e c p)) :
    Compatible φ (evHeadPathIso obj e c (.cons f p)) := by
  rw [evHeadPathIso_cons d]
  exact Compatible.trans hab (Compatible.prepend H hφ hab _ h')
    (Compatible.append H hφ hab h p)

/-- The interchange of an insertion with a path is compatible if those with its layers are. -/
theorem compatible_coevHeadPathIso_cons (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {d : ElbowIsos obj a b e c} {f : Layer (ElbowLayer a b) L L'}
    {p : Layers (ElbowLayer a b) L' L''} (h : Compatible φ ((ElbowMove.natCoev f).eval d))
    (h' : Compatible φ (coevHeadPathIso obj e c p)) :
    Compatible φ (coevHeadPathIso obj e c (.cons f p)) := by
  rw [coevHeadPathIso_cons d]
  exact Compatible.trans hab (Compatible.prepend H hφ hab _ h')
    (Compatible.append H hφ hab h _)

/-- A layer before a path of exchanges keeps the interchange of a removal compatible. -/
theorem IsExchangePath.compatible_evHeadPathIso (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (d : ElbowIsos obj a b e c) {q : Layers (ElbowLayer a b) L' L''}
    {u : SwapWord L' L''} {ι : u.eval obj ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hq : IsExchangePath obj e c q u ι) {f : Layer (ElbowLayer a b) L L'}
    (h : Compatible φ ((ElbowMove.natEv f).eval d)) :
    Compatible φ (evHeadPathIso obj e c (.cons f q)) := by
  induction hq generalizing L with
  | nil => rwa [evHeadPathIso_single d]
  | cons hf _ ih =>
    refine compatible_evHeadPathIso_cons H hφ hab h ?_
    apply ih
    exact (isRobust_natEv H hφ hab hf d).compatible
  | move _ _ ih => exact ih h

/-- A layer before a path of exchanges keeps the interchange of an insertion compatible. -/
theorem IsExchangePath.compatible_coevHeadPathIso (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (d : ElbowIsos obj a b e c) {q : Layers (ElbowLayer a b) L' L''}
    {u : SwapWord L' L''} {ι : u.eval obj ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hq : IsExchangePath obj e c q u ι) {f : Layer (ElbowLayer a b) L L'}
    (h : Compatible φ ((ElbowMove.natCoev f).eval d)) :
    Compatible φ (coevHeadPathIso obj e c (.cons f q)) := by
  induction hq generalizing L with
  | nil => rwa [coevHeadPathIso_single d]
  | cons hf _ ih =>
    refine compatible_coevHeadPathIso_cons H hφ hab h ?_
    apply ih
    exact (isRobust_natCoev H hφ hab hf d).compatible
  | move _ _ ih => exact ih h

/-- A path of exchanges in front keeps the interchange of a removal compatible. -/
theorem IsExchangePath.compatible_evHeadPathIso_append (H : GaugeCoherent obj c)
    (hφ : CancelNatural φ) (hab : a ≠ b) (d : ElbowIsos obj a b e c)
    {p : Layers (ElbowLayer a b) L L'} {u : SwapWord L L'}
    {ι : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)} (hp : IsExchangePath obj e c p u ι)
    {q : Layers (ElbowLayer a b) L' L''} (h : Compatible φ (evHeadPathIso obj e c q)) :
    Compatible φ (evHeadPathIso obj e c (p.append q)) := by
  induction hp with
  | nil => exact h
  | cons hf _ ih =>
    exact compatible_evHeadPathIso_cons H hφ hab (isRobust_natEv H hφ hab hf d).compatible (ih h)
  | move _ _ ih => exact ih h

/-- A path of exchanges in front keeps the interchange of an insertion compatible. -/
theorem IsExchangePath.compatible_coevHeadPathIso_append (H : GaugeCoherent obj c)
    (hφ : CancelNatural φ) (hab : a ≠ b) (d : ElbowIsos obj a b e c)
    {p : Layers (ElbowLayer a b) L L'} {u : SwapWord L L'}
    {ι : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)} (hp : IsExchangePath obj e c p u ι)
    {q : Layers (ElbowLayer a b) L' L''} (h : Compatible φ (coevHeadPathIso obj e c q)) :
    Compatible φ (coevHeadPathIso obj e c (p.append q)) := by
  induction hp with
  | nil => exact h
  | cons hf _ ih =>
    exact compatible_coevHeadPathIso_cons H hφ hab (isRobust_natCoev H hφ hab hf d).compatible
      (ih h)
  | move _ _ ih => exact ih h

/-- The interchange of a removal with every layer is compatible if those with elbows at the head
are. -/
theorem compatible_natEv_of_heads (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (d : ElbowIsos obj a b e c)
    (h : ∀ {K K' : List O} (g : ElbowLayer a b K K'),
      Compatible φ ((ElbowMove.natEv (.of g)).eval d))
    (f : Layer (ElbowLayer a b) L L') : Compatible φ ((ElbowMove.natEv f).eval d) := by
  rcases exists_elbowForm H hφ hab f with ⟨v, ι, hf⟩ | ⟨K, K', g, u, w, κ, hκ⟩
  · exact (isRobust_natEv H hφ hab hf d).compatible
  · rw [← evHeadPathIso_single d, compatible_iff]
    intro N
    refine compatibleAt_evHeadPathIso_congr H hφ hab hκ (compatible_iff.1 ?_ N)
    exact IsExchangePath.compatible_evHeadPathIso_append H hφ hab d
      (isExchangePath_path u) (IsExchangePath.compatible_evHeadPathIso H hφ hab d
        (isExchangePath_path w) (h g))

/-- The interchange of an insertion with a path moves along robust cells between paths. -/
theorem compatible_coevHeadPathIso_congr (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hκ : IsRobust φ κ) (h : Compatible φ (coevHeadPathIso obj e c p)) :
    Compatible φ (coevHeadPathIso obj e c q) := by
  have h₁ := IsRobust.append H hφ hab hκ (.single (.of (.coev L')))
  have h₂ := IsRobust.prepend H hφ hab (.of (.coev L)) ((hκ.lift b).lift a)
  rw [compatible_iff] at h ⊢
  intro N
  convert CompatibleAt.trans hab (CompatibleAt.symm H (compatible_iff.1 (IsRobust.compatible h₁) N))
    (CompatibleAt.trans hab (h N) (compatible_iff.1 (IsRobust.compatible h₂) N)) using 1
  rw [← coevHeadPathIso_natural κ]
  ext
  simp

/-- The interchange of an insertion with every layer is compatible if those with elbows at the
head are. -/
theorem compatible_natCoev_of_heads (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (d : ElbowIsos obj a b e c)
    (h : ∀ {K K' : List O} (g : ElbowLayer a b K K'),
      Compatible φ ((ElbowMove.natCoev (.of g)).eval d))
    (f : Layer (ElbowLayer a b) L L') : Compatible φ ((ElbowMove.natCoev f).eval d) := by
  rcases exists_elbowForm H hφ hab f with ⟨v, ι, hf⟩ | ⟨K, K', g, u, w, κ, hκ⟩
  · exact (isRobust_natCoev H hφ hab hf d).compatible
  · rw [← coevHeadPathIso_single d]
    refine compatible_coevHeadPathIso_congr H hφ hab hκ ?_
    exact IsExchangePath.compatible_coevHeadPathIso_append H hφ hab d
      (isExchangePath_path u) (IsExchangePath.compatible_coevHeadPathIso H hφ hab d
        (isExchangePath_path w) (h g))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
