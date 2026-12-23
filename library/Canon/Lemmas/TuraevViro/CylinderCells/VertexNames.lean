/-
The names of the vertices of a triangulated cylinder.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Triangulation
import Canon.Lemmas.TuraevViro.CylinderCells.Over

/-!
# The names of the vertices of a triangulated cylinder

## Main results

* `TuraevViro.IsPositiveOrder.isOver_iff_of_map`: a cylinder that is decomposed into the cells of a
  triangulation is decomposed into those of the triangulation with renamed vertices.
-/

universe s

namespace TuraevViro

open BordismPresentation.StringNet DartComplex DecomposedCylinder Function Set
open scoped Manifold

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- Renaming the darts of a decomposed cylinder. -/
theorem DecomposedCylinder.IsOver.map {Y Z : Type} {A : DartComplex Y} {B : DartComplex Z}
    {X : DecomposedCylinder σ} {G : Z → Set (S × Icc (0 : ℝ) 1)} {φ : Y → Z} (hφ : Bijective φ)
    (ho : ∀ y, φ y ∈ B.outer ↔ y ∈ A.outer) (hf : ∀ y, φ (A.flip y) = B.flip (φ y))
    (hs : ∀ y, φ (A.step y) = B.step (φ y)) (hg : ∀ y, φ (A.glue y) = B.glue (φ y))
    (hX : X.IsOver A (G ∘ φ)) : X.IsOver B G := by
  obtain ⟨κ, out, h, hc, hc'⟩ := hX
  refine ⟨φ ∘ κ, φ ∘ out, ⟨hφ.injective.comp h.injective, ?_, ?_, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun y => ?_, fun y => ?_⟩, fun x => ?_, hc'⟩
  · ext z
    obtain ⟨y, rfl⟩ := hφ.surjective z
    rw [range_comp, h.range_eq, hφ.injective.mem_set_image, mem_compl_iff, mem_compl_iff, ho]
  · ext z
    obtain ⟨y, rfl⟩ := hφ.surjective z
    rw [range_comp, h.range_out, hφ.injective.mem_set_image, ho]
  · rw [comp_apply, h.flip_apply, hf, comp_apply]
  · rw [comp_apply, h.step_apply, hs, comp_apply]
  · rw [comp_apply, h.glue_apply x hx, hg, comp_apply]
  · rw [comp_apply, ← hg, h.glue_side, comp_apply]
  · rw [comp_apply, ← hf, h.flip_out, comp_apply]
  · rw [comp_apply, ← hf]
    exact hc x

/-- The names of the darts of a decomposed cylinder do not matter. -/
theorem DecomposedCylinder.isOver_comp_iff {Y Z : Type} {A : DartComplex Y} {B : DartComplex Z}
    {X : DecomposedCylinder σ} {G : Z → Set (S × Icc (0 : ℝ) 1)} {φ : Y → Z} (hφ : Bijective φ)
    (ho : ∀ y, φ y ∈ B.outer ↔ y ∈ A.outer) (hf : ∀ y, φ (A.flip y) = B.flip (φ y))
    (hs : ∀ y, φ (A.step y) = B.step (φ y)) (hg : ∀ y, φ (A.glue y) = B.glue (φ y)) :
    X.IsOver A (G ∘ φ) ↔ X.IsOver B G := by
  refine ⟨IsOver.map hφ ho hf hs hg, fun hX => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ e : Y ≃ Z, e = φ := ⟨.ofBijective φ hφ, rfl⟩
  refine IsOver.map (φ := φ.symm) φ.symm.bijective (fun z => ?_) (fun z => ?_) (fun z => ?_)
    (fun z => ?_) (?_ : X.IsOver B ((G ∘ φ) ∘ φ.symm))
  · rw [← ho, φ.apply_symm_apply]
  · rw [φ.symm_apply_eq, hf, φ.apply_symm_apply]
  · rw [φ.symm_apply_eq, hs, φ.apply_symm_apply]
  · rw [φ.symm_apply_eq, hg, φ.apply_symm_apply]
  · rwa [comp_assoc, φ.self_comp_symm, comp_id]

namespace IsPositiveOrder

variable {V V' : Type} {P : V → V → V → V → Prop} {P' : V' → V' → V' → V' → Prop}
  (h : IsPositiveOrder P) (h' : IsPositiveOrder P') {e : V → V'} {p : V} {p' : V'}
  (hp : ∀ a, e a = p' ↔ a = p)
  (hinj : ∀ {a b c d a' b' c' d'}, P a b c d → P a' b' c' d' → e a = e a' → a = a')
  (he : ∀ {a b c d}, P' a b c d ↔
    ∃ a' b' c' d', P a' b' c' d' ∧ e a' = a ∧ e b' = b ∧ e c' = c ∧ e d' = d)
include h h' hp hinj he

/-- Renaming the vertices of a triangulated cylinder. -/
theorem isOver_iff_of_map {X : DecomposedCylinder σ} {G : V × V × V → Set (S × Icc (0 : ℝ) 1)}
    {G' : V' × V' × V' → Set (S × Icc (0 : ℝ) 1)}
    (hG : ∀ {a b c d}, P a b c d → G' (e a, e b, e c) = G (a, b, c)) :
    X.IsOver (h.darts p) (fun t => G t.1) ↔ X.IsOver (h'.darts p') fun t => G' t.1 := by
  have hP {a b c d : V} (hP : P a b c d) : P' (e a) (e b) (e c) (e d) :=
    he.2 ⟨a, b, c, d, hP, rfl, rfl, rfl, rfl⟩
  have hne {a : V} (ha : a ≠ p) : e a ≠ p' := (hp a).not.2 ha
  let φ (t : OrderedTriangle P p) : OrderedTriangle P' p' :=
    ⟨(e t.1.1, e t.1.2.1, e t.1.2.2), hne t.2.1, hne t.2.2.1, hne t.2.2.2.1,
      t.2.2.2.2.elim fun d hd => ⟨e d, hP hd⟩⟩
  have hφ : Bijective φ := by
    constructor
    · rintro ⟨⟨a, b, c⟩, ha, hb, hc, d, hd⟩ ⟨⟨a', b', c'⟩, ha', hb', hc', d', hd'⟩ ht
      have ht := congrArg Subtype.val ht
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj ht
      obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂
      obtain rfl := hinj hd hd' h₁
      obtain rfl := hinj (h.step hd) (h.step hd') h₂
      obtain rfl := hinj (h.step (h.step hd)) (h.step (h.step hd')) h₃
      rfl
    · rintro ⟨⟨a, b, c⟩, ha, hb, hc, d, hd⟩
      obtain ⟨a, b, c, d, hd', rfl, rfl, rfl, rfl⟩ := he.1 hd
      exact ⟨⟨(a, b, c), (hp a).not.1 ha, (hp b).not.1 hb, (hp c).not.1 hc, d, hd'⟩, rfl⟩
  rw [← isOver_comp_iff (A := h.darts p) (B := h'.darts p') hφ (fun t => ?_) (fun t => ?_)
    (fun _ => rfl) fun _ => rfl]
  · refine iff_of_eq (congrArg _ (funext fun t => ?_))
    obtain ⟨d, hd⟩ := t.2.2.2.2
    exact (hG hd).symm
  · constructor
    · intro ht
      obtain ⟨a, b, c, d, hd, ha, hb, hc, hd'⟩ := he.1 ht
      obtain ⟨d', hd''⟩ := t.2.2.2.2
      obtain rfl := (hp d).1 hd'
      obtain rfl := hinj hd hd'' ha
      obtain rfl := hinj (h.step hd) (h.step hd'') hb
      obtain rfl := hinj (h.step (h.step hd)) (h.step (h.step hd'')) hc
      exact hd
    · intro ht
      exact (hp p).2 rfl ▸ hP ht
  · refine Subtype.ext (.trans ?_ (h'.val_flip_darts (t := φ t)
      (d := e ((h.darts p).flip t).1.2.2) ?_).symm)
    · rfl
    · have hp' := (hp p).2 rfl
      exact (h.follows_flipTriangle t).imp (fun hf => ⟨hP hf.1, hne hf.2⟩)
        fun hf => ⟨hp' ▸ hP hf.1, hp' ▸ hP hf.2⟩

end IsPositiveOrder

end TuraevViro
