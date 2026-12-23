import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Canon.Skein.Planar.BoxTangle

/-!
# Labelled planar tangles in the standard box

Jones cuts the planar `k`-tangles out of planar networks by the standard `k`-box. A labelled network
labels their boxes. The tangles are considered up to smooth isotopies of the plane that fix the
boundary of the standard box.

## Main definitions

* `PlanarAlgebra.LabelledBoxTangle L k`: the labelled planar `k`-tangles.
* `PlanarAlgebra.LabelledBoxTangle.Isotopic`: isotopies that fix the boundary of the box.
* `PlanarAlgebra.LabelledBoxTangleClasses L k`: the set `T_k(L)` of the isotopy classes.

## See more

* V. F. R. Jones, *Planar algebras, I*, Definitions 1.3 and 1.7.
-/

open Set
open scoped ContDiff

namespace PlanarAlgebra

/-- A labelled planar `k`-tangle: a labelled planar network whose intersection with the standard
`k`-box is a planar `k`-tangle with a label on each of its boxes. Only this intersection matters,
see `LabelledBoxTangle.Isotopic`.

See more: jones-planar-algebras-i p.15 -/
structure LabelledBoxTangle (L : ℕ → Type*) (k : ℕ) extends LabelledPlanarNetwork L where
  /-- The part of the network in the standard `k`-box is a planar `k`-tangle. -/
  isPlanarTangle : toPlanarNetwork.IsPlanarTangle k (toPlanarNetwork.carrier ∩ standardBox k)
  /-- There are labels for the boxes of the tangle. -/
  nonempty : ∀ i, chart i '' standardBox (size i) ⊆ standardBox k → Nonempty (L (size i))

namespace LabelledBoxTangle

variable {L : ℕ → Type*} {k : ℕ}

section Parts

variable (T : LabelledBoxTangle L k)

/-- The union of the strings of a tangle: the part of the curves that lies in the standard box. -/
def strings : Set ℂ :=
  T.curves.support ∩ standardBox k

/-- The boxes of a tangle: those boxes of the network that lie in the standard box. -/
def Boxes : Type :=
  {i : Fin T.b // T.chart i '' standardBox (T.size i) ⊆ standardBox k}

variable (i : T.Boxes)

/-- A box of a tangle, as a subset of the plane. -/
def box : Set ℂ :=
  T.chart i.1 '' standardBox (T.size i.1)

/-- The marked points of a box of a tangle. -/
noncomputable def mark (j : Fin (2 * T.size i.1)) : ℂ :=
  T.chart i.1 (standardBoxMark _ j)

/-- The label of a box of a tangle, together with the size of the box. -/
def boxLabel : LabelSet L :=
  ⟨T.size i.1, T.label i.1 (T.nonempty i.1 i.2)⟩

end Parts

/-- Two labelled planar `k`-tangles are isotopic if a smooth family of orientation-preserving
diffeomorphisms of the plane, which starts at the identity and fixes every point of the boundary of
the standard `k`-box, ends with one that carries the strings to the strings and the boxes to the
boxes, with their marked points and labels. The directions of the strings are carried along, because
they are determined by the region at the corner of the standard box.

See more: jones-planar-algebras-i p.15 -/
def Isotopic (T T' : LabelledBoxTangle L k) : Prop :=
  ∃ Φ : ℝ → ℂ ≃ₜ ℂ, (∀ t, IsOrientedDiffeo (Φ t)) ∧ ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ Φ p.1 p.2) ∧
    (∀ z, Φ 0 z = z) ∧ (∀ t, ∀ z ∈ frontier (standardBox k), Φ t z = z) ∧
    Φ 1 '' T.strings = T'.strings ∧ ∃ σ : T.Boxes ≃ T'.Boxes, ∀ i,
      T.boxLabel i = T'.boxLabel (σ i) ∧ Φ 1 '' T.box i = T'.box (σ i) ∧
      ∀ (j : Fin (2 * T.size i.1)) (j' : Fin (2 * T'.size (σ i).1)), (j : ℕ) = j' →
        Φ 1 (T.mark i j) = T'.mark (σ i) j'

namespace Isotopic

theorem isOrientedDiffeo_iff {φ : ℂ ≃ₜ ℂ} :
    IsOrientedDiffeo φ ↔ PlaneDiffeo.IsOrientedDiffeo φ :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2, h.3⟩⟩

theorem refl (T : LabelledBoxTangle L k) : T.Isotopic T :=
  ⟨fun _ ↦ .refl ℂ, fun _ ↦ isOrientedDiffeo_iff.2 .refl, contDiff_snd, fun _ ↦ rfl,
    fun _ _ _ ↦ rfl, image_id _, .refl _, fun i ↦ ⟨rfl, image_id _, fun j j' h ↦ by
      obtain rfl := Fin.ext h
      rfl⟩⟩

theorem symm {T T' : LabelledBoxTangle L k} (h : T.Isotopic T') : T'.Isotopic T := by
  obtain ⟨Φ, hΦ, hs, h₀, hf, hT, σ, hσ⟩ := h
  let Ψ (t : ℝ) : ℂ ≃ₜ ℂ := (Φ 1).symm.trans (Φ (1 - t))
  have h₁ : ⇑(Ψ 1) = (Φ 1).symm := funext fun z ↦ by
    change Φ (1 - 1) ((Φ 1).symm z) = _
    rw [sub_self, h₀]
  have hi (S : Set ℂ) : Ψ 1 '' (Φ 1 '' S) = S := by
    rw [h₁]
    exact (Φ 1).toEquiv.symm_image_image S
  refine ⟨Ψ, fun t ↦ isOrientedDiffeo_iff.2
    ((isOrientedDiffeo_iff.1 (hΦ 1)).symm.trans (isOrientedDiffeo_iff.1 (hΦ _))),
    hs.comp (g := fun p : ℝ × ℂ ↦ Φ p.1 p.2)
      ((contDiff_const.sub contDiff_fst).prodMk ((hΦ 1).2.1.comp contDiff_snd)),
    fun z ↦ ?_, fun t z hz ↦ ?_, hT ▸ hi _, σ.symm, fun i ↦ ?_⟩
  · change Φ (1 - 0) ((Φ 1).symm z) = _
    rw [sub_zero, (Φ 1).apply_symm_apply]
  · exact (congrArg _ ((Φ 1).symm_apply_eq.2 (hf 1 z hz).symm)).trans (hf _ z hz)
  · obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨hl, hb, hm⟩ := hσ i
    rw [σ.symm_apply_apply]
    exact ⟨hl.symm, hb ▸ hi _, fun j j' h ↦ by rw [h₁, ← hm j' j h.symm, (Φ 1).symm_apply_apply]⟩

theorem trans {T T' T'' : LabelledBoxTangle L k} (h : T.Isotopic T') (h' : T'.Isotopic T'') :
    T.Isotopic T'' := by
  obtain ⟨Φ, hΦ, hs, h₀, hf, hT, σ, hσ⟩ := h
  obtain ⟨Ψ, hΨ, hs', h₀', hf', hT', σ', hσ'⟩ := h'
  refine ⟨fun t ↦ (Φ t).trans (Ψ t), fun t ↦ isOrientedDiffeo_iff.2
    ((isOrientedDiffeo_iff.1 (hΦ t)).trans (isOrientedDiffeo_iff.1 (hΨ t))),
    hs'.comp (contDiff_fst.prodMk hs), fun z ↦ (congrArg _ (h₀ z)).trans (h₀' z),
    fun t z hz ↦ (congrArg _ (hf t z hz)).trans (hf' t z hz), ?_, σ.trans σ', fun i ↦ ?_⟩
  · rw [← hT', ← hT, ← image_comp]
    rfl
  · obtain ⟨hl, hb, hm⟩ := hσ i
    obtain ⟨hl', hb', hm'⟩ := hσ' (σ i)
    refine ⟨hl.trans hl', ?_, fun j j' h ↦ ?_⟩
    · rw [σ.trans_apply, ← hb', ← hb, ← image_comp]
      rfl
    · have hs : T.size i.1 = T'.size (σ i).1 := congrArg Sigma.fst hl
      exact (congrArg _ (hm j (j.cast (by rw [hs])) rfl)).trans (hm' _ j' h)

end Isotopic

/-- Isotopy is an equivalence relation. -/
instance setoid (L : ℕ → Type*) (k : ℕ) : Setoid (LabelledBoxTangle L k) :=
  ⟨Isotopic, .refl, .symm, .trans⟩

end LabelledBoxTangle

/-- The set `T_k(L)` of the smooth isotopy classes of labelled planar `k`-tangles, with isotopies
that fix the boundary of the standard `k`-box.

See more: jones-planar-algebras-i p.15 -/
def LabelledBoxTangleClasses (L : ℕ → Type*) (k : ℕ) : Type _ :=
  Quotient (LabelledBoxTangle.setoid L k)

end PlanarAlgebra
