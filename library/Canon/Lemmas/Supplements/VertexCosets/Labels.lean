/-
Decorated representations from labels of the vertices in a set with a group action.
-/
import Canon.Lemmas.Ptolemy.DecorationCoordinates

/-!
# Decorated representations from labels

Let a group act on a set of labels, and let the vertices of the tetrahedra of an ordered gluing have
labels that agree across every face up to the group. Carried along paths, the labels become labels
of the vertices of the lifted triangulation, equivariant for the holonomy. So a homomorphism from
the group to `SL(n, ℂ)` and an equivariant map from the labels to the cosets of `N` give a decorated
representation.

## Main definitions

* `Supplements.VertexCosets.label`: the label at a vertex of a lifted tetrahedron.
* `Supplements.VertexCosets.decorationOf`: the decorated representation.

## Main results

* `Supplements.VertexCosets.label_crossing`: the labels agree across faces.
* `Supplements.VertexCosets.change_centrePoint`: at a barycentre no change of frame is needed.
-/

noncomputable section

open Set Topology Matrix TetrahedralGluing Ptolemy
open scoped unitInterval

universe u v

namespace Supplements.VertexCosets

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v} {g : TetrahedralGluing τ}
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {n : ℕ} {G Q : Type*} [Group G] [MulAction G Q]
  (T : PathTransport Y G) (F : g.FrameSystem G Q)

/-- The value of a path transport on a class of paths. -/
def classTransport {a b : Y} (ξ : Path.Homotopic.Quotient a b) : G :=
  Quotient.lift (fun γ : Path a b => T.toFun γ) (fun _ _ h => T.map_homotopic h) ξ

lemma classTransport_trans {a b c : Y} (ξ : Path.Homotopic.Quotient a b)
    (η : Path.Homotopic.Quotient b c) :
    classTransport T (ξ.trans η) = classTransport T ξ * classTransport T η := by
  induction ξ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  induction η using Path.Homotopic.Quotient.ind with | mk δ => ?_
  exact T.map_trans γ δ

lemma classTransport_refl (a : Y) :
    classTransport T (Path.Homotopic.Quotient.refl a) = 1 := by
  have h := classTransport_trans T (Path.Homotopic.Quotient.refl a)
    (Path.Homotopic.Quotient.refl a)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact left_eq_mul.1 h

/-- The label at the vertex `i` of a lifted tetrahedron, carried back to the base point. -/
def label (t : τ) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) (i : Fin 4) : Q :=
  (classTransport T ξ * F.change (centrePoint t)) • F.frame t i

lemma hol_path_cast {p q p' q' : ↥(g.idealVerticesᶜ)} (γ : Path p q) (e : p' = p) (e' : q' = q) :
    F.primitives.hol (γ.cast e e') = F.primitives.hol γ := by
  subst e e'
  rfl

/-- The holonomy of the path across a face is the change between the frames of the two
tetrahedra. -/
lemma hol_crossing (f : τ × Fin 4) {m : G}
    (hm : ∀ i, i ≠ f.2 → m • F.frame (g.partner f).1 (g.vertexMap f i) = F.frame f.1 i) :
    F.primitives.hol (g.crossing f) =
      F.change (centrePoint f.1) * m * (F.change (centrePoint (g.partner f).1))⁻¹ := by
  have hfa : (facePoint f).coord f.2 = 0 := by
    show (1 - ((1 : I) : ℝ)) / 4 + (if f.2 = f.2 then (0 : ℝ) else _) = 0
    simp
  have hfc : ∀ c, (facePoint (g.partner f)).coord (g.vertexMap f c) = (facePoint f).coord c := by
    intro c
    show (1 - ((1 : I) : ℝ)) / 4 + (if g.vertexMap f c = (g.partner f).2 then (0 : ℝ) else _) =
      (1 - ((1 : I) : ℝ)) / 4 + (if c = f.2 then (0 : ℝ) else _)
    simp [← g.vertexMap_self f]
  have hmatch : F.Match (facePoint f) (facePoint (g.partner f)) m :=
    ⟨g.vertexMap f, g.carries_of_glued F.isOrdered hfa hfc,
      fun i hi => hm i fun e => hi (by rw [e]; exact hfa)⟩
  have hch : F.change (facePoint (g.partner f)) = F.change (facePoint f) * m :=
    F.change_eq (z := facePoint f) (z' := facePoint (g.partner f)) (g.faceCentre_eq f) hmatch
  rw [crossing_eq]
  refine (F.primitives.hol_trans _ _).trans ?_
  refine (congrArg₂ (· * ·) (F.hol_map_path _)
    ((hol_path_cast F _ _ _).trans (F.hol_map_path _))).trans ?_
  rw [hch]
  group

/-- Two lifted tetrahedra across a face have the same labels at their common vertices. -/
theorem label_crossing
    (hT : ∀ {p q} (γ : Path p q), T.toFun (γ.map ι.continuous) = F.primitives.hol γ)
    (f : τ × Fin 4) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre f.1))) {i : Fin 4}
    (hi : i ≠ f.2) :
    label T F (g.partner f).1 (ξ.trans (.mk ((g.crossing f).map ι.continuous)))
      (g.vertexMap f i) = label T F f.1 ξ i := by
  obtain ⟨m, hm⟩ := F.exists_match f
  rw [label, classTransport_trans, show classTransport T (Path.Homotopic.Quotient.mk
    ((g.crossing f).map ι.continuous)) = F.primitives.hol (g.crossing f) from hT _,
    hol_crossing F f hm, label, ← hm i hi, ← mul_smul]
  congr 1
  group

/-- The labels are equivariant for the holonomy. -/
theorem label_smul (p : FundamentalGroup Y y₀) (t : τ)
    (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) (i : Fin 4) :
    label T F t ((FundamentalGroup.toPath p⁻¹).trans ξ) i =
      classTransport T (FundamentalGroup.toPath p⁻¹) • label T F t ξ i := by
  rw [label, classTransport_trans, label, ← mul_smul, mul_assoc]

/-- The decorated representation given by a homomorphism to `SL(n, ℂ)` and an equivariant map from
the labels to the cosets. -/
def decorationOf
    (hT : ∀ {p q} (γ : Path p q), T.toFun (γ.map ι.continuous) = F.primitives.hol γ)
    (φ : G →* SpecialLinearGroup (Fin n) ℂ)
    (D : Q → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
    (hD : ∀ h q, D (h • q) = φ h • D q) : DecoratedRepresentation g ι y₀ n where
  rep := φ.comp
    { toFun := fun p => classTransport T (FundamentalGroup.toPath p⁻¹)
      map_one' := by
        rw [inv_one]
        exact classTransport_refl T _
      map_mul' := fun p q => by
        rw [_root_.mul_inv_rev]
        exact classTransport_trans T (FundamentalGroup.toPath p⁻¹) (FundamentalGroup.toPath q⁻¹) }
  coset t ξ i := D (label T F t ξ i)
  coset_crossing f ξ _ hi := congrArg D (label_crossing T F hT f ξ hi)
  coset_equivariant p t ξ i := (congrArg D (label_smul T F p t ξ i)).trans (hD _ _)

/-- A point of an open tetrahedron has one representative. -/
lemma eq_of_idealMk_eq {z z' : IdealPoint τ} (h : g.idealMk z = g.idealMk z')
    (hz : ∀ i, z.coord i ≠ 0) : z = z' :=
  g.idealMk_induction (R := fun z z' => ((∀ i, z.coord i ≠ 0) ∨ ∀ i, z'.coord i ≠ 0) → z = z')
    (fun _ _ => rfl) (fun _ _ h h' => (h h'.symm).symm)
    (fun _ _ _ h₁ h₂ h => h.elim
      (fun h => (h₁ (.inl h)).trans (h₂ (.inl (h₁ (.inl h) ▸ h))))
      fun h => (h₁ (.inr (h₂ (.inr h) ▸ h))).trans (h₂ (.inr h)))
    (fun _ _ ⟨a, ha, _, hc⟩ h => h.elim (fun h => absurd ha (h a))
      fun h => absurd ((hc a).trans ha) (h _)) h (.inl hz)

/-- A barycentre has one representative, so no change of frame is needed there. -/
theorem change_centrePoint (t : τ) : F.change (centrePoint t) = 1 := by
  have hmk := (g.idealMk_surjective (g.idealMk (centrePoint t))).choose_spec
  have hrep : F.Match (FrameSystem.chosenRep (g.idealMk (centrePoint t))) (centrePoint t)
      (F.change (centrePoint t)) := (F.exists_match_of_eq hmk).choose_spec
  have e : centrePoint t = FrameSystem.chosenRep (g.idealMk (centrePoint t)) :=
    eq_of_idealMk_eq hmk.symm fun _ => show (1 : ℝ) / 4 ≠ 0 by norm_num
  rw [← e] at hrep
  exact hrep.unique (FrameSystem.Match.refl _)

end Supplements.VertexCosets

end
