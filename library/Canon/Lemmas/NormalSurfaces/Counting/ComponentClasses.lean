/-
The components of a surface as the unions of the classes of its numbered pieces.
-/
import Canon.Lemmas.NormalSurfaces.Counting.ComponentEuler

/-!
# Components and classes, with their homeomorphisms

For given numbered pieces, the classes of pieces under shared arcs correspond bijectively to the
components of the surface, and each component is homeomorphic to the union of the pieces of its
class.  So whatever is proved of these unions holds of the components.

## Main results

* `NormalSurfaces.exists_components_equiv_classes`: the bijection with the homeomorphisms.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

open OrbitCount

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 10 → ℕ} {S : Set G.space}
  {D : Piece n → Set (stdSimplex ℝ (Fin 4))}
  {L : Fin n → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- **A component is the union of a class of numbered pieces**: a bijection from the classes to
the components, each component homeomorphic to the union of its class. -/
theorem exists_components_equiv_classes
    (h : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p)
    (hd : ∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q))
    (hU : ∀ t y, Quot.mk G.Glued ⟨t, y⟩ ∈ S ↔ ∃ p : Piece n, p.1 = t ∧ y ∈ D p)
    (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
    (hLp : ∀ (p : Piece n) a, D p ∩ faceSet a =
      ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i)
    (hglue : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (y : stdSimplex ℝ (Fin 4)),
      i < arcSum x (t, a) b → y ∈ L t a b i → relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i)
    (hD : ∀ p ∈ allPieces x, IsPieceOfType p.2.1 (D p))
    (hemp : ∀ p ∉ allPieces x, D p = ∅) :
    ∃ F : (Quot fun p q : {p : Piece n // p ∈ allPieces x} => SameComponent G x p.1 q.1) ≃
        ConnectedComponents S,
      ∀ p : {p : Piece n // p ∈ allPieces x},
        Nonempty ({z : S // ConnectedComponents.mk z = F (Quot.mk _ p)} ≃ₜ
          pieceUnion G x D p.1) := by
  obtain ⟨hA, hcov, hadj, hmeet⟩ := pieceSets_spec h hd hU hL hLp hglue hD hemp
  let A : Piece n → Set S := fun p =>
    Subtype.val ⁻¹' ((fun y => Quot.mk G.Glued ⟨p.1, y⟩) '' D p)
  choose pt hpt using fun p : {p : Piece n // p ∈ allPieces x} => (hA p.1 p.2).2.nonempty
  have hiff : ∀ (p q : {p : Piece n // p ∈ allPieces x}) (w : S), w ∈ A q.1 →
      (ConnectedComponents.mk w = ConnectedComponents.mk (pt p) ↔ SameComponent G x p.1 q.1) :=
    fun p q w hw => connectedComponents_eq_iff hA hcov hadj hmeet p.2 q.2 (hpt p) hw
  let F : (Quot fun p q : {p : Piece n // p ∈ allPieces x} => SameComponent G x p.1 q.1) →
      ConnectedComponents S :=
    Quot.lift (fun p => ConnectedComponents.mk (pt p))
      fun p q hpq => ((hiff p q _ (hpt q)).2 hpq).symm
  have hF : Function.Bijective F := by
    refine ⟨fun a b => ?_, fun C => ?_⟩
    · induction a using Quot.ind with
      | mk p =>
        induction b using Quot.ind with
        | mk q => exact fun e => Quot.sound ((hiff p q _ (hpt q)).1 e.symm)
    · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨p, hp, hz⟩ := hcov z
      exact ⟨Quot.mk _ ⟨p, hp⟩, ((hiff ⟨p, hp⟩ ⟨p, hp⟩ z hz).2 (.refl _)).symm⟩
  refine ⟨Equiv.ofBijective F hF, fun p => ?_⟩
  have hmem : ∀ w : S, ConnectedComponents.mk w = F (Quot.mk _ p) ↔
      (w : G.space) ∈ pieceUnion G x D p.1 := by
    intro w
    constructor
    · intro e
      obtain ⟨q, hq, y, hy, hyw⟩ := hcov w
      exact ⟨q, hq, (hiff p ⟨q, hq⟩ w ⟨y, hy, hyw⟩).1 e, y, hy, hyw⟩
    · rintro ⟨q, hq, hpq, y, hy, hyw⟩
      exact (hiff p ⟨q, hq⟩ w ⟨y, hy, hyw⟩).2 hpq
  have hsub : pieceUnion G x D p.1 ⊆ S := by
    rintro _ ⟨q, -, -, y, hy, rfl⟩
    exact (hU q.1 y).2 ⟨q, rfl, hy⟩
  exact ⟨{ toFun := fun w => ⟨w.1.1, (hmem w.1).1 w.2⟩
           invFun := fun w => ⟨⟨w.1, hsub w.2⟩, (hmem ⟨w.1, hsub w.2⟩).2 w.2⟩
           left_inv := fun w => rfl
           right_inv := fun w => rfl
           continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }⟩

end NormalSurfaces
