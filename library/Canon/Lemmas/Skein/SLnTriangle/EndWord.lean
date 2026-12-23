/-
Evaluations of stated webs of the thickened half-plane on the words of their ends.
-/
import Canon.Lemmas.SLnSkein.TriangleValue
import Canon.Lemmas.Skein.SLnTriangle.EndDirection
import Canon.Skein.SLn.Stated

/-!
# Evaluations on the words of ends

The end points of a web over the half-plane, listed from the lowest to the highest and bracketed,
form a word of directions, `true` for a tail; stating the web by the states of this word gives the
entries of a row.  An evaluation is a linear functional on the stated skein of the half-plane for
which these rows are morphisms of the category of strands coloured by the vector representation,
and which takes a web lying over another, with the ends in three bands, to the sorted stack of
the two morphisms.

## Main definitions

* `SLnSkein.Word.map`, `SLnSkein.Word.leaves`: labelled words.
* `Skein.SLnTriangle.IsEndWord W L`: `L` lists the ends of `W` with their directions.
* `Skein.SLnTriangle.endStates L j`: the states `j` at the ends listed by `L`.
* `Skein.SLnTriangle.IsValue`, `Skein.SLnTriangle.IsEvaluation`: evaluations.

## Main results

* `Skein.SLnTriangle.IsEndWord.leaves_eq`: the ends and their directions are determined by the web.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set SLnSkein

noncomputable section

namespace SLnSkein.Word

variable {α β : Type*}

/-- A word with its letters mapped. -/
def map (f : α → β) : Word α → Word β
  | .unit => .unit
  | .gen a => .gen (f a)
  | .tensor l r => .tensor (map f l) (map f r)

/-- The letters of a word, from the first to the last. -/
def leaves : Word α → List α
  | .unit => []
  | .gen a => [a]
  | .tensor l r => leaves l ++ leaves r

end SLnSkein.Word

namespace Skein.SLnTriangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ}

/-- The word `L` lists the end points of the web `W` by increasing height, each with `true` for a
tail and `false` for a head. -/
def IsEndWord (W : FramedWeb I S n) (L : Word ((S × ℝ) × Bool)) : Prop :=
  L.leaves.Pairwise (fun p q => p.1.2 < q.1.2) ∧
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsWebParam n c e ∧ W.frames = webFrames c e ∧
        ∀ p d, (p, d) ∈ L.leaves ↔
          p.1 ∈ I.boundary S ∧ ∃ x, (endFrame e x).proj = p ∧ d = !x.2

/-- Two webs with the same oriented framed points have the same end words. -/
theorem IsEndWord.of_frames_eq {W W' : FramedWeb I S n} {L : Word ((S × ℝ) × Bool)}
    (h : IsEndWord W L) (hf : W'.frames = W.frames) : IsEndWord W' L := by
  obtain ⟨hs, nC, nE, c, e, hp, hw, hL⟩ := h
  exact ⟨hs, nC, nE, c, e, hp, hf.trans hw, hL⟩

/-- **The ends of a web on the walls and their directions are determined by the web.** -/
theorem IsEndWord.leaves_eq [T2Space S] {W : FramedWeb I S n} {L L' : Word ((S × ℝ) × Bool)}
    (h : IsEndWord W L) (h' : IsEndWord W L') : L.leaves = L'.leaves := by
  obtain ⟨hs, nC, nE, c, e, hp, hw, hL⟩ := h
  obtain ⟨hs', nC', nE', c', e', hp', hw', hL'⟩ := h'
  have nodup : ∀ {l : List ((S × ℝ) × Bool)}, l.Pairwise (fun p q => p.1.2 < q.1.2) → l.Nodup :=
    fun hl => List.Pairwise.imp (fun {a b} (hab : a.1.2 < b.1.2) (hne : a = b) =>
      lt_irrefl a.1.2 (by rwa [← hne] at hab)) hl
  refine ((List.perm_ext_iff_of_nodup (nodup hs) (nodup hs')).2 fun x => ?_).eq_of_pairwise
    (fun a b _ _ hab hba => absurd hba (lt_asymm hab)) hs hs'
  obtain ⟨p, d⟩ := x
  rw [hL, hL']
  constructor
  · rintro ⟨hb, x, rfl, rfl⟩
    obtain ⟨x', h₁, h₂⟩ := exists_endFrame_eq hp hp' (hw.symm.trans hw') hb
    exact ⟨hb, x', h₁, by rw [h₂]⟩
  · rintro ⟨hb, x, rfl, rfl⟩
    obtain ⟨x', h₁, h₂⟩ := exists_endFrame_eq hp' hp (hw'.symm.trans hw) hb
    exact ⟨hb, x', h₁, by rw [h₂]⟩

/-- The end points with the state `k`, when the ends listed by `L` have the states `j`. -/
def endStates : ∀ (L : Word ((S × ℝ) × Bool)),
    ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι → Fin n → Set (S × ℝ)
  | .unit, _, _ => ∅
  | .gen p, i, k => {q | q = p.1 ∧ k = i}
  | .tensor l r, j, k => endStates l j.1 k ∪ endStates r j.2 k

/-- The functional `ε` takes the web `W`, stated by the states of the ends listed by `L`, to the
entries of `G`. -/
def IsValue (ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R)
    (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool))
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨L.map Prod.snd⟩) : Prop :=
  ∀ (W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) (j),
    W'.frames = W.frames → W'.vertices = W.vertices → W'.states = endStates L j →
      ε (StatedSLnSkein.mk halfPlaneOrientation R v W') = VectorCat.mat G PUnit.unit j

/-- An evaluation of the stated skein of the half-plane.  The rows of a web are morphisms; when
`U` lies over `U'` and their ends are in three bands, ordered along the wall as in height, with
the ends of `U` above in each band, the row of their union is the sorted stack. -/
structure IsEvaluation (ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R) : Prop where
  /-- The empty web has the value `1`. -/
  map_one : ε 1 = 1
  /-- The row of a web is a morphism. -/
  exists_isValue : ∀ W L, IsEndWord W L → ∃ G, IsValue ε W L G
  /-- A web over another with the ends in three bands. -/
  stack : ∀ (W U U' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (A M C A' M' C' : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) (d d' : ℝ)
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶
      ⟨(Word.tensor A' (.tensor M' C')).map Prod.snd⟩)
    (G' : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨(Word.tensor A (.tensor M C)).map Prod.snd⟩),
    d < d' →
    W.frames = U.frames ∪ U'.frames → W.vertices = U.vertices ∪ U'.vertices →
    (∀ z ∈ U.carrier, ∀ z' ∈ U'.carrier, z.1 = z'.1 → z'.2 < z.2) →
    IsEndWord U' (.tensor A (.tensor M C)) → IsEndWord U (.tensor A' (.tensor M' C')) →
    IsEndWord W (.tensor (.tensor A A') (.tensor (.tensor M M') (.tensor C C'))) →
    (∀ p ∈ A.leaves ++ A'.leaves, p.1.1.1 1 < d) →
    (∀ p ∈ M.leaves ++ M'.leaves, d < p.1.1.1 1 ∧ p.1.1.1 1 < d') →
    (∀ p ∈ C.leaves ++ C'.leaves, d' < p.1.1.1 1) →
    IsValue ε U' _ G' → IsValue ε U _ G →
      IsValue ε W (.tensor (.tensor A A') (.tensor (.tensor M M') (.tensor C C')))
        (VectorCat.sortedStack G' G)

end Skein.SLnTriangle
