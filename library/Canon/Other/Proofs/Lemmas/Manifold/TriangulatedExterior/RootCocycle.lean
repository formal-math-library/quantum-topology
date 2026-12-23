import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.CapEdges
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Field

/-!
# Square roots on the boundary of a triangulation and the parity of patterns

A zero-free complex function `θ` on the boundary triangles has a square root on each of them. With
roots chosen at the vertices, the changes along the edges form an edge function mod 2 there. A
pattern has an odd count on the edges dual to it exactly when `θ` has no square root along the
boundary arcs of the pattern.

## Main definitions

* `Canon.Triangulation.IsRootCocycle`: the changes of the roots along the edges.

## Main results

* `Canon.Triangulation.exists_isRootCocycle`.
* `Canon.Triangulation.IsRootCocycle.countOn_capEdges_eq_zero_of_root`: a root makes the count even.
* `Canon.Triangulation.IsRootCocycle.exists_root`: an even count gives a root.
-/

open Set

noncomputable section

namespace Canon

/-- A sign for a residue mod 2. -/
def rootSign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

/-- Signs multiply as residues add. -/
theorem rootSign_add (a b : ZMod 2) : rootSign (a + b) = rootSign a * rootSign b := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;>
    simp [rootSign, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- A sign is its own inverse. -/
theorem rootSign_mul_self (a : ZMod 2) : rootSign a * rootSign a = 1 := by
  unfold rootSign; split_ifs <;> ring

/-- Signs are not zero. -/
theorem rootSign_ne_zero (a : ZMod 2) : rootSign a ≠ 0 := by
  unfold rootSign; split_ifs <;> norm_num

/-- Signs tell residues apart. -/
theorem rootSign_injective : Function.Injective rootSign := fun a b h => by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;>
    first | rfl | (simp [rootSign] at h; norm_num at h)

/-- Two numbers with one square differ by a sign. -/
theorem exists_rootSign_mul {p q : ℂ} (h : p * p = q * q) : ∃ s, p = rootSign s * q := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact ⟨0, by simp [rootSign, h]⟩
  · exact ⟨1, by simp [rootSign, h]⟩

section Roots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S A : Set E} {θ g h : E → ℂ}

/-- A zero-free function on a convex set has a continuous square root there. -/
theorem exists_sq_root_of_convex (hS : Convex ℝ S) (hne : S.Nonempty) (hθ : ContinuousOn θ S)
    (h0 : ∀ x ∈ S, θ x ≠ 0) :
    ∃ g : E → ℂ, ContinuousOn g S ∧ ∀ x ∈ S, g x * g x = θ x := by
  classical
  have : ContractibleSpace S := hS.contractibleSpace hne
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  obtain ⟨L, hL, hexp⟩ := exists_continuous_log (continuousOn_iff_continuous_domRestrict.1 hθ)
    fun x => h0 x x.2
  refine ⟨fun x => if hx : x ∈ S then Complex.exp (L ⟨x, hx⟩ / 2) else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_congr fun x => ?_).1 (Complex.continuous_exp.comp (hL.div_const 2))
    simp
  · simp only [dif_pos hx]
    rw [← Complex.exp_add, add_halves, hexp]
    rfl

omit [NormedSpace ℝ E] in
/-- Two square roots on a connected set differ by one sign. -/
theorem exists_rootSign_eqOn (hA : IsPreconnected A) (hg : ContinuousOn g A)
    (hh : ContinuousOn h A) (hsq : ∀ x ∈ A, h x * h x = g x * g x) (h0 : ∀ x ∈ A, g x ≠ 0) :
    ∃ s, ∀ x ∈ A, h x = rootSign s * g x := by
  rcases hA.eq_or_eq_neg_of_sq_eq hh hg (fun x hx => by simpa [pow_two] using hsq x hx)
    (fun {x} => h0 x) with e | e
  · exact ⟨0, fun x hx => by simp [rootSign, e hx]⟩
  · exact ⟨1, fun x hx => by simp [rootSign, e hx]⟩

end Roots

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- `w` is the change along the edges of roots of `θ` chosen at the vertices: on every boundary
triangle some root differs from the chosen ones by signs whose differences are `w`. -/
def IsRootCocycle (θ : (Fin T.numVertices → ℝ) → ℂ)
    (w : Fin T.numVertices → Fin T.numVertices → ZMod 2) : Prop :=
  ∃ r : Fin T.numVertices → ℂ, ∀ F, T.tetraComplex.IsBoundaryTriangle F →
    ∃ (g : (Fin T.numVertices → ℝ) → ℂ) (φ : Fin T.numVertices → ZMod 2),
      ContinuousOn g (closedSimplex F) ∧ (∀ x ∈ closedSimplex F, g x * g x = θ x) ∧
        (∀ a ∈ F, g (unitVertex a) = rootSign (φ a) * r a) ∧
        ∀ a ∈ F, ∀ b ∈ F, w a b = φ a + φ b

variable {T}

/-- A vertex lies in each closed simplex on it. -/
theorem unitVertex_mem {n : ℕ} {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) :
    unitVertex a ∈ closedSimplex s :=
  convexHull_map_unitVertex s ▸
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ ha))

/-- Closed simplices are convex. -/
theorem convex_closedSimplex {n : ℕ} (s : Finset (Fin n)) : Convex ℝ (closedSimplex s) :=
  convexHull_map_unitVertex s ▸ convex_convexHull ℝ _

/-- A zero-free function on the boundary triangles has a root cocycle. -/
theorem exists_isRootCocycle {θ : (Fin T.numVertices → ℝ) → ℂ}
    (hθ : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ContinuousOn θ (closedSimplex F))
    (h0 : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ x ∈ closedSimplex F, θ x ≠ 0) :
    ∃ w, T.IsRootCocycle θ w := by
  classical
  have hr : ∀ a, ∃ z : ℂ, z * z = θ (unitVertex a) := fun a =>
    ⟨_, (Complex.cpow_nat_inv_pow (θ (unitVertex a)) two_ne_zero).symm ▸ (pow_two _).symm⟩
  choose r hr using hr
  -- a root on each pair of vertices of a boundary triangle
  have hg : ∀ a b, ∃ g : (Fin T.numVertices → ℝ) → ℂ,
      (∃ F, T.tetraComplex.IsBoundaryTriangle F ∧ a ∈ F ∧ b ∈ F) →
        ContinuousOn g (closedSimplex {a, b}) ∧
          ∀ x ∈ closedSimplex {a, b}, g x * g x = θ x := by
    intro a b
    by_cases h : ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧ a ∈ F ∧ b ∈ F
    · obtain ⟨F, hF, ha, hb⟩ := h
      have hsub : closedSimplex ({a, b} : Finset _) ⊆ closedSimplex F :=
        closedSimplex_mono (by simp [Finset.insert_subset_iff, ha, hb])
      obtain ⟨g, hg⟩ := exists_sq_root_of_convex (convex_closedSimplex _)
        ⟨_, unitVertex_mem (Finset.mem_insert_self a {b})⟩ ((hθ F hF).mono hsub)
        fun x hx => h0 F hF x (hsub hx)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hg
  refine ⟨fun a b => if g a b (unitVertex b) * r a = g a b (unitVertex a) * r b then 0 else 1, r,
    fun F hF => ?_⟩
  obtain ⟨G, hG, hG2⟩ := exists_sq_root_of_convex (convex_closedSimplex F)
    (let ⟨a, ha⟩ := Finset.card_pos.1 (by rw [TetraComplex.card_of_mem_triangles hF.1]; omega)
     ⟨_, unitVertex_mem ha⟩) (hθ F hF) (h0 F hF)
  have hφ : ∀ a, ∃ s, a ∈ F → G (unitVertex a) = rootSign s * r a := fun a => by
    by_cases ha : a ∈ F
    · obtain ⟨s, hs⟩ := exists_rootSign_mul
        ((hG2 _ (unitVertex_mem ha)).trans (hr a).symm)
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose φ hφ using hφ
  refine ⟨G, φ, hG, hG2, hφ, fun a ha b hb => ?_⟩
  obtain ⟨hgc, hgs⟩ := hg a b ⟨F, hF, ha, hb⟩
  have hsub : closedSimplex ({a, b} : Finset _) ⊆ closedSimplex F :=
    closedSimplex_mono (by simp [Finset.insert_subset_iff, ha, hb])
  obtain ⟨s, hs⟩ := exists_rootSign_eqOn (convex_closedSimplex _).isPreconnected (hG.mono hsub)
    hgc (fun x hx => (hgs x hx).trans (hG2 x (hsub hx)).symm) fun x hx h =>
      h0 F hF x (hsub hx) <| by
      rw [← hG2 x (hsub hx), h, zero_mul]
  simp only
  rw [hs _ (unitVertex_mem (Finset.mem_insert_self a {b})),
    hs _ (unitVertex_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))),
    hφ a ha, hφ b hb]
  have hne : ∀ c ∈ F, r c ≠ 0 := fun c hc h => h0 F hF _ (unitVertex_mem hc) (by
    rw [← hr c, h, zero_mul])
  have key : rootSign s * (rootSign (φ b) * r b) * r a =
      rootSign s * (rootSign (φ a) * r a) * r b ↔ φ b = φ a := by
    refine ⟨fun h => rootSign_injective ?_, fun h => by rw [h]; ring⟩
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (rootSign_ne_zero s) (hne b hb)) (hne a ha))
      (by linear_combination h)
  split_ifs with h
  · rw [key.1 h, CharTwo.add_self_eq_zero]
  · have hne' : φ b ≠ φ a := fun e => h (key.2 e)
    revert hne'
    generalize φ a = p, φ b = q
    revert p q
    decide

namespace IsRootCocycle

variable {θ : (Fin T.numVertices → ℝ) → ℂ}
  {w : Fin T.numVertices → Fin T.numVertices → ZMod 2}

/-- Roots along the edges: with a base root at each point on an edge of the boundary, a root on a
triangle differs from them by its labels at the least ends. -/
theorem exists_edgeRoot (hw : T.IsRootCocycle θ w) {P : T.tetraComplex.Pattern}
    (h0 : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ x ∈ closedSimplex F, θ x ≠ 0)
    {pos : Finset (Fin T.numVertices) × ℤ → Fin T.numVertices → ℝ}
    (hpos : ∀ x ∈ P.pts, pos x ∈ closedSimplex x.1) :
    ∃ β : Finset (Fin T.numVertices) × ℤ → ℂ, ∀ F, T.tetraComplex.IsBoundaryTriangle F →
      ∃ (g : (Fin T.numVertices → ℝ) → ℂ) (lab : Finset (Fin T.numVertices) × ℤ → ZMod 2),
        ContinuousOn g (closedSimplex F) ∧ (∀ z ∈ closedSimplex F, g z * g z = θ z) ∧
        (∀ x, P.IsIncidence F x → g (pos x) = rootSign (lab x) * β x) ∧
        ∀ x y, P.IsIncidence F x → P.IsIncidence F y → lab x + lab y =
          TetraComplex.rimValue w F x.1 + TetraComplex.rimValue w F y.1 := by
  classical
  obtain ⟨r, hr⟩ := hw
  have hcard : ∀ x ∈ P.pts, x.1.Nonempty := fun x hx =>
    Finset.card_pos.1 (by rw [P.card_fst hx]; omega)
  have hβ : ∀ x, ∃ ρ : (Fin T.numVertices → ℝ) → ℂ, ∀ hx : x ∈ P.pts,
      T.tetraComplex.IsBoundaryEdge x.1 → ContinuousOn ρ (closedSimplex x.1) ∧
        (∀ z ∈ closedSimplex x.1, ρ z * ρ z = θ z) ∧
        ρ (unitVertex (x.1.min' (hcard x hx))) = r (x.1.min' (hcard x hx)) := by
    intro x
    by_cases h : x ∈ P.pts ∧ T.tetraComplex.IsBoundaryEdge x.1
    · obtain ⟨hx, F, hF, hFb⟩ := h
      have hxF := (Finset.mem_filter.1 hF).2
      obtain ⟨g, φ, hg, hg2, hgr, -⟩ := hr F hFb
      refine ⟨fun z => rootSign (φ (x.1.min' (hcard x hx))) * g z, fun _ _ =>
        ⟨(continuousOn_const.mul (hg.mono (closedSimplex_mono hxF))), fun z hz => ?_, ?_⟩⟩
      · rw [mul_mul_mul_comm, rootSign_mul_self, one_mul, hg2 z (closedSimplex_mono hxF hz)]
      · simp only
        rw [hgr _ (hxF (Finset.min'_mem _ _)), ← mul_assoc, rootSign_mul_self, one_mul]
    · exact ⟨0, fun hx hb => absurd ⟨hx, hb⟩ h⟩
  choose ρ hρ using hβ
  refine ⟨fun x => ρ x (pos x), fun F hF => ?_⟩
  obtain ⟨g, φ, hg, hg2, hgr, hwF⟩ := hr F hF
  refine ⟨g, fun x => if h : x.1.Nonempty then φ (x.1.min' h) else 0, hg, hg2,
    fun x hx => ?_, fun x y hx hy => ?_⟩
  · have hne := hcard x hx.2.1
    have hb : T.tetraComplex.IsBoundaryEdge x.1 :=
      ⟨F, Finset.mem_filter.2 ⟨hx.1, hx.2.2⟩, hF⟩
    obtain ⟨hc, h2, hmin⟩ := hρ x hx.2.1 hb
    have hsub : closedSimplex x.1 ⊆ closedSimplex F := closedSimplex_mono hx.2.2
    obtain ⟨s, hs⟩ := exists_rootSign_eqOn (convex_closedSimplex _).isPreconnected hc
      (hg.mono hsub) (fun z hz => (hg2 z (hsub hz)).trans (h2 z hz).symm) fun z hz h =>
        h0 F hF z (hsub hz) (by rw [← h2 z hz, h, zero_mul])
    have hm := hs _ (unitVertex_mem (Finset.min'_mem x.1 hne))
    rw [hgr _ (hx.2.2 (Finset.min'_mem _ _)), hmin] at hm
    simp only [dif_pos hne]
    rw [hs _ (hpos x hx.2.1)]
    refine congrArg (· * ρ x (pos x)) (mul_right_cancel₀ (fun h => ?_) hm).symm
    refine h0 F hF _ (hsub (unitVertex_mem (Finset.min'_mem x.1 hne))) ?_
    rw [← h2 _ (unitVertex_mem (Finset.min'_mem x.1 hne)), hmin, h, zero_mul]
  · have hxn := hcard x hx.2.1
    have hyn := hcard y hy.2.1
    simp only [dif_pos hxn, dif_pos hyn]
    rw [TetraComplex.rimValue_add_rimValue ?_ hxn hyn hx.2.2 hy.2.2,
      hwF _ (hx.2.2 (Finset.min'_mem _ _)) _ (hy.2.2 (Finset.min'_mem _ _))]
    intro a ha b hb c hc
    rw [hwF a ha b hb, hwF b hb c hc, hwF a ha c hc]
    generalize φ a = p, φ b = q, φ c = s
    revert p q s
    decide

/-- When `θ` has a continuous root on a set that holds a connected piece of every boundary triangle
through the two ends of each arc there, the count on the dual edges is even. -/
theorem countOn_capEdges_eq_zero_of_root (hw : T.IsRootCocycle θ w)
    (h0 : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ x ∈ closedSimplex F, θ x ≠ 0)
    {P : T.tetraComplex.Pattern} (hK : T.tetraComplex.IsPseudoManifold)
    {pos : Finset (Fin T.numVertices) × ℤ → Fin T.numVertices → ℝ}
    (hpos : ∀ x ∈ P.pts, pos x ∈ closedSimplex x.1)
    {S : Set (Fin T.numVertices → ℝ)} {h : (Fin T.numVertices → ℝ) → ℂ} (hh : ContinuousOn h S)
    (hh2 : ∀ z ∈ S, h z * h z = θ z)
    (harc : ∀ F x, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
      ∃ A, IsPreconnected A ∧ A ⊆ closedSimplex F ∩ S ∧ pos x ∈ A ∧ pos (P.partner F x) ∈ A) :
    (P.countOn (T.tetraComplex.capEdges w) : ZMod 2) = 0 := by
  classical
  obtain ⟨β, hβ⟩ := hw.exists_edgeRoot h0 hpos
  refine TetraComplex.Pattern.countOn_capEdges_eq_zero hK
    (fun x => if h (pos x) = β x then 0 else 1) fun F x hF hi => ?_
  obtain ⟨g, l, hg, hg2, hgβ, hl⟩ := hβ F hF
  obtain ⟨A, hA, hAS, hxA, hyA⟩ := harc F x hF hi
  obtain ⟨s, hs⟩ := exists_rootSign_eqOn hA (hg.mono fun z hz => (hAS hz).1)
    (hh.mono fun z hz => (hAS hz).2)
    (fun z hz => (hh2 z (hAS hz).2).trans (hg2 z (hAS hz).1).symm)
    fun z hz e => h0 F hF z (hAS hz).1 (by rw [← hg2 z (hAS hz).1, e, zero_mul])
  have val : ∀ y, P.IsIncidence F y → pos y ∈ A →
      (if h (pos y) = β y then (0 : ZMod 2) else 1) = s + l y := by
    intro y hy hyA
    have hne : β y ≠ 0 := fun e => h0 F hF _ (hAS hyA).1 (by
      rw [← hg2 _ (hAS hyA).1, hgβ y hy, e, mul_zero, zero_mul])
    rw [hs _ hyA, hgβ y hy, ← mul_assoc, ← rootSign_add]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (s + l y) with e | e <;> rw [e]
    · simp [rootSign]
    · rw [if_neg]
      intro he
      apply hne
      have : -β y = β y := by simpa [rootSign] using he
      linear_combination (-1 / 2 : ℂ) * this
  rw [val x hi hxA, val _ hi.partner hyA, ← hl x _ hi hi.partner]
  clear val hs
  generalize l x = p, l (P.partner F x) = q
  revert p q s
  decide

/-- When the boundary edges have two boundary triangles each, the boundary arcs are connected, and
the count on the dual edges is even, `θ` has a continuous root along the arcs. -/
theorem exists_root (hw : T.IsRootCocycle θ w)
    (h0 : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ x ∈ closedSimplex F, θ x ≠ 0)
    {P : T.tetraComplex.Pattern}
    (hdeg : ∀ x ∈ P.pts, T.tetraComplex.IsBoundaryEdge x.1 →
      {F ∈ T.tetraComplex.trianglesAt x.1 | (T.tetraComplex.tetsAt F).card = 1}.card = 2)
    (hconn : ∀ f : Finset (Fin T.numVertices) × ℤ → ZMod 2,
      (∀ F x, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
        f (P.partner F x) = f x) →
      ∀ x ∈ P.pts, T.tetraComplex.IsBoundaryEdge x.1 → ∀ y ∈ P.pts,
        T.tetraComplex.IsBoundaryEdge y.1 → f x = f y)
    (heven : (P.countOn (T.tetraComplex.capEdges w) : ZMod 2) = 0)
    {pos : Finset (Fin T.numVertices) × ℤ → Fin T.numVertices → ℝ}
    (hpos : ∀ x ∈ P.pts, pos x ∈ closedSimplex x.1)
    {A : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) × ℤ →
      Set (Fin T.numVertices → ℝ)}
    (hA : ∀ F x, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
      IsClosed (A F x) ∧ A F x ⊆ closedSimplex F ∧ A F (P.partner F x) = A F x ∧ pos x ∈ A F x)
    (hmeet : ∀ F x G y, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
      T.tetraComplex.IsBoundaryTriangle G → P.IsIncidence G y →
      (F ≠ G ∨ (y ≠ x ∧ y ≠ P.partner F x)) → ∀ z ∈ A F x ∩ A G y,
        ∃ p q, P.IsIncidence F p ∧ P.IsIncidence G q ∧ (p = x ∨ p = P.partner F x) ∧
          (q = y ∨ q = P.partner G y) ∧ p = q ∧ z = pos p) :
    ∃ h : (Fin T.numVertices → ℝ) → ℂ,
      ContinuousOn h (⋃ F ∈ {F | T.tetraComplex.IsBoundaryTriangle F},
        ⋃ x ∈ {x | P.IsIncidence F x}, A F x) ∧
      ∀ F x, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
        ∀ z ∈ A F x, h z * h z = θ z := by
  classical
  obtain ⟨ψ, hψ⟩ := TetraComplex.Pattern.exists_potential hdeg hconn heven
  obtain ⟨β, hβ⟩ := hw.exists_edgeRoot h0 hpos
  let I := {q : Finset (Fin T.numVertices) × (Finset (Fin T.numVertices) × ℤ) //
    q ∈ P.boundaryIncidences}
  have hI : ∀ q : I, T.tetraComplex.IsBoundaryTriangle q.1.1 ∧ P.IsIncidence q.1.1 q.1.2 :=
    fun q => (TetraComplex.Pattern.mem_boundaryIncidences.1 q.2).symm
  choose g l hg hg2 hgβ hl using fun q : I => hβ q.1.1 (hI q).1
  let k : I → (Fin T.numVertices → ℝ) → ℂ := fun q z =>
    rootSign (ψ q.1.2 + l q q.1.2) * g q z
  have hend : ∀ q : I, ∀ p, (p = q.1.2 ∨ p = P.partner q.1.1 q.1.2) →
      k q (pos p) = rootSign (ψ p) * β p := by
    intro q p hp
    obtain ⟨hF, hi⟩ := hI q
    have hip : P.IsIncidence q.1.1 p := by rcases hp with rfl | rfl; exacts [hi, hi.partner]
    simp only [k]
    rw [hgβ q p hip, ← mul_assoc, ← rootSign_add]
    congr 2
    rcases hp with rfl | rfl
    · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [add_assoc, hl q _ _ hi hi.partner, hψ _ _ hF hi, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
  have agree : ∀ q q' : I, ∀ z ∈ A q.1.1 q.1.2 ∩ A q'.1.1 q'.1.2, k q z = k q' z := by
    intro q q' z hz
    obtain ⟨hF, hi⟩ := hI q
    obtain ⟨hG, hj⟩ := hI q'
    by_cases h : q.1.1 ≠ q'.1.1 ∨ (q'.1.2 ≠ q.1.2 ∧ q'.1.2 ≠ P.partner q.1.1 q.1.2)
    · obtain ⟨p, p', -, -, hp, hp', rfl, rfl⟩ := hmeet _ _ _ _ hF hi hG hj h z hz
      rw [hend q p hp, hend q' p hp']
    · simp only [not_or, not_and_or, not_ne_iff] at h
      obtain ⟨e, h⟩ := h
      -- the same arc: both are roots on one triangle, with one sign
      have hsub := (hA _ _ hF hi).2.1
      obtain ⟨s, hs⟩ := exists_rootSign_eqOn (convex_closedSimplex q.1.1).isPreconnected
        ((continuousOn_const (c := rootSign (ψ q.1.2 + l q q.1.2))).mul (hg q))
        ((continuousOn_const (c := rootSign (ψ q'.1.2 + l q' q'.1.2))).mul (e ▸ hg q'))
        (fun z hz => by
          simp only [Pi.mul_apply]
          rw [mul_mul_mul_comm, rootSign_mul_self, mul_mul_mul_comm, rootSign_mul_self,
            hg2 q z hz, hg2 q' z (e ▸ hz)])
        fun z hz => mul_ne_zero (rootSign_ne_zero _) fun h => h0 _ hF z hz (by
          rw [← hg2 q z hz, h, zero_mul])
      simp only [Pi.mul_apply] at hs
      have hp : pos q'.1.2 ∈ closedSimplex q.1.1 :=
        e ▸ (hA _ _ hG hj).2.1 ((hA _ _ hG hj).2.2.2)
      have h1 := hend q q'.1.2 h
      have h2 := hend q' q'.1.2 (Or.inl rfl)
      have hk : k q' (pos q'.1.2) = rootSign s * k q (pos q'.1.2) := hs _ hp
      rw [h1, h2] at hk
      have hne : rootSign (ψ q'.1.2) * β q'.1.2 ≠ 0 := by
        rw [← h1]
        exact mul_ne_zero (rootSign_ne_zero _) fun h => h0 _ hF _ hp (by
          rw [← hg2 q _ hp, h, zero_mul])
      have hs1 : rootSign s = 1 := (mul_eq_right₀ hne).1 hk.symm
      show k q z = k q' z
      rw [show k q' z = rootSign s * k q z from hs z (hsub hz.1), hs1, one_mul]
  let H : (Fin T.numVertices → ℝ) → ℂ := fun z =>
    if hz : ∃ q : I, z ∈ A q.1.1 q.1.2 then k hz.choose z else 0
  have hH : ∀ q : I, ∀ z ∈ A q.1.1 q.1.2, H z = k q z := fun q z hz => by
    have h : ∃ q : I, z ∈ A q.1.1 q.1.2 := ⟨q, hz⟩
    simp only [H, dif_pos h]
    exact agree _ _ z ⟨h.choose_spec, hz⟩
  refine ⟨H, ?_, fun F x hF hi z hz => ?_⟩
  · have hunion : (⋃ F ∈ {F | T.tetraComplex.IsBoundaryTriangle F},
        ⋃ x ∈ {x | P.IsIncidence F x}, A F x) = ⋃ q : I, A q.1.1 q.1.2 := by
      ext z
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨F, hF, x, hi, hz⟩ =>
          ⟨⟨(F, x), TetraComplex.Pattern.mem_boundaryIncidences.2 ⟨hi, hF⟩⟩, hz⟩,
        fun ⟨q, hz⟩ => ⟨q.1.1, (hI q).1, q.1.2, (hI q).2, hz⟩⟩
    rw [hunion]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun q => (hA _ _ (hI q).1 (hI q).2).1) fun q => ?_
    refine ((continuousOn_const.mul (hg q)).mono (hA _ _ (hI q).1 (hI q).2).2.1).congr
      fun z hz => hH q z hz
  · let q : I := ⟨(F, x), TetraComplex.Pattern.mem_boundaryIncidences.2 ⟨hi, hF⟩⟩
    rw [hH q z hz]
    simp only [k]
    rw [mul_mul_mul_comm, rootSign_mul_self, one_mul, hg2 q z ((hA F x hF hi).2.1 hz)]

end IsRootCocycle

end Triangulation

end Canon

end
