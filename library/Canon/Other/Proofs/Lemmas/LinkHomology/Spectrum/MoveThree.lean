import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.TriangleBigon
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.GeneratorTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.IsotopyInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SmallCircles
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# The Khovanov spectrum under a third Reidemeister move

A triangle with a bigon beside its upper side has two resolutions of the four crossings with a
small circle. Eight saddle pairs leave exactly the resolution that is the slid diagram.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram

namespace TriangleCircles

/-- The smoothings of the triangle with corners at the first three crossings and of the near
corner of the bigon in which small circles appear; `e` is the parity of the slot at the third
corner. -/
def circle (e : Bool) (b : Fin 4 → Bool) : Option (Fin 2) :=
  if b 0 = false ∧ b 1 = true ∧ b 2 = e then some 0
  else if b 0 = true ∧ b 1 = false ∧ b 3 = !e then some 1 else none

/-- The slots of the two small circles: the triangle, and the face between it and the bigon. -/
def slots (s t u w : Fin 4) : Fin 2 → List (Fin 4 × Fin 4) :=
  ![[(0, s), (0, s + 3), (1, t), (1, t + 1), (2, u), (2, u + 1)],
    [(0, s), (0, s + 1), (1, t), (1, t + 3), (3, w + 1), (3, w + 2)]]

/-- The keys taken away in turn, with `true` where the pair is closed upwards. -/
def pairs (e : Bool) : List (SmallCircleKey 4 × SmallCircleKey 4 × Bool) :=
  if e then
    [((![false, false, false, false], none), (![true, false, false, false], some .x), false),
     ((![false, false, true, false], none), (![true, false, true, false], some .x), false),
     ((![false, true, true, true], some .one), (![true, true, true, true], none), true),
     ((![false, true, false, false], none), (![false, true, true, false], some .x), false),
     ((![false, true, true, false], some .one), (![true, true, true, false], none), true),
     ((![true, false, true, false], some .one), (![true, false, true, true], none), true),
     ((![false, false, true, true], none), (![false, true, true, true], some .x), true),
     ((![true, false, false, false], some .one), (![true, true, false, false], none), false)]
  else
    [((![false, false, false, false], none), (![false, true, false, false], some .x), false),
     ((![false, false, false, true], none), (![false, true, false, true], some .x), false),
     ((![true, false, true, true], some .one), (![true, true, true, true], none), true),
     ((![true, false, false, false], none), (![true, false, false, true], some .x), false),
     ((![false, true, false, false], some .one), (![true, true, false, false], none), false),
     ((![true, false, false, true], some .one), (![true, true, false, true], none), true),
     ((![false, true, false, true], some .one), (![false, true, true, true], none), true),
     ((![false, false, true, true], none), (![true, false, true, true], some .x), true)]

/-- The keys left: the resolution that is the slid diagram. -/
def goal (e : Bool) : Finset (SmallCircleKey 4) :=
  Finset.univ.filter fun k => k.1 2 = (!e) ∧ k.1 3 = e ∧ k.2 = none

end TriangleCircles

variable {X : UnorientedDiagram} {cr : Fin 4 → Fin X.numCrossings} {s t u w : Fin 4}

open TriangleCircles

/-- The small circles at a triangle with a bigon beside it. -/
def triangleCircles (hcr : Function.Injective cr) (hs : (s : ℕ) % 2 = 1) (ht : (t : ℕ) % 2 = 1)
    (hw : (w : ℕ) % 2 = (u : ℕ) % 2) (hab : X.edge (cr 0, s) = (cr 1, t))
    (hbc : X.edge (cr 1, t + 1) = (cr 2, u)) (hca : X.edge (cr 2, u + 1) = (cr 0, s + 3))
    (had : X.edge (cr 0, s + 1) = (cr 3, w + 1)) (hdb : X.edge (cr 3, w + 2) = (cr 1, t + 3)) :
    SmallCircles X 4 2 where
  crossing := cr
  crossing_injective := hcr
  circle := circle (decide ((u : ℕ) % 2 = 1))
  point := ![(0, s), (0, s)]
  slots := slots s t u w
  point_mem i := by fin_cases i <;> simp [slots]
  edge_mem := by
    have back : ∀ {y z}, X.edge y = z → X.edge z = y := fun h => h ▸ X.edge_edge _
    intro i
    fin_cases i
    · simp [slots, hab, hbc, hca, back hab, back hbc, back hca]
    · simp [slots, hab, had, hdb, back hab, back had, back hdb]
  smooth_mem := by
    have key : ∀ s t u w : Fin 4, (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 1 →
        (w : ℕ) % 2 = (u : ℕ) % 2 → ∀ b i, circle (decide ((u : ℕ) % 2 = 1)) b = some i →
        ∀ y ∈ slots s t u w i, (y.1, smoothingTurn (b y.1) y.2) ∈ slots s t u w i := by
      set_option synthInstance.maxSize 2000 in decide +kernel
    exact key s t u w hs ht hw
  connected := by
    have key : ∀ s t u w : Fin 4, (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 1 →
        (w : ℕ) % 2 = (u : ℕ) % 2 → ∀ b, (circle (decide ((u : ℕ) % 2 = 1)) b = some 0 →
          smoothingTurn (b 1) t = t + 1 ∧ smoothingTurn (b 2) u = u + 1) ∧
        (circle (decide ((u : ℕ) % 2 = 1)) b = some 1 →
          smoothingTurn (b 1) t = t + 3 ∧ smoothingTurn (b 3) (w + 2) = w + 1) := by
      set_option synthInstance.maxSize 2000 in decide +kernel
    intro B i hi y hy
    obtain ⟨k0, k1⟩ := key s t u w hs ht hw fun j => decide (cr j ∈ B)
    have edge : ∀ {z z'}, X.edge z = z' →
        markedCircle (D := X) (.inl z') B = markedCircle (.inl z) B := fun h =>
      ((markedCircle_inl_eq_iff B).2 (.rel _ _ (Or.inl h))).symm
    have turn : ∀ (j : Fin 4) {v v' : Fin 4}, smoothingTurn (decide (cr j ∈ B)) v = v' →
        markedCircle (D := X) (.inl (cr j, v')) B = markedCircle (.inl (cr j, v)) B :=
      fun j v v' h =>
      ((markedCircle_inl_eq_iff B).2 (.rel _ _ (Or.inr (by
        subst h
        by_cases hc : cr j ∈ B <;> simp [smoothPartner, smoothingTurn, hc])))).symm
    fin_cases i
    · obtain ⟨h1, h2⟩ := k0 hi
      have e1 := edge hab
      have e2 := (turn 1 h1).trans e1
      have e3 := (edge hbc).trans e2
      have e4 := (turn 2 h2).trans e3
      have e5 := (edge hca).trans e4
      simp [slots] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rfl, e5, e1, e2, e3, e4]
    · obtain ⟨h1, h3⟩ := k1 hi
      have e1 := edge hab
      have e2 := (turn 1 h1).trans e1
      have e3 := (edge hdb).symm.trans e2
      have e4 := (turn 3 h3).trans e3
      have e5 := (edge had).symm.trans e4
      simp [slots] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rfl, e5, e1, e2, e4, e3]
  flip := by
    have key : ∀ s t u w : Fin 4, (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 1 →
        (w : ℕ) % 2 = (u : ℕ) % 2 → ∀ b i j, circle (decide ((u : ℕ) % 2 = 1)) b = some i →
        ((j, 0) ∈ slots s t u w i ∨ (j, 2) ∈ slots s t u w i) →
        circle (decide ((u : ℕ) % 2 = 1)) (Function.update b j (!b j)) ≠ some i := by
      set_option synthInstance.maxSize 2000 in decide +kernel
    exact key s t u w hs ht hw
  convex := by
    have key : ∀ e, ∀ b b' b'' : Fin 4 → Bool, (∀ j, b j ≤ b' j) → (∀ j, b' j ≤ b'' j) →
        circle e b = circle e b'' → circle e b ≠ none → circle e b' = circle e b := by
      set_option synthInstance.maxSize 2000 in decide +kernel
    exact key _

/-- Each of the pairs is joined by a saddle at a crossing meeting the small circle on one side. -/
theorem isSaddlePair_triangleCircles : ∀ (e : Bool) (s t u w : Fin 4),
    (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 1 → (w : ℕ) % 2 = (u : ℕ) % 2 →
    ∀ p ∈ pairs e, ∃ (j : Fin 4) (i : Fin 2) (v : Fin 4),
      (v = 0 ∨ v = 2) ∧ (j, v) ∈ slots s t u w i ∧ (j, v + 2) ∉ slots s t u w i ∧
        p.1.1 j = false ∧ p.2.1.1 = Function.update p.1.1 j true ∧
        (circle e p.1.1 = none ∧ p.1.2 = none ∧ circle e p.2.1.1 = some i ∧ p.2.1.2 = some .x ∨
          circle e p.1.1 = some i ∧ p.1.2 = some .one ∧ circle e p.2.1.1 = none ∧
            p.2.1.2 = none) := by
  have meets : ∀ s t u w : Fin 4, (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 1 →
      (w : ℕ) % 2 = (u : ℕ) % 2 → ∀ (i : Fin 2) (j : Fin 4),
      j ≠ (![3, 2] i : Fin 4) → ∃ v : Fin 4, (v = 0 ∨ v = 2) ∧ (j, v) ∈ slots s t u w i ∧
        (j, v + 2) ∉ slots s t u w i := by
    set_option synthInstance.maxSize 2000 in decide +kernel
  have pair : ∀ e, ∀ p ∈ pairs e, ∃ (j : Fin 4) (i : Fin 2), j ≠ (![3, 2] i : Fin 4) ∧
        p.1.1 j = false ∧ p.2.1.1 = Function.update p.1.1 j true ∧
        (circle e p.1.1 = none ∧ p.1.2 = none ∧ circle e p.2.1.1 = some i ∧ p.2.1.2 = some .x ∨
          circle e p.1.1 = some i ∧ p.1.2 = some .one ∧ circle e p.2.1.1 = none ∧
            p.2.1.2 = none) := by
    set_option maxRecDepth 100000 in set_option synthInstance.maxSize 2000 in decide +kernel
  intro e s t u w hs ht hw p hp
  obtain ⟨j, i, hj, rest⟩ := pair e p hp
  obtain ⟨v, hv, hmem, hmem'⟩ := meets s t u w hs ht hw i j hj
  exact ⟨j, i, v, hv, hmem, hmem', rest⟩

/-- The pairs can be taken away in their order and leave the goal. -/
theorem isPeeling_triangleCircles : ∀ e : Bool, BurnsideCubeFunctor.IsPeeling
    (fun k k' : SmallCircleKey 4 =>
      decide ((∀ j, k.1 j ≤ k'.1 j) ∧ (circle e k.1 = circle e k'.1 → k.2 = k'.2)))
    (Finset.univ.filter fun k => k.2.isSome = (circle e k.1).isSome) (pairs e) (goal e) := by
  set_option synthInstance.maxSize 2000 in decide +kernel

variable {X D : LinkDiagram}

/-- The enlarged diagram of a third move has the Khovanov spectrum of the slid diagram. -/
theorem haveEquivalentSpectra_triangleBigon {D' : LinkDiagram} {old : Fin D.numCrossings →
    Fin X.numCrossings} {d : Fin X.numCrossings} {a b c : Fin D.numCrossings} {s t u w : Fin 4}
    {f : Fin D'.numCrossings → Fin X.numCrossings} {r : Fin D'.numCrossings → Fin 4}
    {φ : MarkedPoint D'.toUnorientedDiagram → MarkedPoint X.toUnorientedDiagram}
    (hX : X.IsPlanar) (hD' : D'.IsPlanar) (h : D.IsTriangle a b c s t u)
    (hn : X.numPositive = D'.numPositive + 1 ∧ X.numNegative = D'.numNegative + 1)
    (hold : Function.Injective old) (hd : ∀ i, old i ≠ d) (hw : (w : ℕ) % 2 = (u : ℕ) % 2)
    (eab : X.edge (old a, s) = (old b, t)) (ebc : X.edge (old b, t + 1) = (old c, u))
    (eca : X.edge (old c, u + 1) = (old a, s + 3)) (ead : X.edge (old a, s + 1) = (d, w + 1))
    (edb : X.edge (d, w + 2) = (old b, t + 3)) (hf : Function.Injective f)
    (hrange : ∀ i, i ∈ Set.range f ↔ i ≠ old c ∧ i ≠ d) (hr : ∀ i, (r i : ℕ) % 2 = 0)
    (hφ : ∀ i v, φ (.inl (i, v)) = .inl (f i, v + r i))
    (hcirc : ∀ B : Finset (Fin D'.numCrossings),
      let B' := insert (if (u : ℕ) % 2 = 0 then old c else d) (B.image f)
      CirclesAgree φ B B' ∧ ∀ q, ∃ p, markedCircle q B' = markedCircle (φ p) B')
    (left : Bool) (j : ℤ) : HaveEquivalentSpectra left j X D' := by
  obtain ⟨hab, hbc, hca, -, -, -, hs, ht⟩ := h
  have hcr : Function.Injective ![old a, old b, old c, d] := by
    intro i l e
    fin_cases i <;> fin_cases l <;> first
      | rfl
      | exact absurd e (by simp [hold.eq_iff, hab, hab.symm, hbc, hbc.symm, hca, hca.symm,
          hd a, (hd a).symm, hd b, (hd b).symm, hd c, (hd c).symm])
  let S := triangleCircles (X := X.toUnorientedDiagram) hcr hs ht hw eab ebc eca ead edb
  let x₀ := if (u : ℕ) % 2 = 0 then old c else d
  have hx₀ : ∀ i, f i ≠ x₀ := fun i => by
    have := (hrange (f i)).1 ⟨i, rfl⟩
    unfold x₀
    split_ifs <;> simp [this]
  have himage : ∀ B : Finset (Fin D'.numCrossings), B.image f ∪ {x₀} = insert x₀ (B.image f) :=
    fun B => by rw [Finset.union_comm, Finset.singleton_union]
  have hcirc' : ∀ B, CirclesAgree φ B (B.image f ∪ {x₀}) ∧ ∀ q,
      ∃ p, markedCircle q (B.image f ∪ {x₀}) = markedCircle (φ p) (B.image f ∪ {x₀}) :=
    fun B => by rw [himage]; exact hcirc B
  let P : KhovanovGenerator X.toUnorientedDiagram → Prop := fun g =>
    S.key g ∈ TriangleCircles.goal (decide ((u : ℕ) % 2 = 1))
  have hP : ∀ g, P g ↔ ∃ B : Finset (Fin D'.numCrossings), g.state = B.image f ∪ {x₀} := by
    intro g
    have hmem : P g ↔ (old c ∈ g.state ↔ (u : ℕ) % 2 = 0) ∧
        (d ∈ g.state ↔ (u : ℕ) % 2 = 1) := by
      have hnone : ∀ b : Fin 4 → Bool, b 2 = (!decide ((u : ℕ) % 2 = 1)) →
          b 3 = decide ((u : ℕ) % 2 = 1) →
          TriangleCircles.circle (decide ((u : ℕ) % 2 = 1)) b = none := fun b h₂ h₃ => by
        unfold TriangleCircles.circle
        rw [h₂, h₃]
        simp
      constructor
      · intro hg
        obtain ⟨h₂, h₃, -⟩ := (Finset.mem_filter.1 hg).2
        change decide (old c ∈ g.state) = !decide ((u : ℕ) % 2 = 1) at h₂
        change decide (d ∈ g.state) = decide ((u : ℕ) % 2 = 1) at h₃
        rw [decide_eq_decide] at h₃
        rcases Nat.mod_two_eq_zero_or_one (u : ℕ) with hu | hu <;> simp [hu] at h₂ h₃ ⊢ <;>
          exact ⟨h₂, h₃⟩
      · rintro ⟨h₂, h₃⟩
        have b₂ : S.bits g.state 2 = (!decide ((u : ℕ) % 2 = 1)) := by
          rcases Nat.mod_two_eq_zero_or_one (u : ℕ) with hu | hu <;>
            simp [S, SmallCircles.bits, triangleCircles, h₂, hu]
        have b₃ : S.bits g.state 3 = decide ((u : ℕ) % 2 = 1) := by
          simp [S, SmallCircles.bits, triangleCircles, h₃]
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, b₂, b₃, ?_⟩
        show Option.map _ (S.circle (S.bits g.state)) = none
        rw [show S.circle (S.bits g.state) = none from hnone _ b₂ b₃, Option.map_none]
    rw [hmem]
    constructor
    · rintro ⟨h₂, h₃⟩
      refine ⟨Finset.univ.filter fun i => f i ∈ g.state, Finset.ext fun x => ?_⟩
      by_cases hxr : x ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hxr
        simp [hf.eq_iff, hx₀ i]
      · have hx : x = old c ∨ x = d := by
          by_contra hh
          rw [not_or] at hh
          exact hxr ((hrange x).2 hh)
        have hno : ¬ ∃ i, f i ∈ g.state ∧ f i = x := fun ⟨i, _, e⟩ => hxr ⟨i, e⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, hno, false_or, x₀]
        rcases hx with rfl | rfl
        · rw [h₂]; split_ifs with hu <;> simp [hu, hd c]
        · rw [h₃]; split_ifs with hu <;> simp [(hd c).symm] <;> omega
    · rintro ⟨B, hB⟩
      have hnot : ∀ x, (x = old c ∨ x = d) → x ∉ B.image f := fun x hx hmem => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hmem
        have := (hrange (f i)).1 ⟨i, rfl⟩
        tauto
      rw [hB]
      simp only [Finset.mem_union, Finset.mem_singleton, hnot _ (Or.inl rfl), hnot _ (Or.inr rfl),
        false_or, x₀]
      rcases Nat.mod_two_eq_zero_or_one (u : ℕ) with hu | hu <;> simp [hu, hd c, (hd c).symm]
  refine haveEquivalentSpectra_of_embedded_of_surjective f (P := P) hX hD' left j hf
    (fun i => by simpa using hx₀ i)
    (fun i => (by decide : ∀ v : Fin 4, (v : ℕ) % 2 = 0 → v = 0 ∨ v = 2) _ (hr i)) hφ
    (fun B => (hcirc' B).1) (fun B => (hcirc' B).2) hP (by simp [hn.2]) (by simp [hn.1]) ?_
  intro F gen hedge k hk R
  exact S.exists_peeled hedge hX hk (TriangleCircles.pairs _) (TriangleCircles.goal _)
    (isPeeling_triangleCircles _) (isSaddlePair_triangleCircles _ s t u w hs ht hw) R

/-- If second moves keep Khovanov spectra, so do third moves: the diagram with a bigon beside the
triangle is related to both sides. -/
theorem keepsKhovanovSpectra_reidemeisterThree
    (two : KeepsKhovanovSpectra LinkDiagram.IsReidemeisterTwo) :
    KeepsKhovanovSpectra LinkDiagram.IsReidemeisterThree := by
  rintro D D' hD hD' ⟨hfree, a, b, c, s, t, u, e, h, hsign, hslide⟩ left j
  obtain ⟨X, old, d, g, w, f, r, φ, hX, hXD, hpos, hneg, -, -, -, hold, -, hdg, hw, eab, ebc, eca,
    ead, edb, -, -, hf, hrange, -, -, -, -, hr, hφ, hcirc⟩ :=
    LinkDiagram.exists_triangleBigon hD h hfree e hsign hslide
  exact ((two X D hX hD hXD left j).symm).trans hX (haveEquivalentSpectra_triangleBigon hX hD' h
    ⟨hpos, hneg⟩ hold (fun i => (hdg i).1) hw eab ebc eca ead edb hf hrange hr hφ hcirc left j)

end Canon.LinkHomology

end
