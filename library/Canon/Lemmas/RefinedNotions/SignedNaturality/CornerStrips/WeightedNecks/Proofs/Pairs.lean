/-
The pairs of a triangle and a strip from its top vertex.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Proofs.Count
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts.Core
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.WeightedNecks.SortedPairs

/-!
# Pairs of a triangle and a strip

A pair of a triangle of `F` and a strip of `S` from its top vertex, both of index zero, is given by
the two maps, and its multiplicities add up to that of the class it splices to.

## Main definitions

* `RefinedNotions.NeckModels F S C q x y v n`: the pairs of multiplicity `n` at `q`.

## Main results

* `RefinedNotions.NeckModels.maps_injective`, `RefinedNotions.NeckModels.exists_maps_eq`,
  `RefinedNotions.NeckModels.maps_mem`: their maps are the pairs that splice to the classes of
  multiplicity `n`.
* `RefinedNotions.NeckModels.finite`: they are finitely many.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Continuation (discs)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T₀ T' : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set (D.Generator i j)} {B : Set (D.Generator j l)}
  {C : Set (D.Generator i l)} {M : ℕ}

variable (F) in
/-- The rigid triangles of a family between three generators of a multi-diagram. -/
abbrev MultiTriangles (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) : Type :=
  MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) F x.1 y.1
    v.1

variable (S) in
/-- The strips of index zero of a family between two generators of a multi-diagram. -/
abbrev MultiStrips (v' v : D.Generator i l) : Type :=
  Point (α := D.curve i) (β := D.curve l) (fun a b =>
    discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) a.1 b.1) v' v

/-- A triangle has one third vertex and one class. -/
theorem MultiTriangles.ext {x : D.Generator i j} {y : D.Generator j l} {v v' : D.Generator i l}
    {t : MultiTriangles F x y v} {t' : MultiTriangles F x y v'} (h : t.2.1 = t'.2.1) :
    (⟨v, t⟩ : Σ v, MultiTriangles F x y v) = ⟨v', t'⟩ := by
  obtain ⟨⟨c, hc⟩, u, hu⟩ := t
  obtain ⟨⟨c', hc'⟩, u', hu'⟩ := t'
  obtain rfl : u = u' := h
  obtain ⟨h, rfl, -⟩ := id hu
  obtain ⟨h', rfl, -⟩ := id hu'
  have hI : ‖(I : ℂ)‖ ≤ 1 := by simp
  obtain rfl : v = v' := Subtype.ext
    ((h.2.2.1 ⟨I, mem_closedBall_zero_iff.2 hI⟩ rfl).symm.trans (h'.2.2.1 _ rfl))
  rfl

/-- A strip of a joining has one class. -/
theorem MultiStrips.ext (h : Continuation.IsPathJoining S J J' T') {v' v : D.Generator i l}
    {s s' : MultiStrips S v' v} (hs : s.2.1 = s'.2.1) : s = s' := by
  obtain ⟨⟨φ, hφ⟩, w, hw⟩ := s
  obtain ⟨⟨φ', hφ'⟩, w', hw'⟩ := s'
  obtain rfl : w = w' := hs
  obtain ⟨_, rfl, -⟩ := (Continuation.mem_discs_iff h).1 hw
  obtain ⟨_, rfl, -⟩ := (Continuation.mem_discs_iff h).1 hw'
  rfl

variable (F S C) in
/-- The pairs of a triangle of `F` and a strip of `S` from its top vertex in `C`, both of index zero
and of non-negative multiplicities at `q` that add up to `n`. -/
abbrev NeckModels (q : D.Surface) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) (n : ℤ) : Type :=
  Σ (v' : C) (k : ↥(Finset.Icc (0 : ℤ) n)),
    {t : MultiTriangles F x y v'.1 // IsTriangleMultiplicity q t.1.1 k.1} ×
      {s : MultiStrips S v'.1 v //
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve l) q s.1.1 (n - k.1)}

/-- The triangle and the strip of such a pair. -/
def NeckModels.maps {q : D.Surface} {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {n : ℤ} (t : NeckModels F S C q x y v n) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) ×
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  (t.2.2.1.1.2.1, t.2.2.2.1.2.1)

variable (Δ) in
/-- The classes of index zero of the multiplicity `n` at `q`, with no negative multiplicity. -/
def levelClasses (q : D.Surface) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (n : ℤ) : Set (D.TriClass x y v) :=
  {ψ | IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
    IsTriangleMultiplicity q ψ n ∧ ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k}

variable (H : Δ.NeckInputs p Jij Jjl J J' F T₀ S T' A B C M)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {q : D.Surface} (hq : q ∉ ⋃ c, familySet D.curve c)

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {n : ℤ}

include H hq in
/-- A pair is given by its triangle and its strip. -/
theorem NeckModels.maps_injective :
    Function.Injective (NeckModels.maps : NeckModels F S C q x y v n → _) := by
  have hoff : ∀ a k, q ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle hq a k
  exact injective_sorted (X := MultiTriangles F x y) (Y := fun v' => MultiStrips S v' v)
    (f := fun _ t => t.2.1) (g := fun _ s => s.2.1)
    (P := fun _ t => IsTriangleMultiplicity q t.1.1)
    (Q := fun _ s => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve l) q s.1.1)
    MultiTriangles.ext
    (MultiStrips.ext H.joining) fun {v' t k k'} h h' =>
      (existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) t.1.1).unique h h'

include H hil hq in
/-- The pairs that splice to a class of multiplicity `n` are such pairs. -/
theorem NeckModels.exists_maps_eq (hv : v ∈ C)
    {r : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) ×
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hr : r ∈ D.neckPairs F S (levelClasses Δ q x y v n)) :
    ∃ t : NeckModels F S C q x y v n, t.maps = r := by
  have hoff : ∀ a k, q ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle hq a k
  obtain ⟨v', c, φ, hc, hφ, hu, hw, -, hn, -⟩ := hr
  obtain ⟨k, hk, -⟩ := existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) c
  obtain ⟨m, hm, -⟩ := CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff l) φ
  have h0 := H.zero_le_multiplicity hil hu hw hq hk hm
  have hkm : k + m = n := (existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l)
    _).unique (isTriangleMultiplicity_spliceThird (hoff i) (hoff j) (hoff l) hk hm) hn
  obtain rfl : m = n - k := by omega
  exact ⟨⟨⟨v', (H.bottom.mem_iff φ).2 hv⟩, ⟨k, Finset.mem_Icc.2 ⟨h0.1, by omega⟩⟩,
    ⟨⟨⟨c, hc⟩, _, hu⟩, hk⟩, ⟨⟨φ, hφ⟩, _, hw⟩, hm⟩, rfl⟩

include H hij hjl hil hq in
/-- The multiplicities of a triangle and a strip add up in the class they splice to. -/
theorem spliceThird_mem_levelClasses {v' : D.Generator i l} (t : MultiTriangles F x y v')
    (s : MultiStrips S v' v) {k m : ℤ} (hk : IsTriangleMultiplicity q t.1.1 k)
    (hm : IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve l) q s.1.1 m) :
    spliceThird t.1.1 s.1.1 ∈ levelClasses Δ q x y v (k + m) := by
  have hoff : ∀ a k, q ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle hq a k
  have hindex := Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) t.1.2 s.1.2
  rw [add_zero] at hindex
  refine ⟨hindex, isTriangleMultiplicity_spliceThird (hoff i) (hoff j) (hoff l) hk hm,
    fun z hz m hm => ?_⟩
  have hz := Δ.marked_finite_and_off.2 z hz
  have hzo : ∀ a k, z ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle hz a k
  obtain ⟨a, ha, -⟩ := existsUnique_isTriangleMultiplicity (hzo i) (hzo j) (hzo l) t.1.1
  obtain ⟨b, hb, -⟩ := CLS.existsUnique_hasClassMultiplicity (hzo i) (hzo l) s.1.1
  have h0 := H.zero_le_multiplicity hil t.2.2 s.2.2 hz ha hb
  rw [(existsUnique_isTriangleMultiplicity (hzo i) (hzo j) (hzo l) _).unique hm
    (isTriangleMultiplicity_spliceThird (hzo i) (hzo j) (hzo l) ha hb)]
  exact add_nonneg h0.1 h0.2

include H hij hjl hil hq in
/-- Such pairs splice to classes of multiplicity `n`. -/
theorem NeckModels.spliceThird_mem (t : NeckModels F S C q x y v n) :
    spliceThird t.2.2.1.1.1.1 t.2.2.2.1.1.1 ∈ levelClasses Δ q x y v n := by
  have h := spliceThird_mem_levelClasses H hij hjl hil hq t.2.2.1.1 t.2.2.2.1 t.2.2.1.2 t.2.2.2.2
  rwa [add_sub_cancel] at h

include H hij hjl hil hq in
/-- Such pairs are among the pairs that splice to these classes. -/
theorem NeckModels.maps_mem (t : NeckModels F S C q x y v n) :
    t.maps ∈ D.neckPairs F S (levelClasses Δ q x y v n) :=
  ⟨t.1, _, _, t.2.2.1.1.1.2, t.2.2.2.1.1.2, t.2.2.1.1.2.2, t.2.2.2.1.2.2,
    t.spliceThird_mem H hij hjl hil hq⟩

include H hij hjl hil hq in
/-- There are finitely many such pairs. -/
theorem NeckModels.finite (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C)
    (hM : ∀ ψ ∈ levelClasses Δ q x y v n, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k →
      k ≤ (M : ℤ)) : Finite (NeckModels F S C q x y v n) :=
  have := (H.finite_neckPairs hil hx hy hv hM).to_subtype
  .of_injective (fun t => (⟨t.maps, t.maps_mem H hij hjl hil hq⟩ :
    D.neckPairs F S (levelClasses Δ q x y v n))) fun _ _ h =>
      NeckModels.maps_injective H hq (congrArg Subtype.val h)

include H hij hjl hil hq in
/-- The multiplicities of a pair are bounded where those of the classes it splices to are. -/
theorem NeckModels.multiplicity_le
    (hM : ∀ ψ ∈ levelClasses Δ q x y v n, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k →
      k ≤ (M : ℤ)) (t : NeckModels F S C q x y v n) :
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z t.2.2.1.1.1.1 k → k ≤ (M : ℤ)) ∧
      ∀ z ∈ Δ.marked, ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve l) z t.2.2.2.1.1.1 k → k ≤ (M : ℤ) := by
  have hoff : ∀ z ∈ Δ.marked, ∀ a k, z ∉ (range ∘ D.curve a) k := fun z hz a k =>
    D.notMem_circle (Δ.marked_finite_and_off.2 z hz) a k
  have hsum : ∀ z ∈ Δ.marked, ∀ k m, IsTriangleMultiplicity z t.2.2.1.1.1.1 k →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l) z
        t.2.2.2.1.1.1 m → k ≤ M ∧ m ≤ M := fun z hz k m hk hm => by
    have h0 := H.zero_le_multiplicity hil t.2.2.1.1.2.2 t.2.2.2.1.2.2
      (Δ.marked_finite_and_off.2 z hz) hk hm
    have := hM _ (t.spliceThird_mem H hij hjl hil hq) z hz _
      (isTriangleMultiplicity_spliceThird (hoff z hz i) (hoff z hz j) (hoff z hz l) hk hm)
    omega
  refine ⟨fun z hz k hk => ?_, fun z hz m hm => ?_⟩
  · obtain ⟨m, hm, -⟩ := CLS.existsUnique_hasClassMultiplicity (hoff z hz i) (hoff z hz l)
      t.2.2.2.1.1.1
    exact (hsum z hz k m hk hm).1
  · obtain ⟨k, hk, -⟩ := existsUnique_isTriangleMultiplicity (hoff z hz i) (hoff z hz j)
      (hoff z hz l) t.2.2.1.1.1.1
    exact (hsum z hz k m hk hm).2

end RefinedNotions
