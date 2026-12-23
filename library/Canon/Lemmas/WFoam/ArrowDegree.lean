import Canon.Lemmas.WFoam.ArrowCoproductOps

/-!
# The number of arrows of the arrow diagrams on a foam skeleton

The formal combinations of arrow diagrams with `m` arrows on a foam skeleton are combinations
of diagrams with exactly `m` arrows (`WFoamB.ArrowSpace.combOn_le_degreeSpan`): the generators
are, and the disjoint union adds the numbers of arrows while the action of a wiring diagram
and the auxiliary operations keep them. Hence every element of the space of arrow diagrams of
degree `m` on a skeleton is the class of a combination of diagrams with `m` arrows
(`WFoamB.ArrowSpace.exists_mk_eq_of_mem_part`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The formal combinations of the diagrams with `m` arrows. -/
def degreeSpan (m : ℕ) : Submodule K (Diagram Unit →₀ K) :=
  Finsupp.supported K K {d | d.chords.length = m}

variable {K}

/-- A formal combination lies in `degreeSpan K m` if and only if every diagram of its support has
`m` arrows. -/
theorem mem_degreeSpan {m : ℕ} {x : Diagram Unit →₀ K} :
    x ∈ degreeSpan K m ↔ ∀ d ∈ x.support, d.chords.length = m := by
  unfold degreeSpan
  rw [Finsupp.mem_supported]
  exact Iff.rfl

/-- A multiple of a diagram with `m` arrows lies in `degreeSpan K m`. -/
theorem single_mem_degreeSpan {m : ℕ} {d : Diagram Unit} (h : d.chords.length = m) (c : K) :
    Finsupp.single d c ∈ degreeSpan K m :=
  Finsupp.single_mem_supported K c h

/-- A formal sum of diagrams with `m` arrows each lies in `degreeSpan K m`. -/
theorem formalSum_mem_degreeSpan {m : ℕ} {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, t.2.chords.length = m) : ArrowRel.formalSum K ts ∈ degreeSpan K m := by
  induction ts with
  | nil =>
    rw [ArrowFlow.formalSum_nil]
    exact Submodule.zero_mem _
  | cons t ts ih =>
    rw [formalSum_cons]
    exact Submodule.add_mem _ (single_mem_degreeSpan (h t List.mem_cons_self) _)
      (ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

/-- The combination `Finsupp.linearCombination K v x` lies in `degreeSpan K n` as soon as `v d` does
for every diagram `d` of the support of `x`. -/
theorem linearCombination_mem_degreeSpan {n : ℕ} {v : Diagram Unit → Diagram Unit →₀ K}
    {x : Diagram Unit →₀ K} (hv : ∀ d ∈ x.support, v d ∈ degreeSpan K n) :
    Finsupp.linearCombination K v x ∈ degreeSpan K n := by
  rw [Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (hv d hd)

/-- An auxiliary operation keeps the number of arrows. -/
theorem auxLin_mem_degreeSpan (i : (End ⊕ End ⊕ End) ⊕ Unit) {m : ℕ} {x : Diagram Unit →₀ K}
    (hx : x ∈ degreeSpan K m) : auxLin K i x ∈ degreeSpan K m := by
  refine linearCombination_mem_degreeSpan fun d hd => formalSum_mem_degreeSpan fun t ht => ?_
  have hm := mem_degreeSpan.1 hx d hd
  unfold guard at ht
  split_ifs at ht with h1 h2
  · rw [← hm]
    exact (sum_splitTerm_of_natural K true
      (fun d hd t ht => ArrowOp.valid_of_mem_aux hd i ht) h1 (ArrowOp.natural_aux i h1) ∅).1 t ht
  · rw [List.mem_singleton] at ht
    rw [ht]
    exact hm
  · cases ht

/-- The action of a wiring diagram keeps the number of arrows. -/
theorem rewireLin_mem_degreeSpan {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {m : ℕ} {x : Diagram Unit →₀ K} (hx : x ∈ degreeSpan K m) :
    rewireLin K W x ∈ degreeSpan K m := by
  refine linearCombination_mem_degreeSpan fun d hd => formalSum_mem_degreeSpan fun t ht => ?_
  have hm := mem_degreeSpan.1 hx d hd
  unfold guard at ht
  split_ifs at ht with h1 h2
  · rw [List.mem_singleton] at ht
    rw [ht, chords_rewire]
    exact hm
  · rw [List.mem_singleton] at ht
    rw [ht]
    exact hm
  · cases ht

/-- The disjoint union adds the numbers of arrows. -/
theorem juxtLin_mem_degreeSpan {p q : ℕ} {x y : Diagram Unit →₀ K} (hx : x ∈ degreeSpan K p)
    (hy : y ∈ degreeSpan K q) : juxtLin K x y ∈ degreeSpan K (p + q) := by
  unfold juxtLin
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (linearCombination_mem_degreeSpan fun b hb =>
    formalSum_mem_degreeSpan fun t ht => ?_)
  unfold juxtTerms at ht
  split_ifs at ht
  · rw [List.mem_singleton] at ht
    rw [ht, chords_juxt, List.length_append, mem_degreeSpan.1 hx a ha, mem_degreeSpan.1 hy b hb]
  · cases ht

/-- The disjoint union of a list of combinations has the sum of their numbers of arrows. -/
theorem foldr_juxtLin_mem_degreeSpan (l : List ((Diagram Unit →₀ K) × ℕ))
    (h : ∀ p ∈ l, p.1 ∈ degreeSpan K p.2) :
    (l.map Prod.fst).foldr (fun x z => juxtLin K x z) (Finsupp.single Diagram.empty 1) ∈
      degreeSpan K (l.map Prod.snd).sum := by
  induction l with
  | nil => exact single_mem_degreeSpan rfl 1
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.foldr_cons]
    exact juxtLin_mem_degreeSpan (h p List.mem_cons_self)
      (ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))

/-- **The arrow diagrams with `m` arrows on a skeleton have `m` arrows**: every formal
combination of arrow diagrams on a skeleton, in degree `m`, is a combination of diagrams with
exactly `m` arrows. -/
theorem combOn_le_degreeSpan {S γ κ : Type} (k : γ → S) (G : γ → Diagram Bool)
    (W : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) → List S → S)
    (U : κ → S → S) (a : κ → (End ⊕ End ⊕ End) ⊕ Unit) (s : S) (m : ℕ) :
    combOn K k G W U a s m ≤ degreeSpan K m := fun _ hx =>
  mem_combOn_iff.1 hx (fun _ n => degreeSpan K n)
    (fun g => single_mem_degreeSpan
      (show ((G g).mapChords fun _ => ()).chords.length = (G g).chords.length from
        List.length_map _) 1)
    (fun D l t y hy => by
      have h := foldr_juxtLin_mem_degreeSpan (List.ofFn fun i => (y i, t i)) fun p hp => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
        exact hy i
      rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn] at h
      exact rewireLin_mem_degreeSpan D.2.2 h)
    (fun i _ _ _ hy => auxLin_mem_degreeSpan (a i) hy)

/-- Every element of the space of arrow diagrams of degree `m` on a foam skeleton is the class
of a formal combination of diagrams with exactly `m` arrows. -/
theorem exists_mk_eq_of_mem_part (o : Bool) (s : (foamSig o).Kind) (m : ℕ) {x : Raw K o}
    (h : x ∈ part K o s m) :
    ∃ y : Diagram Unit →₀ K, mk K o y = x ∧ ∀ d ∈ y.support, d.chords.length = m := by
  cases o
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 h
    exact ⟨y, rfl, mem_degreeSpan.1 (combOn_le_degreeSpan _ _ _ _ _ s m hy)⟩
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 h
    exact ⟨y, rfl, mem_degreeSpan.1 (combOn_le_degreeSpan _ _ _ _ _ s m hy)⟩

end ArrowSpace

end WFoamB
