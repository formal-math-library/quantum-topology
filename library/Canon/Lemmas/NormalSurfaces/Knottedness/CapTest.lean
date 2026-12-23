/-
The test of caps as a function of the table.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTestPolyTime
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap

/-!
# The test of caps

Faces and vertices are found by labelling orbits of darts, and the Euler characteristic of the
faces cut open along the marks by labelling orbits of flags, a dart and an end being numbered
among twice as many numbers as there are darts.

## Main definitions

* `DartTable.isOuterChain`, `DartTable.faceKeyAt`, `DartTable.markDegreeAt`.
* `DartTable.isCap`: the test.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Complexity

/-- Maps of a larger set that commute with an inclusion have the same circles on the smaller
one. -/
theorem circleSetoid_iff_of_injective {A B : Type*} {a b : Perm A} {a' b' : Perm B} {j : A → B}
    (hj : Function.Injective j) (ha : ∀ x, a' (j x) = j (a x)) (hb : ∀ x, b' (j x) = j (b x))
    (x y : A) : circleSetoid a b x y ↔ circleSetoid a' b' (j x) (j y) := by
  classical
  refine ⟨fun h => circleSetoid_le (r := (circleSetoid a' b').comap j)
    (fun z => ?_) (fun z => ?_) h, fun h => ?_⟩
  · rw [Setoid.comap_rel, ← ha]
    exact circleSetoid_left _ _ _
  · rw [Setoid.comap_rel, ← hb]
    exact circleSetoid_right _ _ _
  let g : B → Option (Quotient (circleSetoid a b)) := fun v =>
    if hv : ∃ z, j z = v then some (Quotient.mk _ hv.choose) else none
  have hg : ∀ z, g (j z) = some (Quotient.mk (circleSetoid a b) z) := fun z => by
    have hz : ∃ z', j z' = j z := ⟨z, rfl⟩
    simp only [g, dif_pos hz, hj hz.choose_spec]
  have key : ∀ {c : Perm A} {c' : Perm B}, (∀ z, c' (j z) = j (c z)) →
      (∀ z, circleSetoid a b z (c z)) → ∀ v, g v = g (c' v) := by
    intro c c' hc hcls v
    by_cases hv : ∃ z, j z = v
    · obtain ⟨z, rfl⟩ := hv
      rw [hc, hg, hg]
      exact congrArg some (Quotient.sound (hcls z))
    · have hv' : ¬ ∃ z, j z = c' v := fun ⟨z, hz⟩ => hv ⟨c.symm z, c'.injective <| by
        rw [hc, Equiv.apply_symm_apply, hz]⟩
      simp only [g, dif_neg hv, dif_neg hv']
  have := circleSetoid_le (r := Setoid.ker g) (key ha (circleSetoid_left a b))
    (key hb (circleSetoid_right a b)) h
  rw [Setoid.ker_def, hg, hg] at this
  exact Quotient.exact (Option.some.inj this)

/-- The labels of two permutations of a numbered type tell their circles apart. -/
theorem getD_orbitLabels_circle_iff {α : Type*} [Fintype α] {n : ℕ} (e : α ≃ Fin n)
    (σ τ : Perm α) (x y : α) :
    (orbitLabels [permTable e σ, permTable e τ] n).getD (e x) 0 =
      (orbitLabels [permTable e σ, permTable e τ] n).getD (e y) 0 ↔ circleSetoid σ τ x y := by
  have h := getD_orbitLabels_eq_iff_eqvGen e [σ, τ] x y
  simp only [List.map_cons, List.map_nil] at h
  have hrel : (fun x y => y = σ x ∨ y = τ x) = fun x y => ∃ ρ ∈ [σ, τ], ρ x = y := by
    ext x y
    simp [eq_comm]
  rw [h, ← hrel]
  rfl

/-- A list has no repetition exactly when dropping repetitions keeps its length. -/
theorem length_dedup_eq_iff {α : Type*} [DecidableEq α] {l : List α} :
    l.dedup.length = l.length ↔ l.Nodup :=
  ⟨fun h => (List.dedup_sublist l).eq_of_length h ▸ List.nodup_dedup l,
    fun h => by rw [h.dedup]⟩

/-- The flags of numbered darts, numbered: the tails first, then the heads. -/
def flagNumber (n : ℕ) : Fin n × Bool ≃ Fin (n + n) :=
  ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).trans finSumFinEquiv

/-- A tail has the number of its dart. -/
theorem flagNumber_tail {n : ℕ} (d : Fin n) : (flagNumber n (d, false) : ℕ) = d := by
  simp [flagNumber, Equiv.boolProdEquivSum]

/-- A head has the number of its dart moved past all darts. -/
theorem flagNumber_head {n : ℕ} (d : Fin n) : (flagNumber n (d, true) : ℕ) = n + d := by
  simp [flagNumber, Equiv.boolProdEquivSum, Nat.add_comm]

namespace DartTable

variable (t : DartTable)

/-- The dart before a dart along the rim of its region. -/
def prevAt (d : ℕ) : ℕ := t.flipAt (t.rotAt (t.rotAt d))

/-- The four sides of a region with four sides. -/
def quadAt (o : ℕ) : List ℕ :=
  [o, t.nextAt o, t.nextAt (t.nextAt o), t.nextAt (t.nextAt (t.nextAt o))]

/-- Whether the listed regions make an outer chain. -/
def isOuterChain (out : List ℕ) (closed : Bool) : Bool :=
  !out.isEmpty && decide ((out.flatMap t.quadAt).dedup.length = (out.flatMap t.quadAt).length) &&
    out.all (fun o => decide (t.kindAt o = 1) &&
      decide (t.nextAt (t.nextAt (t.nextAt (t.nextAt o))) = o) && t.markAt o &&
      t.markAt (t.nextAt (t.nextAt o))) &&
    (out.zip out.tail).all (fun p => !t.markAt (t.nextAt p.2) &&
      decide (t.mateAt (t.nextAt (t.nextAt (t.nextAt p.1))) = t.nextAt p.2)) &&
    bif closed then !t.markAt (t.nextAt (out.head?.getD 0)) &&
        decide (t.mateAt (t.nextAt (t.nextAt (t.nextAt (out.getLast?.getD 0)))) =
          t.nextAt (out.head?.getD 0))
      else t.markAt (t.nextAt (out.head?.getD 0)) &&
        t.markAt (t.nextAt (t.nextAt (t.nextAt (out.getLast?.getD 0))))

/-- Whether a dart is of an unmarked edge between lakes. -/
def isSlitOpenAt (d : ℕ) : Bool :=
  decide (t.kindAt d = 1) && !t.markAt d && decide (t.kindAt (t.mateAt d) = 1)

/-- The other lake across an unmarked edge. -/
def slitMateAt (d : ℕ) : ℕ := bif t.isSlitOpenAt d then t.mateAt d else d

/-- The least dart of the face of each dart of a lake. -/
def faceLabels : List ℕ :=
  orbitLabels [t.valueList nextAt, t.valueList slitMateAt] t.length

/-- A number that tells the faces apart, and other darts one from another. -/
def faceKeyAt (d : ℕ) : ℕ :=
  bif decide (t.kindAt d = 1) then 2 * t.faceLabels.getD d 0 + 1 else 2 * d

/-- The next dart at the vertex across a glued region. -/
def vertexStepAt (d : ℕ) : ℕ := bif decide (t.kindAt d = 0) then t.nextAt (t.glueAt d) else d

/-- The least dart of the vertex of the tail of each dart. -/
def vertexLabels : List ℕ :=
  orbitLabels [t.valueList rotAt, t.valueList vertexStepAt] t.length

/-- The number of ends of marks at the vertex of the tail of a dart. -/
def markDegreeAt (d : ℕ) : ℕ :=
  ((List.range t.length).filter fun e => decide (t.kindAt e = 1) && t.markAt e &&
    decide (t.vertexLabels.getD d 0 = t.vertexLabels.getD e 0)).length

/-- The change of the end of each flag. -/
def flagEndList : List ℕ :=
  ((List.range t.length).map fun d => t.length + d) ++ (List.range t.length).map fun d => d

/-- The turn at a corner of each flag. -/
def flagCornerList : List ℕ :=
  ((List.range t.length).map fun d => t.length + t.prevAt d) ++
    (List.range t.length).map fun d => t.nextAt d

/-- The change of the lake of each flag. -/
def flagSlitList : List ℕ :=
  ((List.range t.length).map fun d =>
      bif t.isSlitOpenAt d then t.length + t.mateAt d else d) ++
    (List.range t.length).map fun d => bif t.isSlitOpenAt d then t.mateAt d else t.length + d

/-- The flags of lakes. -/
def lakeFlagList : List ℕ :=
  ((List.range t.length).filter fun d => decide (t.kindAt d = 1)) ++
    ((List.range t.length).filter fun d => decide (t.kindAt d = 1)).map fun d => t.length + d

/-- The number of circles of two maps on the flags of lakes. -/
def flagCount (f g : List ℕ) : ℕ :=
  (t.lakeFlagList.map fun k =>
    (orbitLabels [f, g] (t.length + t.length)).getD k 0).dedup.length

/-- The darts naming the faces of a plate. -/
def capFaceList (a z : ℕ) (lakes : Fin 3) : List ℕ :=
  [a, t.mateAt a, t.mateAt (t.nextAt (t.nextAt a))] ++
    bif decide (lakes = 0) then [] else bif decide (lakes = 1) then [t.mateAt (t.nextAt a)]
      else [t.mateAt (t.nextAt a), t.mateAt (t.nextAt (t.nextAt (t.nextAt z)))]

/-- Whether the ends are one face each. -/
def hasCapEnds (out : List ℕ) : Bool :=
  out.all fun o =>
    decide (t.faceKeyAt (t.mateAt (out.head?.getD 0)) = t.faceKeyAt (t.mateAt o)) &&
      decide (t.faceKeyAt (t.mateAt (t.nextAt (t.nextAt (out.head?.getD 0)))) =
        t.faceKeyAt (t.mateAt (t.nextAt (t.nextAt o))))

/-- Whether the faces are those of a plate with first side `a` and last side `z`. -/
def hasCapFaces (a z : ℕ) (lakes : Fin 3) : Bool :=
  decide (((t.capFaceList a z lakes).map t.faceKeyAt).dedup.length =
      ((t.capFaceList a z lakes).map t.faceKeyAt).length) &&
    ((List.range t.length).all fun d => !decide (t.kindAt d = 1) ||
      !(t.capFaceList a z lakes).all fun x => !decide (t.faceKeyAt x = t.faceKeyAt d)) &&
    (!decide (lakes = 1) || decide (t.faceKeyAt (t.mateAt (t.nextAt a)) =
      t.faceKeyAt (t.mateAt (t.nextAt (t.nextAt (t.nextAt z))))))

/-- Whether the ends are apart. -/
def hasApartEnds (a : ℕ) : Bool :=
  (List.range t.length).all fun d => !t.markAt d ||
    !decide (t.faceKeyAt (t.mateAt a) = t.faceKeyAt d) ||
    !decide (t.faceKeyAt (t.mateAt (t.nextAt (t.nextAt a))) = t.faceKeyAt (t.mateAt d))

/-- Whether the counts of faces and branches are those of a plate. -/
def hasCapCounts (lakes : Fin 3) : Bool :=
  decide (t.flagCount t.flagCornerList t.flagSlitList +
      t.flagCount t.flagEndList t.flagCornerList =
    t.flagCount t.flagEndList t.flagSlitList + (![2, 4, 5] : Fin 3 → ℕ) lakes) &&
    ((List.range t.length).all fun d => !decide (t.kindAt d = 1) ||
      (decide (t.markDegreeAt d = 0) || decide (t.markDegreeAt d = 2) ||
        decide (t.markDegreeAt d = 3))) &&
    decide (((List.range t.length).filter fun d => decide (t.kindAt d = 1) && t.markAt d &&
      decide (t.markDegreeAt d = 3)).length = (![0, 12, 18] : Fin 3 → ℕ) lakes)

/-- The test of caps. -/
def isCap (out : List ℕ) (lakes : Fin 3) : Bool :=
  t.isOuterChain out (decide (lakes = 0)) &&
    ((List.range t.length).all fun d =>
      !decide (t.kindAt d = 1) || decide (t.kindAt (t.mateAt d) = 1)) &&
    t.hasCapEnds out && t.hasCapFaces (out.head?.getD 0) (out.getLast?.getD 0) lakes &&
    t.hasApartEnds (out.head?.getD 0) && t.hasCapCounts lakes

end DartTable

end NormalSurfaces.Knottedness
