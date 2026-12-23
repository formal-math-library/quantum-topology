import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree
import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.LinkHomology.Lee.Basic

/-!
# Maps of brackets that do not lower the degree too much

A map all of whose entries raise the quantum degree by at least a given amount carries each piece
of Lee's filtration into the piece shifted by that amount.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram}

variable (R) in
/-- A map of brackets that raises the quantum degree by at least `s`. -/
def RaisesDegreeBy (T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)) (s : ℤ) :
    Prop :=
  ∀ g, T (Pi.single g 1) ∈ supportedChains R D' fun g' => g.bracketDegree + s ≤ g'.bracketDegree

theorem RaisesBidegree.raisesDegreeBy
    {T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)} {s : ℤ × ℤ}
    (hT : RaisesBidegree R T s) : RaisesDegreeBy R T s.2 := fun g g' hg' =>
  hT g g' fun h => hg' h.2.ge

namespace RaisesDegreeBy

variable {T U : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)} {s : ℤ}

theorem map_mem (hT : RaisesDegreeBy R T s) {c : ℤ} {v : KhovanovGenerator D → R}
    (hv : v ∈ supportedChains R D fun g => c ≤ g.bracketDegree) :
    T v ∈ supportedChains R D' fun g' => c + s ≤ g'.bracketDegree := by
  refine map_mem_of_mem_supportedChains (T := T) (fun g hg => ?_) hv
  exact fun g' hg' => hT g g' fun h => hg' (by omega)

theorem of_map_mem (h : ∀ c v, v ∈ supportedChains R D (fun g => c ≤ g.bracketDegree) →
    T v ∈ supportedChains R D' fun g' => c + s ≤ g'.bracketDegree) : RaisesDegreeBy R T s :=
  fun g => h g.bracketDegree _
    (single_mem_supportedChains (P := fun g' => g.bracketDegree ≤ g'.bracketDegree) le_rfl 1)

theorem map_mem_zero (hT : RaisesDegreeBy R T 0) {c : ℤ} {v : KhovanovGenerator D → R}
    (hv : v ∈ supportedChains R D fun g => c ≤ g.bracketDegree) :
    T v ∈ supportedChains R D' fun g' => c ≤ g'.bracketDegree :=
  add_zero c ▸ hT.map_mem hv

theorem comp {D'' : UnorientedDiagram}
    {V : (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D'' → R)} {u : ℤ}
    (hT : RaisesDegreeBy R T s) (hV : RaisesDegreeBy R V u) :
    RaisesDegreeBy R (V ∘ₗ T) (s + u) := fun g => by
  rw [← add_assoc]
  exact hV.map_mem (hT g)

theorem sub (hT : RaisesDegreeBy R T s) (hU : RaisesDegreeBy R U s) :
    RaisesDegreeBy R (T - U) s := fun g => Submodule.sub_mem _ (hT g) (hU g)

theorem mem_leeFiltration {D D' : LinkDiagram}
    {T : (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D'.toUnorientedDiagram → ℚ)} {s : ℤ}
    (hT : RaisesDegreeBy ℚ T s)
    (hs : (D.numPositive : ℤ) - 2 * D.numNegative = D'.numPositive - 2 * D'.numNegative + s)
    {j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → ℚ} (hv : v ∈ leeFiltration D j) :
    T v ∈ leeFiltration D' j := by
  have h := hT.map_mem (c := j - D.numPositive + 2 * D.numNegative) (v := v) fun g hg =>
    hv g fun h => hg (by simp only [quantumDegree] at h; omega)
  exact fun g' hg' => h g' fun h' => hg' (by simp only [quantumDegree]; omega)

end RaisesDegreeBy

theorem raisesDegreeBy_supportProjection (P : KhovanovGenerator D → Prop) [DecidablePred P] :
    RaisesDegreeBy R (supportProjection R D P) 0 :=
  (raisesBidegree_supportProjection P).raisesDegreeBy

/-- The differential at `(0, 1)` does not lower the quantum degree. -/
theorem raisesDegreeBy_bracketDifferential {D : UnorientedDiagram} (hD : D.IsPlanar) :
    RaisesDegreeBy ℚ (bracketDifferential ℚ D 0 1) 0 := fun g g' hg' => by
  rw [bracketDifferential_single]
  by_contra hne
  obtain ⟨-, h | h⟩ := lee_degree_of_differentialCoeff_ne_zero hD hne <;> exact hg' (by omega)

/-- Lee's differential does not lower the quantum degree. -/
theorem raisesDegreeBy_leeDifferential {D : LinkDiagram} (hD : D.IsPlanar) :
    RaisesDegreeBy ℚ (leeDifferential D) 0 :=
  raisesDegreeBy_bracketDifferential hD

end Canon.LinkHomology
