import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismSimplices
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CellularHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareTable.Boxes

/-!
# Straight simplices of the table, as labels

A corner is coded by a number `4 a + p`: the origin for `a = 0`, the unit point of the coordinate
`a - 1` otherwise, over the point `p / 3`. A generator and a list of corners name a straight
simplex in the prism of the generator. Such a simplex is either at the base point or the simplex
on the same corners of a unique lower generator, and a search of the table finds out which.
-/

noncomputable section

namespace Canon.LinkHomology.SquareTable

open CubePlus RealizationCohomology

/-- The generators one or two steps below a generator, read off the table. -/
def belowList (g : Fin 48) : List (Fin 48) :=
  let row := fun a : ℕ => (coveredGenerators.getD a []).map fun b => Fin.ofNat 48 b
  row g ++ (row g).flatMap fun m => row m

/-- The list below a generator holds its descendants. -/
theorem mem_belowList : ∀ g h, h ∈ belowList g ↔ h ∈ descendants g := by decide +kernel

/-- The coordinate of a coded corner, if it is not the origin. -/
def cornerBit (c : ℕ) : Option (Fin 8) :=
  if h : 1 ≤ c / 4 ∧ c / 4 ≤ 8 then some ⟨c / 4 - 1, by omega⟩ else none

/-- A coded corner with its point of the interval. -/
def corner (c : ℕ) : Option (Fin 8) × (Fin 1 → ℝ) :=
  (cornerBit c, fun _ => (c % 4 : ℕ) / 3)

/-- Whether the coordinates of the corners are those of the vertex of `h`. -/
def atCorners (h : Fin 48) (vs : List ℕ) : Bool :=
  (List.finRange 8).all fun i => (code h).testBit i == vs.any fun c => c / 4 == i.1 + 1

/-- Whether some corner is the origin. -/
def hasOrigin (vs : List ℕ) : Bool := vs.any fun c => c / 4 == 0

/-- Whether all corners are over one end of the interval of `h`. -/
def atEnd (h : Fin 48) (vs : List ℕ) : Bool :=
  vs.all (fun c => c % 4 == (left h).1) || vs.all fun c => c % 4 == (right h).1

/-- Whether all corners are over the interval of `h`. -/
def inInterval (h : Fin 48) (vs : List ℕ) : Bool :=
  vs.all fun c => decide ((left h).1 ≤ c % 4 ∧ c % 4 ≤ (right h).1)

/-- Whether all corners are to one side of the interior of the interval of `h`. -/
def apart (h : Fin 48) (vs : List ℕ) : Bool :=
  (vs.all fun c => decide (c % 4 ≤ (left h).1)) || vs.all fun c => decide ((right h).1 ≤ c % 4)

/-- The generator in whose prism a simplex lies properly, if it is not at the base point. -/
def normalise (g : Fin 48) (vs : List ℕ) : Option (Fin 48) :=
  if !hasOrigin vs || atEnd g vs then none
  else if atCorners g vs then some g
  else match (belowList g).find? fun h => atCorners h vs && inInterval h vs with
    | none => none
    | some h => if atEnd h vs then none else some h

/-- Whether the search decides the place of the simplex on a list of `q + 1` corners. -/
def admissible (q : ℕ) (g : Fin 48) (vs : List ℕ) : Bool :=
  vs.length == q + 1 &&
    vs.all (fun c => c / 4 == 0 || decide (c / 4 ≤ 8) && (code g).testBit (c / 4 - 1)) &&
    inInterval g vs &&
    (belowList g).all fun h => !atCorners h vs || inInterval h vs || apart h vs

/-- A coordinate of a vertex is a digit of the code. -/
theorem vertex_apply (g : Fin 48) (i : Fin 8) : vertex g i = (code g).testBit i := rfl

/-- An entry of a list of corners is in the list. -/
theorem getD_mem {vs : List ℕ} {q : ℕ} (hq : vs.length = q + 1) (j : Fin (q + 1)) :
    vs.getD j 0 ∈ vs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

/-- The coordinate that a corner names. -/
theorem cornerBit_eq_some {c : ℕ} {i : Fin 8} : cornerBit c = some i ↔ c / 4 = i.1 + 1 := by
  unfold cornerBit
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff]
    omega

section Simplices

variable {F : BurnsideCubeFunctor 8} {gen : ∀ v, F.obj v ≃ {g : Fin 48 // vertex g = v}}
  (hedge : IsEdgeTable gen) {q : ℕ}

variable (gen) in
/-- The element of the functor that a generator names. -/
def element (g : Fin 48) : F.obj (vertex g) := (gen _).symm ⟨g, rfl⟩

/-- The generator of a named element. -/
theorem gen_element (g : Fin 48) : (gen _ (element gen g)).1 = g := by
  rw [element, Equiv.apply_symm_apply]

/-- The singular simplex of a label. -/
def simplex (q : ℕ) (g : Fin 48) (vs : List ℕ) :
    SingularSimplex (nestedBoxes hedge).refinement.Realization q :=
  (nestedBoxes hedge).straightPrism (element gen g) fun j => corner (vs.getD j 0)

variable {g : Fin 48} {vs : List ℕ}

/-- A straight simplex keeps bounds on its vertices. -/
theorem straight_bounds {p : ℕ} {lo hi : ℝ} (v : Fin (p + 1) → Fin 1 → ℝ)
    (h : ∀ j, lo ≤ v j 0 ∧ v j 0 ≤ hi) (t : stdSimplex ℝ (Fin (p + 1))) (i : Fin 1) :
    lo ≤ straightSimplex v t i ∧ straightSimplex v t i ≤ hi := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hconv : Convex ℝ {w : Fin 1 → ℝ | lo ≤ w 0 ∧ w 0 ≤ hi} :=
    (convex_Icc lo hi).linear_preimage (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ)
  exact straightSimplex_mem (V := {w : Fin 1 → ℝ | lo ≤ w 0 ∧ w 0 ≤ hi}) hconv h t

/-- Corners in an interval keep the simplex in it. -/
theorem point_mem_interval (hq : vs.length = q + 1) {h : Fin 48} (hin : inInterval h vs)
    (t : stdSimplex ℝ (Fin (q + 1))) :
    straightSimplex (fun j => (corner (vs.getD j 0)).2) t ∈ (interval h).toSet := fun i => by
  refine straight_bounds _ (fun j => ?_) t i
  obtain ⟨h1, h2⟩ := of_decide_eq_true (List.all_eq_true.1 hin _ (getD_mem hq j))
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.2 h1) (by norm_num),
    div_le_div_of_nonneg_right (Nat.cast_le.2 h2) (by norm_num)⟩

/-- A simplex of the table evaluated at a point. -/
theorem simplex_apply (g : Fin 48) (vs : List ℕ) (t : stdSimplex ℝ (Fin (q + 1))) :
    simplex hedge q g vs t = (nestedBoxes hedge).prism (element gen g)
      (BurnsideCubeFunctor.NestedBoxes.cornerSimplex (vertex g)
        (fun j : Fin (q + 1) => cornerBit (vs.getD j 0)) t)
      (straightSimplex (fun j => (corner (vs.getD j 0)).2) t) :=
  rfl

/-- The box of a named element is its interval. -/
theorem box_element (g : Fin 48) : (nestedBoxes hedge).box (element gen g) = interval g := by
  rw [box_nestedBoxes, gen_element]

/-- Corners at one height give a constant height. -/
theorem straight_eq_of_all (hq : vs.length = q + 1) {m : ℕ}
    (hm : (vs.all fun c => c % 4 == m) = true) (t : stdSimplex ℝ (Fin (q + 1))) :
    straightSimplex (fun j : Fin (q + 1) => (corner (vs.getD j 0)).2) t 0 = (m : ℝ) / 3 := by
  have e : ∀ j : Fin (q + 1), (corner (vs.getD j 0)).2 0 = (m : ℝ) / 3 := fun j => by
    show (((vs.getD j 0 % 4 : ℕ) : ℝ)) / 3 = _
    rw [beq_iff_eq.1 (List.all_eq_true.1 hm _ (getD_mem hq j))]
  obtain ⟨h1, h2⟩ := straight_bounds _ (lo := (m : ℝ) / 3) (hi := (m : ℝ) / 3)
    (fun j => ⟨(e j).ge, (e j).le⟩) t 0
  exact le_antisymm h2 h1

/-- A simplex at an end of its interval is constant at the base point. -/
theorem simplex_of_atEnd (hq : vs.length = q + 1) (he : atEnd g vs) :
    simplex hedge q g vs = ContinuousMap.const _ (base _) := by
  refine ContinuousMap.ext fun t => ?_
  rw [simplex_apply, ContinuousMap.const_apply]
  refine (nestedBoxes hedge).prism_boundary _ _ (i := 0) ?_
  rw [box_element]
  exact (Bool.or_eq_true_iff.1 he).imp (straight_eq_of_all hq · t) (straight_eq_of_all hq · t)

/-- A simplex without the origin is constant at the base point. -/
theorem simplex_of_not_hasOrigin (hq : vs.length = q + 1)
    (hv : ∀ c ∈ vs, c / 4 = 0 ∨ c / 4 ≤ 8 ∧ (code g).testBit (c / 4 - 1))
    (ho : hasOrigin vs = false) :
    simplex hedge q g vs = ContinuousMap.const _ (base _) := by
  refine ContinuousMap.ext fun t => ?_
  rw [simplex_apply, ContinuousMap.const_apply]
  refine (nestedBoxes hedge).prism_sum _ _ _ ?_
  have hone : ∀ j : Fin (q + 1),
      simplexSum (vertex g) (simplexCorner (vertex g) (cornerBit (vs.getD j 0))) = 1 := fun j => by
    have hm := getD_mem hq j
    have h0 : vs.getD j 0 / 4 ≠ 0 := fun e => by
      exact List.any_eq_false.1 ho _ hm (beq_iff_eq.2 e)
    obtain ⟨h8, hbit⟩ := (hv _ hm).resolve_left h0
    have hc : cornerBit (vs.getD j 0) = some ⟨vs.getD j 0 / 4 - 1, by omega⟩ :=
      cornerBit_eq_some.2 (by simp only; omega)
    rw [hc, simplexSum, Finset.sum_eq_single ⟨vs.getD j 0 / 4 - 1, by omega⟩]
    · simp only [simplexCorner, vertex_apply, hbit, and_self, if_true]
    · intro i _ hi
      simp only [simplexCorner, Option.some.injEq, Ne.symm hi, false_and, if_false, ite_self]
    · simp
  show simplexSum (vertex g) (straightSimplex _ t) = 1
  rw [straightSimplex_apply, simplexSum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => show (if vertex g i then
      ∑ j, t j * simplexCorner (vertex g) (cornerBit (vs.getD j 0)) i else 0) =
      ∑ j, t j * if vertex g i then simplexCorner (vertex g) (cornerBit (vs.getD j 0)) i else 0 by
    split_ifs <;> simp, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (stdSimplex.sum_eq_one t)
  rw [show (∑ i, if vertex g i then simplexCorner (vertex g) (cornerBit (vs.getD j 0)) i else 0)
    = 1 from hone j, mul_one]

/-- When the corners name exactly the coordinates of a vertex. -/
theorem atCorners_iff {h : Fin 48} :
    atCorners h vs ↔ ∀ i : Fin 8, vertex h i = vs.any fun c => c / 4 == i.1 + 1 := by
  simp [atCorners, vertex_apply]

/-- The other coordinates then vanish on the simplex. -/
theorem zero_off {v : CubeVertex 8} (hq : vs.length = q + 1)
    (hv : ∀ i : Fin 8, v i = vs.any fun c => c / 4 == i.1 + 1) (u : CubeVertex 8)
    (t : stdSimplex ℝ (Fin (q + 1))) {i : Fin 8} (hi : v i = false) :
    (BurnsideCubeFunctor.NestedBoxes.cornerSimplex u
      (fun j : Fin (q + 1) => cornerBit (vs.getD j 0)) t).1 i = 0 := by
  show (straightSimplex (fun j : Fin (q + 1) => simplexCorner u (cornerBit (vs.getD j 0))) t :
    Fin 8 → ℝ) i = 0
  rw [straightSimplex_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hv i, List.any_eq_false] at hi
  have : cornerBit (vs.getD j 0) ≠ some i := fun e =>
    hi _ (getD_mem hq j) (beq_iff_eq.2 (cornerBit_eq_some.1 e))
  simp only [Pi.smul_apply, simplexCorner, this, false_and, if_false, smul_zero]

/-- Such a vertex is below the vertex of the generator. -/
theorem le_of_valid {v : CubeVertex 8}
    (hval : ∀ c ∈ vs, c / 4 = 0 ∨ c / 4 ≤ 8 ∧ (code g).testBit (c / 4 - 1))
    (hv : ∀ i : Fin 8, v i = vs.any fun c => c / 4 == i.1 + 1) : v ≤ vertex g := fun i => by
  rcases hi : v i with - | -
  · exact Bool.false_le _
  rw [hv i, List.any_eq_true] at hi
  obtain ⟨c, hc, e⟩ := hi
  rw [beq_iff_eq] at e
  rw [vertex_apply, ← show c / 4 - 1 = i.1 by omega,
    ((hval c hc).resolve_left (by omega)).2]

/-- The four conditions that admissibility checks. -/
theorem admissible_iff {g : Fin 48} :
    admissible q g vs ↔ vs.length = q + 1 ∧
      (∀ c ∈ vs, c / 4 = 0 ∨ c / 4 ≤ 8 ∧ (code g).testBit (c / 4 - 1)) ∧ inInterval g vs ∧
      ∀ h ∈ belowList g, atCorners h vs → inInterval h vs ∨ apart h vs := by
  simp only [admissible, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun h _ => ?_
  rcases atCorners h vs <;> simp

/-- A simplex with no properly lower place is at the base point. -/
theorem simplex_eq_base (hadm : admissible q g vs) (hn : normalise g vs = none) :
    simplex hedge q g vs = ContinuousMap.const _ (base _) := by
  obtain ⟨hq, hval, hin, hap⟩ := admissible_iff.1 hadm
  by_cases ho : hasOrigin vs = false
  · exact simplex_of_not_hasOrigin hedge hq hval ho
  by_cases he : atEnd g vs
  · exact simplex_of_atEnd hedge hq he
  rw [Bool.not_eq_false] at ho
  rw [Bool.not_eq_true] at he
  rw [normalise, ho, he] at hn
  by_cases hg : atCorners g vs
  · simp [hg] at hn
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false, hg] at hn
  obtain ⟨v, hv⟩ : ∃ v : CubeVertex 8, ∀ i, v i = vs.any fun c => c / 4 == i.1 + 1 :=
    ⟨_, fun _ => rfl⟩
  have hvg : v < vertex g := lt_of_le_of_ne (le_of_valid hval hv)
    fun e => hg (atCorners_iff.2 fun i => by rw [← e, hv])
  refine ContinuousMap.ext fun t => ?_
  rw [simplex_apply, ContinuousMap.const_apply]
  set p := straightSimplex (fun j : Fin (q + 1) => (corner (vs.getD j 0)).2) t with hp
  have hpg : p ∈ ((nestedBoxes hedge).box (element gen g)).toSet :=
    box_element hedge g ▸ point_mem_interval hq hin t
  rcases hfind : (belowList g).find? fun h => atCorners h vs && inInterval h vs with - | h
  · refine (nestedBoxes hedge).prism_face_of_notMem hvg _ _
      (fun i _ hi => zero_off hq hv _ t hi) hpg fun a ha hmem => ?_
    have hd := (descendant_of_span hedge a).1
    rw [ha, gen_element] at hd
    set h := (gen v (F.tgt a)).1 with hh
    have hat : atCorners h vs := atCorners_iff.2 fun i => by
      rw [hh, (gen v _).2, hv]
    have hno : inInterval h vs = false := by
      have := List.find?_eq_none.1 hfind h ((mem_belowList g h).2 hd)
      simpa [hat] using this
    rcases (hap h ((mem_belowList g h).2 hd) hat).resolve_left (by simp [hno]) |>
      Bool.or_eq_true_iff.1 with hside | hside
    · have hb := (straight_bounds (fun j : Fin (q + 1) => (corner (vs.getD j 0)).2)
        (lo := 0) (hi := ((left h : ℕ) : ℝ) / 3) (fun j => ⟨by simp [corner]; positivity,
          div_le_div_of_nonneg_right (Nat.cast_le.2 (of_decide_eq_true
            (List.all_eq_true.1 hside _ (getD_mem hq j)))) (by norm_num)⟩) t 0).2
      exact absurd (hmem 0).1 (not_lt.2 hb)
    · have hb := (straight_bounds (fun j : Fin (q + 1) => (corner (vs.getD j 0)).2)
        (lo := ((right h : ℕ) : ℝ) / 3) (hi := 1) (fun j => ⟨div_le_div_of_nonneg_right
          (Nat.cast_le.2 (of_decide_eq_true (List.all_eq_true.1 hside _ (getD_mem hq j))))
            (by norm_num), by
          simp only [corner, div_le_one (show (0 : ℝ) < 3 by norm_num)]
          exact_mod_cast (show vs.getD j 0 % 4 ≤ 3 by omega)⟩) t 0).1
      exact absurd (hmem 0).2 (not_lt.2 hb)
  · rw [hfind] at hn
    have hh : atCorners h vs ∧ inInterval h vs := by
      simpa [Bool.and_eq_true] using List.find?_some hfind
    have heh : atEnd h vs := by simpa using hn
    obtain ⟨hlt, a, hsa, hta⟩ := exists_span hedge (element gen g) (g := h) (by
      rw [gen_element]
      exact (mem_belowList g h).1 (List.mem_of_find?_eq_some hfind))
    have hvh : vertex h = v := funext fun i => by rw [atCorners_iff.1 hh.1, hv]
    have htgt : F.tgt a = element gen h := (gen _).injective (Subtype.ext (hta.trans
      (gen_element h).symm))
    rw [← hsa, (nestedBoxes hedge).prism_face_of_mem hlt a _
      (fun i _ hi => zero_off hq (fun i => by rw [hvh, hv]) _ t hi)
      (by rw [htgt, box_element]; exact point_mem_interval hq hh.2 t), htgt]
    refine (nestedBoxes hedge).prism_boundary _ _ (i := 0) ?_
    rw [box_element]
    exact (Bool.or_eq_true_iff.1 heh).imp (straight_eq_of_all hq · t)
      (straight_eq_of_all hq · t)

/-- A simplex with a lower place is the simplex on the same corners there. -/
theorem simplex_eq_simplex (hadm : admissible q g vs) {h : Fin 48}
    (hn : normalise g vs = some h) : simplex hedge q g vs = simplex hedge q h vs := by
  obtain ⟨hq, -, -, -⟩ := admissible_iff.1 hadm
  unfold normalise at hn
  split_ifs at hn with h1 h2
  · cases hn
    rfl
  rcases hfind : (belowList g).find? fun h => atCorners h vs && inInterval h vs with - | h'
  · simp [hfind] at hn
  rw [hfind] at hn
  obtain rfl : h' = h := by
    dsimp only at hn
    split_ifs at hn
    exact Option.some.inj hn
  have hh : atCorners h' vs ∧ inInterval h' vs := by
    simpa [Bool.and_eq_true] using List.find?_some hfind
  obtain ⟨hlt, a, hsa, hta⟩ := exists_span hedge (element gen g) (g := h') (by
    rw [gen_element]
    exact (mem_belowList g h').1 (List.mem_of_find?_eq_some hfind))
  have htgt : F.tgt a = element gen h' := (gen _).injective (Subtype.ext (hta.trans
    (gen_element h').symm))
  refine ContinuousMap.ext fun t => ?_
  rw [simplex_apply, simplex_apply, ← hsa, (nestedBoxes hedge).prism_face_of_mem hlt a _
    (fun i _ hi => zero_off hq (atCorners_iff.1 hh.1) _ t hi)
    (by rw [htgt, box_element]; exact point_mem_interval hq hh.2 t), htgt]
  refine congrArg (fun s => (nestedBoxes hedge).prism _ s _) (Subtype.ext ?_)
  show straightSimplex _ t = straightSimplex _ t
  refine congrArg (fun v => straightSimplex v t) (funext fun j => funext fun i => ?_)
  unfold simplexCorner
  refine if_congr (and_congr_right fun e => ?_) rfl rfl
  have hi : vertex h' i = true := by
    rw [atCorners_iff.1 hh.1, List.any_eq_true]
    exact ⟨_, getD_mem hq j, beq_iff_eq.2 (cornerBit_eq_some.1 e)⟩
  have hg : vertex g i = true := le_antisymm le_top (hi ▸ hlt.le i)
  simp [hi, hg]

end Simplices

end Canon.LinkHomology.SquareTable

end
