/-
The dual surface of a closed function on the edges of a triangulation.
-/
import Canon.Lemmas.SingularHomology.CollapsedBoundary
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.RelativeCocycle
import Canon.StatementNotions.AdmissibleTriangulation
import Mathlib.Data.Fin.Parity

/-!
# The dual surface of a closed function on the edges

An integral function on the edges of a triangulation weighs the triangles of the barycentric
subdivision that join the middle of an edge to the centre of a side and the centre of a tetrahedron.
If the function adds up on every side and vanishes on the boundary, these triangles form a cycle of
the space without the vertices.

## Main definitions

* `TriangulatedSpace.flag`, `TriangulatedSpace.flagSimplex`: the triangles.
* `TriangulatedSpace.dualSurface`: the chain of a function on the edges.

## Main results

* `TriangulatedSpace.sbdry_dualSurface`: the chain of a closed function is a cycle.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp QuantumTeichmuller Set SingularSubdivision TuraevViro

namespace StatementNotions.TriangulatedSpace

variable {X : OrderedTriangulation}

/-- The point of the space with given barycentric coordinates in a tetrahedron. -/
def toSpace (t : X.Tet) (x : Splx 3) : TriangulatedSpace X :=
  Quot.mk _ ⟨t, x⟩

theorem continuous_toSpace (t : X.Tet) : Continuous (toSpace t) :=
  continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : X.Tet => stdSimplex ℝ (Fin 4)))

/-- A point of a tetrahedron is a vertex of the space exactly when one of its coordinates is
one. -/
theorem toSpace_mem_vertices_iff {t : X.Tet} {x : Splx 3} :
    toSpace t x ∈ vertices X ↔ ∃ a, x a = 1 := by
  have hV : ∀ p q : Σ _ : X.Tet, stdSimplex ℝ (Fin 4), GluesPoints X p q →
      (∃ a, p.2 a = 1) = ∃ a, q.2 a = 1 := by
    rintro p q ⟨i, -, hi, hi', h⟩
    refine propext ⟨fun ⟨a, ha⟩ => ?_, fun ⟨a, ha⟩ => ?_⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := a) (y := i)
        fun e => zero_ne_one (hi.symm.trans (e ▸ ha))
      exact ⟨_, (h k).trans ha⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := a) (y := (X.partner (p.1, i)).2)
        fun e => zero_ne_one (hi'.symm.trans (e ▸ ha))
      exact ⟨_, (h k).symm.trans ha⟩
  constructor
  · rintro ⟨t', a, h⟩
    have := congrArg (Quot.lift (fun p : Σ _ : X.Tet, stdSimplex ℝ (Fin 4) => ∃ a, p.2 a = 1) hV) h
    exact this.mpr ⟨a, by simp⟩
  · rintro ⟨a, ha⟩
    refine ⟨t, a, congrArg (toSpace t) (Subtype.ext (funext fun b => ?_))⟩
    rcases eq_or_ne b a with rfl | hb
    · exact ha.trans (by simp)
    · have h := Finset.add_le_sum (fun i _ => stdSimplex.zero_le x i) (Finset.mem_univ b)
        (Finset.mem_univ a) hb
      rw [stdSimplex.sum_eq_one, ha] at h
      refine (le_antisymm (by linarith) (stdSimplex.zero_le x b)).trans (by simp [hb])

/-- **A flag of a tetrahedron.**  The triangle whose vertices are the middle of an edge, the centre
of a side and the centre of the tetrahedron: the side is opposite to the vertex `i`, and the edge
misses the `k`-th vertex of the side. -/
def flag (i : Fin 4) (k : Fin 3) : C(Splx 2, Splx 3) :=
  affine ![face 2 i (face 1 k stdSimplex.barycenter), face 2 i stdSimplex.barycenter,
    stdSimplex.barycenter]

theorem flag_apply (i : Fin 4) (k : Fin 3) (s : Splx 2) (l : Fin 4) :
    flag i k s l = s 0 * face 2 i (face 1 k stdSimplex.barycenter) l +
      s 1 * face 2 i stdSimplex.barycenter l + s 2 / 4 := by
  rw [flag, affine_apply, Fin.sum_univ_three]
  rfl

theorem flag_apply_self (i : Fin 4) (k : Fin 3) (s : Splx 2) : flag i k s i = s 2 / 4 := by
  rw [flag_apply, show face 2 i _ i = 0 from stdFace_apply_self i _,
    show face 2 i _ i = 0 from stdFace_apply_self i _]
  ring

theorem flag_apply_succAbove (i : Fin 4) (k : Fin 3) (s : Splx 2) :
    flag i k s (i.succAbove k) = s 1 / 3 + s 2 / 4 := by
  rw [flag_apply, show face 2 i _ _ = _ from stdFace_apply_succAbove i _ k,
    show face 2 i _ _ = _ from stdFace_apply_succAbove i _ k,
    show face 1 k _ k = 0 from stdFace_apply_self k _]
  show _ + s 1 * (Fintype.card (Fin 3) : ℝ)⁻¹ + _ = _
  simp [div_eq_mul_inv]

theorem flag_apply_succAbove_succAbove (i : Fin 4) (k : Fin 3) (j : Fin 2) (s : Splx 2) :
    flag i k s (i.succAbove (k.succAbove j)) = s 0 / 2 + s 1 / 3 + s 2 / 4 := by
  rw [flag_apply, show face 2 i _ _ = _ from stdFace_apply_succAbove i _ _,
    show face 2 i _ _ = _ from stdFace_apply_succAbove i _ _,
    show face 1 k _ _ = _ from stdFace_apply_succAbove k _ _]
  show s 0 * (Fintype.card (Fin 2) : ℝ)⁻¹ + s 1 * (Fintype.card (Fin 3) : ℝ)⁻¹ + _ = _
  simp [div_eq_mul_inv]

/-- Every vertex of a tetrahedron has one of three positions with respect to a flag. -/
theorem eq_or_exists_eq (i : Fin 4) (k : Fin 3) (a : Fin 4) :
    a = i ∨ a = i.succAbove k ∨ ∃ j : Fin 2, a = i.succAbove (k.succAbove j) := by
  rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨b, rfl⟩
  · exact Or.inl rfl
  · rcases Fin.eq_self_or_eq_succAbove k b with rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)

theorem toSpace_flag_notMem_vertices (t : X.Tet) (i : Fin 4) (k : Fin 3) (s : Splx 2) :
    toSpace t (flag i k s) ∈ (vertices X)ᶜ := fun h => by
  obtain ⟨a, ha⟩ := toSpace_mem_vertices_iff.1 h
  have hs := stdSimplex.sum_eq_one s
  rw [Fin.sum_univ_three] at hs
  have h0 := stdSimplex.zero_le s 0
  have h1 := stdSimplex.zero_le s 1
  have h2 := stdSimplex.zero_le s 2
  rcases eq_or_exists_eq i k a with rfl | rfl | ⟨j, rfl⟩
  · rw [flag_apply_self] at ha
    linarith
  · rw [flag_apply_succAbove] at ha
    linarith
  · rw [flag_apply_succAbove_succAbove] at ha
    linarith

/-- The flag of a tetrahedron as a singular triangle of the space without the vertices. -/
def flagSimplex (t : X.Tet) (i : Fin 4) (k : Fin 3) : C(Splx 2, ↥(vertices X)ᶜ) where
  toFun s := ⟨toSpace t (flag i k s), toSpace_flag_notMem_vertices t i k s⟩
  continuous_toFun := ((continuous_toSpace t).comp (flag i k).continuous).subtype_mk _

/-- The edge of the flag. -/
def flagEdge (i : Fin 4) (k : Fin 3) : TetEdge :=
  ⟨{i.succAbove (k.succAbove 0), i.succAbove (k.succAbove 1)}, Finset.card_pair fun h =>
    absurd (Fin.succAbove_right_injective (Fin.succAbove_right_injective h)) (by decide)⟩

/-- **The dual surface** of an integral function on the edges, as a singular chain of the space
without the vertices. -/
def dualSurface (w : X.Edge → ℤ) : SChain ↥(vertices X)ᶜ 2 :=
  ∑ t : X.Tet, ∑ i : Fin 4, ∑ k : Fin 3,
    ((X.sign t : ℤ) * (-1) ^ (i + k : ℕ) * w (X.edge t (flagEdge i k))) •
      single (flagSimplex t i k) 1

/-- The part of the boundary that joins centres of sides to centres of tetrahedra. -/
theorem sum_zero_face {w : X.Edge → ℤ} (hw : IsRelativeCocycle X w) (t : X.Tet) (i : Fin 4) :
    ∑ k : Fin 3, ((X.sign t : ℤ) * (-1) ^ (i + k : ℕ) * w (X.edge t (flagEdge i k))) •
      single ((flagSimplex t i k).comp (face 1 0)) (1 : ℤ) = 0 := by
  have h : ∀ k, (flagSimplex t i k).comp (face 1 0) = (flagSimplex t i 0).comp (face 1 0) :=
    fun k => ContinuousMap.ext fun u => Subtype.ext <| congrArg (toSpace t) <|
      Subtype.ext <| funext fun l => by
        have h0 : face 1 0 u 0 = 0 := stdFace_apply_self 0 u
        show flag i k (face 1 0 u) l = flag i 0 (face 1 0 u) l
        rw [flag_apply, flag_apply, h0, zero_mul, zero_mul]
  have hc : w (X.edge t (flagEdge i 1)) = w (X.edge t (flagEdge i 2)) +
      w (X.edge t (flagEdge i 0)) :=
    hw.1 t (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)
      (Fin.strictMono_succAbove i (by decide)) (Fin.strictMono_succAbove i (by decide))
  simp only [h, ← Finset.sum_smul]
  rw [Fin.sum_univ_three, hc]
  refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_add]
  ring

/-- The part of the boundary that joins middles of edges to centres of tetrahedra. -/
theorem sum_one_face (w : X.Edge → ℤ) (t : X.Tet) :
    ∑ i : Fin 4, ∑ k : Fin 3, ((X.sign t : ℤ) * (-1) ^ (i + k : ℕ) *
      w (X.edge t (flagEdge i k))) • single ((flagSimplex t i k).comp (face 1 1)) (1 : ℤ) = 0 := by
  rw [← Fintype.sum_prod_type' (f := fun (i : Fin 4) (k : Fin 3) => ((X.sign t : ℤ) *
    (-1) ^ (i + k : ℕ) * w (X.edge t (flagEdge i k))) •
      single ((flagSimplex t i k).comp (face 1 1)) (1 : ℤ))]
  have hcomp : ∀ (i : Fin 4) (k : Fin 3) (j : Fin 2),
      (i.succAbove k).succAbove ((k.predAbove i).succAbove j) = i.succAbove (k.succAbove j) :=
    fun i k j => Fin.succAbove_succAbove_succAbove_predAbove i k j
  have hedge : ∀ i k, flagEdge (i.succAbove k) (k.predAbove i) = flagEdge i k := fun i k =>
    Subtype.ext (by simp only [flagEdge, hcomp])
  have hface : ∀ i k, (flagSimplex t (i.succAbove k) (k.predAbove i)).comp (face 1 1) =
      (flagSimplex t i k).comp (face 1 1) := fun i k =>
    ContinuousMap.ext fun u => Subtype.ext <| congrArg (toSpace t) <| Subtype.ext <|
      funext fun l => by
        have h1 : face 1 1 u 1 = 0 := stdFace_apply_self 1 u
        show flag (i.succAbove k) (k.predAbove i) (face 1 1 u) l = flag i k (face 1 1 u) l
        rw [flag_apply, flag_apply, h1, zero_mul, zero_mul]
        refine congrArg (fun y : Splx 3 => _ * y l + _ + _) ?_
        show stdSimplex.map _ (stdSimplex.map _ _) = stdSimplex.map _ (stdSimplex.map _ _)
        rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
        exact congrArg (stdSimplex.map · _) (funext (hcomp i k))
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
    (fun p _ => ?_) (fun p _ _ h => ?_) (fun _ _ => Finset.mem_univ _) fun p _ => ?_
  · rw [hedge, hface, Fin.neg_one_pow_succAbove_add_predAbove, ← add_smul]
    refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
    ring
  · exact Fin.succAbove_ne _ _ (congrArg Prod.fst h)
  · revert p
    decide

/-- The part of the boundary that joins middles of edges to centres of sides. -/
theorem sum_two_face {w : X.Edge → ℤ} (hw : IsRelativeCocycle X w) (k : Fin 3) :
    ∑ t : X.Tet, ∑ i : Fin 4, ((X.sign t : ℤ) * (-1) ^ (i + k : ℕ) *
      w (X.edge t (flagEdge i k))) • single ((flagSimplex t i k).comp (face 1 2)) (1 : ℤ) = 0 := by
  rw [← Fintype.sum_prod_type' (f := fun (t : X.Tet) (i : Fin 4) => ((X.sign t : ℤ) *
    (-1) ^ (i + k : ℕ) * w (X.edge t (flagEdge i k))) •
      single ((flagSimplex t i k).comp (face 1 2)) (1 : ℤ))]
  have hzero : ∀ p : X.Tet × Fin 4, X.partner p = p → w (X.edge p.1 (flagEdge p.2 k)) = 0 := by
    refine fun p hp => hw.2 _ fun h => h p.1 p.2 (flagEdge p.2 k) hp ?_ rfl
    simp [flagEdge, (Fin.succAbove_ne _ _).symm]
  have hface : ∀ p : X.Tet × Fin 4,
      (flagSimplex (X.partner p).1 (X.partner p).2 k).comp (face 1 2) =
        (flagSimplex p.1 p.2 k).comp (face 1 2) := fun p =>
    ContinuousMap.ext fun u => Subtype.ext <| Eq.symm <| Quot.sound <| by
      have h2 : face 1 2 u 2 = 0 := stdFace_apply_self 2 u
      refine ⟨p.2, rfl, ?_, ?_, fun l => ?_⟩
      · exact (flag_apply_self _ _ _).trans (by rw [h2, zero_div])
      · exact (flag_apply_self _ _ _).trans (by rw [h2, zero_div])
      · show flag _ k (face 1 2 u) _ = flag _ k (face 1 2 u) _
        rw [flag_apply, flag_apply]
        simp only [show ∀ i x, face 2 i x (i.succAbove l) = x l from
          fun i x => stdFace_apply_succAbove i x l]
  refine Finset.sum_involution (fun p _ => X.partner p) (fun p _ => ?_) (fun p _ h hp => ?_)
    (fun _ _ => Finset.mem_univ _) fun p _ => X.partner_involutive p
  · by_cases hp : X.partner p = p
    · rw [hp, hzero p hp]
      simp
    · have hedge : X.edge (X.partner p).1 (flagEdge (X.partner p).2 k) =
          X.edge p.1 (flagEdge p.2 k) :=
        (Quot.sound ⟨p.2, k.succAbove 0, k.succAbove 1, hp, rfl, rfl, rfl⟩).symm
      have hsign := congrArg Units.val (X.sign_partner p hp)
      push_cast at hsign
      rw [hface, hedge, ← add_smul]
      refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
      simp only [pow_add]
      linear_combination (-1) ^ (k : ℕ) * w (X.edge p.1 (flagEdge p.2 k)) * hsign
  · rw [hzero p hp] at h
    simp at h

/-- **The dual surface of a closed function on the edges is a cycle.** -/
theorem sbdry_dualSurface {w : X.Edge → ℤ} (hw : IsRelativeCocycle X w) :
    sbdry _ 1 (dualSurface w) = 0 := by
  have hd : ∀ (c : ℤ) (σ : C(Splx 2, ↥(vertices X)ᶜ)), sbdry _ 1 (c • single σ 1) =
      c • single (σ.comp (face 1 0)) 1 - c • single (σ.comp (face 1 1)) 1 +
        c • single (σ.comp (face 1 2)) 1 := fun c σ => by
    rw [map_zsmul, sbdry_single, Fin.sum_univ_three, smul_add, smul_add]
    simp [sub_eq_add_neg]
  have h2 := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) => sum_two_face hw k
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm] at h2
  simp only [dualSurface, map_sum, hd, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2,
    sum_zero_face hw, sum_one_face, Finset.sum_const_zero, sub_zero, add_zero]

end StatementNotions.TriangulatedSpace
