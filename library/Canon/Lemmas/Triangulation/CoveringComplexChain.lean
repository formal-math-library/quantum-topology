/-
The cellular chain complex of the covering complex of a coloured simplicial complex.
-/
import Canon.Lemmas.Covering.SimplicialExistence
import Canon.Lemmas.Triangulation.TwistedCellular

/-!
# The cellular chains of the covering complex of a coloured simplicial complex

Let `K` be a simplicial complex on the vertices `0, …, m - 1`, `G` a finite group and `c` a flat
colouring of the pairs of vertices by elements of `G`.  The projection of the realisation of the
covering complex `K.coveringComplex c` onto the realisation of `K` is a regular covering with
group `G`, and `K` triangulates its own realisation, so the realisation of the covering complex
has a cellular chain complex over the group ring `ℤ[G]`.

For vertices `v 0, …, v d` of a face of `K`, the affine simplex of the covering complex with the
vertices `(v j, g * c (v 0) (v j))` is a singular simplex `sheetSimplex K hc v hv g` over the
face: the lift that passes through `(v 0, g)`.  Its class in the cellular chain complex, for
`g = 1`, is `simplexCell K hc v`.

## Main results

* `AbstractSimplicialComplex.d_simplexCell`: for `v 0 < ⋯ < v (d + 1)`, the differential of the
  class of the lifted simplex is the alternating sum of the classes of the lifted faces, the
  face opposite `v 0` with the coefficient `c (v 0) (v 1)`.
* `AbstractSimplicialComplex.d_simplexCell_edge`,
  `AbstractSimplicialComplex.d_simplexCell_triangle`: the cases of an edge and of a triangle.

The classes of the lifted simplices of dimension `d` are a basis of the module of cellular
`d`-chains over `ℤ[G]`: see `AbstractSimplicialComplex.exists_basis_simplexCell` in
`Canon/Lemmas/Triangulation/CoveringComplexBasis.lean`.
-/

open Set Topology AlgebraicTopology

namespace AbstractSimplicialComplex

variable {m : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
  (K : AbstractSimplicialComplex (Fin m)) {c : Fin m → Fin m → G}
  (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k)

/-- The triangulation of the realisation of a simplicial complex by the complex itself. -/
abbrev selfTriangulation : TriangulationB K.stdRealization :=
  TriangulationB.ofHomeomorph K (Homeomorph.refl _)

omit [Fintype G] [DecidableEq G] in
include hc in
/-- A flat colouring has the value `1` on a vertex of a face, taken twice. -/
theorem colour_self_of_flat {s : Finset (Fin m)} (hs : s ∈ K.faces) {i : Fin m} (hi : i ∈ s) :
    c i i = 1 :=
  mul_eq_left.mp (hc s hs i hi i hi i hi)

/-- The lift of the affine simplex with the vertices `v 0, …, v d` of a face of `K` to the sheet
of the covering complex through the vertex `(v 0, g)`: the affine simplex with the vertices
`(v j, g * c (v 0) (v j))`, as a singular simplex of the realisation of the covering complex. -/
noncomputable def sheetSimplex {d : ℕ} (v : Fin (d + 1) → Fin m)
    (hv : Finset.univ.image v ∈ K.faces) (g : G) :
    C(stdSimplex ℝ (Fin (d + 1)), (K.coveringComplex c).stdRealization) where
  toFun x := ⟨coveringLift c (v 0) g (stdSimplex.map v x : Fin m → ℝ),
    coveringLift_mem_realization hc hv (Finset.mem_image_of_mem v (Finset.mem_univ 0)) g
      (map_mem_closedFace v (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) x)⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_coveringLift c (v 0) g).comp
    (continuous_subtype_val.comp (stdSimplex.continuous_map v))) _

/-- The coordinates of a point of a lifted simplex. -/
theorem coe_sheetSimplex {d : ℕ} (v : Fin (d + 1) → Fin m)
    (hv : Finset.univ.image v ∈ K.faces) (g : G) (x : stdSimplex ℝ (Fin (d + 1))) :
    (sheetSimplex K hc v hv g x : Fin m × G → ℝ) =
      coveringLift c (v 0) g (stdSimplex.map v x : Fin m → ℝ) :=
  rfl

/-- A lifted simplex lies over the affine simplex with the same vertices. -/
theorem coveringProj_sheetSimplex {d : ℕ} (v : Fin (d + 1) → Fin m)
    (hv : Finset.univ.image v ∈ K.faces) (g : G) (x : stdSimplex ℝ (Fin (d + 1))) :
    (K.coveringProj c (sheetSimplex K hc v hv g x) : Fin m → ℝ) = stdSimplex.map v x :=
  coveringProj_coveringLift (v 0) g _ _

/-- The group moves the lift through `(v 0, g)` to the lift through `(v 0, h * g)`. -/
theorem smul_sheetSimplex {d : ℕ} (v : Fin (d + 1) → Fin m)
    (hv : Finset.univ.image v ∈ K.faces) (h g : G) (x : stdSimplex ℝ (Fin (d + 1))) :
    h • sheetSimplex K hc v hv g x = sheetSimplex K hc v hv (h * g) x := by
  apply Subtype.ext
  funext a
  rw [coe_covering_smul, coe_sheetSimplex, coe_sheetSimplex]
  unfold coveringLift
  simp only [inv_mul_eq_iff_eq_mul, mul_assoc]

/-- The faces of a lifted simplex: the `i`-th face of the lift through `(v 0, g)` is the lift of
the `i`-th face through its first vertex `(w, g * c (v 0) w)`. -/
theorem sheetSimplex_stdFace {d : ℕ} (v : Fin (d + 2) → Fin m)
    (hv : Finset.univ.image v ∈ K.faces) (i : Fin (d + 2))
    (hv' : Finset.univ.image (v ∘ i.succAbove) ∈ K.faces) (g : G)
    (x : stdSimplex ℝ (Fin (d + 1))) :
    sheetSimplex K hc v hv g (stdFace i x) =
      sheetSimplex K hc (v ∘ i.succAbove) hv' (g * c (v 0) (v (i.succAbove 0))) x := by
  apply Subtype.ext
  funext a
  rw [coe_sheetSimplex, coe_sheetSimplex]
  have hmap : (stdSimplex.map v (stdFace i x) : Fin m → ℝ) =
      stdSimplex.map (v ∘ i.succAbove) x :=
    congrArg Subtype.val (stdSimplex.map_comp_apply i.succAbove v x)
  rw [hmap]
  unfold coveringLift
  by_cases h0 : (stdSimplex.map (v ∘ i.succAbove) x : Fin m → ℝ) a.1 = 0
  · simp only [h0, ite_self]
  · have ha : a.1 ∈ Finset.univ.image (v ∘ i.succAbove) :=
      mem_of_mem_closedFace_of_ne_zero (map_mem_closedFace (v ∘ i.succAbove)
        (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) x) h0
    have hsub : ∀ w ∈ Finset.univ.image (v ∘ i.succAbove), w ∈ Finset.univ.image v := by
      intro w hw
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
      exact Finset.mem_image_of_mem v (Finset.mem_univ _)
    have hflat := hc _ hv (v 0) (Finset.mem_image_of_mem v (Finset.mem_univ 0))
      (v (i.succAbove 0)) (Finset.mem_image_of_mem v (Finset.mem_univ _)) a.1 (hsub _ ha)
    simp only [Function.comp_apply, mul_assoc, hflat]

end AbstractSimplicialComplex

namespace TriangulationB

open Topology.RelCWComplex

variable {X E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] {p : E → X}
  {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The differential of a lifted simplex in the equivariant cellular chain complex: for a space
`E` over a triangulated space, with a group acting on `E` along the fibres, and a singular
simplex `σ` of `E` over the simplex `q`, the differential sends the class of `σ` to the
alternating sum of the classes of the faces of `σ`. -/
theorem equivariantCellularComplex_d_cellClass_ballLift (T : TriangulationB X)
    (hp : ∀ (g : G) (e : E), p (g • e) = p e) {n : ℕ} (q : T.Simplex (n + 1))
    (σ : C(stdSimplex ℝ (Fin (n + 2)), E)) (hσ : ∀ x, p (σ x) = q.toSingular x) :
    letI := T.cwComplex
    ((equivariantCellularComplex ℤ (univ : Set X) G hp).d (n + 1) n).hom
        (equivariantCellClass ℤ (univ : Set X) G hp (n + 1) (ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        equivariantCellClass ℤ (univ : Set X) G hp n (ballLift (σ.comp (stdFace i))) := by
  let _ := T.cwComplex
  have key := T.cellularChainComplex_d_cellClass_ballLift p q σ hσ
  have key' : (cellularDifferential ℤ p (univ : Set X) n).hom
      (cellClass ℤ p (univ : Set X) (n + 1) (ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (cellClass ℤ p (univ : Set X) n (ballLift (σ.comp (stdFace i))) :
          cellularChainGroup ℤ p (univ : Set X) n) :=
    (congrArg (fun φ => φ.hom (cellClass ℤ p (univ : Set X) (n + 1) (ballLift σ)))
      (cellularChainComplex_dB ℤ p (univ : Set X) n)).symm.trans key
  refine ((equivariantCellularComplex_d_apply ℤ (univ : Set X) G hp n _).trans
    (congrArg (deckRepresentation ℤ (univ : Set X) G hp n).asModuleEquiv.symm key')).trans ?_
  refine (map_sum (deckRepresentation ℤ (univ : Set X) G hp n).asModuleEquiv.symm _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact map_zsmul (deckRepresentation ℤ (univ : Set X) G hp n).asModuleEquiv.symm _ _

end TriangulationB

namespace AbstractSimplicialComplex

open Topology.RelCWComplex TriangulationB

variable {m : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
  (K : AbstractSimplicialComplex (Fin m)) {c : Fin m → Fin m → G}
  (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k)

open Classical in
/-- The class, in the cellular chain complex of the covering complex over `ℤ[G]`, of the lift
through the vertex `(v 0, 1)` of the simplex with the vertices `v 0, …, v d`.  It is `0` when
these are not the vertices of a face of `K`. -/
noncomputable def simplexCell {d : ℕ} (v : Fin (d + 1) → Fin m) :
    letI := (selfTriangulation K).cwComplex
    (Topology.CWComplex.coveringCellularChainComplex
      (isQuotientCoveringMap_coveringProj (K := K) hc)).X d :=
  letI := (selfTriangulation K).cwComplex
  if hv : Finset.univ.image v ∈ K.faces then
    equivariantCellClass ℤ (univ : Set K.stdRealization) G
      (fun g _ => (isQuotientCoveringMap_coveringProj (K := K) hc).map_smul g) d
      (ballLift (sheetSimplex K hc v hv 1))
  else 0

open Classical in
/-- The class of a lifted simplex whose vertices span a face. -/
theorem simplexCell_of_mem {d : ℕ} (v : Fin (d + 1) → Fin m)
    (hv : Finset.univ.image v ∈ K.faces) :
    letI := (selfTriangulation K).cwComplex
    simplexCell K hc v = equivariantCellClass ℤ (univ : Set K.stdRealization) G
      (fun g _ => (isQuotientCoveringMap_coveringProj (K := K) hc).map_smul g) d
      (ballLift (sheetSimplex K hc v hv 1)) :=
  dif_pos hv

/-- The simplex of the triangulation with the vertices `v 0 < ⋯ < v d`. -/
def simplexOfStrictMono {d : ℕ} (v : Fin (d + 1) → Fin m) (hmono : StrictMono v)
    (hv : Finset.univ.image v ∈ K.faces) : (selfTriangulation K).Simplex d :=
  ⟨Finset.univ.image v, hv, (Finset.card_image_of_injective _ hmono.injective).trans
    (Finset.card_univ.trans (Fintype.card_fin _))⟩

/-- The vertices of the simplex with the vertices `v 0 < ⋯ < v d`, in order. -/
theorem simplexOfStrictMono_vertex {d : ℕ} (v : Fin (d + 1) → Fin m) (hmono : StrictMono v)
    (hv : Finset.univ.image v ∈ K.faces) (j : Fin (d + 1)) :
    (simplexOfStrictMono K v hmono hv).vertex j = v j :=
  (congrFun (Finset.orderEmbOfFin_unique (simplexOfStrictMono K v hmono hv).2.2
    (fun x => Finset.mem_image_of_mem v (Finset.mem_univ x)) hmono) j).symm

/-- **The differential of a lifted simplex of the covering complex.**  For vertices
`v 0 < ⋯ < v (d + 1)` of a face of `K`, the differential of the cellular chain complex of the
covering complex sends the class of the lift through `(v 0, 1)` to the alternating sum of the
classes of the lifts of the faces, the `i`-th one multiplied by the colour of the pair of `v 0`
and the first vertex of the face: this colour is `c (v 0) (v 1)` for `i = 0`, and `1` for the
other faces. -/
theorem d_simplexCell {d : ℕ} (v : Fin (d + 2) → Fin m) (hmono : StrictMono v)
    (hv : Finset.univ.image v ∈ K.faces) :
    letI := (selfTriangulation K).cwComplex
    ((Topology.CWComplex.coveringCellularChainComplex
        (isQuotientCoveringMap_coveringProj (K := K) hc)).d (d + 1) d).hom
        (simplexCell K hc v) =
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
        MonoidAlgebra.of ℤ G (c (v 0) (v (i.succAbove 0))) •
          simplexCell K hc (v ∘ i.succAbove) := by
  let _ := (selfTriangulation K).cwComplex
  have hface : ∀ i : Fin (d + 2), Finset.univ.image (v ∘ i.succAbove) ∈ K.faces := fun i =>
    (K.isRelLowerSet_faces hv).2 (by
      intro w hw
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
      exact Finset.mem_image_of_mem v (Finset.mem_univ _))
      (Finset.image_nonempty.2 Finset.univ_nonempty)
  have hσ : ∀ x, K.coveringProj c (sheetSimplex K hc v hv 1 x) =
      (simplexOfStrictMono K v hmono hv).toSingular x := by
    intro x
    apply Subtype.ext
    rw [coveringProj_sheetSimplex]
    change _ = (stdSimplex.map (simplexOfStrictMono K v hmono hv).vertex x : Fin m → ℝ)
    exact congrArg (fun f : Fin (d + 2) → Fin m => (stdSimplex.map f x : Fin m → ℝ))
      (funext fun j => (simplexOfStrictMono_vertex K v hmono hv j).symm)
  rw [simplexCell_of_mem K hc v hv]
  refine ((selfTriangulation K).equivariantCellularComplex_d_cellClass_ballLift
    (fun g _ => (isQuotientCoveringMap_coveringProj (K := K) hc).map_smul g)
    (simplexOfStrictMono K v hmono hv) (sheetSimplex K hc v hv 1) hσ).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  have hcomp : (sheetSimplex K hc v hv 1).comp (stdFace i) =
      (smulMap G (c (v 0) (v (i.succAbove 0)))).comp
        (sheetSimplex K hc (v ∘ i.succAbove) (hface i) 1) := by
    ext1 x
    change sheetSimplex K hc v hv 1 (stdFace i x) = c (v 0) (v (i.succAbove 0)) •
      sheetSimplex K hc (v ∘ i.succAbove) (hface i) 1 x
    rw [sheetSimplex_stdFace K hc v hv i (hface i), smul_sheetSimplex, one_mul, mul_one]
  rw [simplexCell_of_mem K hc _ (hface i), of_smul_equivariantCellClass, hcomp]
  rfl

/-- The vertices `a` and `b` of an edge, as the values of a function on `Fin 2`. -/
theorem image_pair (a b : Fin m) : Finset.univ.image ![a, b] = {a, b} := by
  ext w
  simp [Fin.exists_fin_two, eq_comm]

/-- The vertices `a`, `b` and `e` of a triangle, as the values of a function on `Fin 3`. -/
theorem image_triple (a b e : Fin m) : Finset.univ.image ![a, b, e] = {a, b, e} := by
  ext w
  simp [Fin.exists_fin_succ, eq_comm]

/-- **The boundary of a lifted edge.**  For an edge of `K` with the vertices `a < b`, the
differential sends the class of the lifted edge from `(a, 1)` to `(b, c a b)` to `c a b` times
the class of the lifted vertex `b` minus the class of the lifted vertex `a`. -/
theorem d_simplexCell_edge (a b : Fin m) (hab : a < b) (hf : ({a, b} : Finset (Fin m)) ∈ K.faces) :
    letI := (selfTriangulation K).cwComplex
    ((Topology.CWComplex.coveringCellularChainComplex
        (isQuotientCoveringMap_coveringProj (K := K) hc)).d 1 0).hom
        (simplexCell K hc ![a, b]) =
      MonoidAlgebra.of ℤ G (c a b) • simplexCell K hc ![b] - simplexCell K hc ![a] := by
  let _ := (selfTriangulation K).cwComplex
  have hmono : StrictMono ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hab | exact absurd hij (by decide)
  have hv : Finset.univ.image ![a, b] ∈ K.faces := by
    rw [image_pair]
    exact hf
  have h0 : (![a, b] ∘ (0 : Fin 2).succAbove : Fin 1 → Fin m) = ![b] := by
    funext j
    fin_cases j
    rfl
  have h1 : (![a, b] ∘ (1 : Fin 2).succAbove : Fin 1 → Fin m) = ![a] := by
    funext j
    fin_cases j
    rfl
  have haa : c a a = 1 := colour_self_of_flat K hc hf (Finset.mem_insert_self a _)
  have key := d_simplexCell K hc ![a, b] hmono hv
  rw [Fin.sum_univ_two, h0, h1] at key
  refine key.trans ?_
  have e0 : c (![a, b] 0) (![a, b] ((0 : Fin 2).succAbove 0)) = c a b := rfl
  have e1 : c (![a, b] 0) (![a, b] ((1 : Fin 2).succAbove 0)) = c a a := rfl
  rw [e0, e1, haa, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def,
    one_smul]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  exact (sub_eq_add_neg _ _).symm

/-- **The boundary of a lifted triangle.**  For a triangle of `K` with the vertices
`a < b < e`, the differential sends the class of the lifted triangle through `(a, 1)` to
`c a b` times the class of the lifted edge `b e`, minus the class of the lifted edge `a e`, plus
the class of the lifted edge `a b`. -/
theorem d_simplexCell_triangle (a b e : Fin m) (hab : a < b) (hbe : b < e)
    (hf : ({a, b, e} : Finset (Fin m)) ∈ K.faces) :
    letI := (selfTriangulation K).cwComplex
    ((Topology.CWComplex.coveringCellularChainComplex
        (isQuotientCoveringMap_coveringProj (K := K) hc)).d 2 1).hom
        (simplexCell K hc ![a, b, e]) =
      MonoidAlgebra.of ℤ G (c a b) • simplexCell K hc ![b, e] - simplexCell K hc ![a, e] +
        simplexCell K hc ![a, b] := by
  let _ := (selfTriangulation K).cwComplex
  have hmono : StrictMono ![a, b, e] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact hab | exact hbe | exact hab.trans hbe | exact absurd hij (by decide)
  have hv : Finset.univ.image ![a, b, e] ∈ K.faces := by
    rw [image_triple]
    exact hf
  have h0 : (![a, b, e] ∘ (0 : Fin 3).succAbove : Fin 2 → Fin m) = ![b, e] := by
    funext j
    fin_cases j <;> rfl
  have h1 : (![a, b, e] ∘ (1 : Fin 3).succAbove : Fin 2 → Fin m) = ![a, e] := by
    funext j
    fin_cases j <;> rfl
  have h2 : (![a, b, e] ∘ (2 : Fin 3).succAbove : Fin 2 → Fin m) = ![a, b] := by
    funext j
    fin_cases j <;> rfl
  have haa : c a a = 1 := colour_self_of_flat K hc hf (Finset.mem_insert_self a _)
  have key := d_simplexCell K hc ![a, b, e] hmono hv
  rw [Fin.sum_univ_three, h0, h1, h2] at key
  refine key.trans ?_
  have e0 : c (![a, b, e] 0) (![a, b, e] ((0 : Fin 3).succAbove 0)) = c a b := rfl
  have e1 : c (![a, b, e] 0) (![a, b, e] ((1 : Fin 3).succAbove 0)) = c a a := rfl
  have e2 : c (![a, b, e] 0) (![a, b, e] ((2 : Fin 3).succAbove 0)) = c a a := rfl
  rw [e0, e1, e2, haa, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def,
    one_smul, one_smul]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow]
  exact congrArg (· + _) (sub_eq_add_neg _ _).symm

end AbstractSimplicialComplex
