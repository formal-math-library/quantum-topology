import Canon.Lemmas.Soergel.Cartan.GraphBimodule
import Canon.Lemmas.Soergel.Monoidal

/-!
# Complexes of functions on unions of graphs

A shape is a family of sets of graphs with a homological degree for each of them and one internal
shift. Maps between the families are given, component by component, by lists of scalars and
source components; the component is restricted to the target set.

* `Soergel.GraphBimodule.Shape`, `Diagram`: shapes, and shapes with a differential given by lists.
* `Soergel.GraphBimodule.Diagram.complex`: the complex of bimodules of a diagram.
* `Soergel.GraphBimodule.Diagram.htpyData`: a homotopy equivalence from scalar identities.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel.GraphBimodule

variable {k : Type} [CommRing k] {n : ℕ}

/-- The combination `∑ c • x u` over a list of pairs `(c, u)`. -/
def lsum {V M : Type*} [AddCommGroup M] [Module k M] (l : List (k × V)) (x : V → M) : M :=
  (l.map fun p => p.1 • x p.2).sum

@[simp]
theorem lsum_nil {V M : Type*} [AddCommGroup M] [Module k M] (x : V → M) :
    lsum ([] : List (k × V)) x = 0 :=
  rfl

@[simp]
theorem lsum_cons {V M : Type*} [AddCommGroup M] [Module k M] (p : k × V) (l : List (k × V))
    (x : V → M) : lsum (p :: l) x = p.1 • x p.2 + lsum l x :=
  rfl

theorem lsum_congr {V M : Type*} [AddCommGroup M] [Module k M] {l : List (k × V)} {x y : V → M}
    (h : ∀ p ∈ l, x p.2 = y p.2) : lsum l x = lsum l y := by
  unfold lsum
  rw [List.map_congr_left fun p hp => by rw [h p hp]]

theorem lsum_mem {V M : Type*} [AddCommGroup M] [Module k M] {l : List (k × V)} {x : V → M}
    {N : Submodule k M} (h : ∀ p ∈ l, x p.2 ∈ N) : lsum l x ∈ N :=
  list_sum_mem fun _ hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact N.smul_mem _ (h p hp)

theorem map_lsum {V M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
    (f : M →ₗ[k] M') (l : List (k × V)) (x : V → M) : f (lsum l x) = lsum l fun u => f (x u) := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

theorem lsum_smul_const {V M : Type*} [AddCommGroup M] [Module k M] (l : List (k × V)) (f : V → k)
    (m : M) : lsum l (fun u => f u • m) = lsum l f • m := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, add_smul, smul_smul]

variable (k n)

/-- A finitely supported family of sets of graphs, with homological degrees and an internal
shift. -/
structure Shape where
  /-- The index type. -/
  V : Type
  /-- The indices whose sets may be non-empty. -/
  support : Finset V
  /-- The set of graphs of an index. -/
  set : V → Set (degreeEnd k n)
  set_eq_empty : ∀ v, v ∉ support → set v = ∅
  /-- The homological degree of an index. -/
  deg : V → ℤ
  /-- The internal shift. -/
  shift : ℤ

variable {k n}

namespace Shape

variable (S S' : Shape k n)

/-- The families of functions, the one at `v` on the graphs in `S.set v`. -/
def families : Submodule k (S.V → degreeEnd k n → MvPolynomial (Fin n) k) :=
  Submodule.pi Set.univ fun v => graphSpan (S.set v)

variable {S}

theorem apply_mem (x : S.families) (v : S.V) : x.1 v ∈ graphSpan (S.set v) :=
  x.2 v trivial

theorem apply_eq_zero_of_notMem (x : S.families) {v : S.V} {w : degreeEnd k n}
    (hw : w ∉ S.set v) : x.1 v w = 0 :=
  GraphBimodule.apply_eq_zero_of_notMem (apply_mem x v) hw

@[ext]
theorem families_ext {x y : S.families} (h : ∀ v, ∀ w ∈ S.set v, x.1 v w = y.1 v w) : x = y := by
  refine Subtype.ext (funext fun v => funext fun w => ?_)
  by_cases hw : w ∈ S.set v
  · exact h v w hw
  · rw [apply_eq_zero_of_notMem x hw, apply_eq_zero_of_notMem y hw]

variable (S)

/-- Multiplication by the values of an element of `R ⊗ R`. -/
def mulEval (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.families →ₗ[k] S.families where
  toFun x := ⟨fun v => (fun w : degreeEnd k n => evalAt w t) * x.1 v,
    fun v _ => mul_mem_graphSpan t (apply_mem x v)⟩
  map_add' x y := by
    refine Subtype.ext (funext fun v => ?_)
    exact mul_add _ _ _
  map_smul' c x := by
    refine Subtype.ext (funext fun v => ?_)
    exact mul_smul_comm c _ _

@[simp]
theorem mulEval_apply (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (x : S.families)
    (v : S.V) (w : degreeEnd k n) : (S.mulEval t x).1 v w = evalAt w t * x.1 v w :=
  rfl

theorem mulEval_comm (t t' : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.mulEval t ∘ₗ S.mulEval t' = S.mulEval t' ∘ₗ S.mulEval t := by
  refine LinearMap.ext fun x => ?_
  refine families_ext fun v w hw => ?_
  simp [mul_left_comm]

/-- The families homogeneous of bidegree `(a, b)`. -/
def piece (a b : ℤ) : Submodule k S.families :=
  Submodule.comap S.families.subtype
    (Submodule.pi Set.univ fun v => if S.deg v = b then homPiece (a + S.shift) else ⊥)

variable {S}

theorem mem_piece {a b : ℤ} {x : S.families} :
    x ∈ S.piece a b ↔
      ∀ v, (S.deg v = b → x.1 v ∈ homPiece (a + S.shift)) ∧ (S.deg v ≠ b → x.1 v = 0) := by
  simp only [piece, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
    Submodule.subtype_apply]
  refine forall_congr' fun v => ?_
  by_cases hv : S.deg v = b <;> simp [hv]

variable (S)

/-- The family with a given component at `v` and the others zero. -/
def single (v : S.V) : graphSpan (S.set v) →ₗ[k] S.families :=
  LinearMap.codRestrict S.families
    ((open Classical in
        LinearMap.single k (fun _ : S.V => degreeEnd k n → MvPolynomial (Fin n) k) v) ∘ₗ
      (graphSpan (S.set v)).subtype)
    fun y u _ => by
      classical
      by_cases hu : u = v
      · subst hu; simp
      · simp [Pi.single_eq_of_ne hu]

theorem single_apply_same (v : S.V) (y : graphSpan (S.set v)) :
    (S.single v y).1 v = y.1 := by
  classical
  change LinearMap.single k (fun _ : S.V => degreeEnd k n → MvPolynomial (Fin n) k) v y.1 v = y.1
  exact Pi.single_eq_same (M := fun _ => degreeEnd k n → MvPolynomial (Fin n) k) v y.1

theorem single_apply_of_ne {u v : S.V} (h : u ≠ v) (y : graphSpan (S.set v)) :
    (S.single v y).1 u = 0 := by
  classical
  change LinearMap.single k (fun _ : S.V => degreeEnd k n → MvPolynomial (Fin n) k) v y.1 u = 0
  exact Pi.single_eq_of_ne (M := fun _ => degreeEnd k n → MvPolynomial (Fin n) k) h y.1

theorem single_mem_piece {a : ℤ} (v : S.V) {y : graphSpan (S.set v)}
    (hy : y.1 ∈ homPiece (a + S.shift)) : S.single v y ∈ S.piece a (S.deg v) := by
  rw [mem_piece]
  intro u
  by_cases hu : u = v
  · subst hu
    exact ⟨fun _ => by rwa [single_apply_same], fun h => absurd rfl h⟩
  · simp [S.single_apply_of_ne hu]

theorem eq_sum_single (x : S.families) :
    x = ∑ v ∈ S.support, S.single v ⟨x.1 v, apply_mem x v⟩ := by
  refine families_ext fun u w hw => ?_
  have hu : u ∈ S.support := by
    by_contra hu
    rw [S.set_eq_empty u hu] at hw
    exact hw
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single u
    (fun v _ hv => by rw [S.single_apply_of_ne (Ne.symm hv)]; rfl) (fun h => absurd hu h),
    single_apply_same]

/-- The projection to the families of bidegree `(a, b)`. -/
def projPiece (a b : ℤ) : S.families →ₗ[k] S.families :=
  LinearMap.codRestrict S.families
    ((LinearMap.pi fun v => if S.deg v = b then
      LinearMap.pi (fun w => Internal.proj (polyPiece k n) (isInternal_polyPiece k n)
        (a + S.shift) ∘ₗ LinearMap.proj w) ∘ₗ LinearMap.proj v
      else 0) ∘ₗ S.families.subtype)
    fun x v _ => by
      by_cases hv : S.deg v = b
      · obtain ⟨t, ht⟩ := apply_mem x v
        refine ⟨Internal.proj _
          (Internal.isInternal_tensorPiece _ _ (isInternal_polyPiece k n)
            (isInternal_polyPiece k n)) (a + S.shift) t, funext fun w => ?_⟩
        by_cases hw : w ∈ S.set v
        · simp [hv, graphEval_of_mem hw, evalAt_proj, ← ht]
        · simp [hv, graphEval_of_notMem hw, ← ht]
      · simp [hv]

theorem isInternal_piece : DirectSum.IsInternal fun p : ℤ × ℤ => S.piece p.1 p.2 := by
  refine Internal.isInternal_of_proj _ ?_ (fun p => S.projPiece p.1 p.2) ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    rw [S.eq_sum_single x]
    refine Submodule.sum_mem _ fun v _ => ?_
    obtain ⟨t, ht⟩ := apply_mem x v
    have hP := Internal.isInternal_tensorPiece (polyPiece k n) (polyPiece k n)
      (isInternal_polyPiece k n) (isInternal_polyPiece k n)
    suffices h : ∀ s, S.single v ⟨graphEval (S.set v) s, ⟨s, rfl⟩⟩ ∈
        ⨆ p : ℤ × ℤ, S.piece p.1 p.2 by
      have h' := h t
      simp only [ht] at h'
      exact h'
    intro s
    induction s using Internal.induction_of_isInternal _ hP with
    | zero =>
      convert zero_mem (⨆ p : ℤ × ℤ, S.piece p.1 p.2)
      convert map_zero (S.single v)
      simp
    | mem c s hs =>
      refine Submodule.mem_iSup_of_mem (c - S.shift, S.deg v) (S.single_mem_piece v ?_)
      rw [sub_add_cancel]
      exact graphEval_mem_homPiece _ hs
    | add s s' hs hs' =>
      convert add_mem hs hs'
      rw [← map_add]
      congr 1
      exact Subtype.ext (map_add (graphEval (S.set v)) s s')
  · rintro ⟨a, b⟩ x hx
    refine families_ext fun v w _ => ?_
    have h := mem_piece.mp hx v
    by_cases hv : S.deg v = b
    · simp [projPiece, hv, Internal.proj_of_mem _ _ (mem_homPiece.mp (h.1 hv) w)]
    · simp [projPiece, hv, h.2 hv]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hne x hx
    refine families_ext fun v w _ => ?_
    have h := mem_piece.mp hx v
    by_cases hv : S.deg v = b
    · by_cases hv' : S.deg v = b'
      · have haa : a + S.shift ≠ a' + S.shift := fun e => hne (by
          rw [add_right_cancel e, ← hv, hv'])
        simp [projPiece, hv,
          Internal.proj_of_mem_ne _ _ haa (mem_homPiece.mp (h.1 hv') w)]
      · simp [projPiece, hv, h.2 hv']
    · simp [projPiece, hv]

variable {S S'}

/-- The lists `src` give a map of homological degree `q`: each target set lies in the sets of its
sources and has the degree raised by `q`. -/
structure IsSource (S S' : Shape k n) (q : ℤ) (src : S'.V → List (k × S.V)) : Prop where
  shift_eq : S'.shift = S.shift
  subset : ∀ v, ∀ p ∈ src v, S'.set v ⊆ S.set p.2
  deg_eq : ∀ v, ∀ p ∈ src v, (S'.set v).Nonempty → S'.deg v = S.deg p.2 + q

/-- The map given by lists of sources. -/
def listMap (S S' : Shape k n) (src : S'.V → List (k × S.V))
    (hsub : ∀ v, ∀ p ∈ src v, S'.set v ⊆ S.set p.2) : S.families →ₗ[k] S'.families where
  toFun x := ⟨fun v => restrict (S'.set v) (lsum (src v) x.1), fun v _ => by
    change restrict (S'.set v) (lsum (src v) x.1) ∈ graphSpan (S'.set v)
    rw [map_lsum]
    exact lsum_mem fun p hp => restrict_mem_graphSpan (hsub v p hp) (apply_mem x p.2)⟩
  map_add' x y := by
    refine Subtype.ext (funext fun v => ?_)
    simp only [Submodule.coe_add, Pi.add_apply, ← map_add]
    congr 1
    induction src v with
    | nil => simp
    | cons p l ih => simp only [lsum_cons, ih, Pi.add_apply, smul_add]; abel
  map_smul' c x := by
    refine Subtype.ext (funext fun v => ?_)
    simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, ← map_smul]
    congr 1
    induction src v with
    | nil => simp
    | cons p l ih => simp only [lsum_cons, ih, Pi.smul_apply, smul_add, smul_comm p.1 c]

theorem listMap_apply {src : S'.V → List (k × S.V)}
    (hsub : ∀ v, ∀ p ∈ src v, S'.set v ⊆ S.set p.2) (x : S.families) {v : S'.V}
    {w : degreeEnd k n} (hw : w ∈ S'.set v) :
    (listMap S S' src hsub x).1 v w = lsum (src v) fun u => x.1 u w := by
  change restrict (S'.set v) (lsum (src v) x.1) w = _
  rw [restrict_of_mem hw]
  exact map_lsum (LinearMap.proj (R := k) (φ := fun _ : degreeEnd k n => MvPolynomial (Fin n) k) w)
      _ _

theorem listMap_listMap_apply {S'' : Shape k n} {src : S'.V → List (k × S.V)}
    {src' : S''.V → List (k × S'.V)} (hsub : ∀ v, ∀ p ∈ src v, S'.set v ⊆ S.set p.2)
    (hsub' : ∀ v, ∀ p ∈ src' v, S''.set v ⊆ S'.set p.2) (x : S.families) {v : S''.V}
    {w : degreeEnd k n} (hw : w ∈ S''.set v) :
    (listMap S' S'' src' hsub' (listMap S S' src hsub x)).1 v w =
      lsum (src' v) fun u => lsum (src u) fun u' => x.1 u' w := by
  rw [listMap_apply hsub' _ hw]
  exact lsum_congr fun p hp => listMap_apply hsub x (hsub' v p hp hw)

theorem listMap_mulEval {src : S'.V → List (k × S.V)}
    (hsub : ∀ v, ∀ p ∈ src v, S'.set v ⊆ S.set p.2)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    listMap S S' src hsub ∘ₗ S.mulEval t = S'.mulEval t ∘ₗ listMap S S' src hsub := by
  refine LinearMap.ext fun x => ?_
  refine families_ext fun v w hw => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, mulEval_apply, listMap_apply hsub _ hw]
  exact (map_lsum (LinearMap.mulLeft k (evalAt w t)) _ _).symm

theorem IsSource.mem_piece {q : ℤ} {src : S'.V → List (k × S.V)} (h : IsSource S S' q src)
    {a b : ℤ} {x : S.families} (hx : x ∈ S.piece a b) :
    listMap S S' src h.subset x ∈ S'.piece a (b + q) := by
  rw [Shape.mem_piece] at hx ⊢
  intro v
  refine ⟨fun _ => mem_homPiece.mpr fun w => ?_, fun hv => funext fun w => ?_⟩
  · by_cases hw : w ∈ S'.set v
    · rw [listMap_apply h.subset x hw, h.shift_eq]
      refine lsum_mem fun p _ => ?_
      by_cases hp : S.deg p.2 = b
      · exact mem_homPiece.mp ((hx p.2).1 hp) w
      · rw [(hx p.2).2 hp]; exact zero_mem _
    · rw [apply_eq_zero_of_notMem _ hw]; exact zero_mem _
  · by_cases hw : w ∈ S'.set v
    · rw [listMap_apply h.subset x hw, Pi.zero_apply]
      refine (Submodule.mem_bot k).mp (lsum_mem fun p hp => (Submodule.mem_bot k).mpr ?_)
      rw [(hx p.2).2 fun e => hv (by rw [h.deg_eq v p hp ⟨w, hw⟩, e]), Pi.zero_apply]
    · rw [apply_eq_zero_of_notMem _ hw, Pi.zero_apply]

end Shape

variable (k n)

/-- A shape with a differential given by lists of sources, squaring to zero. -/
structure Diagram extends Shape k n where
  /-- The sources of the differential. -/
  src : V → List (k × V)
  isSource : Shape.IsSource toShape toShape 1 src
  src_sq : ∀ v, (set v).Nonempty → ∀ y : V → MvPolynomial (Fin n) k,
    lsum (src v) (fun u => lsum (src u) y) = 0

variable {k n}

namespace Diagram

/-- The complex of bimodules of a diagram: a variable acts on the left by multiplication and on
the right, on the graph of `w`, by multiplication with its image under `w`. -/
def complex (D : Diagram k n) : BimoduleComplex k n where
  carrier := D.families
  xl i := D.mulEval (X i ⊗ₜ 1)
  xr i := D.mulEval (1 ⊗ₜ X i)
  xl_comm _ _ := D.mulEval_comm _ _
  xr_comm _ _ := D.mulEval_comm _ _
  xl_xr_comm _ _ := D.mulEval_comm _ _
  piece := D.piece
  isInternal := D.isInternal_piece
  xl_mem i a b x hx := by
    rw [Shape.mem_piece] at hx ⊢
    refine fun v => ⟨fun hv => mem_homPiece.mpr fun w => ?_, fun hv => funext fun w => ?_⟩
    · rw [Shape.mulEval_apply, evalAt_tmul, map_one, mul_one,
        show a + 2 + D.shift = a + D.shift + 2 by ring]
      exact X_mul_mem_polyPiece k n i _ _ (mem_homPiece.mp ((hx v).1 hv) w)
    · rw [Shape.mulEval_apply, (hx v).2 hv, Pi.zero_apply, mul_zero]
  xr_mem i a b x hx := by
    rw [Shape.mem_piece] at hx ⊢
    refine fun v => ⟨fun hv => mem_homPiece.mpr fun w => ?_, fun hv => funext fun w => ?_⟩
    · rw [Shape.mulEval_apply, evalAt_tmul, one_mul,
        show a + 2 + D.shift = 2 + (a + D.shift) by ring]
      exact mul_mem_polyPiece k n _ _ _ _ (w.2 _ _ (X_mem_polyPiece k n i))
        (mem_homPiece.mp ((hx v).1 hv) w)
    · rw [Shape.mulEval_apply, (hx v).2 hv, Pi.zero_apply, mul_zero]
  d := Shape.listMap D.toShape D.toShape D.src D.isSource.subset
  d_xl _ := Shape.listMap_mulEval _ _
  d_xr _ := Shape.listMap_mulEval _ _
  d_mem _ _ _ hx := D.isSource.mem_piece hx
  d_comp_d := by
    refine LinearMap.ext fun x => ?_
    refine Shape.families_ext fun v w hw => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply,
      Shape.listMap_listMap_apply D.isSource.subset D.isSource.subset x hw]
    exact D.src_sq v ⟨w, hw⟩ _

variable {D D' : Diagram k n}

theorem isBimodHom_listMap {q : ℤ} {src : D'.V → List (k × D.V)}
    (h : Shape.IsSource D.toShape D'.toShape q src) :
    BimoduleComplex.IsBimodHom D.complex D'.complex 0 q
      (Shape.listMap D.toShape D'.toShape src h.subset) where
  xl i x := LinearMap.congr_fun (Shape.listMap_mulEval h.subset (X i ⊗ₜ[k] 1)) x
  xr i x := LinearMap.congr_fun (Shape.listMap_mulEval h.subset (1 ⊗ₜ[k] X i)) x
  mem p r x hx := by rw [add_zero]; exact h.mem_piece hx

/-- A homotopy equivalence of the complexes of two diagrams from maps given by lists of sources
that satisfy the identities for scalar families. -/
def htpyData {f : D'.V → List (k × D.V)} {g : D.V → List (k × D'.V)}
    {h : D.V → List (k × D.V)} (hf : Shape.IsSource D.toShape D'.toShape 0 f)
    (hg : Shape.IsSource D'.toShape D.toShape 0 g)
    (hh : Shape.IsSource D.toShape D.toShape (-1) h)
    (f_d : ∀ v, (D'.set v).Nonempty → ∀ y : D.V → MvPolynomial (Fin n) k,
      lsum (f v) (fun u => lsum (D.src u) y) = lsum (D'.src v) fun u => lsum (f u) y)
    (g_d : ∀ v, (D.set v).Nonempty → ∀ y : D'.V → MvPolynomial (Fin n) k,
      lsum (g v) (fun u => lsum (D'.src u) y) = lsum (D.src v) fun u => lsum (g u) y)
    (gf : ∀ v, (D.set v).Nonempty → ∀ y : D.V → MvPolynomial (Fin n) k,
      lsum (g v) (fun u => lsum (f u) y) - y v =
        lsum (D.src v) (fun u => lsum (h u) y) + lsum (h v) fun u => lsum (D.src u) y)
    (fg : ∀ v, (D'.set v).Nonempty → ∀ y : D'.V → MvPolynomial (Fin n) k,
      lsum (f v) (fun u => lsum (g u) y) = y v) :
    BimoduleComplex.HtpyData D.complex D'.complex where
  f := Shape.listMap D.toShape D'.toShape f hf.subset
  g := Shape.listMap D'.toShape D.toShape g hg.subset
  h := Shape.listMap D.toShape D.toShape h hh.subset
  h' := 0
  hf := isBimodHom_listMap hf
  hg := isBimodHom_listMap hg
  hh := isBimodHom_listMap hh
  hh' := BimoduleComplex.IsBimodHom.zero _ _ _ _
  f_d x := Shape.families_ext fun v w hw => by
    exact (Shape.listMap_listMap_apply D.isSource.subset hf.subset x hw).trans
      ((f_d v ⟨w, hw⟩ _).trans
        (Shape.listMap_listMap_apply hf.subset D'.isSource.subset x hw).symm)
  g_d x := Shape.families_ext fun v w hw => by
    exact (Shape.listMap_listMap_apply D'.isSource.subset hg.subset x hw).trans
      ((g_d v ⟨w, hw⟩ _).trans
        (Shape.listMap_listMap_apply hg.subset D.isSource.subset x hw).symm)
  gf x := Shape.families_ext fun v w hw => by
    exact (congrArg (· - x.1 v w) (Shape.listMap_listMap_apply hf.subset hg.subset x hw)).trans
      ((gf v ⟨w, hw⟩ fun u => x.1 u w).trans
        (congrArg₂ (· + ·) (Shape.listMap_listMap_apply hh.subset D.isSource.subset x hw)
          (Shape.listMap_listMap_apply D.isSource.subset hh.subset x hw)).symm)
  fg x := by
    simp only [LinearMap.zero_apply, map_zero, add_zero, sub_eq_zero]
    exact Shape.families_ext fun v w hw =>
      (Shape.listMap_listMap_apply hg.subset hf.subset x hw).trans (fg v ⟨w, hw⟩ _)

end Diagram

end Soergel.GraphBimodule
