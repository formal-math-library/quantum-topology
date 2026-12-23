/-
Cocycles on the paths of a space and the colourings that they give on a triangulation.
-/
import Canon.Lemmas.SpineCalculus.Derived.LinkCurves
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners
import Canon.RelativeModular.Spherical.ClassPullback
import Canon.RelativeModular.Spherical.HTriangulation
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Path cocycles

A path cocycle is an additive, homotopy invariant function on the paths of a space. Its values on
loops are a first cohomology class; every class arises in this way, from two cocycles only if they
differ by the coboundary of a function of the points. Evaluated on the straight paths along the
edges of an H-triangulation a cocycle is a colouring, and the colourings that represent a class
`φ` are those of the cocycles with class `φ`. Cocycles do not refer to a triangulation, so one
cocycle colours all triangulations at once.

## Main results

* `SpineCalculus.PathCocycle.exists_toClass_eq`: every class has a cocycle.
* `SpineCalculus.PathCocycle.exists_eq_gauge`: cocycles of one class differ by a coboundary.
* `SpineCalculus.cocycleColouring_represents`, `SpineCalculus.exists_cocycleColouring_eq`: the
  colourings representing a class are those of its cocycles.
-/

open TuraevViro QuantumHyperbolic

namespace SpineCalculus

/-- An additive, homotopy invariant function on the paths of a space. -/
structure PathCocycle (M : Type*) [TopologicalSpace M] (G : Type*) [AddCommGroup G] where
  /-- The value on a path. -/
  toFun : ∀ {x y : M}, Path x y → G
  /-- Homotopic paths have the same value. -/
  homotopic : ∀ {x y : M} {γ γ' : Path x y}, γ.Homotopic γ' → toFun γ = toFun γ'
  /-- The values add up along a concatenation. -/
  trans : ∀ {x y z : M} (γ : Path x y) (γ' : Path y z), toFun (γ.trans γ') = toFun γ + toFun γ'

/-- Two classes with the same values on all loops are equal. -/
theorem firstCohomologyClass_ext {M : Type*} [TopologicalSpace M] {G : Type*} [AddCommGroup G]
    {φ φ' : FirstCohomologyClass M G} (h : ∀ {x : M} (γ : Path x x), φ.toFun γ = φ'.toFun γ) :
    φ = φ' := by
  cases φ
  cases φ'
  congr 1
  funext x γ
  exact h γ

namespace PathCocycle

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {G : Type*} [AddCommGroup G]
  (ψ : PathCocycle M G) {x y z : M}

/-- Cocycles with the same values are equal. -/
@[ext]
theorem ext {ψ ψ' : PathCocycle M G} (h : ∀ {x y : M} (γ : Path x y), ψ.toFun γ = ψ'.toFun γ) :
    ψ = ψ' := by
  cases ψ
  cases ψ'
  congr 1
  funext x y γ
  exact h γ

/-- Paths with the same points have the same value, whatever the names of their ends. -/
theorem apply_congr {x' y' : M} (γ : Path x y) (γ' : Path x' y') (h : ∀ t, γ t = γ' t) :
    ψ.toFun γ = ψ.toFun γ' := by
  obtain rfl : x = x' := by rw [← γ.source, ← γ'.source, h]
  obtain rfl : y = y' := by rw [← γ.target, ← γ'.target, h]
  rw [Path.ext (funext h)]

/-- The constant path has the value zero. -/
theorem apply_refl (x : M) : ψ.toFun (Path.refl x) = 0 := by
  have h := ψ.trans (Path.refl x) (Path.refl x)
  rwa [Path.refl_trans_refl, left_eq_add] at h

/-- The reversed path has the opposite value. -/
theorem apply_symm (γ : Path x y) : ψ.toFun γ.symm = -ψ.toFun γ := by
  have h := ψ.homotopic (γ := Path.refl x) (γ' := γ.trans γ.symm)
    ⟨Path.Homotopy.reflTransSymm γ⟩
  rw [ψ.trans, ψ.apply_refl] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The class of a cocycle: its values on the loops. -/
def toClass : FirstCohomologyClass M G where
  toFun γ := ψ.toFun γ
  homotopic h := ψ.homotopic h
  trans γ γ' := ψ.trans γ γ'
  conj p γ := by
    rw [ψ.trans, ψ.trans, ψ.apply_symm]
    abel

/-- The values of the class of a cocycle. -/
@[simp]
theorem toClass_toFun (γ : Path x x) : ψ.toClass.toFun γ = ψ.toFun γ :=
  rfl

/-- The cocycle changed by the coboundary of a function of the points. -/
def gauge (c : M → G) : PathCocycle M G where
  toFun {x y} γ := ψ.toFun γ + (c y - c x)
  homotopic h := by rw [ψ.homotopic h]
  trans γ γ' := by rw [ψ.trans]; abel

/-- The values of the changed cocycle. -/
@[simp]
theorem gauge_toFun (c : M → G) (γ : Path x y) :
    (ψ.gauge c).toFun γ = ψ.toFun γ + (c y - c x) :=
  rfl

/-- Two changes are one change by the sum. -/
theorem gauge_gauge (c c' : M → G) : (ψ.gauge c).gauge c' = ψ.gauge (c + c') := by
  ext x y γ
  simp only [gauge_toFun, Pi.add_apply]
  abel

/-- A coboundary does not change the class. -/
@[simp]
theorem toClass_gauge (c : M → G) : (ψ.gauge c).toClass = ψ.toClass :=
  firstCohomologyClass_ext fun γ => by simp

/-- The cocycle pulled back along a continuous map. -/
def comap (f : C(M', M)) : PathCocycle M' G where
  toFun γ := ψ.toFun (γ.map f.continuous)
  homotopic h := ψ.homotopic (h.map f)
  trans γ γ' := by rw [Path.map_trans, ψ.trans]

/-- The values of the pulled back cocycle. -/
@[simp]
theorem comap_toFun (f : C(M', M)) {x y : M'} (γ : Path x y) :
    (ψ.comap f).toFun γ = ψ.toFun (γ.map f.continuous) :=
  rfl

/-- Every class is the class of a cocycle. -/
theorem exists_toClass_eq (φ : FirstCohomologyClass M G) :
    ∃ ψ : PathCocycle M G, ψ.toClass = φ := by
  classical
  let base : M → M := fun x => ((ZerothHomotopy.mk x : ZerothHomotopy M)).out
  have hbase : ∀ x, Joined (base x) x := fun x => Quotient.mk_out (s := pathSetoid M) x
  have hsame : ∀ {x y}, Path x y → base x = base y := fun γ =>
    congrArg Quotient.out (ZerothHomotopy.sound γ)
  -- the value of a path between points with a common base point
  let val : ∀ {x y : M}, Path x y → ∀ (h : base x = base y), G := fun {x y} γ h =>
    φ.toFun ((((hbase x).somePath.cast rfl rfl).trans γ).trans
      ((hbase y).somePath.symm.cast rfl h))
  refine ⟨{
    toFun := fun γ => val γ (hsame γ)
    homotopic := fun {x y γ γ'} h => φ.homotopic
      (((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _))
    trans := fun {x y z} γ γ' => ?_ }, firstCohomologyClass_ext fun {x} γ => ?_⟩
  · -- the path back to the base point and forward again is null-homotopic
    have key : ∀ (o o' o'' : M) (ho : o = o') (ho' : o' = o'') (p : Path o x) (q : Path o' y)
        (r : Path o'' z), φ.toFun ((p.trans (γ.trans γ')).trans (r.symm.cast rfl (ho.trans ho'))) =
          φ.toFun ((p.trans γ).trans (q.symm.cast rfl ho)) +
            φ.toFun ((q.trans γ').trans (r.symm.cast rfl ho')) := by
      intro o o' o'' ho ho' p q r
      subst ho' ho
      simp only [Path.cast_rfl_rfl]
      rw [← φ.trans]
      refine φ.homotopic (Path.Homotopic.Quotient.eq.1 ?_)
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      congr 2
      rw [← Path.Homotopic.Quotient.trans_assoc]
      simp
    exact key _ _ _ (hsame γ) (hsame γ') _ _ _
  · have key : ∀ (o : M) (p : Path o x), φ.toFun ((p.trans γ).trans p.symm) = φ.toFun γ := by
      intro o p
      simpa using φ.conj p.symm γ
    exact key _ _

/-- Cocycles of one class differ by the coboundary of a function of the points. -/
theorem exists_eq_gauge {ψ ψ' : PathCocycle M G} (h : ψ.toClass = ψ'.toClass) :
    ∃ c : M → G, ψ' = ψ.gauge c := by
  classical
  let base : M → M := fun x => ((ZerothHomotopy.mk x : ZerothHomotopy M)).out
  have hbase : ∀ x, Joined (base x) x := fun x => Quotient.mk_out (s := pathSetoid M) x
  refine ⟨fun x => ψ'.toFun (hbase x).somePath - ψ.toFun (hbase x).somePath, ?_⟩
  ext x y γ
  have hxy : base x = base y := congrArg Quotient.out (ZerothHomotopy.sound γ)
  let l : Path (base x) (base x) :=
    ((hbase x).somePath.trans γ).trans ((hbase y).somePath.symm.cast rfl hxy)
  have hl : ψ.toFun l = ψ'.toFun l := by
    simpa using congrArg (fun φ => FirstCohomologyClass.toFun φ l) h
  have he : ∀ χ : PathCocycle M G, χ.toFun l =
      χ.toFun (hbase x).somePath + χ.toFun γ - χ.toFun (hbase y).somePath := fun χ => by
    rw [χ.trans, χ.trans, χ.apply_congr (((hbase y).somePath.symm).cast rfl hxy)
      (hbase y).somePath.symm fun _ => rfl, χ.apply_symm, sub_eq_add_neg]
  rw [he, he] at hl
  rw [gauge_toFun]
  linear_combination (norm := abel) -hl

end PathCocycle

section Triangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (hT : ∀ t a, ¬T.ideal t a)

/-- A path with the barycentric coordinates of an edge runs along the path of that edge. -/
theorem apply_eq_edgePath {t : T.Tet} {a b : Fin 4} {x y : M} {γ : Path x y}
    (h : ∀ s : unitInterval, ∃ p : TuraevViro.truncatedTetrahedron (T.ideal t),
      (p : Fin 4 → ℝ) = (1 - (s : ℝ)) • Pi.single a 1 + (s : ℝ) • Pi.single b 1 ∧
        T.tetrahedronMap t p = γ s) (s : unitInterval) :
    γ s = edgePath T hT t a b s := by
  obtain ⟨p, hp, hγ⟩ := h s
  rw [← hγ]
  exact congrArg _ (Subtype.ext hp)

/-- The path from a vertex to a third is homotopic to the paths through a second one. -/
theorem edgePath_homotopic_trans (t : T.Tet) (a b c : Fin 4) :
    (edgePath T hT t a c).Homotopic ((edgePath T hT t a b).trans (edgePath T hT t b c)) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  let seg (a b : Fin 4) : Path (⟨_, single_mem_stdSimplex ℝ a⟩ : stdSimplex ℝ (Fin 4))
      ⟨_, single_mem_stdSimplex ℝ b⟩ :=
    { toFun := fun s => ⟨segmentPoint hT t a b s, (segmentPoint hT t a b s).2.1⟩
      continuous_toFun := by unfold segmentPoint; fun_prop
      source' := Subtype.ext (funext fun i => by simp [segmentPoint])
      target' := Subtype.ext (funext fun i => by simp [segmentPoint]) }
  have h := (SimplyConnectedSpace.paths_homotopic (seg a c) ((seg a b).trans (seg b c))).map
    ⟨_, QuantumHyperbolic.continuous_point T hT t⟩
  simp only [ContinuousMap.coe_mk, Path.map_trans] at h
  exact h

end Triangulation

section Colouring

variable {M : Type*} [TopologicalSpace M] {L : Set M} {G : Type*} [AddCommGroup G]

/-- Colourings with the same values are equal. -/
theorem colouring_ext {H : HTriangulation M L} {Φ Φ' : H.Colouring G}
    (h : ∀ t a b, Φ.value t a b = Φ'.value t a b) : Φ = Φ' := by
  cases Φ
  cases Φ'
  congr 1
  funext t a b
  exact h t a b

/-- The colouring of an H-triangulation given by a cocycle: its values on the straight paths
along the edges. -/
noncomputable def cocycleColouring (H : HTriangulation M L) (ψ : PathCocycle M G) :
    H.Colouring G where
  value t a b := ψ.toFun (edgePath H.tri H.quasiRegular.1 t a b)
  value_perm f _ _ ha hb := ψ.apply_congr _ _ (edgePath_perm H.quasiRegular.1 f ha hb)
  value_add t a b c :=
    (ψ.homotopic (edgePath_homotopic_trans H.tri H.quasiRegular.1 t a b c)).trans (ψ.trans _ _)

/-- The colouring of a changed cocycle. -/
theorem cocycleColouring_gauge_value (H : HTriangulation M L) (ψ : PathCocycle M G) (c : M → G)
    (t : H.tri.Tet) (a b : Fin 4) :
    (cocycleColouring H (ψ.gauge c)).value t a b = (cocycleColouring H ψ).value t a b +
      (c (corner H.tri H.quasiRegular.1 t b) - c (corner H.tri H.quasiRegular.1 t a)) :=
  rfl

/-- The colouring of a cocycle represents its class. -/
theorem cocycleColouring_represents (H : HTriangulation M L) {ψ : PathCocycle M G}
    {φ : FirstCohomologyClass M G} (h : ψ.toClass = φ) :
    (cocycleColouring H ψ).Represents φ :=
  ⟨ψ.toFun, fun _ _ hγ => ψ.homotopic hγ, ψ.trans, fun _ => by rw [← h]; rfl,
    fun _ _ _ _ _ γ hγ => ψ.apply_congr γ _ (apply_eq_edgePath H.tri H.quasiRegular.1 hγ)⟩

/-- A colouring that represents a class comes from a cocycle of that class. -/
theorem exists_cocycleColouring_eq {H : HTriangulation M L} {Φ : H.Colouring G}
    {φ : FirstCohomologyClass M G} (h : Φ.Represents φ) :
    ∃ ψ : PathCocycle M G, ψ.toClass = φ ∧ cocycleColouring H ψ = Φ := by
  obtain ⟨f, hh, ht, hl, he⟩ := h
  exact ⟨⟨f, fun h => hh _ _ h, ht⟩, firstCohomologyClass_ext fun γ => hl γ,
    colouring_ext fun t a b => he t a b _ fun s => ⟨_, rfl, rfl⟩⟩

/-- A colouring that represents the class of a cocycle is the colouring of that cocycle changed by
a coboundary. -/
theorem exists_gauge_cocycleColouring_eq {H : HTriangulation M L} {Φ : H.Colouring G}
    {ψ : PathCocycle M G} (h : Φ.Represents ψ.toClass) :
    ∃ c : M → G, cocycleColouring H (ψ.gauge c) = Φ := by
  obtain ⟨ψ', hψ', rfl⟩ := exists_cocycleColouring_eq h
  obtain ⟨c, rfl⟩ := PathCocycle.exists_eq_gauge hψ'.symm
  exact ⟨c, rfl⟩

end Colouring

end SpineCalculus
