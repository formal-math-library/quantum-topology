/-
First singular cohomology of a path-connected space and homomorphisms on its fundamental group.
-/
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Singular one-cocycles and the fundamental group

Let `X` be a topological space and `A` an abelian group.  A singular `1`-cochain of `X` with
values in `A` is a function on the singular `1`-simplices of `X`, that is, on the `1`-simplices
of Mathlib's singular simplicial set `TopCat.toSSet.obj (TopCat.of X)`.  It is a cocycle when
its alternating sum over the faces of every singular `2`-simplex vanishes, and a coboundary
when it is the difference of the values of a function on points at the two ends.

A cocycle takes the same value on homotopic paths, is additive on concatenation and vanishes on
constant paths, so it restricts to a homomorphism on the fundamental group.  For a
path-connected space this restriction identifies cocycles modulo coboundaries with
homomorphisms from the fundamental group to `A`.  The proof only uses singular simplices that
are affine in a parameter domain; no subdivision is needed.

## Main definitions and results

* `SingularCochain.oneCocycles X A`, `SingularCochain.oneCoboundaries X A`: subgroups of the
  group of functions on singular `1`-simplices.
* `SingularCochain.loopHom x φ`: the homomorphism on the fundamental group at `x` given by a
  cocycle `φ`.
* `SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero`: a cocycle vanishing on loops is a
  coboundary.
* `SingularCochain.loopHom_homCochain`: every homomorphism comes from a cocycle.
* `SingularCochain.firstCohomologyEquivHom A x`: the resulting isomorphism.
-/

open CategoryTheory Simplicial Opposite SingularSimplex

universe u

namespace SingularCochain

variable (X : Type u) [TopologicalSpace X] (A : Type*) [AddCommGroup A]

/-- The alternating sum `a - b + c` is additive. -/
theorem alternating_add {A : Type*} [AddCommGroup A] {a b c a' b' c' : A}
    (h : a - b + c = 0) (h' : a' - b' + c' = 0) : a + a' - (b + b') + (c + c') = 0 := by
  rw [show a + a' - (b + b') + (c + c') = a - b + c + (a' - b' + c') by abel, h, h', add_zero]

/-- The alternating sum `a - b + c` commutes with negation. -/
theorem alternating_neg {A : Type*} [AddCommGroup A] {a b c : A}
    (h : a - b + c = 0) : -a - -b + -c = 0 := by
  rw [show -a - -b + -c = -(a - b + c) by abel, h, neg_zero]

/-- The group of singular `1`-cocycles of `X` with values in `A`: the functions `φ` on singular
`1`-simplices whose alternating sum over the three faces of every singular `2`-simplex
vanishes. -/
def oneCocycles : AddSubgroup ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A) where
  carrier := {φ | ∀ s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌,
    φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) - φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) +
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 s) = 0}
  zero_mem' := fun s => by simp
  add_mem' := fun {φ ψ} hφ hψ s => alternating_add (hφ s) (hψ s)
  neg_mem' := fun {φ} hφ s => alternating_neg (hφ s)

/-- The group of singular `1`-coboundaries of `X` with values in `A`: the functions on singular
`1`-simplices of the form `e ↦ ψ (end of e) - ψ (start of e)` for a function `ψ` on singular
`0`-simplices. -/
def oneCoboundaries : AddSubgroup ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A) where
  carrier := {φ | ∃ ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ → A, ∀ e,
    φ e = ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 e) - ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 e)}
  zero_mem' := ⟨0, fun e => by simp⟩
  add_mem' := by
    rintro φ φ' ⟨ψ, hψ⟩ ⟨ψ', hψ'⟩
    refine ⟨ψ + ψ', fun e => ?_⟩
    simp only [Pi.add_apply, hψ e, hψ' e]
    abel
  neg_mem' := by
    rintro φ ⟨ψ, hψ⟩
    refine ⟨-ψ, fun e => ?_⟩
    simp only [Pi.neg_apply, hψ e]
    abel

variable {X A}

theorem mem_oneCocycles {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A} :
    φ ∈ oneCocycles X A ↔ ∀ s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌,
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) - φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) +
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 s) = 0 :=
  Iff.rfl

theorem mem_oneCoboundaries {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A} :
    φ ∈ oneCoboundaries X A ↔ ∃ ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ → A, ∀ e,
      φ e = ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 e) -
        ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 e) :=
  Iff.rfl

/-- The retraction of the real line onto the unit interval, as a continuous map. -/
noncomputable def clampI : C(ℝ, unitInterval) :=
  ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

/-- The retraction onto the unit interval fixes its points. -/
theorem clampI_coe (t : unitInterval) : clampI (t : ℝ) = t := Set.projIcc_val zero_le_one t

/-- The retraction onto the unit interval fixes `0`. -/
theorem clampI_zero : clampI 0 = 0 := Set.projIcc_left zero_le_one

/-- The retraction onto the unit interval fixes `1`. -/
theorem clampI_one : clampI 1 = 1 := Set.projIcc_right zero_le_one

section Cocycle

variable {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A} (hφ : φ ∈ oneCocycles X A)
include hφ

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- A cocycle is additive along the edges of a triangle read through a continuous map. -/
theorem map_seg_add (g : C(E, X)) (P₀ P₁ P₂ : E) :
    φ (seg g P₀ P₂) = φ (seg g P₀ P₁) + φ (seg g P₁ P₂) := by
  have h := hφ (tri g P₀ P₁ P₂)
  rw [δ_zero_tri, δ_one_tri, δ_two_tri] at h
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- A cocycle vanishes on degenerate segments. -/
theorem map_seg_self (g : C(E, X)) (P : E) : φ (seg g P P) = 0 := by
  have h := map_seg_add hφ g P P P
  exact left_eq_add.mp h

/-- A cocycle vanishes on constant paths. -/
theorem map_ofPath_refl (a : X) : φ (ofPath (Path.refl a)) = 0 := by
  rw [← seg_eq_ofPath (Path.refl a).extend (0 : ℝ) 0 (Path.refl a) (fun t => by simp)]
  exact map_seg_self hφ _ _

/-- A cocycle is additive on concatenation of paths. -/
theorem map_ofPath_trans {a b c : X} (γ₁ : Path a b) (γ₂ : Path b c) :
    φ (ofPath (γ₁.trans γ₂)) = φ (ofPath γ₁) + φ (ofPath γ₂) := by
  have h := map_seg_add hφ (γ₁.trans γ₂).extend (0 : ℝ) (1 / 2) 1
  rw [seg_eq_ofPath (γ₁.trans γ₂).extend (0 : ℝ) (1 / 2) γ₁, 
    seg_eq_ofPath (γ₁.trans γ₂).extend (1 / 2 : ℝ) 1 γ₂] at h
  · exact h
  · intro t
    have ht := t.2
    rw [Path.extend_trans_of_half_le _ _ (by simp only [smul_eq_mul]; nlinarith [ht.1, ht.2]),
      ← Path.extend_apply γ₂ ht]
    congr 1
    simp only [smul_eq_mul]
    ring
  · intro t
    have ht := t.2
    rw [Path.extend_trans_of_le_half _ _ (by simp only [smul_eq_mul]; nlinarith [ht.1, ht.2]),
      ← Path.extend_apply γ₁ ht]
    congr 1
    simp only [smul_eq_mul]
    ring

/-- A cocycle takes the same value on homotopic paths. -/
theorem map_ofPath_eq_of_homotopic {a b : X} {γ γ' : Path a b} (h : γ.Homotopic γ') :
    φ (ofPath γ) = φ (ofPath γ') := by
  obtain ⟨F⟩ := h
  let G : C(ℝ × ℝ, X) := F.toContinuousMap.comp (clampI.prodMap clampI)
  have hG : ∀ p : ℝ × ℝ, G p = F (clampI p.1, clampI p.2) := fun p => rfl
  have h1 : seg G (0, 0) (0, 1) = ofPath γ := seg_eq_ofPath G _ _ γ fun t => by
    have key : (1 - (t : ℝ)) • ((0 : ℝ), (0 : ℝ)) + (t : ℝ) • ((0 : ℝ), (1 : ℝ)) = (0, (t : ℝ)) := by
      ext <;> simp
    rw [key, hG, clampI_zero, clampI_coe]
    exact F.apply_zero t
  have h2 : seg G (1, 0) (1, 1) = ofPath γ' := seg_eq_ofPath G _ _ γ' fun t => by
    have key : (1 - (t : ℝ)) • ((1 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (1 : ℝ)) = (1, (t : ℝ)) := by
      ext <;> simp
    rw [key, hG, clampI_one, clampI_coe]
    exact F.apply_one t
  have h3 : seg G (0, 0) (1, 0) = ofPath (Path.refl a) :=
    seg_eq_ofPath G _ _ (Path.refl a) fun t => by
      have key : (1 - (t : ℝ)) • ((0 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (0 : ℝ)) =
          ((t : ℝ), 0) := by
        ext <;> simp
      rw [key, hG, clampI_zero, clampI_coe]
      exact F.source t
  have h4 : seg G (0, 1) (1, 1) = ofPath (Path.refl b) :=
    seg_eq_ofPath G _ _ (Path.refl b) fun t => by
      have key : (1 - (t : ℝ)) • ((0 : ℝ), (1 : ℝ)) + (t : ℝ) • ((1 : ℝ), (1 : ℝ)) =
          ((t : ℝ), 1) := by
        ext <;> simp
      rw [key, hG, clampI_one, clampI_coe]
      exact F.target t
  have e1 := map_seg_add hφ G (0, 0) (0, 1) (1, 1)
  have e2 := map_seg_add hφ G (0, 0) (1, 0) (1, 1)
  rw [h1, h4, map_ofPath_refl hφ, add_zero] at e1
  rw [h3, h2, map_ofPath_refl hφ, zero_add] at e2
  rw [← e1, e2]

/-- A cocycle changes sign when a path is reversed. -/
theorem map_ofPath_symm {a b : X} (γ : Path a b) : φ (ofPath γ.symm) = -φ (ofPath γ) := by
  have h := map_ofPath_trans hφ γ γ.symm
  rw [map_ofPath_eq_of_homotopic hφ ⟨(Path.Homotopy.reflTransSymm γ).symm⟩,
    map_ofPath_refl hφ] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end Cocycle



section LoopHom

/-- The value of a `1`-cocycle on the homotopy class of a path. -/
noncomputable def pathValue (φ : oneCocycles X A) {a b : X} (p : Path.Homotopic.Quotient a b) : A :=
  Quotient.lift (s := Path.Homotopic.setoid a b) (fun γ : Path a b => φ.1 (ofPath γ))
    (fun _ _ h => map_ofPath_eq_of_homotopic φ.2 h) p

/-- The value of a cocycle on the class of a path is its value on the simplex of the path. -/
theorem pathValue_mk (φ : oneCocycles X A) {a b : X} (γ : Path a b) :
    pathValue φ (Path.Homotopic.Quotient.mk γ) = φ.1 (ofPath γ) := rfl

/-- The value of a cocycle on classes of paths is additive on concatenation. -/
theorem pathValue_trans (φ : oneCocycles X A) {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) :
    pathValue φ (p.trans q) = pathValue φ p + pathValue φ q := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ₁ => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk γ₂ => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, pathValue_mk, pathValue_mk, pathValue_mk]
  exact map_ofPath_trans φ.2 γ₁ γ₂

/-- The value of a cocycle on the class of a constant path is zero. -/
theorem pathValue_refl (φ : oneCocycles X A) (a : X) :
    pathValue φ (Path.Homotopic.Quotient.refl a) = 0 :=
  map_ofPath_refl φ.2 a

/-- The value of a cocycle on classes of paths changes sign under reversal. -/
theorem pathValue_symm (φ : oneCocycles X A) {a b : X} (p : Path.Homotopic.Quotient a b) :
    pathValue φ p.symm = -pathValue φ p := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, pathValue_mk, pathValue_mk]
  exact map_ofPath_symm φ.2 γ

/-- The homomorphism from the fundamental group at `x` to `A` given by a singular `1`-cocycle:
the class of a loop goes to the value of the cocycle on the singular simplex of the loop. -/
noncomputable def loopHom (x : X) (φ : oneCocycles X A) :
    Additive (FundamentalGroup X x) →+ A where
  toFun p := pathValue φ (FundamentalGroup.toPath p.toMul)
  map_zero' := pathValue_refl φ x
  map_add' p q := by
    change pathValue φ (FundamentalGroup.toPath (p.toMul * q.toMul)) = _
    rw [FundamentalGroup.mul_def, add_comm]
    exact pathValue_trans φ _ _

/-- The homomorphism of a cocycle evaluated on the class of a loop. -/
theorem loopHom_apply (x : X) (φ : oneCocycles X A) (γ : Path x x) :
    loopHom x φ (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      φ.1 (ofPath γ) := rfl

/-- The value on a class of paths is additive in the cocycle. -/
theorem pathValue_add (φ ψ : oneCocycles X A) {a b : X} (p : Path.Homotopic.Quotient a b) :
    pathValue (φ + ψ) p = pathValue φ p + pathValue ψ p := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rfl

/-- The zero cocycle has value zero on every class of paths. -/
theorem pathValue_zero {a b : X} (p : Path.Homotopic.Quotient a b) :
    pathValue (0 : oneCocycles X A) p = 0 := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rfl

variable (A) in
/-- Restriction of singular `1`-cocycles to loops at `x`, as a homomorphism from the group of
cocycles to the group of homomorphisms from the fundamental group to `A`. -/
noncomputable def loopHomAddHom (x : X) :
    oneCocycles X A →+ (Additive (FundamentalGroup X x) →+ A) where
  toFun φ := loopHom x φ
  map_zero' := AddMonoidHom.ext fun _ => pathValue_zero _
  map_add' φ ψ := AddMonoidHom.ext fun _ => pathValue_add φ ψ _

end LoopHom



section Kernel

/-- The homomorphism of a coboundary is zero: a coboundary vanishes on loops. -/
theorem loopHom_eq_zero_of_mem_oneCoboundaries (x : X) (φ : oneCocycles X A)
    (h : φ.1 ∈ oneCoboundaries X A) : loopHom x φ = 0 := by
  obtain ⟨ψ, hψ⟩ := h
  refine AddMonoidHom.ext fun p => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p.toMul)
  change pathValue φ (FundamentalGroup.toPath p.toMul) = 0
  rw [← hγ, pathValue_mk, hψ, δ_zero_ofPath, δ_one_ofPath, sub_self]

/-- On a path-connected space, a cocycle that vanishes on the loops at one point is a
coboundary. -/
theorem mem_oneCoboundaries_of_loopHom_eq_zero [PathConnectedSpace X] (x : X)
    (φ : oneCocycles X A) (h : loopHom x φ = 0) : φ.1 ∈ oneCoboundaries X A := by
  let p : ∀ y : X, Path x y := fun y => PathConnectedSpace.somePath x y
  let ψ' : X → A := fun y => φ.1 (ofPath (p y))
  have key : ∀ {a b : X} (γ : Path a b), φ.1 (ofPath γ) = ψ' b - ψ' a := by
    intro a b γ
    have h0 : φ.1 (ofPath (((p a).trans γ).trans (p b).symm)) = 0 := by
      rw [← loopHom_apply, h]
      rfl
    rw [map_ofPath_trans φ.2, map_ofPath_trans φ.2, map_ofPath_symm φ.2] at h0
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h0]
    abel
  refine ⟨fun v => ψ' (toMap v default), fun e => ?_⟩
  obtain ⟨a, b, γ, rfl⟩ : ∃ (a b : X) (γ : Path a b), ofPath γ = e :=
    ⟨_, _, edgePath e, ofPath_edgePath e⟩
  rw [δ_zero_ofPath, δ_one_ofPath, key]
  simp [vertexAt]

end Kernel



section StdEdge

/-- The straight path in the standard `2`-simplex from the vertex `i` to the vertex `j`. -/
noncomputable def stdEdge (i j : Fin 3) :
    Path (stdSimplex.vertex (S := ℝ) i) (stdSimplex.vertex (S := ℝ) j) where
  toFun t := stdSimplex.map ![i, j] (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun :=
    (stdSimplex.continuous_map _).comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]
    exact stdSimplex.map_vertex ![i, j] 0
  target' := by
    rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]
    exact stdSimplex.map_vertex ![i, j] 1

/-- The `k`-th face of a singular `2`-simplex is the simplex of the image of the straight path
between the two vertices other than the `k`-th. -/
theorem δ_eq_ofPath_map_stdEdge (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) (k i j : Fin 3)
    (h : k.succAbove = ![i, j]) :
    (TopCat.toSSet.obj (TopCat.of X)).δ k s = ofPath ((stdEdge i j).map (toMap s).continuous) := by
  refine ext_toMap fun z => ?_
  rw [toMap_ofPath]
  change toMap s (stdSimplex.map k.succAbove z) =
    toMap s (stdSimplex.map ![i, j] (stdSimplexHomeomorphUnitInterval.symm ⟨z 1, coord_one_mem z⟩))
  rw [h]
  congr 2
  rw [Homeomorph.eq_symm_apply]
  rfl

/-- In the standard `2`-simplex the straight path from vertex `0` to vertex `2` is homotopic to
the concatenation of the straight paths from `0` to `1` and from `1` to `2`. -/
theorem stdEdge_homotopic : (stdEdge 0 2).Homotopic ((stdEdge 0 1).trans (stdEdge 1 2)) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

end StdEdge



section Surjective

variable [PathConnectedSpace X]

/-- The value on a path `γ` from `a` to `b` of the cochain built from a homomorphism `f` on the
fundamental group at `x`: the value of `f` on the loop that runs from `x` to `a` along a chosen
path, then along `γ`, then back from `b` to `x` along a chosen path. -/
noncomputable def conjValue (x : X) (f : Additive (FundamentalGroup X x) →+ A) {a b : X}
    (γ : Path a b) : A :=
  f (Additive.ofMul (FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x a)).trans
      (Path.Homotopic.Quotient.mk γ)).trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x b)).symm)))

/-- The value `conjValue` depends only on the path as a function. -/
theorem conjValue_congr (x : X) (f : Additive (FundamentalGroup X x) →+ A) {a b a' b' : X}
    (γ : Path a b) (γ' : Path a' b') (ha : a = a') (hb : b = b') (h : ∀ t, γ t = γ' t) :
    conjValue x f γ = conjValue x f γ' := by
  subst ha hb
  have : γ = γ' := Path.ext (funext h)
  rw [this]

/-- The value `conjValue` is the same on homotopic paths. -/
theorem conjValue_eq_of_homotopic (x : X) (f : Additive (FundamentalGroup X x) →+ A) {a b : X}
    {γ γ' : Path a b} (h : γ.Homotopic γ') : conjValue x f γ = conjValue x f γ' := by
  rw [conjValue, conjValue, Path.Homotopic.Quotient.eq.mpr h]

/-- The value `conjValue` is additive on concatenation. -/
theorem conjValue_trans (x : X) (f : Additive (FundamentalGroup X x) →+ A) {a b c : X}
    (γ₁ : Path a b) (γ₂ : Path b c) :
    conjValue x f (γ₁.trans γ₂) = conjValue x f γ₁ + conjValue x f γ₂ := by
  rw [conjValue, conjValue, conjValue, add_comm, ← map_add, ← ofMul_mul, FundamentalGroup.mul_def]
  congr 3
  change _ = Path.Homotopic.Quotient.trans _ _
  rw [Path.Homotopic.Quotient.mk_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- On loops at the base point, `conjValue` is the homomorphism itself. -/
theorem conjValue_loop (x : X) (f : Additive (FundamentalGroup X x) →+ A) (γ : Path x x) :
    conjValue x f γ =
      f (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  have h : FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)).trans
        (Path.Homotopic.Quotient.mk γ)).trans
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)).symm) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)))⁻¹ *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) *
          FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x))) := rfl
  rw [conjValue, h, ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg]
  abel

/-- The singular `1`-cochain built from a homomorphism on the fundamental group. -/
noncomputable def homCochain (x : X) (f : Additive (FundamentalGroup X x) →+ A) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A :=
  fun e => conjValue x f (edgePath e)

/-- The cochain of a homomorphism evaluated on the simplex of a path. -/
theorem homCochain_ofPath (x : X) (f : Additive (FundamentalGroup X x) →+ A) {a b : X}
    (γ : Path a b) : homCochain x f (ofPath γ) = conjValue x f γ := by
  refine conjValue_congr x f _ _ ?_ ?_ fun t => ?_
  · rw [toMap_ofPath]
    simp
  · rw [toMap_ofPath]
    simp
  · change toMap (ofPath γ) (stdSimplexHomeomorphUnitInterval.symm t) = γ t
    rw [toMap_ofPath]
    congr 1

/-- The cochain of a homomorphism on the fundamental group is a cocycle. -/
theorem homCochain_mem_oneCocycles (x : X) (f : Additive (FundamentalGroup X x) →+ A) :
    homCochain x f ∈ oneCocycles X A := by
  intro s
  rw [δ_eq_ofPath_map_stdEdge s 0 1 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 1 0 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 2 0 1 (by funext i; fin_cases i <;> rfl),
    homCochain_ofPath, homCochain_ofPath, homCochain_ofPath,
    conjValue_eq_of_homotopic x f (stdEdge_homotopic.map (toMap s)), Path.map_trans,
    conjValue_trans]
  abel

/-- The homomorphism of the cocycle built from a homomorphism `f` is `f`. -/
theorem loopHom_homCochain (x : X) (f : Additive (FundamentalGroup X x) →+ A) :
    loopHom x ⟨homCochain x f, homCochain_mem_oneCocycles x f⟩ = f := by
  refine AddMonoidHom.ext fun p => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p.toMul)
  change pathValue _ (FundamentalGroup.toPath p.toMul) = f p
  rw [← hγ, pathValue_mk]
  change homCochain x f (ofPath γ) = _
  rw [homCochain_ofPath, conjValue_loop, hγ]
  rfl

end Surjective



section Equiv

/-- Every singular `1`-coboundary is a `1`-cocycle. -/
theorem oneCoboundaries_le_oneCocycles : oneCoboundaries X A ≤ oneCocycles X A := by
  rintro φ ⟨ψ, hψ⟩ s
  rw [hψ, hψ, hψ]
  have h00 := SSet.δ_comp_δ_apply (S := TopCat.toSSet.obj (TopCat.of X)) (n := 0)
    (i := 0) (j := 0) le_rfl s
  have h01 := SSet.δ_comp_δ_apply (S := TopCat.toSSet.obj (TopCat.of X)) (n := 0)
    (i := 0) (j := 1) (by decide) s
  have h11 := SSet.δ_comp_δ_apply (S := TopCat.toSSet.obj (TopCat.of X)) (n := 0)
    (i := 1) (j := 1) le_rfl s
  change (TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) =
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) at h00
  change (TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 s) =
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) at h01
  change (TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 s) =
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) at h11
  rw [h00, h01, h11]
  abel

variable [PathConnectedSpace X]

variable (A) in
/-- On a path-connected space every homomorphism from the fundamental group to `A` is the
restriction of a singular `1`-cocycle. -/
theorem loopHomAddHom_surjective (x : X) : Function.Surjective (loopHomAddHom (X := X) A x) :=
  fun f => ⟨⟨homCochain x f, homCochain_mem_oneCocycles x f⟩, loopHom_homCochain x f⟩

variable (A) in
/-- On a path-connected space the cocycles that vanish on loops are the coboundaries. -/
theorem ker_loopHomAddHom (x : X) :
    (loopHomAddHom (X := X) A x).ker = (oneCoboundaries X A).addSubgroupOf (oneCocycles X A) := by
  ext φ
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  exact ⟨mem_oneCoboundaries_of_loopHom_eq_zero x φ, loopHom_eq_zero_of_mem_oneCoboundaries x φ⟩

variable (A) in
/-- **First singular cohomology and the fundamental group.**  For a path-connected space `X`
with base point `x` and an abelian group `A`, the group of singular `1`-cocycles with values in
`A` modulo the coboundaries is isomorphic to the group of homomorphisms from the fundamental
group of `X` at `x` to `A`; the class of a cocycle `φ` goes to the homomorphism sending the
class of a loop `γ` to the value of `φ` on the singular `1`-simplex of `γ`. -/
noncomputable def firstCohomologyEquivHom (x : X) :
    (oneCocycles X A ⧸ (oneCoboundaries X A).addSubgroupOf (oneCocycles X A)) ≃+
      (Additive (FundamentalGroup X x) →+ A) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_loopHomAddHom A x).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (loopHomAddHom A x)
      (loopHomAddHom_surjective A x))

/-- The isomorphism `firstCohomologyEquivHom` sends the class of a cocycle `φ` to the
homomorphism whose value on the class of a loop `γ` is `φ` of the simplex of `γ`. -/
theorem firstCohomologyEquivHom_apply (x : X) (φ : oneCocycles X A) (γ : Path x x) :
    firstCohomologyEquivHom A x (QuotientAddGroup.mk φ)
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      φ.1 (ofPath γ) := rfl

end Equiv

end SingularCochain
