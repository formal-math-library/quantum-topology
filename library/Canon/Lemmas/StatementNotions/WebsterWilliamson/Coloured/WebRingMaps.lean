import Canon.Lemmas.Soergel.Singular.Web.SendsRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.GluedRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RaiseMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebClasses

/-!
# Inverse images on the rings of open webs

For open webs, the inverse image for a map of webs is the homomorphism of the rings. So the map of a
negative letter is known on the rings: it is the homomorphism for the web in which the index is
split off, followed by the coefficient of the highest power of its variable.

## Main definitions

* `WebsterWilliamson.Web.strandVariable`: the variable of a strand of colour one.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.UnitClass.pull_map_ringEquiv`: the inverse images.
* `WebsterWilliamson.Web.Move.lower_ringEquiv`: the map of a negative letter.
-/

open CategoryTheory MvPolynomial Soergel Soergel.Singular

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

/-- The variable of a colour with one element is symmetric. -/
theorem X_mem_blockInvariants {R : Type} [CommRing R] {ι : Type*} {c : Fin N → ι} {i : Fin N}
    (hi : ∀ j, c j = c i → j = i) : X i ∈ blockInvariants R c := fun j j' h ↦ by
  rw [rename_X]
  obtain rfl | hj := eq_or_ne j i
  · rw [hi j' h.symm, Equiv.swap_self, Equiv.refl_apply]
  · rw [Equiv.swap_apply_of_ne_of_ne hj.symm fun h' ↦ hj (hi j (h' ▸ h))]

namespace Web

section Rings

variable {V W : Web N} {R : Type} [CommRing R]

variable (W R) in
/-- The symmetric polynomials, as elements of the ring of a web. -/
def toRing : W.symmetricPolynomials R →ₐ[R] W.ring R :=
  Ideal.Quotient.mkₐ R _

theorem surjective_toRing : Function.Surjective (W.toRing R) :=
  Ideal.Quotient.mk_surjective

variable (R) in
/-- The variable of a strand of colour one. -/
def strandVariable {x : W.Edge} {i : Fin N} (hi : ∀ j, W.edge x j = W.edge x i → j = i) :
    W.ring R :=
  W.edgeClass R x ⟨X i, X_mem_blockInvariants hi⟩

theorem strandVariable_congr {x y : W.Edge} (h : x = y) {i : Fin N}
    (hx : ∀ j, W.edge x j = W.edge x i → j = i) (hy : ∀ j, W.edge y j = W.edge y i → j = i) :
    strandVariable R hx = strandVariable R hy := by
  subst h
  rfl

/-- The variables of a block of a vertex that has the colour one agree on both sides. -/
theorem strandVariable_left_eq_right {a : W.Vertex} {i : Fin N}
    (hi : ∀ j, W.vertex a j = W.vertex a i → j = i)
    (hl : ∀ j, W.edge (W.left a) j = W.edge (W.left a) i → j = i)
    (hr : ∀ j, W.edge (W.right a) j = W.edge (W.right a) i → j = i) :
    strandVariable R hl = strandVariable R hr :=
  W.edgeClass_left_eq_right a (X_mem_blockInvariants hi)

/-- If a set of roots has one more element, then its polynomial has one more linear factor. -/
theorem eq_mul_of_sendsRoots {x : W.Edge} {i : Fin N} (hi : ∀ j, W.edge x j = W.edge x i → j = i)
    {S S' : Finset (Fin N)} {F F' : Polynomial (W.ring R)} (h : SendsRoots (W.edgeClass R x) S F)
    (h' : SendsRoots (W.edgeClass R x) S' F') (hS : ∀ j, j ∈ S' ↔ j = i ∨ j ∈ S) (hiS : i ∉ S) :
    F' = (Polynomial.X - Polynomial.C (strandVariable R hi)) * F := by
  have hX : SendsRoots (W.edgeClass R x) {i} (Polynomial.X - Polynomial.C (strandVariable R hi)) :=
    ⟨Polynomial.X - Polynomial.C ⟨X i, X_mem_blockInvariants hi⟩, by simp [rootPoly], by
      simp [strandVariable]⟩
  refine h'.unique ?_
  convert hX.mul h (Finset.disjoint_singleton_left.2 hiS) using 1
  ext j
  rw [hS, Finset.mem_union, Finset.mem_singleton]

theorem eval_eq_zero_of_sendsRoots {x : W.Edge} {i : Fin N}
    (hi : ∀ j, W.edge x j = W.edge x i → j = i) {S : Finset (Fin N)} {F : Polynomial (W.ring R)}
    (h : SendsRoots (W.edgeClass R x) S F) (hiS : i ∈ S) : F.eval (strandVariable R hi) = 0 := by
  obtain ⟨P, hP, rfl⟩ := h
  let a : blockInvariants R (W.edge x) := ⟨X i, X_mem_blockInvariants hi⟩
  have h₀ : P.eval a = 0 := Subtype.ext <| by
    refine (Polynomial.eval₂_at_apply (blockInvariants R (W.edge x)).val.toRingHom a).symm.trans ?_
    rw [← Polynomial.eval_map, hP, rootPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hiS (by simp [a])
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (W.edgeClass R x).toRingHom a).trans
    ((congrArg (W.edgeClass R x) h₀).trans (map_zero _))

variable [IsDomain R] [Fintype W.Edge] (f : V.Hom W)

theorem Hom.ringMap_toRing (p : W.symmetricPolynomials R) : f.ringMap R (W.toRing R p) =
    V.toRing R ⟨rename f.onVariables p.1, f.rename_mem_symmetricPolynomials p.2⟩ := by
  let g : W.symmetricPolynomials R →ₐ[R] V.symmetricPolynomials R :=
    ((rename f.onVariables).comp (Subalgebra.val _)).codRestrict _ fun p ↦
      f.rename_mem_symmetricPolynomials p.2
  refine DFunLike.congr_fun (W.symmetricPolynomials_hom_ext (B := V.ring R)
    (φ := (f.ringMap R).comp (W.toRing R)) (ψ := (V.toRing R).comp g)
      fun x ↦ AlgHom.ext fun p ↦ ?_) p
  refine (f.ringMap_edgeClass x p (blockInvariants_mono (f.edge_eq x) p.2)).trans ?_
  exact congrArg (V.toRing R) (Subtype.ext (rename_rename (Prod.mk x) f.onVariables p.1).symm)

theorem Hom.ringMap_comp [Fintype V.Edge] {U : Web N} (g : U.Hom V) (x : W.ring R) :
    (f.comp g).ringMap R x = g.ringMap R (f.ringMap R x) := by
  obtain ⟨p, rfl⟩ := surjective_toRing x
  rw [ringMap_toRing, ringMap_toRing, ringMap_toRing]
  exact congrArg (U.toRing R) (Subtype.ext (rename_rename f.onVariables g.onVariables p.1).symm)

/-- The homomorphism of a map of webs, on monic polynomials with given roots. -/
theorem Hom.sendsRoots_ringMap {x : W.Edge} {S : Finset (Fin N)} {F : Polynomial (W.ring R)}
    (h : SendsRoots (W.edgeClass R x) S F) :
    SendsRoots (V.edgeClass R (f.edge x)) S (F.map (f.ringMap R).toRingHom) := by
  refine .of_inclusion (f.edge_eq x) ?_
  have : (V.edgeClass R (f.edge x)).comp (Subalgebra.inclusion (blockInvariants_mono (f.edge_eq x)))
      = (f.ringMap R).comp (W.edgeClass R x) :=
    AlgHom.ext fun p ↦ (f.ringMap_edgeClass x p _).symm
  exact this ▸ h.comp (f.ringMap R)

end Rings

/-- The map of the webs without vertices. -/
def Hom.edges {V W : Web N} (f : V.Hom W) : V.edges.Hom W.edges where
  vertex := nofun
  edge := f.edge
  left_vertex := nofun
  right_vertex := nofun
  vertex_eq := nofun
  edge_eq := f.edge_eq

/-- Two maps to a web without vertices agree, if they agree on the groups. -/
def translationOfIsEmpty {k : Type} [CommRing k] {W : Web N} [IsEmpty W.Vertex]
    {S : QuotientStack k} {φ ψ : Map S (W.stack k)} (h : ∀ (A : Type) [CommRing A] [Algebra k A]
      (t : S.Group A), φ.onGroup A t = ψ.onGroup A t) : φ.Translation ψ where
  elem _ := 1
  elem_mapPoint _ _ := (map_one _).symm
  elem_smul_onPoints {A} _ _ _ :=
    (W.points A).injective (funext fun a ↦ isEmptyElim (α := W.Vertex) a)
  elem_smul _ _ := by rw [one_mul, mul_one, h]

end Web

namespace QuotientStack.FlagTheory.UnitClass

variable {k R : Type} [CommRing k] [CommRing R] [IsDomain R] {T : FlagTheory.{w} k R}
  (u : T.UnitClass) {V W : Web N} [Finite W.Vertex] [Fintype W.Edge] [Finite V.Vertex]
  [Fintype V.Edge]

/-- The classes of symmetric polynomials agree on a quotient stack with maps to two webs, if the
matrices of the edges do. -/
theorem pull_symmetricClass_eq (f : V.Hom W) {S : QuotientStack k} {φ : Map S (W.stack k)}
    {ψ : Map S (V.stack k)} (hφ : φ.IsSmooth) (hψ : ψ.IsSmooth)
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (t : S.Group A),
      W.group A (φ.onGroup A t) = f.onEdges A (V.group A (ψ.onGroup A t)))
    (p : W.symmetricPolynomials R) : T.pull hφ (u.symmetricClass W p) = T.pull hψ
      (u.symmetricClass V ⟨rename f.onVariables p, f.rename_mem_symmetricPolynomials p.2⟩) := by
  have key {U : Web N} [Finite U.Vertex] [Fintype U.Edge] (p : U.symmetricPolynomials R) :
      u.symmetricClass U p = T.pull (U.isSmooth_toEdges k) (u.symmetricClass U.edges p) :=
    (congrArg (u.symmetricClass U) (Subtype.ext (rename_id_apply p.1).symm)).trans
      (u.pull_map_symmetricClass U.toEdges (fun a : Empty ↦ a.elim) (fun a : Empty ↦ a.elim)
        p).symm
  have hf : (f.edges.map k).IsSmooth :=
    f.edges.isSmooth_map k (fun a : Empty ↦ a.elim) fun a : Empty ↦ a.elim
  rw [key, key, T.pull_pull]
  refine .trans ?_ (congrArg _ (congrArg _ (u.pull_map_symmetricClass f.edges
    (fun a : Empty ↦ a.elim) (fun a : Empty ↦ a.elim) p)))
  rw [T.pull_pull, T.pull_pull]
  exact LinearMap.congr_fun (T.pull_eq (Web.translationOfIsEmpty h) _ _) _

/-- The inverse image for a map of open webs. -/
theorem pull_map_ringEquiv (hW : W.IsOpen) (hV : V.IsOpen) {f : V.Hom W} (hf : (f.map k).IsSmooth)
    (x : W.ring R) : T.pull hf (u.ringEquiv hW x) = u.ringEquiv hV (f.ringMap R x) := by
  obtain ⟨p, rfl⟩ := Web.surjective_toRing x
  rw [f.ringMap_toRing]
  refine T.injective_pull V.isFlag_fromFlags ((T.pull_pull ..).trans ?_)
  exact u.pull_symmetricClass_eq f _ _ (fun _ _ _ _ ↦ rfl) p

theorem mul_ringEquiv (hW : W.IsOpen) {x : W.Edge} {i : Fin N}
    (hi : ∀ j, W.edge x j = W.edge x i → j = i) (y : W.ring R) :
    T.mul (W.strandCharacter k x i hi) (u.ringEquiv hW y) =
      u.ringEquiv hW (Web.strandVariable R hi * y) := by
  obtain ⟨p, rfl⟩ := Web.surjective_toRing y
  exact u.mul_symmetricClass hi (congrArg (· * p.1) (rename_X (Prod.mk x) i))

/-- The action of the polynomials in the classes of characters. -/
theorem eval_ringEquiv (hW : W.IsOpen) {κ : Type} {χ : κ → Character (W.stack k)} {v : κ → W.ring R}
    (h : ∀ i y, T.mul (χ i) (u.ringEquiv hW y) = u.ringEquiv hW (v i * y)) (p : MvPolynomial κ R)
    (y : W.ring R) : T.eval χ p (u.ringEquiv hW y) = u.ringEquiv hW (aeval v p * y) := by
  induction p using MvPolynomial.induction_on generalizing y with
  | C r => simp [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add, add_mul, map_add]
  | mul_X p i hp =>
    rw [map_mul, Module.End.mul_apply, T.eval_X, h, hp, map_mul (aeval v), aeval_X, mul_assoc]

theorem pow_mul_ringEquiv (hW : W.IsOpen) {x : W.Edge} {i : Fin N}
    (hi : ∀ j, W.edge x j = W.edge x i → j = i) (n : ℕ) (y : W.ring R) :
    (T.mul (W.strandCharacter k x i hi) ^ n) (u.ringEquiv hW y) =
      u.ringEquiv hW (Web.strandVariable R hi ^ n * y) := by
  induction n generalizing y with
  | zero => rw [pow_zero, pow_zero, one_mul, Module.End.one_apply]
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, mul_ringEquiv, ih, mul_assoc]

end QuotientStack.FlagTheory.UnitClass

namespace Web

instance {W : Web N} [h : Finite W.Vertex] (p : W.Pivot) : Finite p.web.Vertex := h

instance {W : Web N} [h : Fintype W.Edge] (p : W.Pivot) : Fintype p.web.Edge := h

/-- The web in which an index is split off a vertex has a map to the web in which it is not. -/
def Pivot.toWeb {W : Web N} (p : W.Pivot) : p.web.Hom W where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq a i j h := by
    obtain rfl | ha := eq_or_ne a p.vertex
    · obtain rfl | h := p.blocks_vertex_eq_iff.1 h
      exacts [rfl, h.2.2]
    · exact p.blocks_of_ne ha ▸ h
  edge_eq _ _ _ := id

namespace Move

variable {W W' : Web N} (m : W.Move W')

/-- In the web where the index is split off the vertex and its edges, it merges with its old
strand. -/
def toOld : m.pivot.web.Hom W := m.source.comp m.pivot.toWeb

variable {k R : Type} [Field k] [CommRing R] [IsDomain R] {T : FlagTheory.{w} k R}
  (u : T.UnitClass) [Finite W.Vertex] [Fintype W.Edge] [Finite W'.Vertex] [Fintype W'.Edge]

instance : Fintype m.web.Edge := inferInstanceAs (Fintype W.Edge)

/-- The map of a negative letter on the rings of open webs. -/
theorem lower_ringEquiv (hW : W.IsOpen) (hV : m.pivot.web.IsOpen) (x : W.ring R) :
    m.lower T (u.ringEquiv hW x) =
      FlagTheory.coefficient (T.bijective_powerSum_of_isMerge (k := k) m.isMerge_target)
        ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩ (u.ringEquiv hV (m.toOld.ringMap R x)) := by
  obtain ⟨p, rfl⟩ := Web.surjective_toRing x
  have he : (m.pivot.elimination k).IsSmooth := (m.pivot.isAffineBundle_elimination k).isSmooth
  rw [m.toOld.ringMap_toRing]
  refine (congrArg (FlagTheory.coefficient (m.bijective_powerSum T) _)
    (u.pull_symmetricClass_eq m.toOld (m.isSmooth_toSource k) he (fun _ _ _ _ ↦ rfl) p)).trans ?_
  exact FlagTheory.coefficient_map (T.bijective_powerSum_of_isMerge m.isMerge_target)
    (m.bijective_powerSum T) (T.pull he).toAddMonoidHom (.id _) (fun y ↦ T.pull_pull _ _ y)
    (fun y ↦ T.pull_mul he (fun _ _ _ _ ↦ rfl) y) _ _

end Move

end Web

end WebsterWilliamson
