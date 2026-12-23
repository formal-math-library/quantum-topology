/-
The outgoing collars of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.DetTheory

/-!
# Families of collars

A space with open collars is glued from itself and the collars. The collars are contractible, so
their cohomology consists of one number for each of them.

## Main definitions

* `StatementNotions.OpenModuli.CollarSpace`: the disjoint union of families of collars.
* `StatementNotions.OpenModuli.collarMap`: the union of collars in a space.

## Main statements

* `StatementNotions.OpenModuli.isPairGluing_collarMap`
-/

open AlgebraicTopology ChainFactorization Set Function Topology DetCohomology Module

noncomputable section

namespace StatementNotions.OpenModuli

/-- The disjoint union of `k` families of collars. -/
abbrev CollarSpace (k n : ℕ) : Type := (_ : Fin k) × (ExtendedSimplex n × halfAnnulus)

namespace CollarSpace

variable {k n : ℕ}

instance : SimplyConnectedSpace (ExtendedSimplex n × halfAnnulus) := SimplyConnectedSpace.prod

/-- The collars with one number. -/
def part (i : Fin k) : C(ExtendedSimplex n × halfAnnulus, CollarSpace k n) :=
  .sigmaMk (X := fun _ : Fin k => ExtendedSimplex n × halfAnnulus) i

theorem exists_primitive (c : relCocycles (∅ : Set (CollarSpace k n))) :
    ∃ e : CollarSpace k n → ℤ, ∀ {x y} (p : Path x y), c.1 _ _ p = e y - e x := by
  obtain ⟨e, -, he⟩ := c.2.exists_primitive_iUnion (a := part) (fun _ => IsOpenEmbedding.sigmaMk)
    (fun i j hij p q h => hij (congrArg Sigma.fst h :)) (Classical.arbitrary _)
  exact ⟨e, fun p => he p fun t => ⟨(p t).1, (p t).2, rfl⟩⟩

instance : Subsingleton (relativeCohomology ℤ (CollarSpace k n) ℤ ∅ 1) := by
  have : Subsingleton (relCocycles (∅ : Set (CollarSpace k n)) ⧸
      LinearMap.range (relCoboundary ∅)) :=
    Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 fun c => by
      obtain ⟨e, he⟩ := exists_primitive c
      exact ⟨⟨e, fun _ h => h.elim⟩, Subtype.ext (funext fun x => funext fun y => funext fun p =>
        (he p).symm)⟩)
  exact (relH1Equiv _).toEquiv.subsingleton

theorem apply_eq_of_path (f : Fin k → ℤ) {x y : CollarSpace k n} (p : Path x y) :
    f x.1 = f y.1 := by
  have h : Continuous fun q : CollarSpace k n => f q.1 :=
    continuous_sigma fun i => (continuous_const : Continuous fun _ => f i)
  simpa using PreconnectedSpace.constant inferInstance (h.comp p.continuous) (x := 0) (y := 1)

/-- The cohomology of the collars in degree `0` consists of the functions of their numbers. -/
def h0Equiv (k n : ℕ) : relativeCohomology ℤ (CollarSpace k n) ℤ ∅ 0 ≃ₗ[ℤ] (Fin k → ℤ) :=
  (relH0Equiv ∅).trans
    { toFun f i := f.1.1 ⟨i, Classical.arbitrary _⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := ⟨⟨fun q => f q.1, fun _ h => h.elim⟩, Subtype.ext (funext fun x => funext fun y =>
        funext fun p => sub_eq_zero.2 (apply_eq_of_path f p).symm)⟩
      left_inv f := Subtype.ext (Subtype.ext (funext fun q => by
        have h := congrFun (congrFun (congrFun (congrArg Subtype.val f.2) _) _)
          ((PathConnectedSpace.somePath (Classical.arbitrary _) q.2).map (part q.1).continuous)
        exact (sub_eq_zero.1 h).symm))
      right_inv _ := rfl }

theorem nonempty_res (k n : ℕ) : Nonempty (Res (relCoboundary (∅ : Set (CollarSpace k n)))) :=
  ⟨⟨_, isQuis_basisApprox ((Basis.ofEquivFun (h0Equiv k n)).map (relH0Equiv ∅))
    ((Basis.empty _ : Basis (Fin 0) ℤ _).map (relH1Equiv ∅))
      fun _ => surjInv_eq (Submodule.mkQ_surjective _) _⟩⟩

end CollarSpace

section Glued

variable {k n : ℕ} {T : Type} [TopologicalSpace T]
  {a : Fin k → C(ExtendedSimplex n × halfAnnulus, T)} {A : Set T}

/-- The union of the collars `a`. -/
def collarMap (a : Fin k → C(ExtendedSimplex n × halfAnnulus, T)) : C(CollarSpace k n, T) :=
  ⟨fun q => a q.1 q.2, continuous_sigma fun i => (a i).continuous⟩

theorem isOpenEmbedding_collarMap (ha : ∀ i, IsOpenEmbedding (a i))
    (hne : ∀ i j, i ≠ j → ∀ p q, a i p ≠ a j q) : IsOpenEmbedding (collarMap a) := by
  refine .of_continuous_injective_isOpenMap (collarMap a).continuous ?_
    (isOpenMap_sigma.2 fun i => (ha i).isOpenMap)
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  obtain rfl : i = j := by
    by_contra hij
    exact hne i j hij p q h
  exact congrArg (Sigma.mk i) ((ha i).injective h)

/-- A space with collars is glued from itself and the collars. -/
theorem isPairGluing_collarMap (ha : ∀ i, IsOpenEmbedding (a i))
    (hne : ∀ i j, i ≠ j → ∀ p q, a i p ≠ a j q) (hA : ∀ q, q ∈ A ↔ ∃ i p, a i p = q) :
    IsPairGluing A (∅ : Set (CollarSpace k n)) (∅ : Set T) (.id T : C(T, T)) (collarMap a) where
  left := .id
  right := isOpenEmbedding_collarMap ha hne
  mem_range z := .inl ⟨z, rfl⟩
  isOpen := isOpen_empty
  mem_left x := (hA x).trans
    ⟨fun ⟨i, p, h⟩ => .inr ⟨⟨i, p⟩, h⟩, fun h => h.elim False.elim fun ⟨q, h⟩ => ⟨q.1, q.2, h⟩⟩
  mem_right _ := .rfl
  exists_cocycle c := by
    obtain ⟨e, he⟩ := CollarSpace.exists_primitive c
    have hj := (isOpenEmbedding_collarMap ha hne).injective
    refine exists_cocycle_of_primitive (extend (collarMap a) e 0) (fun {x y x' y'} p q h => ?_)
      fun p h => (h 0).elim
    have h₀ : p 0 = collarMap a (q 0) := h 0
    have h₁ : p 1 = collarMap a (q 1) := h 1
    rw [p.source, q.source] at h₀
    rw [p.target, q.target] at h₁
    rw [he, h₀, h₁, hj.extend_apply, hj.extend_apply]

end Glued

end StatementNotions.OpenModuli
