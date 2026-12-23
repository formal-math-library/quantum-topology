/-
The Mayer–Vietoris sequence of a space that is glued from two pieces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.GluedBases

/-!
# The Mayer–Vietoris sequence in terms of functions on points and paths

Let the space `Z` be glued from `X` and `Y`, and let `A` be what `X` shares with `Y`. If the
cocycles of `A` are coboundaries, then the relative cochains of the pair `(X, A)` are the kernel of
the restriction from `X` to `A`, and also of that from `Z` to `Y`.

## Main statements

* `RefinedNotions.DetGluing.isPairGluing_restrict`
* `RefinedNotions.DetGluing.isPairGluing_empty`
-/

open AlgebraicTopology DetCohomology Function Module Set SingularSimplex StatementNotions.OpenModuli
  Topology

universe u

noncomputable section

namespace RefinedNotions.DetGluing

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {i : C(X, Z)} {j : C(Y, Z)}

/-- If the first cohomology of `A` vanishes, then its cocycles are coboundaries. -/
theorem surjective_relCoboundary [Subsingleton (relativeCohomology ℤ A ℤ ∅ 1)] :
    Surjective (relCoboundary (∅ : Set A)) := by
  have : Subsingleton (relCocycles (∅ : Set A) ⧸ LinearMap.range (relCoboundary ∅)) :=
    (relH1Equiv (∅ : Set A)).symm.toEquiv.subsingleton
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 this)

/-- The points of `A` as points of the second piece. -/
theorem exists_overlap (hj : IsOpenEmbedding j) (h : MapsTo i A (range j)) :
    ∃ k : C(A, Y), ∀ a, j (k a) = i a := by
  choose k hk using fun a : A => h a.2
  refine ⟨⟨k, hj.isInducing.continuous_iff.2 ?_⟩, hk⟩
  rw [show j ∘ k = i ∘ Subtype.val from funext hk]
  exact i.continuous.comp continuous_subtype_val

/-- Two open subspaces that cover a space glue it if the cocycles of their common part are
coboundaries. -/
theorem isPairGluing_of_mem_iff (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hZ : ∀ z, z ∈ range i ∨ z ∈ range j) (hA : ∀ x, x ∈ A ↔ i x ∈ range j)
    (h : Surjective (relCoboundary (∅ : Set A))) : IsPairGluing A (∅ : Set Y) (∅ : Set Z) i j where
  left := hi
  right := hj
  mem_range := hZ
  isOpen := isOpen_empty
  mem_left x := (hA x).trans ⟨.inr, fun hx => hx.elim False.elim id⟩
  mem_right _ := .rfl
  exists_cocycle c := by
    obtain ⟨k, hk⟩ := exists_overlap hj fun x => (hA x).1
    obtain ⟨u, hu⟩ := h ((relRestrict k (mapsTo_empty k ∅)).φ₁ c)
    refine exists_cocycle_of_primitive (extend Subtype.val u.1 0) (fun {x y x' y'} p q hpq => ?_)
      fun p h => (h 0).elim
    have hp : ∀ t, p t ∈ A := fun t => (hA _).2 ⟨q t, (hpq t).symm⟩
    have hx : x ∈ A := by simpa using hp 0
    have hy : y ∈ A := by simpa using hp 1
    have hr := congrFun (congrFun (congrFun (congrArg Subtype.val hu) ⟨x, hx⟩) ⟨y, hy⟩)
      (p.subtypeMk hp)
    refine Eq.trans ?_ (hr.trans (VanKampen.congr_of_forall_eq c.1 _ _ fun t =>
      hj.injective ((hk _).trans (hpq t))))
    exact congrArg₂ (· - ·) (Subtype.val_injective.extend_apply u.1 0 ⟨y, hy⟩)
      (Subtype.val_injective.extend_apply u.1 0 ⟨x, hx⟩)

/-- A glued pair of spaces remains one without the subspace `C` of the second piece. -/
theorem isPairGluing_empty (h : IsPairGluing A B C i j) (hC : C ⊆ range j)
    (hA : Surjective (relCoboundary (∅ : Set A))) :
    IsPairGluing A (∅ : Set Y) (∅ : Set Z) i j :=
  isPairGluing_of_mem_iff h.left h.right h.mem_range
    (fun x => (h.mem_left x).trans (or_iff_right_of_imp (hC ·))) hA

/-- A space is glued from itself and an open subspace whose cocycles are coboundaries. -/
theorem isPairGluing_restrict (hA : IsOpen A) (h : Surjective (relCoboundary (∅ : Set A)))
    {q : C(Y, A)} (hq : IsOpenEmbedding q) (hs : Surjective q) :
    IsPairGluing A (∅ : Set Y) (∅ : Set X) (.id X : C(X, X))
      (((ContinuousMap.id X).restrict A).comp q) :=
  isPairGluing_of_mem_iff .id (hA.isOpenEmbedding_subtypeVal.comp hq) (fun x => .inl ⟨x, rfl⟩)
    (fun x => ⟨fun hx => (hs ⟨x, hx⟩).imp fun _ hy => congrArg Subtype.val hy,
      fun ⟨y, (hy : (q y).1 = x)⟩ => hy ▸ (q y).2⟩) h

/-- The restrictions of cochains of `Z` to `A` through the two pieces agree. -/
theorem restrict_comp_restrict {k : C(A, Y)} (hk : ∀ a, j (k a) = i a) :
    (relRestrict i (mapsTo_empty i ∅)).comp
        (relRestrict ((ContinuousMap.id X).restrict A) (mapsTo_empty _ ∅)) =
      (relRestrict j (mapsTo_empty j ∅)).comp (relRestrict k (mapsTo_empty k ∅)) :=
  relRestrict_congr (f := i.comp ((ContinuousMap.id X).restrict A)) (g := j.comp k)
    (fun a => (hk a).symm) (mapsTo_empty _ ∅) (mapsTo_empty _ ∅)

/-- The connecting homomorphism of a pair in terms of functions on points and paths. -/
theorem exists_connecting (y : relativeCohomology ℤ A ℤ ∅ 0) :
    ∃ m n, ((relRestrict ((ContinuousMap.id X).restrict A) (mapsTo_empty _ ∅)).φ₀ m) =
        (relH0Equiv _ y).1 ∧
      relCoboundary (∅ : Set X) m = (relRestrict (.id X) (mapsTo_empty _ A)).φ₁ n ∧
        (LinearMap.range (relCoboundary A)).mkQ n =
          relH1Equiv A (relativeCohomology.connecting ℤ ℤ A ∅ 0 y) := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hψ : singularCochainExtend ℤ ℤ 0 ((ContinuousMap.id X).restrict A) ψ.1 ∈
      relativeCochains ℤ X ℤ ∅ 0 := extend_mem_relativeCochains (by
    rw [preimage_empty]
    exact ψ.2.1)
  refine ⟨relFunctionsEquiv ∅ ⟨_, hψ⟩,
    relCocyclesEquiv _ (relativeCocycleConnecting ℤ ℤ _ _ 0 ψ), ?_, ?_, rfl⟩
  · refine Subtype.ext (funext fun w => ?_)
    have h := congrFun (singularCochainMap_singularCochainExtend (R := ℤ) 0
      ((ContinuousMap.id X).restrict A) (restrict_id_injective _) ψ.1) (vertexAt w)
    exact h
  · exact (relCocyclesEquiv_coboundary _ (singularCoboundaryTo_mem_relativeCocycles 1 hψ)).symm

end RefinedNotions.DetGluing
