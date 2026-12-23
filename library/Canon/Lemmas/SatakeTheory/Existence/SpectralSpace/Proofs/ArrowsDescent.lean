import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.DisjointDescent

/-!
# Descent along arrows that invert one of several idempotents

Let `Z` lie over the animated algebras and `z` be a point of `Z` with a complete family of
orthogonal idempotents in the ring of components under it.  When each arrow from `z` to a set `P` of
points inverts exactly one of them, and the arrows that invert a given one have an initial étale one
with end in `P`, maps into a prestack that keeps finite products descend from all arrows out of `z`
to those with end in `P`.

## Main results

* `SatakeTheory.restricts_of_arrows`: the descent.
-/

universe u

open CategoryTheory Opposite Limits Simplicial InfinityCat DerivedGeometry
  InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory

/-- A vertex that is strongly initial in a full part is so in a full part of another full part that
lies in it. -/
theorem isStronglyInitial_nested {L : SSet.{u}} {P Q : Set (L _⦋0⦌)}
    {U : Set ((fullSubcomplex L P : SSet.{u}) _⦋0⦌)} (hU : ∀ w ∈ U, w.1 ∈ Q)
    {v : (fullSubcomplex (fullSubcomplex L P : SSet.{u}) U : SSet.{u}) _⦋0⦌}
    (h : v.1.1 ∈ (fullSubcomplex L Q).obj (op ⦋0⦌))
    (hv : IsStronglyInitial (X := (fullSubcomplex L Q : SSet.{u})) ⟨v.1.1, h⟩) :
    IsStronglyInitial v := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hv n (SSet.Subcomplex.lift (σ ≫ (fullSubcomplex _ U).ι ≫ (fullSubcomplex L P).ι)
    (range_le_fullSubcomplex _ fun y => hU _ ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ y).2)))
      (Subtype.ext (congrArg (fun w => w.1.1) hσ))
  have hy : ∀ y, y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun y => by
    simp [SSet.boundary_obj_eq_univ]
  have key : ∀ y, (τ.app _ y).1 = (σ.app (op ⦋0⦌) ⟨y, hy y⟩).1.1 := fun y =>
    congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) ⟨y, hy y⟩)
  let τ₁ := SSet.Subcomplex.lift (τ ≫ (fullSubcomplex L Q).ι) (range_le_fullSubcomplex (P := P) _
    fun y => (congrArg (· ∈ P) (key y)).mpr ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ _).1.2))
  refine ⟨SSet.Subcomplex.lift τ₁ (range_le_fullSubcomplex _ fun y => ?_), ?_⟩
  · exact (congrArg (· ∈ U) (Subtype.ext (key y))).mpr ((vertex_mem_fullSubcomplex_iff _).1
      (σ.app (op ⦋0⦌) ⟨y, hy y⟩).2)
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (Subtype.ext ?_))
    exact congrArg (fun w : (fullSubcomplex L Q : SSet.{u}).obj m => w.1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hτ m) x)

/-- A choice of vertices in a set as vertices of its full part. -/
private theorem exists_vertices {L : SSet.{u}} {P : Set (L _⦋0⦌)} {ι : Type*}
    {q : ι → L _⦋0⦌ → Prop} {p : ∀ i a, q i a → Prop}
    (h : ∀ i, ∃ (a : L _⦋0⦌) (ha : q i a), a ∈ P ∧ p i a ha) :
    ∃ (a : ι → (fullSubcomplex L P : SSet.{u}) _⦋0⦌) (ha : ∀ i, q i (a i).1),
      ∀ i, p i (a i).1 (ha i) := by
  choose a ha hP hp using h
  exact ⟨fun i => ⟨a i, (vertex_mem_fullSubcomplex_iff _).2 (hP i)⟩, ha, hp⟩

variable {k : Type u} [CommRing k]

/-- The arrows that invert one element of the algebra of a point, along a map. -/
theorem mem_unitArrows_comp {Z B : SSet.{u + 1}} (A : Z ⟶ B) (π : B ⟶ nerve (CommAlgCat.{u} k))
    {z : Z _⦋0⦌} (r : pointRing π A z) (a : (slice z) _⦋0⦌) :
    a ∈ unitArrows (A ≫ π) ![r] ↔ IsUnit ((pointMap π A (sliceEdge a)).hom r) :=
  ⟨fun ⟨i, h⟩ => by fin_cases i; exact h, fun h => ⟨0, h⟩⟩

/-- **Descent along arrows that invert one of several idempotents.** -/
theorem restricts_of_arrows [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k)} (hW : SSet.leftFibrations W.hom)
    (hP : PreservesFiniteProductsOfPoints W) {Z : SSet.{u + 1}} [SSet.Quasicategory Z]
    (A : Z ⟶ animatedAlgebras k) (z : Z _⦋0⦌) {n : ℕ}
    {e : ULift.{u + 1} (Fin n) → pointRing (animatedAlgebras.piZero k) A z}
    (he : CompleteOrthogonalIdempotents e) (P : Set (Z _⦋0⦌))
    (hu : ∀ {z'} (ζ : SSet.Edge z z'), z' ∈ P →
      ∃! i, IsUnit ((pointMap (animatedAlgebras.piZero k) A ζ).hom (e i)))
    (ha : ∀ i, ∃ (a : (slice z) _⦋0⦌) (ha : a ∈ unitArrows (A ≫ animatedAlgebras.piZero k) ![e i]),
      (sliceEnd z).app _ a ∈ P ∧
      (animatedAlgebras.IsEtale (sliceEdge ((sliceMap A z).app _ a)).edge ∧
        SplitsOff (edgeMap (animatedAlgebras.piZero k)
          (sliceEdge ((sliceMap A z).app _ a))).hom.toRingHom (e i)) ∧
      IsStronglyInitial (X := (fullSubcomplex (slice z)
        (unitArrows (A ≫ animatedAlgebras.piZero k) ![e i]) : SSet.{u + 1}))
          ⟨a, (vertex_mem_fullSubcomplex_iff _).2 ha⟩) :
    Restricts (subι (sliceEnd z ≫ A) ((fullSubcomplex Z P).preimage (sliceEnd z))) W := by
  have key := @restricts_of_disjoint k _ _ W hT hW hP
  generalize animatedAlgebras.piZero k = π at *
  obtain ⟨c, -, hc, hci⟩ := exists_isStronglyInitial_slice (A ≫ π) z
  let P' : Set ((slice z) _⦋0⦌) := {a | (sliceEnd z).app _ a ∈ P}
  obtain ⟨a, ha, h⟩ := exists_vertices (P := P') ha
  have hu' := fun v : (fullSubcomplex (slice z) P' : SSet.{u + 1}) _⦋0⦌ =>
    hu (sliceEdge v.1) ((vertex_mem_fullSubcomplex_iff v.1).1 v.2)
  have hPR : (fullSubcomplex Z P).preimage (sliceEnd z) = fullSubcomplex (slice z) P' :=
    preimage_fullSubcomplex_eq (sliceEnd z) (𝟙 _) fun _ => Iff.rfl
  have hmem := fun i => mem_unitArrows_comp A π (e i)
  rw [hPR, ← sliceMap_sliceEnd]
  refine key (sliceMap A z) hci ?_ he P' a (fun i => (h i).1) (fun v => (hu' v).choose)
    (fun ε => ?_) (fun i => ?_) fun i => ?_
  · exact isInvertibleEdge_of_edge_eq (f := (SSet.Edge.id z).map A)
      ((congrArg (A.app _) hc).symm.trans (map_sliceEdge_edge A z c))
      ((InfinityCat.isInvertibleEdge_id z).map A)
  · let ε' : SSet.Edge ((fullSubcomplex (slice z) P' : SSet.{u + 1}).δ 1 ε).1
      ((fullSubcomplex (slice z) P' : SSet.{u + 1}).δ 0 ε).1 := SSet.Edge.mk ε.1 rfl rfl
    exact (hu' _).choose_spec.2 _ ((hmem _ _).1 (mem_unitArrows_of_edge _ ε'
      ((hmem _ _).2 (hu' _).choose_spec.1)))
  · exact ((hu' (a i)).choose_spec.2 i ((hmem i (a i).1).1 (ha i))).symm
  · refine isStronglyInitial_nested ?_ _ (h i).2
    rintro w rfl
    exact (hmem _ _).2 (hu' w).choose_spec.1

end SatakeTheory
