import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.ClopenSubfunctor
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Exhausted
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.AffineGrassmannian.QuotientIso

/-!
# Bands as pieces of `LG/L⁺G`

For a matrix model the classes whose lattice lies in the band of width `N` form a closed
subfunctor of `LG/L⁺G` that is a projective scheme, and these pieces exhaust it.  A set of
`k`-points that is open and closed in each piece is closed.

## Main results

* `HopfAlgebra.MatrixModel.exists_bandPieces`: the pieces.
* `HopfAlgebra.MatrixModel.exists_bandPieces_lattice`: the pieces and their lattices.
* `HopfAlgebra.MatrixModel.exists_bandPieces_clopen`: with the criterion for clopen sets.
-/

noncomputable section

universe u

open CategoryTheory Opposite PowerSeries AlgebraicGeometry Topology

namespace SatakePackage.HopfAlgebra.MatrixModel

open _root_.HopfAlgebra

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  (M : MatrixModel k H)

/-- The pieces of `LG/L⁺G` given by the bands, with the lattices of their points. -/
theorem exists_bandPieces_lattice :
    ∃ (e : loopQuotient k H ≅ M.latticeFunctor ⋙ uliftFunctor.{u + 1})
      (B : ℕ → Subfunctor (loopQuotient k H)) (G : ℕ → Over (Spec (CommRingCat.of k)))
      (ι : ∀ N, schemePointsUlift.{u, u + 1} (G N) ⟶ loopQuotient k H),
      (∀ N R, Function.Injective ((ι N).app R)) ∧ (∀ N R, (B N).obj R = Set.range ((ι N).app R)) ∧
      (∀ N R, ∀ x ∈ (B N).obj R, x ∈ (B (N + 1)).obj R) ∧
      (∀ R x, ∃ N, x ∈ (B N).obj R) ∧
      (∀ N, IsProjectiveOver
        (Over.homMk (G N).hom : G N ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))) ∧
      (∀ N R x, x ∈ (B N).obj R ↔ InBand (X : (R : Type u)⟦X⟧) N (e.hom.app R x).down.1) ∧
      ∀ (R : CommAlgCat.{u} k) (g : LoopGroup k H R),
        (e.hom.app R (loopQuotientPoint k H R g)).down.1 =
          pointLattice (R : Type u)⟦X⟧ M.c g.1.ofConv := by
  obtain ⟨e, he⟩ := M.exists_loopQuotient_iso
  choose Z hZ eZ using M.exists_bandScheme
  let ι : ∀ N, schemePointsUlift.{u, u + 1} (Z N) ⟶ loopQuotient k H := fun N =>
    Functor.whiskerRight ((eZ N).some.hom ≫ (M.bandSubfunctor N).ι) uliftFunctor.{u + 1} ≫ e.inv
  let B : ℕ → Subfunctor (loopQuotient k H) := fun N =>
    { obj := fun R => {x | InBand (X : (R : Type u)⟦X⟧) N ((e.hom.app R x).down).1}
      map := fun {R S} φ x hx => by
        show InBand _ N _
        rw [NatTrans.naturality_apply e.hom φ x]
        exact M.inBand_map φ hx }
  have hinj : ∀ N R, Function.Injective ((ι N).app R) := fun N R a b h => by
    have h' := congrArg (fun x => (e.hom.app R x).down) h
    change ((e.hom.app R (e.inv.app R _)).down) = (e.hom.app R (e.inv.app R _)).down at h'
    rw [Iso.inv_hom_id_app_apply, Iso.inv_hom_id_app_apply] at h'
    exact ULift.down_injective
      ((ConcreteCategory.bijective_of_isIso (C := Type u) ((eZ N).some.hom.app R)).1
        (Subtype.ext h'))
  have hB : ∀ N R, (B N).obj R = Set.range ((ι N).app R) := fun N R => by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, hy⟩ :=
        (ConcreteCategory.bijective_of_isIso (C := Type u) ((eZ N).some.hom.app R)).2
          ⟨(e.hom.app R x).down, hx⟩
      refine ⟨ULift.up y, ?_⟩
      show e.inv.app R (ULift.up ((eZ N).some.hom.app R y).1) = x
      rw [hy]
      exact Iso.hom_inv_id_app_apply e R x
    · rintro ⟨z, rfl⟩
      show InBand _ N ((e.hom.app R (e.inv.app R _)).down).1
      rw [Iso.inv_hom_id_app_apply]
      exact ((eZ N).some.hom.app R z.down).2
  refine ⟨e, B, Z, ι, hinj, hB, fun N R x hx => InBand.mono _ N.le_succ hx, fun R x => ?_,
    fun N => hZ N _, fun N R x => Iff.rfl, fun R g => ?_⟩
  · exact (e.hom.app R x).down.2.1.exists_inBand (X : (R : Type u)⟦X⟧)
  · rw [he]
    rfl

/-- The pieces of `LG/L⁺G` given by the bands. -/
theorem exists_bandPieces :
    ∃ (B : ℕ → Subfunctor (loopQuotient k H)) (G : ℕ → Over (Spec (CommRingCat.of k)))
      (ι : ∀ N, schemePointsUlift.{u, u + 1} (G N) ⟶ loopQuotient k H),
      (∀ N R, Function.Injective ((ι N).app R)) ∧ (∀ N R, (B N).obj R = Set.range ((ι N).app R)) ∧
      (∀ N R, ∀ x ∈ (B N).obj R, x ∈ (B (N + 1)).obj R) ∧
      (∀ R x, ∃ N, x ∈ (B N).obj R) ∧
      (∀ N, IsProjectiveOver
        (Over.homMk (G N).hom : G N ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))) ∧
      ∀ (N : ℕ) (R : CommAlgCat.{u} k) (g : LoopGroup k H R),
        loopQuotientPoint k H R g ∈ (B N).obj R ↔
          InBand (X : (R : Type u)⟦X⟧) N (pointLattice (R : Type u)⟦X⟧ M.c g.1.ofConv) := by
  obtain ⟨e, B, G, ι, hinj, hB, hmono, hex, hproj, hmem, hlat⟩ := M.exists_bandPieces_lattice
  exact ⟨B, G, ι, hinj, hB, hmono, hex, hproj, fun N R g => by rw [hmem, hlat]⟩

variable [IsAlgClosed k]

attribute [local instance] zariskiTopologyPoints

/-- **The bands as projective closed subfunctors**, and closedness of sets that are open and
closed in each band. -/
theorem exists_bandPieces_clopen :
    ∃ (B : ℕ → Subfunctor (loopQuotient k H)) (G : ℕ → Over (Spec (CommRingCat.of k))),
      (∀ N, IsClosedSubfunctor (B N)) ∧
      (∀ N, Nonempty (schemePointsUlift.{u, u + 1} (G N) ≅ (B N).toFunctor)) ∧
      (∀ N, LocallyOfFiniteType (G N).hom) ∧
      (∀ N, IsProjectiveOver
        (Over.homMk (G N).hom : G N ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))) ∧
      (∀ N R, ∀ x ∈ (B N).obj R, x ∈ (B (N + 1)).obj R) ∧
      (∀ R x, ∃ N, x ∈ (B N).obj R) ∧
      (∀ (N : ℕ) (R : CommAlgCat.{u} k) (g : LoopGroup k H R),
        loopQuotientPoint k H R g ∈ (B N).obj R ↔
          InBand (X : (R : Type u)⟦X⟧) N (pointLattice (R : Type u)⟦X⟧ M.c g.1.ofConv)) ∧
      ∀ s : Set ((loopQuotient k H).obj (CommAlgCat.of k k)),
        (∀ N, IsClosed (s ∩ (B N).obj (CommAlgCat.of k k)) ∧
          IsClosed ((B N).obj (CommAlgCat.of k k) \ s)) → IsClosed s := by
  obtain ⟨B, G, ι, hinj, hB, hmono, hex, hproj, hmem⟩ := M.exists_bandPieces
  have : ∀ N, IsProper (G N).hom := fun N => (hproj N).isProper
  have hmono' : ∀ m R z, ∃ z', (ι (m + 1)).app R z' = (ι m).app R z := fun m R z => by
    have h := hmono m R _ ((hB m R).ge ⟨z, rfl⟩)
    rwa [hB] at h
  have hex' : ∀ R x, ∃ m z, (ι m).app R z = x := fun R x => by
    obtain ⟨N, hN⟩ := hex R x
    rw [hB] at hN
    exact ⟨N, hN⟩
  refine ⟨B, G, fun N => isClosedSubfunctor_of_exhaustion ι hinj hmono' hex' N (hB N), fun N => ?_,
    fun N => inferInstance, hproj, hmono, hex, hmem, fun s hs => ?_⟩
  · obtain ⟨e, -⟩ := exists_iso_of_range_eq (ι N) (hinj N) fun R => (hB N R).symm
    exact ⟨e⟩
  obtain ⟨W, hW, hWs⟩ := exists_isClosedSubfunctor_of_isClopen ι hinj hmono' hex' (s := s) fun
      N => by
    obtain ⟨e, he⟩ := exists_iso_of_range_eq (ι N) (hinj N) fun R => (hB N R).symm
    have hcl : ∀ t : Set ((loopQuotient k H).obj (CommAlgCat.of k k)), IsClosed t →
        ∃ C : Set (G N).left, IsClosed C ∧
          ∀ y, (ι N).app (CommAlgCat.of k k) y ∈ t ↔ rationalImage y ∈ C := fun t ht => by
      obtain ⟨C, hC, hC'⟩ :=
          isClosed_induced_iff.1 (ht.preimage (continuous_closedPointEmbedding e))
      refine ⟨C, hC, fun y => ?_⟩
      have h := (Set.ext_iff.1 hC' (rationalImageEquiv y)).symm
      rwa [Set.mem_preimage, Set.mem_preimage, closedPointEmbedding_rationalImageEquiv, he,
        coe_rationalImageEquiv] at h
    obtain ⟨C₁, hC₁, h₁⟩ := hcl _ (hs N).1
    obtain ⟨C₂, hC₂, h₂⟩ := hcl _ (hs N).2
    have hy : ∀ y, (ι N).app (CommAlgCat.of k k) y ∈ (B N).obj (CommAlgCat.of k k) :=
      fun y => (hB N _).ge ⟨y, rfl⟩
    have hcompl : ∀ x, IsClosed {x} → (x ∈ C₂ ↔ x ∉ C₁) := fun x hx => by
      obtain ⟨y, rfl⟩ := range_rationalImage.{u, u + 1}.ge (mem_closedPoints_iff.2 hx)
      rw [← h₂, ← h₁, Set.mem_sdiff, Set.mem_inter_iff]
      simp only [hy y, true_and, and_true]
    have : JacobsonSpace (G N).left := LocallyOfFiniteType.jacobsonSpace (G N).hom
    refine ⟨C₁, ⟨hC₁, ?_⟩, fun y => Iff.trans ?_ (h₁ y)⟩
    · rw [← isClosed_compl_iff]
      convert hC₂ using 1
      ext x
      refine ⟨fun hx => ?_, fun hx₂ hx₁ => ?_⟩
      · by_contra hx₂
        obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ := nonempty_inter_closedPoints
          (Z := C₁ᶜ ∩ C₂ᶜ) ⟨x, hx, hx₂⟩
          (hC₁.isOpen_compl.inter hC₂.isOpen_compl).isLocallyClosed
        exact hz₂ ((hcompl z hz).2 hz₁)
      · obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ := nonempty_inter_closedPoints
          (Z := C₁ ∩ C₂) ⟨x, hx₁, hx₂⟩ (hC₁.inter hC₂).isLocallyClosed
        exact (hcompl z hz).1 hz₂ hz₁
    · rw [Set.mem_inter_iff]
      simp only [hy y, and_true]
  exact isClosed_zariskiTopologyPoints_iff.2 ⟨W, hW, hWs⟩

end SatakePackage.HopfAlgebra.MatrixModel
