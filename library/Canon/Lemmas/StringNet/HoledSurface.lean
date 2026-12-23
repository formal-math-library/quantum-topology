import Canon.Lemmas.Published5.StringNet.BoxProductMap
import Canon.Lemmas.Published5.StringNet.ExtendedSurface
import Canon.Lemmas.StringNet.ExtendedGroundStates
import Canon.Lemmas.TensorCat.Equivalence.LeftDual
import Canon.Lemmas.TensorCat.Equivalence.Simples

/-!
# String nets on a surface with boundary circles and the extended Turaev–Viro space

The string-net space `StringNet.extendedClosedSpace` lives on a closed surface with marked points.
Here the result about it is carried over to the surface without small discs round the marked
points, whose boundary circles carry objects of the Drinfeld centre.

## Main result

* `StringNet.exists_equivalence_boundarySpace_equiv_turaevViroSpace`: Kirillov's Theorems 6.4 and
  7.3 for graphs drawn on the annulus and on the surface with boundary circles.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents Set
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open scoped Manifold

universe w s v u t

namespace StringNet

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **Excitations of the Levin–Wen model and the extended Turaev–Viro space, on the surface with
boundary circles** (Kirillov, Theorems 6.4 and 7.3). The category of coloured points on the circle
and string nets on the annulus, completed under finite sums and idempotents, is equivalent to the
Drinfeld centre of `C`, so that the simple objects correspond. One such equivalence `K` serves all
surfaces: let `S` be a closed oriented surface with a cell decomposition, some of whose faces are
labelled by objects `Y f` of the centre. Cut small discs round their marked points out of `S`, which
lie in any disjoint discs with these centres. The string nets of the surface so obtained, with the
boundary value `K (Y f)` at the circle of `f`, form the Turaev–Viro space of the labels `(Y f)*`.

The circles are read as the boundaries of the discs: `K X` is the boundary value where strands of
colour `X` enter the surface, so strands of the dual colour leave it there. -/
theorem exists_equivalence_boundarySpace_equiv_turaevViroSpace :
    ∃ K : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C)),
      (∃ b : SimpleClass (DrinfeldCenter C) ≃ SimpleClass (Karoubi (Mat_ (CircleCat k C))),
        ∀ a, Nonempty (K.functor.obj a.out ≅ (b a).out)) ∧
      ∀ (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
        {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
        [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Nonempty S] {σ : SurfaceOrientation S}
        {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
        {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
        {A : Type} [Fintype A] {Y : F → Option (DrinfeldCenter C)} (α : A ≃ {f | (Y f).isSome}),
        (Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) →
        ∀ {g : A → ℂ → S} (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
          (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)),
          (∀ a, g a squareCentre = Δ.point (M.vert (base.1 (α a)))) →
          Nonempty (BoundarySpace k (squareCollars hd hg)
            (boxProduct k fun a => K.functor.obj ((Y (α a)).get (α a).2)) ≃ₗ[k]
              extendedTuraevViroSpace k M o base
                (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C)) r) := by
  obtain ⟨K, hK⟩ := exists_centreEquivalence C (k := k)
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero (C := C) k
  obtain ⟨D, hD⟩ := exists_equivalence_leftDual k (DrinfeldCenter C)
  refine ⟨D.trans K, ⟨SimpleClass.equivOfEquivalence (D.trans K), fun a => ?_⟩,
    fun r _ _ _ _ _ _ _ _ _ _ _ _ _ o _ Δ _ _ Y α hY _ hd hg hc => ?_⟩
  · obtain ⟨f⟩ := SimpleClass.nonempty_out_map_iso (D.trans K).functor a
    exact ⟨f.symm⟩
  · obtain ⟨e⟩ := nonempty_squareCollars_equiv_extendedClosedSpace o hK Δ hY α hd hg hc
    obtain ⟨e'⟩ := nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace k _ o _ Y r
    obtain ⟨d⟩ := nonempty_boundarySpace_boxProduct_equiv k (squareCollars hd hg)
      fun a => (hD ((Y (α a)).get (α a).2)).map K.functor.mapIso
    exact ⟨d.trans (e.trans e')⟩

end StringNet
