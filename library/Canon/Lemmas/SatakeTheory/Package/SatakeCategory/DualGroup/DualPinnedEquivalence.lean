import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum

/-!
# The dual pinned group from the weights of the intermediate extensions

Let `(Spec Hd, Pd)` be dual to the pinned group `(Spec H, P)`. For a semisimple monoidal category
with a functor to vector spaces graded by cocharacters it suffices to know: the objects `IC μ`,
one for each dominant `μ`, are the simple ones, the weights of `IC μ` are the translations in the
closure of the orbit of `t^μ`, and the operator of degree two does not kill every vector of an
antidominant weight of the orbit unless that weight is orthogonal to all roots. The category is
then that of the representations of the dual group, weights and operator matching the torus and
the sum of the pinning vectors.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits RootPairing HopfAlgebra AlgebraicGeometry

universe w

namespace SatakePackage.HopfAlgebra.BorelTorus

open _root_.HopfAlgebra.BorelTorus

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {H : Type w} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type w} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) {ι : Type w}
  {R : RootDatum ι X (Module.Dual ℤ X)} {b : R.Base}

/-- Dominance, the order and the degree of cocharacters in a based root datum of the group. -/
theorem cocharacter_data (hH : IsReductive k H) (hev : ∀ x l, R.toLinearMap x l = l x)
    (hR : P.HasBasedRootDatum R b) :
    (∀ i : b.support, P.IsCoroot (R.root i) (R.coroot i).toAddMonoidHom ∧
      (R.coroot i).toAddMonoidHom P.twoRho = 2) ∧
    (∀ l : Module.Dual ℤ X,
      P.IsDominant l.toAddMonoidHom ↔ ∀ i : b.support, 0 ≤ l (R.root i)) ∧
    ∀ l m : Module.Dual ℤ X, P.DominanceLE l.toAddMonoidHom m.toAddMonoidHom →
      m - l ∈ AddSubmonoid.closure (R.coroot '' b.support) := by
  have := hH.1
  obtain ⟨ι₁, _, D, b₁, F, -, -, -, _, hev₁, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  have hco : ∀ i : ι, P.IsCoroot (R.root i) (R.coroot i).toAddMonoidHom := fun i => by
    have h := hR.isCoroot i
    rwa [show (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom = (R.coroot i).toAddMonoidHom from
      AddMonoidHom.ext fun x => hev x _] at h
  have hsupp : R.root '' b.support = D.P.root '' b₁.support :=
    hR.image_support.trans hbrd.image_support.symm
  have hmatch : ∀ j ∈ b₁.support, ∃ i ∈ b.support,
      (R.coroot i).toAddMonoidHom = D.P.coroot j := fun j hj => by
    obtain ⟨i, hi, he⟩ := hsupp.ge (Set.mem_image_of_mem _ hj)
    exact ⟨i, hi, (hco i).unique P (he ▸ isCoroot_coroot hev₁ hbrd j)⟩
  refine ⟨fun i => ⟨hco i, ?_⟩, fun l => ?_, fun l m h => ?_⟩
  · obtain ⟨j, hj, he⟩ := hsupp.le (Set.mem_image_of_mem _ i.2)
    rw [(hco i).unique P (he ▸ isCoroot_coroot hev₁ hbrd j)]
    exact coroot_twoRho hev₁ hpos hj
  · rw [BorelTorus.isDominant_iff hev₁ hpos]
    refine ⟨fun h i => ?_, fun h j hj => ?_⟩
    · obtain ⟨j, hj, he⟩ := hsupp.le (Set.mem_image_of_mem _ i.2)
      have hl := h j hj
      rw [RootPairing.root', hev₁, he] at hl
      exact hl
    · obtain ⟨i, hi, he⟩ := hsupp.ge (Set.mem_image_of_mem _ hj)
      rw [RootPairing.root', hev₁, ← he]
      exact h ⟨i, hi⟩
  · have h' := (dominanceLE_iff hev₁ hbrd hpos).1 h
    have hle : b₁.corootCone ≤ (AddSubmonoid.closure (R.coroot '' b.support)).map
        (addMonoidHomLequivInt ℤ).symm.toAddEquiv.toAddMonoidHom := by
      refine AddSubmonoid.closure_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, hi, he⟩ := hmatch j hj
      exact ⟨R.coroot i, AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hi), he⟩
    obtain ⟨x, hx, he⟩ := hle h'
    have hx' : m - l = x := LinearMap.ext fun z => (DFunLike.congr_fun he z).symm
    exact hx' ▸ hx

end SatakePackage.HopfAlgebra.BorelTorus
