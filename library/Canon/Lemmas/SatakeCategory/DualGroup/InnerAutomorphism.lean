/-
An automorphism of a connected reductive group that fixes every irreducible representation is
inner.
-/
import Canon.Lemmas.Comodule.Tannaka.Autoequivalence
import Canon.Lemmas.Comodule.Tannaka.FixedWeights
import Canon.Lemmas.SatakeCategory.DualGroup.FrameAutomorphism
import Canon.Lemmas.SatakeCategory.DualGroup.PinnedEndomorphism

/-!
# Automorphisms fixing every irreducible representation

Let `G = Spec H` be connected with a root decomposition and a triangular frame for a torus. An
automorphism of `G` along which every irreducible representation restricts to an isomorphic one is
conjugation by a point. Indeed one may assume that it keeps the torus, permutes the simple roots
and fixes the sum of the simple root vectors; it then fixes the highest weights, hence the torus
pointwise, and rigidity makes it the identity. So a monoidal autoequivalence of the representations
that fixes every irreducible one is monoidally isomorphic to the identity: the input to the
uniqueness of a Satake functor up to a local system for the centre of the dual group.

## Main results

* `RootPairing.Base.WeightRep.exists_sub_rootSum_eq`: weights lie below the singular one.
* `HopfAlgebra.TriangularFrame.exists_eq_pointConjugationEquiv`: the automorphism is inner.
* `HopfAlgebra.TriangularFrame.exists_monoidal_iso_id_corestrict`: it acts as the identity on
  representations, up to a monoidal isomorphism.
-/

noncomputable section

open CategoryTheory WithConv HopfAlgebra

universe u

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  [P.IsReduced] {k : Type*} [Field k] [CharZero k] {b : P.Base} {V : Type*} [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] {ρ : WeightRep k b V}

omit [Fintype ι] [P.IsReduced] [CharZero k] [FiniteDimensional k V] in
/-- A weight of a representation spanned by lowerings of a singular vector lies below its
weight. -/
theorem exists_sub_rootSum_eq {μ ν : X} {v : V} (hv : v ∈ ρ.wt μ) (htop : ρ.lowerSpan v = ⊤)
    (hν : ρ.wt ν ≠ ⊥) : ∃ w, μ - b.rootSum w = ν := by
  by_contra! h
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hν
  have hle : ρ.lowerSpan v ≤ LinearMap.ker (ρ.component ν) := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ρ.component_apply_of_mem ν (ρ.lowerVec_mem hv w),
      if_neg (h w)])
  have h0 := LinearMap.mem_ker.1 (hle (htop ▸ Submodule.mem_top : x ∈ _))
  rw [ρ.component_apply_of_mem ν hx, if_pos rfl] at h0
  exact hx0 h0

end RootPairing.Base.WeightRep

namespace FDComod

/-- Two corestrictions in a row are one. -/
def corestrictObjComp {k A B C : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing B]
    [Bialgebra k B] [CommRing C] [Bialgebra k C] {f : A →ₗc[k] B} {g : B →ₗc[k] C}
    {h : A →ₗc[k] C} (hh : ∀ a, g (f a) = h a) (M : FDComod k A) :
    corestrictObj g (corestrictObj f M) ≅ corestrictObj h M :=
  isoOfLinearEquiv (M := corestrictObj g (corestrictObj f M)) (N := corestrictObj h M)
    (LinearEquiv.refl k M.carrier) (by
      have h1 : h.toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
        LinearMap.ext fun a => (hh a).symm
      have h2 := LinearMap.lTensor_comp M g.toLinearMap f.toLinearMap
      rw [← h1] at h2
      exact LinearMap.ext fun v => (LinearMap.congr_fun h2 (M.coact v)).trans
        (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := C) (N := M)) _).symm)

end FDComod

namespace HopfAlgebra.TriangularFrame

open RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι Y : Type*} [AddCommGroup Y]
  [Fintype ι] {P : RootDatum ι X Y} [P.IsReduced] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {b : P.Base} (T : TriangularFrame φ b) (F : RootDecomposition φ P)

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- A point conjugates its conjugation to the identity. -/
theorem _root_.HopfAlgebra.pointConjugationEquiv_relation (g : H →ₐ[k] k) (ψ : H →ₗ[k] k) :
    toConv g.toLinearMap * toConv ψ =
      toConv (ψ ∘ₗ (pointConjugationEquiv g : H →ₐc[k] H).toCoalgHom.toLinearMap) *
        toConv g.toLinearMap := by
  rw [show toConv (ψ ∘ₗ (pointConjugationEquiv g : H →ₐc[k] H).toCoalgHom.toLinearMap) =
      toConv g.toLinearMap * toConv ψ * toConv (pointInv g).toLinearMap from
    ofConv_injective (LinearMap.ext fun x => apply_pointConjugation g (toConv ψ) x), mul_assoc,
    toConv_pointInv_mul_toLinearMap, mul_one]

include T F

/-- **An automorphism that fixes every irreducible representation is inner.** -/
theorem exists_eq_pointConjugationEquiv (a : H ≃ₐc[k] H)
    (ha : ∀ M : FDComod k H, Simple M →
      Nonempty (FDComod.corestrictObj (a : H →ₐc[k] H).toCoalgHom M ≅ M)) :
    ∃ g : H →ₐ[k] k, a = pointConjugationEquiv g := by
  classical
  have : Fintype b.support := inferInstance
  obtain ⟨g, f, σ, hf, hσ, hsum⟩ := T.exists_trans_fixing F a
  set a' := (pointConjugationEquiv g).trans a
  let r : X → X → Prop := fun x y => ∃ w, x + b.rootSum w = y
  have : Std.Antisymm r := ⟨fun x y ⟨v, hv⟩ ⟨w, hw⟩ => by
    have h0 : b.rootSum v + b.rootSum w = 0 := by
      rw [← hv, add_assoc] at hw
      simpa using hw
    have hh := congrArg (fun z => P.toLinearMap z b.flip.twoRho) h0
    simp only [map_add, LinearMap.add_apply, Base.rootSum_height, map_zero,
      LinearMap.zero_apply] at hh
    have : v = [] := List.length_eq_zero_iff.1 (by omega)
    rw [← hv, this, Base.rootSum_nil, add_zero]⟩
  have hrootSum : ∀ w, f (b.rootSum w) = b.rootSum (w.map σ) := by
    intro w
    induction w with
    | nil => simp
    | cons i w ih => simp only [List.map_cons, Base.rootSum_cons, map_add, hσ, ih]
  obtain ⟨η, -⟩ := (FDComod.exists_monoidal_iso_id_corestrict_iff
    (pointConjugationEquiv g : H →ₐc[k] H)).2 ⟨g, pointConjugationEquiv_relation g⟩
  have hiso : ∀ M : FDComod k H, Simple M →
      Nonempty (FDComod.corestrictObj (a' : H →ₐc[k] H).toCoalgHom M ≅ M) := fun M hM => by
    obtain ⟨e⟩ := ha M hM
    exact ⟨(FDComod.corestrictObjComp (fun _ => rfl) M).symm ≪≫
      (FDComod.corestrict (a : H →ₐc[k] H).toCoalgHom).mapIso (η.app M).symm ≪≫ e⟩
  have hex : ∀ s : {s // T.IsHighest s}, ∃ N : FDComod k H, Simple N ∧
      ∃ x : N, (T.weightRep N).IsSingular s.1 x ∧ x ≠ 0 := fun ⟨s, M, v, hv, hv0⟩ =>
    exists_simple_isSingular hv hv0
  choose L hL x hx hx0 using hex
  have hgen : AddSubgroup.closure (Set.range fun s : {s // T.IsHighest s} => s.1) = ⊤ :=
    eq_top_iff.2 fun z _ => by
      obtain ⟨s, t, hs, ht, rfl⟩ := exists_isHighest_add_eq (F := T) z
      simpa using sub_mem
        (AddSubgroup.subset_closure (Set.mem_range_self
          (f := fun s : {s // T.IsHighest s} => s.1) ⟨z + s, ht⟩))
        (AddSubgroup.subset_closure (Set.mem_range_self
          (f := fun s : {s // T.IsHighest s} => s.1) ⟨s, hs⟩))
  have hfid : f.toAddMonoidHom = AddMonoidHom.id X :=
    FDComod.eq_id_of_forall_iso_corestrict (τ := φ) (φ := (a' : H →ₐc[k] H)) (r := r)
      (f := f.toAddMonoidHom) hf f.injective
      (fun z y ⟨w, hw⟩ => ⟨w.map σ, by
        rw [← hrootSum, AddEquiv.coe_toAddMonoidHom, ← map_add, hw]⟩)
      L (fun s => s.1) (fun s => hiso _ (hL s))
      (fun s => (Submodule.ne_bot_iff _).2 ⟨x s, (hx s).mem, hx0 s⟩)
      (fun s χ hχ => by
        obtain ⟨w, hw⟩ := Base.WeightRep.exists_sub_rootSum_eq (ρ := T.weightRep (L s)) (hx s).mem
          (((simple_iff_isSimple (F := T)).1 (hL s)).lowerSpan_eq_top (hx s) (hx0 s)) hχ
        exact ⟨w, by rw [← hw, sub_add_cancel]⟩) hgen
  have hid := SatakeCategory.eq_id_of_frame T (a' : H →ₐc[k] H) (fun z => by
    have h := hf z
    rwa [hfid, AddMonoidAlgebra.mapDomainBialgHom_id] at h) hsum
  refine ⟨pointInv g, DFunLike.ext _ _ fun z => ?_⟩
  have h := DFunLike.congr_fun hid ((pointConjugationEquiv g).symm z)
  change a (pointConjugationEquiv g ((pointConjugationEquiv g).symm z)) = _ at h
  rw [BialgEquiv.apply_symm_apply] at h
  exact h

/-- Restriction along such an automorphism is monoidally isomorphic to the identity. -/
theorem exists_monoidal_iso_id_corestrict (a : H ≃ₐc[k] H)
    (ha : ∀ M : FDComod k H, Simple M →
      Nonempty (FDComod.corestrictObj (a : H →ₐc[k] H).toCoalgHom M ≅ M)) :
    ∃ e : 𝟭 (FDComod k H) ≅ FDComod.corestrict (a : H →ₐc[k] H).toCoalgHom,
      NatTrans.IsMonoidal e.hom := by
  obtain ⟨g, rfl⟩ := T.exists_eq_pointConjugationEquiv F a ha
  exact (FDComod.exists_monoidal_iso_id_corestrict_iff _).2
    ⟨g, pointConjugationEquiv_relation g⟩

end HopfAlgebra.TriangularFrame
