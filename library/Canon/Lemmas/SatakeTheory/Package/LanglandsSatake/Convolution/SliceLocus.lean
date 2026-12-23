import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SemismallPieces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocusBase
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SliceLoop

/-!
# A slice meets the locus of loop graphs in its part over the bounded loops

Let `D` be the slice data of a local section of loops over the open copy `u` of `Spec R`, and `C`
a family over `S` whose rational values are the jets of arcs. A graph of a bounded loop over the
open is a value of the slice, and a value of the slice over a bounded loop is a graph of one. So
the locus of loop graphs over the open lies in the slice, and is its part over the closure of the
bounded loops.

## Main results

* `LanglandsSatake.SliceData.mem_range_point_of_mem_loopGraphLocus`
* `LanglandsSatake.SliceData.point_mem_loopGraphLocus`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake.SliceData

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {M N : ℕ} {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
  [Algebra R S] [Algebra k S] [IsScalarTower k R S] (D : SliceData ρ M (M + N) R)
  (C : ∀ j, Matrix (ρ.Slots j M) (ρ.Slots j M) S) (hC : ∀ j, IsUnit (C j).det)
  (u : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient (M + N) k).left) [IsOpenImmersion u]
  (hu : u ≫ (ρ.latticeAmbient (M + N) k).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
  (hsec : ∀ (ψ : R →ₐ[k] k) (γ : LoopGroup k H k), ρ.IsBounded N γ →
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u = (ρ.loopPoint (M + N) γ).left →
    ∃ y : LoopGroup k H k, γ⁻¹ * y ∈ (ArcGroup.toLoopGroup k H k).range ∧
      ρ.IsBounded N y ∧
      (∀ j p, (fun q => ψ (D.image j p q)) = translateClass ρ y j (M + N)
        (Pi.single p.down.1 (HahnSeries.single ((p.down.2.1 : ℤ) - M) 1))) ∧
      ∀ j, Submodule.span k (Set.range ((D.upper j).map ψ).row) =
        upperImage ρ y j M (M + N))

omit [IsAlgClosed k] [IsScalarTower k R S] in
include hu hsec in
/-- **The locus over the open lies in the slice**, if every jet of an arc is a value of `C`. -/
theorem mem_range_point_of_mem_loopGraphLocus
    (hlift : ∀ (ψ : R →ₐ[k] k) (η : ArcGroup k H k), ∃ ψ' : S →ₐ[k] k,
      ψ'.toRingHom.comp (algebraMap R S) = ψ.toRingHom ∧
        ∀ j, (C j).map ψ' = (ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M)))
    (hclosed : ∀ p ∈ closure (Set.range (D.point C hC)),
      p ∈ (graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange → p ∈ Set.range (D.point C hC))
    {p : (graphAmbient ρ M (M + N)).left} (hp : p ∈ loopGraphLocus ρ M N)
    (hpu : (graphLattice ρ M (M + N)).left p ∈ u.opensRange) :
    p ∈ Set.range (D.point C hC) := by
  refine hclosed p (closure_mono ?_
    (((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).2.inter_closure ⟨hpu, hp⟩)) hpu
  rintro _ ⟨hγu, ⟨γ, hγ⟩, rfl⟩
  have hq : (graphPoint ρ M N γ hγ).left ≫ (graphLattice ρ M (M + N)).left =
      (ρ.loopPoint (M + N) γ).left :=
    congrArg Over.Hom.left (graphPoint_graphLattice ρ hγ)
  have hrange : Set.range (ρ.loopPoint (M + N) γ).left ⊆ Set.range u := by
    rintro _ ⟨o, rfl⟩
    rw [← hq, Scheme.Hom.comp_apply,
      Subsingleton.elim (α := Spec (CommRingCat.of k)) o (IsLocalRing.closedPoint k)]
    exact hγu
  let ψ₀ := Spec.preimage (IsOpenImmersion.lift u _ hrange)
  have hψ₀ : Spec.map ψ₀ ≫ u = (ρ.loopPoint (M + N) γ).left := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hψc : CommRingCat.ofHom (algebraMap k R) ≫ ψ₀ = CommRingCat.ofHom (algebraMap k k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hu, ← Category.assoc, hψ₀]
    exact Over.w (ρ.loopPoint (M + N) γ)
  let ψ : R →ₐ[k] k :=
    { ψ₀.hom with commutes' := fun c => congrArg (fun f : CommRingCat.of k ⟶ _ => f.hom c) hψc }
  obtain ⟨y, ⟨η', hη'⟩, hy, hX, hY⟩ := hsec ψ γ hγ hψ₀
  have hγy : y * ArcGroup.toLoopGroup k H k η'⁻¹ = γ := by
    rw [map_inv, hη', mul_inv_rev, inv_inv, mul_inv_cancel_left]
  obtain ⟨ψ', hψ', hC'⟩ := hlift ψ η'⁻¹
  have hval := D.point_eq_graphPoint ρ C hC ψ' η'⁻¹ (hγy.symm ▸ hγ)
    (fun j p => (funext fun q => RingHom.congr_fun hψ' _).trans (hX j p))
    (fun j => by
      rw [show (ψ' ∘ algebraMap R S : R → k) = ψ from funext fun r => RingHom.congr_fun hψ' r]
      exact hY j) hC'
  refine ⟨Spec.map (CommRingCat.ofHom ψ'.toRingHom) (IsLocalRing.closedPoint k), ?_⟩
  refine (congrArg (fun f : Spec (CommRingCat.of k) ⟶ (graphAmbient ρ M (M + N)).left =>
    f (IsLocalRing.closedPoint k)) hval).trans ?_
  subst hγy
  rfl

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

omit [IsOpenImmersion u] in
include hu hsec hG P in
/-- **The part of the slice over the bounded loops lies in the locus**, if every rational value
of `C` is the jet of an arc. -/
theorem point_mem_loopGraphLocus [Algebra.FiniteType k S]
    (hjet : ∀ ψ' : S →ₐ[k] k, ∃ η : ArcGroup k H k,
      ∀ j, (C j).map ψ' = (ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M)))
    (hpq : D.point C hC ≫ (graphLattice ρ M (M + N)).left =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u)
    {x : Spec (CommRingCat.of S)}
    (hx : (graphLattice ρ M (M + N)).left (D.point C hC x) ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) :
    D.point C hC x ∈ loopGraphLocus ρ M N := by
  let Y : Over (Spec (CommRingCat.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k S)))
  have : LocallyOfFiniteType Y.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 inferInstance)
  have := ρ.smooth_latticeAmbient (M + N) k
  refine subset_of_forall_point (X := Y)
    (S := (fun o => (graphLattice ρ M (M + N)).left (D.point C hC o)) ⁻¹'
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))
    (T := D.point C hC ⁻¹' loopGraphLocus ρ M N) ?_ ?_ (fun z hz => ?_) hx
  · exact isClosed_closure.preimage
      ((graphLattice ρ M (M + N)).left.continuous.comp (D.point C hC).continuous)
  · exact (isClosed_loopGraphLocus ρ M N).preimage (D.point C hC).continuous
  let ψ₀ := Spec.preimage z.left
  have hψ₀ : Spec.map ψ₀ = z.left := Spec.map_preimage _
  have hψc : CommRingCat.ofHom (algebraMap k S) ≫ ψ₀ = CommRingCat.ofHom (algebraMap k k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ₀]
    exact Over.w z
  let ψ' : S →ₐ[k] k :=
    { ψ₀.hom with commutes' := fun c => congrArg (fun f : CommRingCat.of k ⟶ _ => f.hom c) hψc }
  let ψ : R →ₐ[k] k := ψ'.comp (IsScalarTower.toAlgHom k R S)
  have hval : Spec.map (CommRingCat.ofHom ψ'.toRingHom) = z.left := hψ₀
  have he : z.left ≫ D.point C hC ≫ (graphLattice ρ M (M + N)).left =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u := by
    rw [hpq, ← hval, ← Category.assoc, ← Spec.map_comp]
    rfl
  let w : rationalPointObj (k := k) ⟶ ρ.latticeAmbient (M + N) k :=
    Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u) (by
      rw [Category.assoc, hu, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show ψ.toRingHom.comp (algebraMap k R) = algebraMap k k from RingHom.ext ψ.commutes]
      rfl)
  have hw : w.left.base (IsLocalRing.closedPoint k) =
      (graphLattice ρ M (M + N)).left (D.point C hC (z.left (IsLocalRing.closedPoint k))) :=
    (congrArg (fun f : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient (M + N) k).left =>
      f (IsLocalRing.closedPoint k)) he).symm
  obtain ⟨γ, hγ, hγe⟩ := (closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (N := N)
    (by omega)).subset ⟨(hw ▸ hz : w.left.base (IsLocalRing.closedPoint k) ∈ _),
      closedPoint_mem_closedPoints w⟩
  have hwγ : w = ρ.loopPoint (M + N) γ := eq_of_closedPoint_eq hγe.symm
  obtain ⟨y, -, hy, hX, hY⟩ := hsec ψ γ hγ (congrArg Over.Hom.left hwγ)
  obtain ⟨η, hη⟩ := hjet ψ'
  have hbd : ρ.IsBounded N (y * ArcGroup.toLoopGroup k H k η) := by
    simpa using hy.arc_mul_mul_arc 1 η
  have hpt := D.point_eq_graphPoint ρ C hC ψ' η hbd hX hY hη
  refine subset_closure ⟨⟨_, hbd⟩, ?_⟩
  rw [hval] at hpt
  exact (congrArg (fun f : Spec (CommRingCat.of k) ⟶ (graphAmbient ρ M (M + N)).left =>
    f (IsLocalRing.closedPoint k)) hpt).symm

end SatakePackage.LanglandsSatake.SliceData

end
