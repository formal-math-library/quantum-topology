/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.LanglandsStatement.Semipurity.DeltaLocalization

/-!
# Adding a module on the boundary

Let `M` be the intermediate extension of the functions of a smooth locally closed subset `Y` and
`L ≠ 0` a holonomic module on the boundary of `Y`. The sum `M ⊞ L` is holonomic, lives on the
closure of `Y` and is the delta module of `Y` near `Y`; but `L` is a submodule and a quotient of it
on the boundary, so it is not the intermediate extension. In particular `IC_m ⊞ IC_l` is not
`IC_m` for dominant `l < m`.

## Main results

* `SatakeTheory.clauses_biprod_boundary`.
* `SatakeTheory.clauses_intersectionCohomology_biprod`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

section General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {M L : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
/-- Where `L` vanishes the sections of `M ⊞ L` are those of `M`. -/
theorem nonempty_dSections_biprod_equiv {V : X.left.Opens} (hL : IsZeroOn L V) :
    Nonempty (dSections M V ≃ₗ[differentialOperatorsOn X V] dSections (M ⊞ L) V) := by
  have := hL V le_rfl
  refine ⟨LinearEquiv.ofBijective ((biprod.inl : M ⟶ M ⊞ L).val.app (op V)).hom
    ⟨fun x y h => ?_, fun z => ⟨((biprod.fst : M ⊞ L ⟶ M).val.app (op V)).hom z, ?_⟩⟩⟩
  · have hl : ∀ w : dSections M V, ((biprod.fst : M ⊞ L ⟶ M).val.app (op V)).hom
        (((biprod.inl : M ⟶ M ⊞ L).val.app (op V)).hom w) = w :=
      fun w => congrArg (fun q : M ⟶ M => (q.val.app (op V)).hom w) biprod.inl_fst
    exact (hl x).symm.trans ((congrArg _ h).trans (hl y))
  · have h := DModuleMap.biprod_section_eq (M := M) (M' := L) V z
    refine Eq.trans ?_ h
    refine (add_zero _).symm.trans (congrArg (_ + ·) ?_)
    exact ((map_zero ((biprod.inr : L ⟶ M ⊞ L).val.app (op V)).hom).symm.trans
      (congrArg _ (this.elim _ _)))

variable [Smooth X.hom] {Y : Set X.left}

/-- **Adding a module on the boundary.** The sum has all properties of the intermediate extension
but that on submodules and quotients on the boundary. -/
theorem clauses_biprod_boundary (hY : IsLocallyClosed Y)
    (hM : IsIntermediateExtensionOfStructure X Y M) (hL : IsHolonomicDModule L)
    (hL0 : IsZeroOn L ⟨(closure (closure Y \ Y))ᶜ, isClosed_closure.isOpen_compl⟩)
    (hne : ¬ IsZero L) :
    IsHolonomicDModule (M ⊞ L) ∧
      IsZeroOn (M ⊞ L) ⟨(closure Y)ᶜ, isClosed_closure.isOpen_compl⟩ ∧
      (∀ x ∈ Y, ∃ (V : X.left.Opens) (hV : IsAffineOpen V) (n : ℕ)
        (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (S : Set (Fin n)),
        x ∈ V ∧ (∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) ∧
          Nonempty ((differentialOperatorsOn X V ⧸ deltaRelations hV c S)
            ≃ₗ[differentialOperatorsOn X V] dSections (M ⊞ L) V)) ∧
      ¬ IsIntermediateExtensionOfStructure X Y (M ⊞ L) := by
  have hbd : IsClosed (closure Y \ Y) :=
    isLocallyClosed_iff_isOpen_coborder.1 hY |> fun h => by
      simpa [coborder, isOpen_compl_iff] using h
  refine ⟨isHolonomicDModule_of_shortExact
      (ShortComplex.Splitting.ofHasBinaryBiproduct M L).shortExact hM.1 hL,
    hM.2.1.biprod fun V hV => hL0 V fun x hx hc => hV hx
      (closure_minimal Set.sdiff_subset isClosed_closure hc), fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨V, hV, n, c, S, hxV, hS, ⟨E⟩⟩ := hM.2.2.2 x hx
    obtain ⟨g, hg, hxg⟩ := hV.exists_basicOpen_le
      (⟨x, fun hc => (hbd.closure_eq ▸ hc).2 hx⟩ :
        (⟨(closure (closure Y \ Y))ᶜ, isClosed_closure.isOpen_compl⟩ : X.left.Opens)) hxV
    obtain ⟨E'⟩ := Semipurity.nonempty_deltaEquiv_basicOpen hV c g S hM.1.1.1 E
    obtain ⟨F⟩ := nonempty_dSections_biprod_equiv (M := M) (L := L) (V := X.left.basicOpen g)
      fun W hW => hL0 W (hW.trans hg)
    refine ⟨X.left.basicOpen g, hV.basicOpen g, n, basicOpenCoordinates X hV g c, S, hxg,
      fun y hy => (hS y (X.left.basicOpen_le g hy)).trans (forall₂_congr fun i _ => not_congr ?_),
      ⟨E'.trans F⟩⟩
    have h := X.left.basicOpen_res (c.coord i) (homOfLE (X.left.basicOpen_le g)).op
    exact ⟨fun hi => h.ge ⟨hy, hi⟩, fun hi => (h.le hi).2⟩
  · have h0 := (h.2.2.1 L hL.1.1 hL0).1 biprod.inr
    refine hne ((IsZero.iff_id_eq_zero L).2 ?_)
    rw [← biprod.inr_snd (X := M) (Y := L), h0, zero_comp]

end General

section Schubert

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {l m : X →+ ℤ}

include hG

/-- The cell of `m` is dense in its Schubert variety. -/
theorem closure_schubertCell (hm : P.IsDominant m) :
    closure (ρ.schubertCell P N m) = ρ.schubertVariety P N m :=
  subset_antisymm (closure_minimal Set.sdiff_subset isClosed_closure)
    (closure_mono fun _ hx => ((ρ.schubertCell_inter_closedPoints hG P hm).superset hx).1)

/-- The Schubert variety of a smaller cocharacter is in the boundary of the cell. -/
theorem schubertVariety_subset_boundary (hl : P.IsDominant l) (hm : P.IsDominant m)
    (hlm : P.DominanceLE l m) (hne : l ≠ m) (hb : ρ.IsBounded N (P.loopPoint m)) :
    ρ.schubertVariety P N l ⊆
      closure (closure (ρ.schubertCell P N m) \ ρ.schubertCell P N m) := by
  obtain ⟨s, hs, heq⟩ := ρ.exists_finset_schubertVariety_eq hG P (N := N) hm
    ((ρ.schubertPoints_nonempty_iff P).2 hb)
  rw [← closure_schubertCell hG P ρ hl, closure_schubertCell hG P ρ hm, heq]
  exact closure_mono fun x hx => ⟨Set.mem_biUnion ((hs l).2 ⟨hl, hlm⟩) hx,
    Set.disjoint_left.1 (ρ.disjoint_schubertCell hG P hl hm hne) hx⟩

variable {M L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- **`IC_m ⊞ IC_l` for `l < m` is not `IC_m`**, though it is an object of the Satake category at
the level that lives on the Schubert variety of `m` and is the delta module of the orbit near the
orbit. -/
theorem clauses_intersectionCohomology_biprod (hl : P.IsDominant l) (hm : P.IsDominant m)
    (hlm : P.DominanceLE l m) (hne : l ≠ m) (hM : ρ.IsIntersectionCohomology P N m M)
    (hL : ρ.IsIntersectionCohomology P N l L) :
    ρ.IsSatakeModule P N (M ⊞ L) ∧
      IsZeroOn (M ⊞ L) ⟨(closure (ρ.schubertCell P N m))ᶜ, isClosed_closure.isOpen_compl⟩ ∧
      (∀ x ∈ ρ.schubertCell P N m, ∃ (V : (ρ.latticeAmbient N k).left.Opens)
        (hV : IsAffineOpen V) (n : ℕ)
        (c : CoordinateSystem k Γ((ρ.latticeAmbient N k).left, V) (Fin n)) (S : Set (Fin n)),
        x ∈ V ∧ (∀ y ∈ V, y ∈ ρ.schubertCell P N m ↔
          ∀ i ∈ S, y ∉ (ρ.latticeAmbient N k).left.basicOpen (c.coord i)) ∧
          Nonempty ((differentialOperatorsOn (ρ.latticeAmbient N k) V ⧸ deltaRelations hV c S)
            ≃ₗ[differentialOperatorsOn (ρ.latticeAmbient N k) V] dSections (M ⊞ L) V)) ∧
      ¬ ρ.IsIntersectionCohomology P N m (M ⊞ L) := by
  have h0 : IsZeroOn L ⟨(closure (closure (ρ.schubertCell P N m) \ ρ.schubertCell P N m))ᶜ,
      isClosed_closure.isOpen_compl⟩ := fun V hV => hL.2.2.1 V fun x hx hc => hV hx
    (schubertVariety_subset_boundary hG P ρ hl hm hlm hne hM.1
      ((closure_schubertCell hG P ρ hl).subset hc))
  obtain ⟨_, hs⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hl hL
  have hz : ¬ IsZero L := fun h => Simple.not_isZero (X := (⟨L, _⟩ : DModule _))
    ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (h.eq_of_src _ _)))
  obtain ⟨-, h2, h3, h4⟩ := clauses_biprod_boundary (ρ.isLocallyClosed_schubertCell P m) hM.2
    hL.2.1 h0 hz
  exact ⟨(IsIntersectionCohomology.isSatakeModule hG P ρ hm hM).biprod
    (IsIntersectionCohomology.isSatakeModule hG P ρ hl hL), h2, h3, fun h => h4 h.2⟩

end Schubert

end SatakeTheory

end
