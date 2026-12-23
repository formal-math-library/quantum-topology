/-
Circle-like pieces in an infinite cyclic covering.
-/
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris
import Canon.Lemmas.SingularHomology.CyclicCoveringTrivial
import Canon.Lemmas.SingularHomology.CyclicCoveringWang
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.MayerVietoris

/-!
# Circle-like pieces in an infinite cyclic covering

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`.  This file
treats the open sets of the base that look like a circle: the union of two contractible open
sets `W₀`, `W₁` whose intersection is the union of two disjoint contractible open sets `T₀`,
`T₁`.  Going once around such a set lifts to a power `c` of the deck transformation: there are
points `y₀` over `T₀` and `y₁` over `T₁` such that `y₀` and `y₁` are joined by a path over `W₀`,
while `c +ᵥ y₀` and `y₁` are joined by a path over `W₁`.  When `c` is not zero, the preimage of
`W₀ ∪ W₁` has no homology in positive degrees; when moreover `|c|` is a power of a prime, the
deck transformation is reduced on its zeroth homology, because every point of the preimage is
joined in it to its translate by `c`.

## Main results

* `CyclicCovering.subsingleton_preimageHomology_one_union_of_joinedIn`: the preimage of
  `W₀ ∪ W₁` has no first homology when `c ≠ 0`, by the Mayer–Vietoris sequence.
* `CyclicCovering.isReducedAt_zero_of_joinedIn_vadd`: the deck transformation is reduced on
  the zeroth homology of the preimage of a set all of whose points are joined, in this preimage,
  to their translates by a fixed power of a prime.
* `CyclicCovering.isThin_union_of_joinedIn`, `CyclicCovering.isThin_inter_union_of_joinedIn`:
  the preimage of `W₀ ∪ W₁`, and of its intersection with a set `A` that meets the four pieces
  in contractible open sets, is thin when `|c|` is a power of a prime.
* `CyclicCovering.exists_joinedIn_of_path`: the integer `c` for a loop `γN * γB` of the base,
  made of a path in a set `N` and a path in a set `B`: its absolute value is the absolute value
  of the image of the loop under any epimorphism of the fundamental group onto the integers,
  if this does not depend on the epimorphism.
-/

open CategoryTheory AlgebraicTopology

namespace AlgebraicTopology

universe w v t

variable {R : Type v} [Ring R] (A : ModuleCat.{max w t} R)

/-- The map induced on singular homology by a composition of continuous maps is the composition
of the induced maps. -/
theorem singularHomologyFunctor_map_comp_apply {X X' X'' : Type w} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace X''] (k : ℕ) (g : C(X', X'')) (f : C(X, X'))
    (z : ((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj A).obj (TopCat.of X)) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj A).map
        (TopCat.ofHom (g.comp f))).hom z =
      (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj A).map (TopCat.ofHom g)).hom
        ((((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj A).map
          (TopCat.ofHom f)).hom z) := by
  rw [show TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g from rfl, Functor.map_comp]
  rfl

/-- If every point of a space lies in the image of one of two continuous maps, then every class
of its zeroth singular homology is the sum of the images of a class of the first source and of a
class of the second. -/
theorem exists_map_add_map_eq_of_range {Z Z₀ Z₁ : Type w} [TopologicalSpace Z]
    [TopologicalSpace Z₀] [TopologicalSpace Z₁] (g₀ : C(Z₀, Z)) (g₁ : C(Z₁, Z))
    (h : ∀ x : Z, x ∈ Set.range g₀ ∨ x ∈ Set.range g₁)
    (z : ((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of Z)) :
    ∃ z₀ z₁, (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).map
        (TopCat.ofHom g₀)).hom z₀ +
      (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).map
        (TopCat.ofHom g₁)).hom z₁ = z := by
  obtain ⟨u, rfl⟩ := (singularHomologyZeroLinearEquiv A Z).symm.surjective z
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by rw [map_zero, map_zero, map_zero, add_zero]⟩
  | add u v hu hv =>
    obtain ⟨a₀, a₁, ha⟩ := hu
    obtain ⟨b₀, b₁, hb⟩ := hv
    exact ⟨a₀ + b₀, a₁ + b₁, by rw [map_add, map_add, map_add, ← ha, ← hb]; abel⟩
  | single c n =>
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    rcases h x with ⟨x', rfl⟩ | ⟨x', rfl⟩
    · exact ⟨(singularHomologyZeroLinearEquiv A Z₀).symm
        (Finsupp.single (ZerothHomotopy.mk x') n), 0, by
        rw [singularHomologyZeroLinearEquiv_symm_single_map, map_zero, add_zero]⟩
    · exact ⟨0, (singularHomologyZeroLinearEquiv A Z₁).symm
        (Finsupp.single (ZerothHomotopy.mk x') n), by
        rw [singularHomologyZeroLinearEquiv_symm_single_map, map_zero, zero_add]⟩

end AlgebraicTopology

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

variable (hp : IsAddQuotientCoveringMap p ℤ)

include hp

/-! ### The zeroth homology of a preimage -/

/-- The action of the integers on the set of path components of the preimage of a set of the
base, induced by the deck transformations. -/
@[reducible] def zerothHomotopyAddAction (U : Set Y) : AddAction ℤ (ZerothHomotopy ↥(p ⁻¹' U)) where
  vadd j := ZerothHomotopy.lift
    (fun x : ↥(p ⁻¹' U) =>
      ZerothHomotopy.mk (⟨j +ᵥ (x : E), vadd_mem_preimage hp U j x.2⟩ : ↥(p ⁻¹' U)))
    (fun _ _ γ => ZerothHomotopy.sound (γ.map
      (f := fun x : ↥(p ⁻¹' U) => (⟨j +ᵥ (x : E), vadd_mem_preimage hp U j x.2⟩ : ↥(p ⁻¹' U)))
      (((hp.continuous_const_vadd j).comp continuous_subtype_val).subtype_mk _)))
  zero_vadd c := by
    induction c with
    | mk x => exact congrArg ZerothHomotopy.mk (Subtype.ext (zero_vadd ℤ (x : E)))
  add_vadd i j c := by
    induction c with
    | mk x => exact congrArg ZerothHomotopy.mk (Subtype.ext (add_vadd i j (x : E)))

/-- If every point of the preimage of a set `U` of the base is joined in this preimage to its
translate by a fixed power of a prime, then the deck transformation is reduced on the zeroth
homology of the preimage of `U`. -/
theorem isReducedAt_zero_of_joinedIn_vadd {U : Set Y} {q e : ℕ} (hq : q.Prime)
    (h : ∀ y : E, p y ∈ U → JoinedIn (p ⁻¹' U) y (((q : ℤ) ^ e) +ᵥ y)) :
    IsReducedAt hp U 0 := by
  let _ := zerothHomotopyAddAction hp U
  have hS : (Finsupp.mapDomain.addMonoidHom
      (fun s : ZerothHomotopy ↥(p ⁻¹' U) => (1 : ℤ) +ᵥ s) :
      (ZerothHomotopy ↥(p ⁻¹' U) →₀ ℤ) →+ (ZerothHomotopy ↥(p ⁻¹' U) →₀ ℤ)).IsReduced := by
    refine AddMonoidHom.isReduced_mapDomain_vadd fun s => Or.inr ⟨q, e, hq, ?_⟩
    induction s with
    | mk x => exact (Quotient.sound (h x x.2).joined_subtype).symm
  refine hS.of_injective
    (singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ) ↥(p ⁻¹' U)).toLinearMap.toAddMonoidHom
    (singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ) ↥(p ⁻¹' U)).injective fun z => ?_
  have h := mapDomain_singularHomologyZeroLinearEquiv_map (ModuleCat.of ℤ ℤ) (preimageShift hp U)
    id (fun s => (1 : ℤ) +ᵥ s) (fun _ => rfl) z
  rwa [Finsupp.mapDomain_id] at h

/-! ### The first homology of the preimage of a union -/

/-- Let `W₀`, `W₁` be contractible open sets of the base whose intersection is the union of two
contractible open sets `T₀`, `T₁`, and let `y₀` over `T₀`, `y₁` over `T₁` be joined in the
preimage of `W₀`, while `c +ᵥ y₀` and `y₁` are joined in the preimage of `W₁`, with `c ≠ 0`.
Then the preimage of `W₀ ∪ W₁` has no first homology. -/
theorem subsingleton_preimageHomology_one_union_of_joinedIn {W₀ W₁ T₀ T₁ : Set Y}
    (hW₀ : IsSimpleOpen W₀) (hW₁ : IsSimpleOpen W₁) (hT₀ : IsSimpleOpen T₀)
    (hT₁ : IsSimpleOpen T₁) (hT : W₀ ∩ W₁ = T₀ ∪ T₁) {y₀ y₁ : E} (hy₀ : p y₀ ∈ T₀)
    (hy₁ : p y₁ ∈ T₁) (hj₀ : JoinedIn (p ⁻¹' W₀) y₀ y₁) {c : ℤ}
    (hj₁ : JoinedIn (p ⁻¹' W₁) (c +ᵥ y₀) y₁) (hc : c ≠ 0) :
    Subsingleton (preimageHomology p (W₀ ∪ W₁) 1) := by
  have hT₀W : T₀ ⊆ W₀ ∩ W₁ := hT ▸ Set.subset_union_left
  have hT₁W : T₁ ⊆ W₀ ∩ W₁ := hT ▸ Set.subset_union_right
  have hcont : Continuous fun x : ↥(p ⁻¹' (W₀ ∪ W₁)) => p (x : E) :=
    hp.continuous.comp continuous_subtype_val
  -- the two pieces of the preimage of the union
  set U : Set ↥(p ⁻¹' (W₀ ∪ W₁)) := {x | p (x : E) ∈ W₀}
  set V : Set ↥(p ⁻¹' (W₀ ∪ W₁)) := {x | p (x : E) ∈ W₁}
  have hUo : IsOpen U := hW₀.1.preimage hcont
  have hVo : IsOpen V := hW₁.1.preimage hcont
  have hUV : interior U ∪ interior V = Set.univ := by
    rw [hUo.interior_eq, hVo.interior_eq]
    exact Set.eq_univ_of_forall fun x => x.2
  -- the pieces are copies of the preimages of `W₀` and `W₁`
  let kU : C(↥U, ↥(p ⁻¹' W₀)) :=
    ⟨fun x => ⟨((x : ↥(p ⁻¹' (W₀ ∪ W₁))) : E), x.2⟩, by fun_prop⟩
  let kU' : C(↥(p ⁻¹' W₀), ↥U) := ⟨fun x => ⟨⟨(x : E), Or.inl x.2⟩, x.2⟩, by fun_prop⟩
  let kV : C(↥V, ↥(p ⁻¹' W₁)) :=
    ⟨fun x => ⟨((x : ↥(p ⁻¹' (W₀ ∪ W₁))) : E), x.2⟩, by fun_prop⟩
  let kV' : C(↥(p ⁻¹' W₁), ↥V) := ⟨fun x => ⟨⟨(x : E), Or.inr x.2⟩, x.2⟩, by fun_prop⟩
  let eU : ↥U ≃ₜ ↥(p ⁻¹' W₀) :=
    { toFun := kU, invFun := kU', left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := kU.continuous, continuous_invFun := kU'.continuous }
  let eV : ↥V ≃ₜ ↥(p ⁻¹' W₁) :=
    { toFun := kV, invFun := kV', left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := kV.continuous, continuous_invFun := kV'.continuous }
  have hU1 : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (0 + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥U)) :=
    (ModuleCat.isZero_iff_subsingleton.2 ((isThin_of_isSimpleOpen hp hW₀).1 1 le_rfl)).of_iso
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ ℤ) 1 eU)
  have hV1 : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (0 + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥V)) :=
    (ModuleCat.isZero_iff_subsingleton.2 ((isThin_of_isSimpleOpen hp hW₁).1 1 le_rfl)).of_iso
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ ℤ) 1 eV)
  have hmono := SingularHomology.mono_mayerVietorisδ (ModuleCat.of ℤ ℤ) U V hUV 0 hU1 hV1
  have hδ := SingularHomology.mayerVietorisδ_comp_lift (ModuleCat.of ℤ ℤ) U V hUV 0
  have hδ₀ := hδ =≫ Limits.biprod.fst
  have hδ₁ := hδ =≫ Limits.biprod.snd
  rw [Category.assoc, Limits.biprod.lift_fst, Limits.zero_comp] at hδ₀
  rw [Category.assoc, Limits.biprod.lift_snd, Limits.zero_comp] at hδ₁
  -- a class of the intersection that dies in both pieces is zero
  have hinj : ∀ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(U ∩ V)),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)))).hom z = 0 →
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)))).hom z = 0 →
      z = 0 := by
    intro z hz₀ hz₁
    let g₀ : C(↥(p ⁻¹' T₀), ↥(U ∩ V)) :=
      ⟨fun x => ⟨⟨(x : E), Or.inl (hT₀W x.2).1⟩, (hT₀W x.2).1, (hT₀W x.2).2⟩, by fun_prop⟩
    let g₁ : C(↥(p ⁻¹' T₁), ↥(U ∩ V)) :=
      ⟨fun x => ⟨⟨(x : E), Or.inl (hT₁W x.2).1⟩, (hT₁W x.2).1, (hT₁W x.2).2⟩, by fun_prop⟩
    obtain ⟨z₀, z₁, rfl⟩ := exists_map_add_map_eq_of_range (ModuleCat.of ℤ ℤ) g₀ g₁ (fun x => by
      have hx : p ((x : ↥(p ⁻¹' (W₀ ∪ W₁))) : E) ∈ T₀ ∪ T₁ := hT ▸ x.2
      rcases hx with hx | hx
      · exact Or.inl ⟨⟨_, hx⟩, rfl⟩
      · exact Or.inr ⟨⟨_, hx⟩, rfl⟩) z
    have hy₀W₀ : p y₀ ∈ W₀ := (hT₀W hy₀).1
    have hy₁W₁ : p y₁ ∈ W₁ := (hT₁W hy₁).2
    have h00 := preimageHomologyZeroEquiv_map hp hT₀ hW₀ hy₀ hy₀W₀ (c := 0)
      (by rw [zero_vadd]; exact JoinedIn.refl hy₀W₀)
      (kU.comp ((ContinuousMap.inclusion Set.inter_subset_left).comp g₀)) (fun _ => rfl) z₀
    have h10 := preimageHomologyZeroEquiv_map hp hT₁ hW₀ hy₁ hy₀W₀ (c := 0)
      (by rw [zero_vadd]; exact hj₀)
      (kU.comp ((ContinuousMap.inclusion Set.inter_subset_left).comp g₁)) (fun _ => rfl) z₁
    have h01 := preimageHomologyZeroEquiv_map hp hT₀ hW₁ hy₀ hy₁W₁ (c := -c)
      (by have := joinedIn_vadd hp W₁ (-c) hj₁; rw [neg_vadd_vadd] at this; exact this.symm)
      (kV.comp ((ContinuousMap.inclusion Set.inter_subset_right).comp g₀)) (fun _ => rfl) z₀
    have h11 := preimageHomologyZeroEquiv_map hp hT₁ hW₁ hy₁ hy₁W₁ (c := 0)
      (by rw [zero_vadd]; exact JoinedIn.refl hy₁W₁)
      (kV.comp ((ContinuousMap.inclusion Set.inter_subset_right).comp g₁)) (fun _ => rfl) z₁
    have hid : (fun j : ℤ => j + 0) = id := funext add_zero
    rw [hid, Finsupp.mapDomain_id] at h00 h10 h11
    have hz₀' := congrArg (fun w => preimageHomologyZeroEquiv hp hW₀ hy₀W₀
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom kU)).hom w)) hz₀
    have hz₁' := congrArg (fun w => preimageHomologyZeroEquiv hp hW₁ hy₁W₁
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom kV)).hom w)) hz₁
    simp only [map_add, map_zero, ← singularHomologyFunctor_map_comp_apply] at hz₀' hz₁'
    rw [h00, h10] at hz₀'
    rw [h01, h11] at hz₁'
    have hu : preimageHomologyZeroEquiv hp hT₀ hy₀ z₀ = 0 := by
      refine Finsupp.eq_zero_of_mapDomain_act_eq (fun i j : ℤ => j + i * -c)
        (fun i j a => by ring) (fun a => by ring) (fun j a h => ?_) _ ?_
      · simpa [hc] using h
      · simp only [one_mul]
        exact add_right_cancel (hz₁'.trans hz₀'.symm)
    have hv : preimageHomologyZeroEquiv hp hT₁ hy₁ z₁ = 0 := by rwa [hu, zero_add] at hz₀'
    rw [(preimageHomologyZeroEquiv hp hT₀ hy₀).map_eq_zero_iff] at hu
    rw [(preimageHomologyZeroEquiv hp hT₁ hy₁).map_eq_zero_iff] at hv
    rw [hu, hv, map_zero, map_zero, add_zero]
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ a, (SingularHomology.mayerVietorisδ (ModuleCat.of ℤ ℤ) U V hUV 0).hom a = 0 :=
    fun a => hinj _ (by rw [← ModuleCat.comp_apply, hδ₀]; rfl)
      (by rw [← ModuleCat.comp_apply, hδ₁]; rfl)
  exact (ModuleCat.mono_iff_injective _).1 hmono ((h0 a).trans (h0 b).symm)

/-! ### Circle-like pieces -/

/-- Let `W₀`, `W₁` be contractible open sets of the base whose intersection is the union of two
disjoint contractible open sets `T₀`, `T₁`, and let `y₀` over `T₀`, `y₁` over `T₁` be joined in
the preimage of `W₀`, while `c +ᵥ y₀` and `y₁` are joined in the preimage of `W₁`, where `|c|`
is a power of a prime.  Then the preimage of `W₀ ∪ W₁` has no homology in positive degrees, and
the deck transformation is reduced on its homology in degree zero. -/
theorem isThin_union_of_joinedIn {W₀ W₁ T₀ T₁ : Set Y}
    (hW₀ : IsSimpleOpen W₀) (hW₁ : IsSimpleOpen W₁) (hT₀ : IsSimpleOpen T₀)
    (hT₁ : IsSimpleOpen T₁) (hT : W₀ ∩ W₁ = T₀ ∪ T₁) (hd : Disjoint T₀ T₁)
    {y₀ y₁ : E} (hy₀ : p y₀ ∈ T₀) (hy₁ : p y₁ ∈ T₁) (hj₀ : JoinedIn (p ⁻¹' W₀) y₀ y₁)
    {c : ℤ} (hj₁ : JoinedIn (p ⁻¹' W₁) (c +ᵥ y₀) y₁)
    {q e : ℕ} (hq : q.Prime) (hc : c.natAbs = q ^ e) : IsThin hp (W₀ ∪ W₁) := by
  have hT₀W : T₀ ⊆ W₀ ∩ W₁ := hT ▸ Set.subset_union_left
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (pow_pos hq.pos e).ne hc
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      exact subsingleton_preimageHomology_one_union_of_joinedIn hp hW₀ hW₁ hT₀ hT₁ hT hy₀ hy₁ hj₀
        hj₁ hc0
    · have hI : VanishesFrom p (W₀ ∩ W₁) 1 := by
        intro k hk
        rw [hT]
        exact subsingleton_preimageHomology_union_of_disjoint hp hT₀.1 hT₁.1 hd k
          ((isThin_of_isSimpleOpen hp hT₀).1 k hk) ((isThin_of_isSimpleOpen hp hT₁).1 k hk)
      exact vanishesFrom_union hp hW₀.1 hW₁.1 1
        (fun k hk => (isThin_of_isSimpleOpen hp hW₀).1 k (by omega))
        (fun k hk => (isThin_of_isSimpleOpen hp hW₁).1 k (by omega)) hI k hk2
  · -- every point over `W₀ ∪ W₁` is joined to its translate by `c`
    have hsub₀ : p ⁻¹' W₀ ⊆ p ⁻¹' (W₀ ∪ W₁) := Set.preimage_mono Set.subset_union_left
    have hsub₁ : p ⁻¹' W₁ ⊆ p ⁻¹' (W₀ ∪ W₁) := Set.preimage_mono Set.subset_union_right
    have hbase : JoinedIn (p ⁻¹' (W₀ ∪ W₁)) y₀ (c +ᵥ y₀) :=
      (hj₀.mono hsub₀).trans (hj₁.mono hsub₁).symm
    have hall : ∀ x : E, p x ∈ W₀ ∪ W₁ → JoinedIn (p ⁻¹' (W₀ ∪ W₁)) x (c +ᵥ x) := by
      intro x hx
      have hxj : ∃ j : ℤ, JoinedIn (p ⁻¹' (W₀ ∪ W₁)) (j +ᵥ y₀) x := by
        rcases hx with hx | hx
        · obtain ⟨j, hj, -⟩ := existsUnique_joinedIn_vadd hp hW₀ (hT₀W hy₀).1 hx
          exact ⟨j, hj.mono hsub₀⟩
        · obtain ⟨j, hj, -⟩ := existsUnique_joinedIn_vadd hp hW₁ (hT₀W hy₀).2 hx
          exact ⟨j, hj.mono hsub₁⟩
      obtain ⟨j, hj⟩ := hxj
      have h1 := joinedIn_vadd hp _ j hbase
      have h2 := joinedIn_vadd hp _ c hj
      rw [vadd_comm j c y₀] at h1
      exact (hj.symm.trans h1).trans h2
    refine isReducedAt_zero_of_joinedIn_vadd hp hq (e := e) fun x hx => ?_
    rcases Int.natAbs_eq c with h | h
    · have := hall x hx
      rwa [h, hc, Nat.cast_pow] at this
    · have := hall (((q : ℤ) ^ e) +ᵥ x) (vadd_mem_preimage hp _ _ hx)
      rw [h, hc, Nat.cast_pow, neg_vadd_vadd] at this
      exact this.symm

/-- **Circle-like pieces.**  Let `W₀`, `W₁` be contractible open sets of the base whose
intersection is the union of two disjoint contractible open sets `T₀`, `T₁`, and let `y₀` over
`T₀`, `y₁` over `T₁` be joined in the preimage of `W₀`, while `c +ᵥ y₀` and `y₁` are joined in
the preimage of `W₁`, where `|c|` is a power of a prime: going once around `W₀ ∪ W₁` lifts to
the `c`-th power of the deck transformation.  Let `A` be a set that meets `W₀`, `W₁`, `T₀`,
`T₁` in contractible open sets.  Then the preimage of `A ∩ (W₀ ∪ W₁)` has no homology in
positive degrees, and the deck transformation is reduced on its homology in degree zero. -/
theorem isThin_inter_union_of_joinedIn {W₀ W₁ T₀ T₁ : Set Y}
    (hW₀ : IsSimpleOpen W₀) (hW₁ : IsSimpleOpen W₁) (hT₀ : IsSimpleOpen T₀)
    (hT₁ : IsSimpleOpen T₁) (hT : W₀ ∩ W₁ = T₀ ∪ T₁) (hd : Disjoint T₀ T₁)
    {y₀ y₁ : E} (hy₀ : p y₀ ∈ T₀) (hy₁ : p y₁ ∈ T₁) (hj₀ : JoinedIn (p ⁻¹' W₀) y₀ y₁)
    {c : ℤ} (hj₁ : JoinedIn (p ⁻¹' W₁) (c +ᵥ y₀) y₁)
    {q e : ℕ} (hq : q.Prime) (hc : c.natAbs = q ^ e)
    (A : Set Y) (hA₀ : IsSimpleOpen (A ∩ W₀)) (hA₁ : IsSimpleOpen (A ∩ W₁))
    (hAT₀ : IsSimpleOpen (A ∩ T₀)) (hAT₁ : IsSimpleOpen (A ∩ T₁)) :
    IsThin hp (A ∩ (W₀ ∪ W₁)) := by
  have hT₀W : T₀ ⊆ W₀ ∩ W₁ := hT ▸ Set.subset_union_left
  have hT₁W : T₁ ⊆ W₀ ∩ W₁ := hT ▸ Set.subset_union_right
  have hTW₀ : p ⁻¹' T₀ ⊆ p ⁻¹' W₀ := Set.preimage_mono fun _ h => (hT₀W h).1
  have hTW₁ : p ⁻¹' T₀ ⊆ p ⁻¹' W₁ := Set.preimage_mono fun _ h => (hT₀W h).2
  have hTW₀' : p ⁻¹' T₁ ⊆ p ⁻¹' W₀ := Set.preimage_mono fun _ h => (hT₁W h).1
  have hTW₁' : p ⁻¹' T₁ ⊆ p ⁻¹' W₁ := Set.preimage_mono fun _ h => (hT₁W h).2
  have hAW₀ : p ⁻¹' (A ∩ W₀) ⊆ p ⁻¹' W₀ := Set.preimage_mono Set.inter_subset_right
  have hAW₁ : p ⁻¹' (A ∩ W₁) ⊆ p ⁻¹' W₁ := Set.preimage_mono Set.inter_subset_right
  -- points over `A ∩ T₀` and `A ∩ T₁`
  have := hAT₀.2
  have := hAT₁.2
  obtain ⟨⟨t₀, ht₀⟩⟩ : Nonempty ↥(A ∩ T₀) := inferInstance
  obtain ⟨⟨t₁, ht₁⟩⟩ : Nonempty ↥(A ∩ T₁) := inferInstance
  obtain ⟨x₀, rfl⟩ := hp.surjective t₀
  obtain ⟨x₁, rfl⟩ := hp.surjective t₁
  -- a new base point `y₀'` over `A ∩ T₀`, on the sheet of `y₀` over `T₀`
  obtain ⟨j, hj, -⟩ := existsUnique_joinedIn_vadd hp hT₀ hy₀ ht₀.2
  have hy₀' : JoinedIn (p ⁻¹' T₀) y₀ (-j +ᵥ x₀) := by
    have := joinedIn_vadd hp _ (-j) hj
    rwa [neg_vadd_vadd] at this
  have hpy₀' : p (-j +ᵥ x₀) ∈ A ∩ T₀ := vadd_mem_preimage hp _ _ ht₀
  -- a new base point `y₁'` over `A ∩ T₁`, on the sheet of `y₀'` over `A ∩ W₀`
  obtain ⟨i, hi, -⟩ := existsUnique_joinedIn_vadd hp hA₀ (y := -j +ᵥ x₀) (y' := x₁)
    ⟨hpy₀'.1, (hT₀W hpy₀'.2).1⟩ ⟨ht₁.1, (hT₁W ht₁.2).1⟩
  have hj₀' : JoinedIn (p ⁻¹' (A ∩ W₀)) (-j +ᵥ x₀) (-i +ᵥ x₁) := by
    have := joinedIn_vadd hp _ (-i) hi
    rwa [neg_vadd_vadd] at this
  have hpy₁' : p (-i +ᵥ x₁) ∈ A ∩ T₁ := vadd_mem_preimage hp _ _ ht₁
  -- `y₁'` lies on the sheet of `y₁` over `T₁`
  have hy₁' : JoinedIn (p ⁻¹' T₁) y₁ (-i +ᵥ x₁) := by
    obtain ⟨k, hk, -⟩ := existsUnique_joinedIn_vadd hp hT₁ hy₁ hpy₁'.2
    have h1 : JoinedIn (p ⁻¹' W₀) (k +ᵥ y₀) y₀ :=
      (((joinedIn_vadd hp _ k hj₀).trans (hk.mono hTW₀')).trans (hj₀'.mono hAW₀).symm).trans
        (hy₀'.mono hTW₀).symm
    have h2 : JoinedIn (p ⁻¹' W₀) ((0 : ℤ) +ᵥ y₀) y₀ := by
      rw [zero_vadd]
      exact JoinedIn.refl (hT₀W hy₀).1
    obtain rfl : k = 0 :=
      (existsUnique_joinedIn_vadd hp hW₀ (hT₀W hy₀).1 (hT₀W hy₀).1).unique h1 h2
    rwa [zero_vadd] at hk
  -- going around lifts to the same power of the deck transformation
  obtain ⟨c', hc', -⟩ := existsUnique_joinedIn_vadd hp hA₁ (y := -j +ᵥ x₀) (y' := -i +ᵥ x₁)
    ⟨hpy₀'.1, (hT₀W hpy₀'.2).2⟩ ⟨hpy₁'.1, (hT₁W hpy₁'.2).2⟩
  have h1 : JoinedIn (p ⁻¹' W₁) (c' +ᵥ y₀) y₁ :=
    (((joinedIn_vadd hp _ c' hy₀').mono hTW₁).trans (hc'.mono hAW₁)).trans
      (hy₁'.mono hTW₁').symm
  obtain rfl : c' = c :=
    (existsUnique_joinedIn_vadd hp hW₁ (hT₀W hy₀).2 (hT₁W hy₁).2).unique h1 hj₁
  have hT' : (A ∩ W₀) ∩ (A ∩ W₁) = (A ∩ T₀) ∪ (A ∩ T₁) := by
    rw [← Set.inter_inter_distrib_left, hT, Set.inter_union_distrib_left]
  rw [Set.inter_union_distrib_left]
  exact isThin_union_of_joinedIn hp hA₀ hA₁ hAT₀ hAT₁ hT'
    (hd.mono Set.inter_subset_right Set.inter_subset_right) hpy₀' hpy₁' hj₀' hc' hq hc

/-! ### The monodromy of a loop made of two paths -/

/-- **The monodromy of a loop made of two paths.**  Let the covering space be path connected,
and let a loop of the base at `a` be made of a path `γN` from `a` to `b` in a set `N` followed
by a path `γB` from `b` to `a` in a set `B`.  If every epimorphism of the fundamental group of
the base onto the integers sends the class of this loop to an integer of absolute value `n`,
then there are points `y₀` over `a` and `y₁` over `b` that are joined by a path over `N`, and an
integer `c` of absolute value `n` such that `c +ᵥ y₀` and `y₁` are joined by a path over `B`:
the loop lifts to a path from `y₀` to `c +ᵥ y₀`. -/
theorem exists_joinedIn_of_path [PathConnectedSpace E] {N B : Set Y} {a b : Y}
    (γN : Path a b) (hγN : ∀ t, γN t ∈ N) (γB : Path b a) (hγB : ∀ t, γB t ∈ B) {n : ℕ}
    (hmon : ∀ ψ : FundamentalGroup Y a →* Multiplicative ℤ, Function.Surjective ψ →
      (Multiplicative.toAdd (ψ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γN.trans γB))))).natAbs = n) :
    ∃ (y₀ y₁ : E) (c : ℤ), p y₀ = a ∧ p y₁ = b ∧ JoinedIn (p ⁻¹' N) y₀ y₁ ∧
      JoinedIn (p ⁻¹' B) (c +ᵥ y₀) y₁ ∧ c.natAbs = n := by
  obtain ⟨y₀, rfl⟩ := hp.surjective a
  have cov := hp.isCoveringMap
  have h0 : (γN : C(unitInterval, Y)) 0 = p y₀ := γN.source
  have hlN := cov.liftPath_lifts (γN : C(unitInterval, Y)) y₀ h0
  have hzN := cov.liftPath_zero (γN : C(unitInterval, Y)) y₀ h0
  have hy₁ : p (cov.liftPath (γN : C(unitInterval, Y)) y₀ h0 1) = b :=
    (congrFun hlN 1).trans γN.target
  have h1 : (γB : C(unitInterval, Y)) 0 = p (cov.liftPath (γN : C(unitInterval, Y)) y₀ h0 1) :=
    γB.source.trans hy₁.symm
  have hlB := cov.liftPath_lifts (γB : C(unitInterval, Y)) _ h1
  have hzB := cov.liftPath_zero (γB : C(unitInterval, Y)) _ h1
  have hy₂ : p (cov.liftPath (γB : C(unitInterval, Y)) _ h1 1) = p y₀ :=
    (congrFun hlB 1).trans γB.target
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c +ᵥ y₀ = cov.liftPath (γB : C(unitInterval, Y)) _ h1 1 :=
    hp.apply_eq_iff_mem_orbit.1 hy₂
  refine ⟨y₀, _, c, rfl, hy₁, ⟨⟨_, hzN, rfl⟩, fun t => ?_⟩, ?_, ?_⟩
  · show p (cov.liftPath (γN : C(unitInterval, Y)) y₀ h0 t) ∈ N
    rw [show p (cov.liftPath (γN : C(unitInterval, Y)) y₀ h0 t) = γN t from congrFun hlN t]
    exact hγN t
  · rw [hc]
    refine JoinedIn.symm ⟨⟨_, hzB, rfl⟩, fun t => ?_⟩
    show p (cov.liftPath (γB : C(unitInterval, Y)) _ h1 t) ∈ B
    rw [show p (cov.liftPath (γB : C(unitInterval, Y)) _ h1 t) = γB t from congrFun hlB t]
    exact hγB t
  · have key : Hurewicz.monodromyInt hp y₀ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γN.trans γB))) = Multiplicative.ofAdd c := by
      rw [Hurewicz.monodromyInt_eq_iff, hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
      have ht := cov.liftPath_trans (e := y₀) rfl γN γB
      have h2 : (cov.monodromy (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γN.trans γB))) ⟨y₀, rfl⟩ : E) =
          cov.liftPath ((γN.trans γB : Path (p y₀) (p y₀)) : C(unitInterval, Y)) y₀
            (by simp) 1 := rfl
      rw [h2, ht]
      exact hc.trans (Path.target _).symm
    have h := hmon (Hurewicz.monodromyInt hp y₀) (Hurewicz.monodromyInt_surjective hp y₀)
    rw [key] at h
    exact h

end CyclicCovering
