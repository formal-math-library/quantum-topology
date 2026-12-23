import Canon.RingTheory.HopfAlgebra.Representation.GoodPart
import Canon.RingTheory.HopfAlgebra.Representation.Monoidal
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Multiplicities of simple representations in the representation semiring

Let `U` be an algebra over a field `k`.  For finite-dimensional representations `a` and `X` the
number `FDRep.homRank a X`, the dimension of the space of morphisms `a ⟶ X`, is invariant under
isomorphisms of `X` and additive under direct sums.  If `a` and `b` are simple and not
isomorphic it vanishes at `X = b` (Schur's lemma), and it is positive at `X = a`.

Consequences for the classes of representations under direct sum (`Hopf.RepSemiring`):

* `RepresentationSemiring.labelSum_injective`: for a finite set `L` of pairwise
  non-isomorphic simple representations the classes of the members of `L` are independent, so
  the multiplicities `N a` of a sum `⊕ N a · a` are determined by its class;
* `RepresentationSemiring.sInter_add_closed_eq_range`: the additive closure of `L` is the set of
  all these sums;
* `RepresentationSemiring.existsUnique_pair_iff_existsUnique_multiplicities`: a unique splitting
  into an element of that closure and an element of a second set is the same as a unique choice
  of multiplicities and of the second summand.
-/

universe u v

open CategoryTheory

namespace HopfAlgebra

namespace FDRep

section Algebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Algebra k U]

/-- The dimension of the space of morphisms of representations `a ⟶ X`. -/
noncomputable def homRank (a X : FDRep k U) : ℕ :=
  Module.finrank k (intertwiners a X)

/-- Composition with an isomorphism `X ≅ Y` identifies the morphisms `a ⟶ X` with the morphisms
`a ⟶ Y`. -/
noncomputable def intertwinersCongr (a : FDRep k U) {X Y : FDRep k U} (e : X ≅ Y) :
    intertwiners a X ≃ₗ[k] intertwiners a Y where
  toFun f := ⟨e.hom.toLinearMap ∘ₗ f.1, fun c => by
    rw [LinearMap.comp_assoc, f.2 c, ← LinearMap.comp_assoc, e.hom.comm c, LinearMap.comp_assoc]⟩
  invFun f := ⟨e.inv.toLinearMap ∘ₗ f.1, fun c => by
    rw [LinearMap.comp_assoc, f.2 c, ← LinearMap.comp_assoc, e.inv.comm c, LinearMap.comp_assoc]⟩
  map_add' f h := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' c f := Subtype.ext (LinearMap.comp_smul _ _ _)
  left_inv f := Subtype.ext (by
    show e.inv.toLinearMap ∘ₗ (e.hom.toLinearMap ∘ₗ f.1) = f.1
    rw [← LinearMap.comp_assoc, show e.inv.toLinearMap ∘ₗ e.hom.toLinearMap = LinearMap.id from
      congrArg Hom.toLinearMap e.hom_inv_id, LinearMap.id_comp])
  right_inv f := Subtype.ext (by
    show e.hom.toLinearMap ∘ₗ (e.inv.toLinearMap ∘ₗ f.1) = f.1
    rw [← LinearMap.comp_assoc, show e.hom.toLinearMap ∘ₗ e.inv.toLinearMap = LinearMap.id from
      congrArg Hom.toLinearMap e.inv_hom_id, LinearMap.id_comp])

/-- Isomorphic representations receive the same number of independent morphisms from `a`. -/
theorem homRank_eq_of_iso (a : FDRep k U) {X Y : FDRep k U} (e : X ≅ Y) :
    homRank a X = homRank a Y :=
  (intertwinersCongr a e).finrank_eq

/-- A morphism into a direct sum is a pair of morphisms into the summands. -/
noncomputable def intertwinersProd (a X Y : FDRep k U) :
    intertwiners a (X.prod Y) ≃ₗ[k] intertwiners a X × intertwiners a Y where
  toFun f := (⟨LinearMap.fst k X Y ∘ₗ f.1, fun c => LinearMap.ext fun x =>
      congrArg Prod.fst (LinearMap.congr_fun (f.2 c) x)⟩,
    ⟨LinearMap.snd k X Y ∘ₗ f.1, fun c => LinearMap.ext fun x =>
      congrArg Prod.snd (LinearMap.congr_fun (f.2 c) x)⟩)
  invFun p := ⟨p.1.1.prod p.2.1, fun c => LinearMap.ext fun x =>
    Prod.ext (LinearMap.congr_fun (p.1.2 c) x) (LinearMap.congr_fun (p.2.2 c) x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of independent morphisms from `a` is additive under direct sums. -/
theorem homRank_prod (a X Y : FDRep k U) :
    homRank a (X.prod Y) = homRank a X + homRank a Y :=
  (intertwinersProd a X Y).finrank_eq.trans (Module.finrank_prod (R := k))

/-- There is no non-zero morphism into the zero representation. -/
theorem homRank_of_subsingleton (a X : FDRep k U) [Subsingleton X] : homRank a X = 0 := by
  have : Subsingleton (intertwiners a X) :=
    ⟨fun f h => Subtype.ext (LinearMap.ext fun x => Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

/-- Schur's lemma: a morphism between simple representations that are not isomorphic is zero. -/
theorem homRank_eq_zero_of_simple {a b : FDRep k U}
    (ha : letI := Module.compHom a a.ρ.toRingHom; IsSimpleModule U a)
    (hb : letI := Module.compHom b b.ρ.toRingHom; IsSimpleModule U b)
    (hab : ¬ Nonempty (a ≅ b)) : homRank a b = 0 := by
  have : Subsingleton (intertwiners a b) := by
    refine ⟨fun f h => ?_⟩
    have key : ∀ f : intertwiners a b, f.1 = 0 := fun f => by
      let _ := Module.compHom a a.ρ.toRingHom
      let _ := Module.compHom b b.ρ.toRingHom
      have : IsSimpleModule U a := ha
      have : IsSimpleModule U b := hb
      let F : a →ₗ[U] b :=
        { toFun := f.1
          map_add' := f.1.map_add
          map_smul' := fun c x => LinearMap.congr_fun (f.2 c) x }
      rcases F.bijective_or_eq_zero with hF | hF
      · exact absurd ⟨isoMk (LinearEquiv.ofBijective f.1 hF) f.2⟩ hab
      · exact LinearMap.ext fun x => LinearMap.congr_fun hF x
    exact Subtype.ext ((key f).trans (key h).symm)
  exact Module.finrank_zero_of_subsingleton

/-- A simple representation has a non-zero endomorphism, the identity. -/
theorem homRank_self_pos {a : FDRep k U}
    (ha : letI := Module.compHom a a.ρ.toRingHom; IsSimpleModule U a) : 0 < homRank a a := by
  have hn : Nontrivial a := by
    let _ := Module.compHom a a.ρ.toRingHom
    have : IsSimpleModule U a := ha
    exact IsSimpleModule.nontrivial U a
  refine Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨LinearMap.id, fun c => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : a)
  exact hx (LinearMap.congr_fun (congrArg Subtype.val h) x)

end Algebra

end FDRep

namespace RepresentationSemiring

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]

open FDRep (classOf exists_classOf_eq classOf_eq_classOf_iff)

/-- The sum of two classes is the class of the direct sum. -/
theorem classOf_add_classOf (X Y : FDRep k U) : classOf X + classOf Y = classOf (X.prod Y) :=
  rfl

/-- The zero of the representation semiring is the class of the zero representation. -/
theorem classOf_trivial_punit :
    classOf (FDRep.trivial PUnit) = (0 : Hopf.RepSemiring.Carrier k U) :=
  rfl

section Multiplicity

/-- The number of independent morphisms from `a` into a representation, on classes. -/
noncomputable def homRank (a : FDRep k U) : Hopf.RepSemiring.Carrier k U →+ ℕ where
  toFun := Quotient.lift (fun M : Hopf.FDRep k U => FDRep.homRank a ⟨M.V, M.ρ⟩) fun M N h =>
    FDRep.homRank_eq_of_iso a
      ((classOf_eq_classOf_iff (X := ⟨M.V, M.ρ⟩) (Y := ⟨N.V, N.ρ⟩)).1 (Quotient.sound h)).some
  map_zero' :=
    have : Subsingleton (FDRep.trivial (k := k) (U := U) PUnit) :=
      inferInstanceAs (Subsingleton PUnit)
    FDRep.homRank_of_subsingleton a (FDRep.trivial PUnit)
  map_add' x y := by
    obtain ⟨X, rfl⟩ := exists_classOf_eq x
    obtain ⟨Y, rfl⟩ := exists_classOf_eq y
    exact FDRep.homRank_prod a X Y

/-- On the class of `X` it is the dimension of the space of morphisms `a ⟶ X`. -/
theorem homRank_classOf (a X : FDRep k U) : homRank a (classOf X) = FDRep.homRank a X :=
  rfl

/-- The class of the direct sum `⊕ N a · a` of `N a` copies of each member `a` of `L`. -/
noncomputable def labelSum (L : Finset (FDRep k U)) (N : L → ℕ) : Hopf.RepSemiring.Carrier k U :=
  ∑ a, N a • classOf a.1

/-- No copies at all give the zero class. -/
theorem labelSum_zero (L : Finset (FDRep k U)) : labelSum L 0 = 0 := by
  simp only [labelSum, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- Adding the numbers of copies adds the classes. -/
theorem labelSum_add (L : Finset (FDRep k U)) (N N' : L → ℕ) :
    labelSum L (N + N') = labelSum L N + labelSum L N' := by
  simp only [labelSum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- One copy of a single member `a` gives the class of `a`. -/
theorem labelSum_single (L : Finset (FDRep k U)) [DecidableEq L] (a : L) :
    labelSum L (Pi.single a 1) = classOf a.1 := by
  rw [labelSum, Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, one_smul]

/-- For pairwise non-isomorphic simple representations the multiplicities are determined by the
class of the direct sum: `N a` is the number of independent morphisms from `a` divided by the
dimension of the endomorphisms of `a`. -/
theorem labelSum_injective (L : Finset (FDRep k U))
    (hs : ∀ a ∈ L, letI := Module.compHom a a.ρ.toRingHom; IsSimpleModule U a)
    (hiso : ∀ a ∈ L, ∀ b ∈ L, Nonempty (a ≅ b) → a = b) : Function.Injective (labelSum L) := by
  intro N N' h
  funext a
  have key : ∀ M : L → ℕ, homRank a.1 (labelSum L M) = M a * FDRep.homRank a.1 a.1 := fun M => by
    rw [labelSum, map_sum, Finset.sum_eq_single a ?_ (fun h => absurd (Finset.mem_univ a) h),
      map_nsmul, homRank_classOf, smul_eq_mul]
    intro b _ hb
    rw [map_nsmul, homRank_classOf, FDRep.homRank_eq_zero_of_simple (hs a.1 a.2) (hs b.1 b.2)
      fun e => hb (Subtype.ext (hiso a.1 a.2 b.1 b.2 e)).symm, smul_zero]
  have h' := congrArg (homRank a.1) h
  rw [key, key] at h'
  exact Nat.eq_of_mul_eq_mul_right (FDRep.homRank_self_pos (hs a.1 a.2)) h'

/-- The additive closure of the classes of the members of `L`, with the empty sum, is the set of
the classes of the direct sums `⊕ N a · a`. -/
theorem sInter_add_closed_eq_range (L : Finset (FDRep k U)) :
    ⋂₀ {S : Set (Hopf.RepSemiring.Carrier k U) | 0 ∈ S ∧
      (∀ a ∈ L, (FDRep.classOf a) ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S} = Set.range (labelSum L) := by
  classical
  refine Set.Subset.antisymm (fun x hx => Set.mem_sInter.1 hx _ ⟨⟨0, labelSum_zero L⟩,
    fun a ha => ⟨Pi.single ⟨a, ha⟩ 1, labelSum_single L ⟨a, ha⟩⟩, ?_⟩) ?_
  · rintro _ ⟨N, rfl⟩ _ ⟨N', rfl⟩
    exact ⟨N + N', labelSum_add L N N'⟩
  · rintro _ ⟨N, rfl⟩
    refine Set.mem_sInter.2 fun S hS => ?_
    refine Finset.sum_induction _ (· ∈ S) (fun x y hx hy => hS.2.2 x hx y hy) hS.1 fun a _ => ?_
    induction N a with
    | zero => rw [zero_smul]; exact hS.1
    | succ n ih => rw [succ_nsmul]; exact hS.2.2 _ ih _ (hS.2.1 a.1 a.2)

/-- Let `G` be the set of the classes of the direct sums `⊕ N a · a` of members of a set `L` of
pairwise non-isomorphic simple representations.  Every `x` in `R` is `y + z` for a unique pair
of `y` in `G` and `z` in `B` if and only if every `x` in `R` is `(⊕ N a · a) + z` for unique
multiplicities `N` and a unique `z` in `B`. -/
theorem existsUnique_pair_iff_existsUnique_multiplicities (L : Finset (FDRep k U))
    (hs : ∀ a ∈ L, letI := Module.compHom a a.ρ.toRingHom; IsSimpleModule U a)
    (hiso : ∀ a ∈ L, ∀ b ∈ L, Nonempty (a ≅ b) → a = b)
    (R B : Set (Hopf.RepSemiring.Carrier k U)) :
    (∀ x ∈ R, ∃! p : Hopf.RepSemiring.Carrier k U × Hopf.RepSemiring.Carrier k U,
      p.1 ∈ Set.range (labelSum L) ∧ p.2 ∈ B ∧ x = p.1 + p.2) ↔
    ∀ x ∈ R, ∃! q : (L → ℕ) × Hopf.RepSemiring.Carrier k U, q.2 ∈ B ∧ x = labelSum L q.1 + q.2 := by
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨⟨_, z⟩, ⟨⟨N, rfl⟩, hz, hx⟩, huniq⟩
    refine ⟨(N, z), ⟨hz, hx⟩, ?_⟩
    rintro ⟨N', z'⟩ ⟨hz', hx'⟩
    have h := huniq (labelSum L N', z') ⟨⟨N', rfl⟩, hz', hx'⟩
    have h1 : labelSum L N' = labelSum L N := congrArg Prod.fst h
    have h2 : z' = z := congrArg Prod.snd h
    rw [labelSum_injective L hs hiso h1, h2]
  · rintro ⟨⟨N, z⟩, ⟨hz, hx⟩, huniq⟩
    refine ⟨(labelSum L N, z), ⟨⟨N, rfl⟩, hz, hx⟩, ?_⟩
    rintro ⟨_, z'⟩ ⟨⟨N', rfl⟩, hz', hx'⟩
    have h := huniq (N', z') ⟨hz', hx'⟩
    have h1 : N' = N := congrArg Prod.fst h
    have h2 : z' = z := congrArg Prod.snd h
    rw [h1, h2]

end Multiplicity

end RepresentationSemiring

end HopfAlgebra
