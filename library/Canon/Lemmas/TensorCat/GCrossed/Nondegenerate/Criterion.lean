/-
The Müger centre of the equivariantization of a braided G-crossed fusion category.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided
import Canon.Lemmas.TensorCat.EquivariantFusion.Fusion
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.CosetObject
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.TrivialStructure
import Canon.Lemmas.TensorCat.GradingSupport

/-!
# When is the equivariantization non-degenerate?

Let `S` be a braided `G`-crossed structure on a fusion category `C` over an algebraically closed
field of characteristic zero, `G` finite, and let `C^G` carry a braiding with the rule
`TensorCat.BraidedGCrossed.BraidingRule`.  Then the Müger centre of `C^G` is trivial if and only
if the grading is faithful and the component of degree `1`, with the braiding
`TensorCat.BraidedGCrossed.trivialBraiding`, has trivial Müger centre
(Drinfeld–Gelaki–Nikshych–Ostrik, Proposition 4.56; EGNO Remark 8.24.4).

The equivariant sums of unit objects form a fusion subcategory whose centralizer consists of
the objects of degree `1`; when `C^G` is non-degenerate the double centralizer theorem turns
this round, and induced objects pass between `C` and `C^G`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C)

/-- The equivariant objects whose underlying objects are sums of unit objects. -/
abbrev unitSumObjects : ObjectProperty (Equivariant S.action) := fun X => IsUnitSum X.obj

include k in
/-- The equivariant sums of unit objects form a thick monoidal class. -/
theorem isThickMonoidal_unitSumObjects [IsFusion k C] [∀ g, (S.action.F g).Additive] :
    IsThickMonoidal S.unitSumObjects where
  prop_unit := isUnitSum_tensorUnit k
  prop_tensor _ _ hX hY := IsUnitSum.tensor k hX hY
  of_retract r hY := IsUnitSum.of_retract r.i.1 r.r.1 (congrArg Subtype.val r.retract) hY
  prop_biprod {X Y} b hb hX hY := by
    have htot : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt :=
      IsBilimit.binary_total hb
    have htot' : b.fst.1 ≫ b.inl.1 + b.snd.1 ≫ b.inr.1 = 𝟙 b.pt.obj := congrArg Subtype.val htot
    intro T hT f hf
    by_cases h1 : f ≫ b.fst.1 = 0
    · refine hY T hT (f ≫ b.snd.1) fun h2 => hf ?_
      rw [← Category.comp_id f, ← htot', Preadditive.comp_add, ← Category.assoc, h1, zero_comp,
        zero_add, ← Category.assoc, h2, zero_comp]
    · exact hX T hT _ h1

include k in
/-- The equivariant sums of unit objects are closed under duals. -/
theorem unitSumObjects_of_exactPairing [IsFusion k C] {X X' : Equivariant S.action}
    (p : ExactPairing X X') (hX : S.unitSumObjects X) : S.unitSumObjects X' := by
  let _ : ExactPairing X.obj X'.obj :=
    { coevaluation' := (η_ X X').1
      evaluation' := (ε_ X X').1
      coevaluation_evaluation' :=
        congrArg Subtype.val (ExactPairing.coevaluation_evaluation X X')
      evaluation_coevaluation' :=
        congrArg Subtype.val (ExactPairing.evaluation_coevaluation X X') }
  exact IsUnitSum.of_exactPairing k (X := X.obj) hX

/-- The braiding `b₁` of the component of degree `1` is the crossed braiding followed by the unit
isomorphism of the action. -/
def ComponentBraidingRule [BraidedCategory (S.grading.component 1).FullSubcategory] : Prop :=
  ∀ X Y : (S.grading.component 1).FullSubcategory,
    (β_ X Y).hom.hom = (S.trivialBraiding X.obj X.property Y.obj).hom

include k in
/-- The component of degree `1` has trivial Müger centre if and only if each of its objects
that is transparent in it is a sum of unit objects. -/
theorem hasTrivialMugerCenter_component_iff [IsFusion k C]
    [BraidedCategory (S.grading.component 1).FullSubcategory] (h₁ : S.ComponentBraidingRule) :
    HasTrivialMugerCenter (S.grading.component 1).FullSubcategory ↔
      ∀ (Z : C) (hZ : S.grading.component 1 Z),
        (∀ (W : C) (hW : S.grading.component 1 W),
          (S.trivialBraiding Z hZ W).hom ≫ (S.trivialBraiding W hW Z).hom = 𝟙 (Z ⊗ W)) →
        IsUnitSum Z := by
  have hcen : ∀ X Y : (S.grading.component 1).FullSubcategory, Centralize X Y ↔
      (S.trivialBraiding X.obj X.property Y.obj).hom ≫
        (S.trivialBraiding Y.obj Y.property X.obj).hom = 𝟙 (X.obj ⊗ Y.obj) := by
    intro X Y
    rw [← h₁ X Y, ← h₁ Y X]
    exact ⟨fun h => congrArg (fun f => f.hom) (show (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ from h),
      fun h => ObjectProperty.hom_ext _ h⟩
  constructor
  · intro h Z hZ ht
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h ⟨Z, hZ⟩ fun Y _ => (hcen _ Y).mpr (ht Y.obj Y.property)
    have htot : ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = 
        𝟙 (⟨Z, hZ⟩ : (S.grading.component 1).FullSubcategory) := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp, IsBilimit.total hb]
      simp
    have htot' : ∑ j, (e.hom ≫ b.π j).hom ≫ (b.ι j ≫ e.inv).hom = 𝟙 Z := by
      have := congrArg (S.grading.component 1).ι.map htot
      rw [Functor.map_sum] at this
      exact this
    exact IsUnitSum.of_total (fun j => (b.ι j ≫ e.inv).hom) (fun j => (e.hom ≫ b.π j).hom) htot'
      fun _ => isUnitSum_tensorUnit k
  · intro h X hX
    obtain ⟨D⟩ := (h X.obj X.property fun W hW =>
      (hcen X ⟨W, hW⟩).mp (hX ⟨W, hW⟩ trivial)).nonempty_decomposition k
    refine ⟨D.n, ⟨X, fun j => ObjectProperty.homMk (D.π j), fun j => ObjectProperty.homMk (D.ι j),
      fun i j => ?_⟩, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl X⟩⟩
    · by_cases hij : i = j
      · subst hij
        rw [dif_pos rfl]
        exact ObjectProperty.hom_ext _ (D.ι_π i)
      · rw [dif_neg hij]
        exact ObjectProperty.hom_ext _ (D.ι_π_ne i j hij)
    · refine ObjectProperty.hom_ext _ ?_
      change (S.grading.component 1).ι.map (∑ j, _) = _
      rw [Functor.map_sum]
      exact D.total

variable [IsAlgClosed k] [CharZero k] [Finite G] [IsFusion k C]
  [∀ g, (S.action.F g).Additive] [∀ g, (S.action.F g).Linear k]
  [BraidedCategory (Equivariant S.action)]

include k in
omit [IsAlgClosed k] [CharZero k] [∀ g, (S.action.F g).Linear k] in
/-- If the Müger centre of the equivariantization is trivial then the grading is faithful. -/
theorem isFaithful_of_hasTrivialMugerCenter (hβ : S.BraidingRule)
    (h : HasTrivialMugerCenter (Equivariant S.action)) : S.grading.IsFaithful := by
  intro g₀
  by_contra hno
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hml := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let H : Subgroup G := S.grading.degreeSubgroup k
  have hH : ∀ (g : G) (W : C), S.grading.component g W → ¬ IsZero W → g ∈ H :=
    fun g W hW hW0 => ⟨W, hW, hW0⟩
  have : H.Normal := ⟨fun g ⟨W, hW, hW0⟩ x => hH _ _ (S.map_component x g W hW) fun h0 =>
    hW0 ((IsZero.iff_id_eq_zero _).2 ((S.action.F x).map_injective (by
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]
      exact (IsZero.iff_id_eq_zero _).1 h0)))⟩
  have hg₀ : g₀ ∉ H := fun hmem => hno hmem
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨A, ι, π, hself, hne, htot, hmap⟩ := Equivariant.exists_cosetObject S.action H
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h A fun Y _ => S.centralize_cosetObject hβ H hH ι π htot hmap Y
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H)
  have hq : g₀ • q₀ ≠ q₀ := by
    intro hq
    apply hg₀
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hq
    simpa using hq
  have hcoord : ∀ j, ι (g₀ • q₀) ≫ (e.hom ≫ b.π j).1 = ι q₀ ≫ (e.hom ≫ b.π j).1 := by
    intro j
    obtain ⟨a, ha⟩ := exists_eq_smul_id_of_surjective_algebraMap
      (IsTensor.unit_end (k := k) (C := C)).2 (ι q₀ ≫ (e.hom ≫ b.π j).1)
    have hp := (e.hom ≫ b.π j).2 g₀
    change (S.action.F g₀).map (e.hom ≫ b.π j).1 ≫ η (S.action.F g₀) =
      (A.u g₀).hom ≫ (e.hom ≫ b.π j).1 at hp
    have h2 : η (S.action.F g₀) ≫ ι (g₀ • q₀) ≫ (e.hom ≫ b.π j).1 =
        η (S.action.F g₀) ≫ ι q₀ ≫ (e.hom ≫ b.π j).1 := by
      rw [← reassoc_of% hmap g₀ q₀, ← hp, ← Functor.map_comp_assoc, ha,
        show (S.action.F g₀).map (a • 𝟙 (𝟙_ C)) = a • (S.action.F g₀).map (𝟙 (𝟙_ C)) from
          S.map_smul g₀ a _]
      simp
    exact (cancel_epi (η (S.action.F g₀))).mp h2
  have hbtot : ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = 𝟙 A := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp, IsBilimit.total hb]
    simp
  have hbtot' : ∑ j, (e.hom ≫ b.π j).1 ≫ (b.ι j ≫ e.inv).1 = 𝟙 A.obj := by
    have := congrArg (Equivariant.forget S.action).map hbtot
    rw [Functor.map_sum] at this
    exact this
  have heq : ι (g₀ • q₀) = ι q₀ := by
    rw [← Category.comp_id (ι (g₀ • q₀)), ← hbtot', Preadditive.comp_sum]
    conv_rhs => rw [← Category.comp_id (ι q₀), ← hbtot', Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Category.assoc, ← Category.assoc, hcoord]
  have hzero : 𝟙 (𝟙_ C) = 0 := by rw [← hself q₀, ← hne _ _ hq, heq]
  exact id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C)) hzero

include k in
/-- If the Müger centre of the equivariantization is trivial then each object that is
transparent in the component of degree `1` is a sum of unit objects. -/
theorem isUnitSum_of_hasTrivialMugerCenter (hβ : S.BraidingRule)
    (h : HasTrivialMugerCenter (Equivariant S.action)) (Z : C) (hZ : S.grading.component 1 Z)
    (ht : ∀ (W : C) (hW : S.grading.component 1 W),
      (S.trivialBraiding Z hZ W).hom ≫ (S.trivialBraiding W hW Z).hom = 𝟙 (Z ⊗ W)) :
    IsUnitSum Z := by
  have := Fintype.ofFinite G
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hD : IsFusion k (Equivariant S.action) := Equivariant.isFusion k S.action
  have := S.isThickMonoidal_unitSumObjects
  obtain ⟨A, ι, π, hself, -, htot, hmap⟩ := Equivariant.exists_induced S.action Z
  have hmem : centralizer (centralizer S.unitSumObjects) A := fun W hW =>
    S.centralize_induced hβ Z hZ ι π htot hmap ht W
      (S.component_one_of_centralize_isUnitSum hβ W fun Y hY => hW Y hY)
  rw [centralizer_centralizer_of_hasTrivialMugerCenter k h S.unitSumObjects
    fun X X' p hX => S.unitSumObjects_of_exactPairing p hX] at hmem
  exact (IsUnitSum.of_retract (ι 1) (π 1) (hself 1) hmem).of_iso (S.action.unitIso.app Z)

include k in
omit [IsAlgClosed k] [CharZero k] [∀ g, (S.action.F g).Linear k] in
/-- If the grading is faithful and transparent objects of the component of degree `1` are sums
of unit objects then the Müger centre of the equivariantization is trivial. -/
theorem hasTrivialMugerCenter_of_isFaithful (hβ : S.BraidingRule)
    (hfaith : S.grading.IsFaithful)
    (h : ∀ (Z : C) (hZ : S.grading.component 1 Z),
      (∀ (W : C) (hW : S.grading.component 1 W),
        (S.trivialBraiding Z hZ W).hom ≫ (S.trivialBraiding W hW Z).hom = 𝟙 (Z ⊗ W)) →
      IsUnitSum Z) :
    HasTrivialMugerCenter (Equivariant S.action) := by
  intro Z hZ
  have := Fintype.ofFinite G
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hall : ∀ Y, Centralize Z Y := fun Y => hZ Y trivial
  have hZ1 := S.component_one_of_centralize_isUnitSum hβ Z fun Y _ => hall Y
  refine S.exists_bicone_of_centralize hβ hfaith Z (h Z.obj hZ1 fun W hW => ?_) hall
  obtain ⟨A, ι, π, hself, -, htot, -⟩ := Equivariant.exists_induced S.action W
  have hW' := S.component_one_map 1 hW
  have hA : S.grading.component 1 A.obj :=
    S.grading.of_total ι π htot fun g => S.component_one_map g hW
  have hm := (centralize_iff_val S Z A).mp (hall A)
  rw [braiding_val_of_component_one S hβ Z A hZ1, braiding_val_of_component_one S hβ A Z hA]
    at hm
  have hnat := S.monodromy_naturality_right hZ1 hW' hA (ι 1)
  rw [hm, Category.comp_id] at hnat
  have h1 : (S.trivialBraiding Z.obj hZ1 ((S.action.F 1).obj W)).hom ≫
      (S.trivialBraiding _ hW' Z.obj).hom = 𝟙 (Z.obj ⊗ (S.action.F 1).obj W) := by
    calc _ = ((S.trivialBraiding Z.obj hZ1 ((S.action.F 1).obj W)).hom ≫
          (S.trivialBraiding _ hW' Z.obj).hom ≫ Z.obj ◁ ι 1) ≫ Z.obj ◁ π 1 := by
          simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hself,
            MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = _ := by
          rw [← hnat, ← MonoidalCategory.whiskerLeft_comp, hself,
            MonoidalCategory.whiskerLeft_id]
  have hnat' := S.monodromy_naturality_right hZ1 hW' hW (S.action.unitIso.app W).hom
  rw [reassoc_of% h1] at hnat'
  rw [← cancel_epi (Z.obj ◁ (S.action.unitIso.app W).hom)]
  exact hnat'.trans (Category.comp_id _).symm

/-- **The non-degeneracy criterion.** The equivariantization of a braided `G`-crossed fusion
category has trivial Müger centre if and only if the grading is faithful and the component of
degree `1` has trivial Müger centre. -/
theorem hasTrivialMugerCenter_equivariant_iff (hβ : S.BraidingRule)
    [BraidedCategory (S.grading.component 1).FullSubcategory] (h₁ : S.ComponentBraidingRule) :
    HasTrivialMugerCenter (Equivariant S.action) ↔
      S.grading.IsFaithful ∧
        HasTrivialMugerCenter (S.grading.component 1).FullSubcategory := by
  rw [S.hasTrivialMugerCenter_component_iff h₁]
  exact ⟨fun h => ⟨S.isFaithful_of_hasTrivialMugerCenter hβ h,
      fun Z hZ ht => S.isUnitSum_of_hasTrivialMugerCenter hβ h Z hZ ht⟩,
    fun h => S.hasTrivialMugerCenter_of_isFaithful hβ h.1 h.2⟩

end BraidedGCrossed

end TensorCat
