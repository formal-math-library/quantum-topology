import Canon.Lemmas.Semisimple.Multiplicity
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.FusionRules
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Categories realising fusion rules: consequences

Let `L : ι → C` realise the fusion rules `N` in a `k`-linear monoidal category `C`
(`TensorCat.RealisesFusionRules k N L`).

* `TensorCat.RealisesFusionRules.simpleClassEquiv`, `card_eq_rank`: the labels correspond to the
  isomorphism classes of simple objects, so their number is the rank of `C`.
* `TensorCat.RealisesFusionRules.of_iso`, `relabel`, `exists_equiv`: the property does not depend on
  the objects chosen in their isomorphism classes, it is stable under a bijection of the labels
  preserving `0`, and two realisations in the same category differ by such a bijection.
* `TensorCat.RealisesFusionRules.comm`: in a braided category the multiplicities are symmetric.
* `TensorCat.RealisesFusionRules.unit_left`, `unit_right`: over an algebraically closed field, with
  kernels and finite-dimensional spaces of morphisms, the label `0` is a unit for the rules.
* `TensorCat.RealisesFusionRules.card_eq_of_bicone`, `of_bicone`, `exists_bicone`: the multiplicities
  count the summands of the products `L i ⊗ L j` decomposed into labelled objects, and in a
  semisimple locally finite category over an algebraically closed field such decompositions
  exist.
-/

namespace TensorCat

namespace RealisesFusionRules

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u t t'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {ι : Type t} [Zero ι] {N : ι → ι → ι → ℕ} {L : ι → C}

/-- The object labelled `0` is isomorphic to the unit object. -/
theorem unit_iso (h : RealisesFusionRules k N L) : Nonempty (L 0 ≅ 𝟙_ C) :=
  h.1

/-- The labelled objects are simple. -/
theorem simple (h : RealisesFusionRules k N L) (i : ι) : Simple (L i) :=
  h.2.1 i

/-- Labelled objects with different labels are not isomorphic. -/
theorem eq_of_iso (h : RealisesFusionRules k N L) {i j : ι} (e : L i ≅ L j) : i = j :=
  h.2.2.1 i j ⟨e⟩

/-- Every simple object is isomorphic to a labelled object. -/
theorem exists_iso (h : RealisesFusionRules k N L) (X : C) [hX : Simple X] :
    ∃ i, Nonempty (X ≅ L i) :=
  h.2.2.2.1 X hX

/-- The fusion multiplicities of the labelled objects are the given numbers. -/
theorem fusionCoeff_eq (h : RealisesFusionRules k N L) (i j l : ι) :
    fusionCoeff k (L i) (L j) (L l) = N i j l :=
  h.2.2.2.2 i j l

/-- The unit object of a category realising fusion rules is simple. -/
theorem simple_unit (h : RealisesFusionRules k N L) : Simple (𝟙_ C) := by
  obtain ⟨e⟩ := h.unit_iso
  have := h.simple 0
  exact Simple.of_iso e.symm

/-- The multiplicities are determined by the labelling. -/
theorem eq_of_eq (h : RealisesFusionRules k N L) {N' : ι → ι → ι → ℕ} (h' : RealisesFusionRules k N' L) :
    N = N' := by
  funext i j l
  rw [← h.fusionCoeff_eq, ← h'.fusionCoeff_eq]

/-- Realising fusion rules does not depend on the objects chosen in their isomorphism
classes. -/
theorem of_iso (h : RealisesFusionRules k N L) {L' : ι → C} (e : ∀ i, Nonempty (L' i ≅ L i)) :
    RealisesFusionRules k N L' := by
  refine ⟨?_, fun i => ?_, fun i j ⟨f⟩ => ?_, fun X hX => ?_, fun i j l => ?_⟩
  · obtain ⟨e0⟩ := e 0
    obtain ⟨u⟩ := h.unit_iso
    exact ⟨e0 ≪≫ u⟩
  · obtain ⟨ei⟩ := e i
    have := h.simple i
    exact Simple.of_iso ei
  · obtain ⟨ei⟩ := e i
    obtain ⟨ej⟩ := e j
    exact h.eq_of_iso (ei.symm ≪≫ f ≪≫ ej)
  · obtain ⟨i, ⟨f⟩⟩ := h.exists_iso X
    obtain ⟨ei⟩ := e i
    exact ⟨i, ⟨f ≪≫ ei.symm⟩⟩
  · obtain ⟨ei⟩ := e i
    obtain ⟨ej⟩ := e j
    obtain ⟨el⟩ := e l
    rw [fusionCoeff_congr k ei ej el, h.fusionCoeff_eq]

/-- Realising fusion rules is stable under a bijection of the labels that preserves the
label `0`. -/
theorem relabel (h : RealisesFusionRules k N L) {ι' : Type t'} [Zero ι'] (σ : ι' ≃ ι)
    (h0 : σ 0 = 0) : RealisesFusionRules k (fun i j l => N (σ i) (σ j) (σ l)) (L ∘ σ) := by
  refine ⟨?_, fun i => h.simple (σ i), fun i j ⟨f⟩ => ?_, fun X hX => ?_,
    fun i j l => h.fusionCoeff_eq (σ i) (σ j) (σ l)⟩
  · rw [Function.comp_apply, h0]
    exact h.unit_iso
  · exact σ.injective (h.eq_of_iso f)
  · obtain ⟨i, ⟨f⟩⟩ := h.exists_iso X
    exact ⟨σ.symm i, ⟨f ≪≫ eqToIso (by simp)⟩⟩

/-- The class of the object with a given label. -/
def toSimpleClass (h : RealisesFusionRules k N L) (i : ι) : SimpleClass C :=
  @SimpleClass.mk C _ _ (L i) (h.simple i)

/-- The labels correspond bijectively to the isomorphism classes of simple objects. -/
theorem toSimpleClass_bijective (h : RealisesFusionRules k N L) :
    Function.Bijective h.toSimpleClass := by
  constructor
  · intro i j hij
    have := h.simple i
    have := h.simple j
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (L i) (L j)).1 hij
    exact h.eq_of_iso e
  · intro a
    obtain ⟨⟨X, hX⟩, rfl⟩ := Quotient.exists_rep a
    obtain ⟨i, ⟨e⟩⟩ := h.exists_iso X
    exact ⟨i, Quotient.sound ⟨e.symm⟩⟩

/-- The labels of a realisation of fusion rules, as the isomorphism classes of simple
objects. -/
noncomputable def simpleClassEquiv (h : RealisesFusionRules k N L) : ι ≃ SimpleClass C :=
  Equiv.ofBijective h.toSimpleClass h.toSimpleClass_bijective

/-- The number of labels of a realisation of fusion rules is the rank of the category. -/
theorem card_eq_rank (h : RealisesFusionRules k N L) : Nat.card ι = rank C :=
  Nat.card_congr h.simpleClassEquiv

/-- Two realisations of fusion rules in the same category differ by a bijection of the labels
that preserves the label `0`, matches the labelled objects up to isomorphism and carries one
family of multiplicities to the other. -/
theorem exists_equiv (h : RealisesFusionRules k N L) {ι' : Type t'} [Zero ι']
    {N' : ι' → ι' → ι' → ℕ} {L' : ι' → C} (h' : RealisesFusionRules k N' L') :
    ∃ σ : ι ≃ ι', σ 0 = 0 ∧ (∀ i, Nonempty (L i ≅ L' (σ i))) ∧
      ∀ i j l, N i j l = N' (σ i) (σ j) (σ l) := by
  have hex : ∀ i, ∃ i', Nonempty (L i ≅ L' i') := fun i =>
    have := h.simple i
    h'.exists_iso (L i)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    obtain ⟨ei⟩ := hf i
    obtain ⟨ej⟩ := hf j
    exact h.eq_of_iso (ei ≪≫ eqToIso (by rw [hij]) ≪≫ ej.symm)
  have hsurj : Function.Surjective f := by
    intro i'
    have := h'.simple i'
    obtain ⟨i, ⟨e⟩⟩ := h.exists_iso (L' i')
    obtain ⟨ei⟩ := hf i
    exact ⟨i, h'.eq_of_iso (ei.symm ≪≫ e.symm)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_, hf, fun i j l => ?_⟩
  · obtain ⟨e0⟩ := hf 0
    obtain ⟨u⟩ := h.unit_iso
    obtain ⟨u'⟩ := h'.unit_iso
    exact h'.eq_of_iso (e0.symm ≪≫ u ≪≫ u'.symm)
  · obtain ⟨ei⟩ := hf i
    obtain ⟨ej⟩ := hf j
    obtain ⟨el⟩ := hf l
    rw [← h.fusionCoeff_eq, fusionCoeff_congr k ei ej el]
    exact h'.fusionCoeff_eq (f i) (f j) (f l)

/-- In a braided category the multiplicities of a realisation of fusion rules are symmetric in
the two factors. -/
theorem comm [BraidedCategory C] (h : RealisesFusionRules k N L) (i j l : ι) :
    N i j l = N j i l := by
  rw [← h.fusionCoeff_eq, ← h.fusionCoeff_eq, fusionCoeff_comm]

section Schur

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

open scoped Classical in
/-- Over an algebraically closed field, in a category with kernels and finite-dimensional spaces
of morphisms, the space of morphisms between two labelled objects has dimension one when the
labels agree and zero otherwise. -/
theorem finrank_hom (h : RealisesFusionRules k N L) (i j : ι) :
    finrank k (L i ⟶ L j) = if i = j then 1 else 0 := by
  have := h.simple i
  have := h.simple j
  rw [finrank_hom_simple_simple k (L i) (L j)]
  by_cases hij : i = j
  · subst hij
    rw [if_pos ⟨Iso.refl _⟩, if_pos rfl]
  · rw [if_neg fun ⟨e⟩ => hij (h.eq_of_iso e), if_neg hij]

open scoped Classical in
/-- The label `0` is a left unit for the fusion rules: `N 0 j l` is one when `j = l` and zero
otherwise. -/
theorem unit_left (h : RealisesFusionRules k N L) (j l : ι) :
    N 0 j l = if j = l then 1 else 0 := by
  obtain ⟨e⟩ := h.unit_iso
  rw [← h.fusionCoeff_eq, fusionCoeff,
    (Linear.homCongr k (Iso.refl (L l)) ((e ⊗ᵢ Iso.refl (L j)) ≪≫ λ_ (L j))).finrank_eq,
    h.finrank_hom]
  simp only [eq_comm]

open scoped Classical in
/-- The label `0` is a right unit for the fusion rules: `N i 0 l` is one when `i = l` and zero
otherwise. -/
theorem unit_right (h : RealisesFusionRules k N L) (i l : ι) :
    N i 0 l = if i = l then 1 else 0 := by
  obtain ⟨e⟩ := h.unit_iso
  rw [← h.fusionCoeff_eq, fusionCoeff,
    (Linear.homCongr k (Iso.refl (L l)) ((Iso.refl (L i) ⊗ᵢ e) ≪≫ ρ_ (L i))).finrank_eq,
    h.finrank_hom]
  simp only [eq_comm]

end Schur

section Decomposition

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- Over an algebraically closed field, in a category with kernels and finite-dimensional spaces
of morphisms: if the product of two labelled objects is a direct sum of labelled objects, the
sum of the objects `L (c a)` over a finite index set, then the multiplicity `N i j l` is the
number of summands with the label `l`. -/
theorem card_eq_of_bicone (h : RealisesFusionRules k N L) (i j l : ι) {n : ℕ} (c : Fin n → ι)
    (b : Bicone fun a => L (c a)) (hb : b.IsBilimit) (e : L i ⊗ L j ≅ b.pt) :
    Nat.card {a // c a = l} = N i j l := by
  classical
  have : HasBiproduct fun a => L (c a) := HasBiproduct.mk ⟨b, hb⟩
  have := h.simple l
  have : ∀ a, Simple (L (c a)) := fun a => h.simple (c a)
  rw [← h.fusionCoeff_eq, fusionCoeff,
    Semisimple.finrank_hom_of_iso_biproduct (e ≪≫ biproduct.uniqueUpToIso _ hb) (L l),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
  exact ⟨fun hca => ⟨eqToIso (by rw [hca])⟩, fun ⟨f⟩ => (h.eq_of_iso f).symm⟩

/-- A family of pairwise non-isomorphic simple objects containing the unit object with the label
`0` and a copy of every simple object realises the fusion rules `N` as soon as every product of
two of its members is a direct sum of members in which the label `l` occurs `N i j l` times. -/
theorem of_bicone (h0 : Nonempty (L 0 ≅ 𝟙_ C)) (hs : ∀ i, Simple (L i))
    (hinj : ∀ i j, Nonempty (L i ≅ L j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ L i))
    (hdec : ∀ i j, ∃ (n : ℕ) (c : Fin n → ι) (b : Bicone fun a => L (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (L i ⊗ L j ≅ b.pt) ∧ ∀ l, Nat.card {a // c a = l} = N i j l) :
    RealisesFusionRules k N L := by
  have h : RealisesFusionRules k (fun i j l => fusionCoeff k (L i) (L j) (L l)) L :=
    ⟨h0, hs, hinj, hsurj, fun _ _ _ => rfl⟩
  refine ⟨h0, hs, hinj, hsurj, fun i j l => ?_⟩
  obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩, hc⟩ := hdec i j
  rw [← hc l]
  exact (h.card_eq_of_bicone i j l c b hb e).symm

end Decomposition

section Semisimple

variable [IsAlgClosed k] [IsLocallyFinite k C] [IsSemisimple C]

/-- In a semisimple locally finite category over an algebraically closed field (for instance
a fusion category) that realises the fusion rules `N`, the product of two labelled objects is a
direct sum of labelled objects in which the label `l` occurs `N i j l` times. -/
theorem exists_bicone (h : RealisesFusionRules k N L) (i j : ι) :
    ∃ (n : ℕ) (c : Fin n → ι) (b : Bicone fun a => L (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (L i ⊗ L j ≅ b.pt) ∧
        ∀ l, Nat.card {a // c a = l} = N i j l := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k (L i ⊗ L j)
  have hex : ∀ a, ∃ l, Nonempty (S a ≅ L l) := fun a => h.exists_iso (S a) (hX := hS a)
  choose c hc using hex
  let f : ∀ a, S a ≅ L (c a) := fun a => (hc a).some
  let b' : Bicone fun a => L (c a) :=
    { pt := b.pt
      π := fun a => b.π a ≫ (f a).hom
      ι := fun a => (f a).inv ≫ b.ι a
      ι_π := fun a a' => by
        rw [Category.assoc, ← Category.assoc (b.ι a), b.ι_π]
        by_cases haa : a = a'
        · subst haa
          simp
        · simp [haa] }
  have hb' : b'.IsBilimit := by
    refine isBilimitOfTotal b' ?_
    have : ∀ a, b'.π a ≫ b'.ι a = b.π a ≫ b.ι a := fun a => by
      change (b.π a ≫ (f a).hom) ≫ (f a).inv ≫ b.ι a = _
      simp
    rw [Finset.sum_congr rfl fun a _ => this a]
    exact IsBilimit.total hb
  exact ⟨n, c, b', ⟨hb'⟩, ⟨e⟩, fun l => h.card_eq_of_bicone i j l c b' hb' e⟩

end Semisimple

end RealisesFusionRules

end TensorCat
