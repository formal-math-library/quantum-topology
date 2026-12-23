import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.Fusion
import Canon.Lemmas.Semisimple.FullImage
import Canon.TensorCat.FusionGraph
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tables of fusion multiplicities as fusion graphs

Let finitely many objects of a Frobenius class be orthonormal and closed under tensor products,
and let a table give their multiplicities in their products with the generator on the right. The
direct sums of these objects form a monoidal category, on which the generator acts by tensoring
on the right, and the table is the fusion graph of the generator on it.

For the twelve objects of the crossed 2D2 category and the six objects of the 2D2 category this
identifies the tables that the fusion rules give.

## Main statements

* `Published3.Links.FusionTable.isFusionGraph_directSums`: the general statement.
* `Published3.Links.FusionTable.isFusionGraph_thirdQuotient`: the twelve objects.
* `Published3.Links.FusionTable.isFusionGraph_twoDTwo`: the six objects.
-/

open CategoryTheory Limits MonoidalCategory Module CategoryTheory.Semisimple
open MonoidalOpposite

universe v u w

namespace Published3.Links.FusionTable

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w} {X : ι → C}

/-- The direct sums of finitely many members of a family. -/
def directSums (X : ι → C) : ObjectProperty C :=
  fun Z => Nonempty (Decomposition X Z)

/-- A member of a family is a direct sum of one member. -/
theorem directSums_self (i : ι) : directSums X (X i) :=
  ⟨⟨1, fun _ => i, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => Category.id_comp _,
    fun j j' hj => absurd (Subsingleton.elim j j') hj, by simp⟩⟩

/-- An object whose identity is a sum of morphisms through direct sums of members of an
orthogonal family with scalar endomorphisms is itself a direct sum of members. -/
theorem directSums_of_sum (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Z : C} {S : Type*} [Fintype S]
    {W : S → C} (p : ∀ s, Z ⟶ W s) (i : ∀ s, W s ⟶ Z) (h : ∑ s, p s ≫ i s = 𝟙 Z)
    (hW : ∀ s, directSums X (W s)) : directSums X Z := by
  let D s := (hW s).some
  refine Decomposition.nonempty_of_sum_comp_eq_id o hs (T := Σ s, Fin (D s).n)
    (fun t => (D t.1).idx t.2) (fun t => p t.1 ≫ (D t.1).π t.2) (fun t => (D t.1).ι t.2 ≫ i t.1) ?_
  rw [Fintype.sum_sigma, ← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, (D s).total_comp]

/-- Direct sums of members are invariant under isomorphism. -/
theorem directSums_of_iso {Z W : C} (e : Z ≅ W) (h : directSums X W) : directSums X Z := by
  obtain ⟨D⟩ := h
  refine ⟨⟨D.n, D.idx, fun j => D.ι j ≫ e.inv, fun j => e.hom ≫ D.π j, fun j => ?_,
    fun j j' hj => ?_, ?_⟩⟩
  · simp [D.ι_π]
  · simp [D.ι_π_ne j j' hj]
  · simp only [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, D.total]
    simp

variable [HasBinaryBiproducts C] {K : ObjectProperty C}

/-- The direct sum of two direct sums of members is one. -/
theorem directSums_biprod (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Z W : C} (hZ : directSums X Z)
    (hW : directSums X W) : directSums X (Z ⊞ W) := by
  refine directSums_of_sum o hs (W := fun b : Bool => bif b then Z else W)
    (fun b => match b with | true => biprod.fst | false => biprod.snd)
    (fun b => match b with | true => biprod.inl | false => biprod.inr) (by simp) ?_
  rintro (_ | _)
  exacts [hW, hZ]

section Family

variable [DecidableEq ι]
  (horth : ∀ i j, finrank k (X i ⟶ X j) = if i = j then 1 else 0)

include horth

/-- An orthonormal family in a Schur class is orthogonal. -/
theorem homOrthogonal (hK : K.IsSchurClass k) (hX : ∀ i, K (X i)) : HomOrthogonal X :=
  fun i j hij => by
    have := hK.finite (hX i) (hX j)
    exact finrank_zero_iff.1 ((horth i j).trans (if_neg hij))

omit [HasBinaryBiproducts C] in
/-- The members of an orthonormal family are not zero. -/
theorem id_ne_zero (i : ι) : 𝟙 (X i) ≠ 0 := fun h => by
  have : Subsingleton (X i ⟶ X i) :=
    ⟨fun f g => ((IsZero.iff_id_eq_zero (X i)).2 h).eq_of_src f g⟩
  have h1 := horth i i
  rw [finrank_zero_of_subsingleton, if_pos rfl] at h1
  exact one_ne_zero h1.symm

omit [HasBinaryBiproducts C] in
/-- The members of an orthonormal family have scalar endomorphisms. -/
theorem exists_eq_smul_id (i : ι) (f : X i ⟶ X i) : ∃ c : k, f = c • 𝟙 (X i) := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (X i)) (id_ne_zero horth i)).1
    ((horth i i).trans (if_pos rfl)) f
  exact ⟨c, hc.symm⟩

/-- An object that has multiplicities with respect to an orthonormal family is the direct sum of
members of the family. -/
theorem directSums_of_hasMultiplicity [Fintype ι] (hK : K.IsSchurClass k) (hX : ∀ i, K (X i))
    {Z : C} {n : ι → ℕ} (h : K.HasMultiplicity k X n Z) : directSums X Z := by
  have o := homOrthogonal horth hK hX
  have hs := exists_eq_smul_id horth
  obtain ⟨N, hN⟩ : ∃ N, ∑ i, n i = N := ⟨_, rfl⟩
  induction N generalizing Z n with
  | zero =>
    have h0 : ∀ i, n i = 0 := fun i => (Finset.sum_eq_zero_iff.1 hN) i (Finset.mem_univ i)
    have hZ : IsZero Z := hK.isZero_of_finrank_end_eq_zero h.1 (by simp [h.2 Z h.1, h0])
    exact ⟨⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      hZ.eq_of_src _ _⟩⟩
  | succ N ih =>
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      rw [Finset.sum_eq_zero fun i _ => hcon i] at hN
      exact absurd hN (Nat.succ_ne_zero N).symm
    obtain ⟨Z', hZ', ⟨e⟩⟩ := hK.exists_iso_biprod (hX i) h.1 ((horth i i).trans (if_pos rfl))
      (by rwa [h.finrank_hom_left hK hX horth i])
    let m : ι → ℕ := n - Pi.single i 1
    have hn : ∀ j, n j = m j + (Pi.single i 1 : ι → ℕ) j := fun j => by
      change n j = n j - (Pi.single i 1 : ι → ℕ) j + (Pi.single i 1 : ι → ℕ) j
      rw [Pi.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
    have h' : K.HasMultiplicity k X m Z' := by
      refine ⟨hZ', fun W hW => ?_⟩
      have h1 := h.2 W hW
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr e (Iso.refl W),
        hK.finrank_biprod_hom (hX i) hZ' hW, Finset.sum_congr rfl fun j _ => by rw [hn j, add_mul],
        Finset.sum_add_distrib] at h1
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at h1
      omega
    have hN' : ∑ j, m j = N := by
      rw [Finset.sum_congr rfl fun j _ => hn j, Finset.sum_add_distrib,
        Fintype.sum_pi_single'] at hN
      omega
    exact directSums_of_iso e
      (directSums_biprod o hs (directSums_self i) (ih h' hN'))

end Family

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C]

omit [HasBinaryBiproducts C] in
/-- If the products of the members with an object on the right are direct sums of members, so are
those of all direct sums. -/
theorem directSums_tensorRight (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Y Z : C}
    (hY : ∀ i, directSums X (X i ⊗ Y)) (hZ : directSums X Z) : directSums X (Z ⊗ Y) := by
  obtain ⟨D⟩ := hZ
  refine directSums_of_sum o hs (fun j => D.π j ▷ Y) (fun j => D.ι j ▷ Y) ?_
    fun j => hY (D.idx j)
  simp only [← comp_whiskerRight]
  rw [← sum_whiskerRight, D.total, id_whiskerRight]

omit [HasBinaryBiproducts C] [MonoidalPreadditive C] in
/-- If tensoring on the right with two objects keeps direct sums of members, so does tensoring
with their product. -/
theorem directSums_tensorRight_tensor {Y Y' : C}
    (hY : ∀ Z, directSums X Z → directSums X (Z ⊗ Y))
    (hY' : ∀ Z, directSums X Z → directSums X (Z ⊗ Y')) (Z : C) (hZ : directSums X Z) :
    directSums X (Z ⊗ (Y ⊗ Y')) :=
  directSums_of_iso (α_ Z Y Y').symm (hY' _ (hY Z hZ))

omit [HasBinaryBiproducts C] in
/-- If the unit and the products of the members are direct sums of members, the direct sums form
a monoidal category. -/
theorem isMonoidal_directSums (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h1 : directSums X (𝟙_ C))
    (hX : ∀ i j, directSums X (X i ⊗ X j)) : (directSums X).IsMonoidal where
  prop_unit := h1
  prop_tensor Z W hZ hW := by
    obtain ⟨D⟩ := hW
    refine directSums_of_sum o hs (fun j => Z ◁ D.π j) (fun j => Z ◁ D.ι j) ?_
      fun j => directSums_tensorRight o hs (fun i => hX i (D.idx j)) hZ
    simp only [← whiskerLeft_comp]
    rw [← whiskerLeft_sum, D.total, whiskerLeft_id]

omit [HasBinaryBiproducts C] in
/-- **The fusion graph of an object on a category of direct sums.** Let the direct sums of the
members of an orthonormal family form a monoidal category, containing an object `G`. The table of
the multiplicities of the members in their products with `G` on the right is the fusion graph of
`G`, acting by tensoring on the right. -/
theorem isFusionGraph_directSums [MonoidalLinear k C] [(directSums X).IsMonoidal] [DecidableEq ι]
    (o : HomOrthogonal X) (horth : ∀ i j, finrank k (X i ⟶ X j) = if i = j then 1 else 0)
    {G : C} (hG : directSums X G) {A : ι → ι → ℕ} (hA : ∀ i j, finrank k (X i ⊗ G ⟶ X j) = A i j) :
    letI := MonoidalLeftAction.monoidalOppositeLeftAction (directSums X).FullSubcategory
      (directSums X).FullSubcategory
    TensorCat.IsFusionGraph k (directSums X).FullSubcategory
      (mop (⟨G, hG⟩ : (directSums X).FullSubcategory)) A := by
  let := MonoidalLeftAction.monoidalOppositeLeftAction (directSums X).FullSubcategory
    (directSums X).FullSubcategory
  let S : ι → (directSums X).FullSubcategory := fun i => ⟨X i, directSums_self i⟩
  have oS : HomOrthogonal S := fun i j hij => by
    have := o hij
    exact ⟨fun f g => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩
  have hsS : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i) := fun i f => by
    obtain ⟨c, hc⟩ := exists_eq_smul_id horth i f.hom
    exact ⟨c, ObjectProperty.hom_ext _ hc⟩
  have h0S : ∀ i, 𝟙 (S i) ≠ 0 := fun i h => id_ne_zero horth i (congrArg (·.hom) h)
  have hdec : ∀ Z : (directSums X).FullSubcategory, Nonempty (Decomposition S Z) := fun Z => by
    obtain ⟨D⟩ := Z.property
    refine ⟨⟨D.n, D.idx, fun j => ObjectProperty.homMk (D.ι j),
      fun j => ObjectProperty.homMk (D.π j), fun j => ObjectProperty.hom_ext _ (D.ι_π j),
      fun j j' hj => ObjectProperty.hom_ext _ (D.ι_π_ne j j' hj),
      (directSums X).ι.map_injective ?_⟩⟩
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    exact D.total
  obtain ⟨hss, hsimple, hiso, hall⟩ := isSemisimple_of_forall_decomposition oS hsS h0S hdec
  have hfin : ∀ Z W : (directSums X).FullSubcategory,
      finrank k (Z ⟶ W) = finrank k (Z.obj ⟶ W.obj) := fun Z W =>
    (InducedCategory.homLinearEquiv (R := k)).finrank_eq
  refine ⟨hss, ⟨fun {Z W f g} => ?_⟩, ⟨fun f r => ?_⟩, S, hsimple, hiso, hall, ⟨oS, fun i => ?_⟩,
    fun i j => ?_⟩
  · exact ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight ..)
  · exact ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight ..)
  · rw [hfin, horth, if_pos rfl]
  · exact (hfin _ _).trans (hA i j)

variable [MonoidalLinear k C] {G T S : C}

open FarTopology.Subfactor

/-- **The table of the twelve objects.** Let objects of a Frobenius class satisfy the crossed 2D2
rules, the twelve objects made from them being orthonormal. The direct sums of the twelve objects
form a monoidal category, which contains the generator, and the table `rightTable` is the fusion
graph of the generator, acting on this category by tensoring on the right. -/
theorem isFusionGraph_thirdQuotient {E : C} (hK : K.IsFrobeniusClass k G)
    (h : ThirdQuotient.Rules G T S E) (hT : K T) (hS : K S) (hE : K E)
    (horth : ∀ p q, finrank k (ThirdQuotient.family T S E p ⟶ ThirdQuotient.family T S E q) =
      if p = q then 1 else 0) :
    ∃ (_ : (directSums (ThirdQuotient.family T S E)).IsMonoidal)
      (hG : directSums (ThirdQuotient.family T S E) G),
      letI := MonoidalLeftAction.monoidalOppositeLeftAction
        (directSums (ThirdQuotient.family T S E)).FullSubcategory
        (directSums (ThirdQuotient.family T S E)).FullSubcategory
      TensorCat.IsFusionGraph k (directSums (ThirdQuotient.family T S E)).FullSubcategory
        (mop (⟨G, hG⟩ : (directSums (ThirdQuotient.family T S E)).FullSubcategory))
        ThirdQuotient.rightTable := by
  have hF := ThirdQuotient.prop_family hK hT hS hE
  have o := homOrthogonal horth hK.toIsSchurClass hF
  have hs := exists_eq_smul_id horth
  have dec : ∀ {n : Fin 6 × Bool → ℕ} {Z : C},
      K.HasMultiplicity k (ThirdQuotient.family T S E) n Z →
        directSums (ThirdQuotient.family T S E) Z :=
    fun hn => directSums_of_hasMultiplicity horth hK.toIsSchurClass hF hn
  have self : ∀ p, directSums (ThirdQuotient.family T S E) (ThirdQuotient.family T S E p) :=
    directSums_self
  obtain ⟨w⟩ := h.invol
  obtain ⟨a⟩ := h.exchange
  obtain ⟨b⟩ := h.exchange_symm
  have cT : ∀ Z, directSums (ThirdQuotient.family T S E) Z →
      directSums (ThirdQuotient.family T S E) (Z ⊗ T) := fun Z =>
    directSums_tensorRight o hs fun
      | (i, false) => dec (h.sixParts_tensor hK hT hS hE i).1.1
      | (i, true) => directSums_of_iso
          (α_ _ E T ≪≫ whiskerLeftIso _ a ≪≫ (α_ _ S E).symm)
          (dec (h.sixParts_tensor hK hT hS hE i).2.1.2)
  have cS : ∀ Z, directSums (ThirdQuotient.family T S E) Z →
      directSums (ThirdQuotient.family T S E) (Z ⊗ S) := fun Z =>
    directSums_tensorRight o hs fun
      | (i, false) => dec (h.sixParts_tensor hK hT hS hE i).2.1.1
      | (i, true) => directSums_of_iso
          (α_ _ E S ≪≫ whiskerLeftIso _ b ≪≫ (α_ _ T E).symm)
          (dec (h.sixParts_tensor hK hT hS hE i).1.2)
  have cE : ∀ Z, directSums (ThirdQuotient.family T S E) Z →
      directSums (ThirdQuotient.family T S E) (Z ⊗ E) := fun Z =>
    directSums_tensorRight o hs fun
      | (i, false) => self (i, true)
      | (i, true) => directSums_of_iso
          (α_ _ E E ≪≫ whiskerLeftIso _ w ≪≫ ρ_ _) (self (i, false))
  have c1 : ∀ Z, directSums (ThirdQuotient.family T S E) Z →
      directSums (ThirdQuotient.family T S E) (Z ⊗ 𝟙_ C) := fun Z hZ =>
    directSums_of_iso (ρ_ Z) hZ
  have c6 : ∀ i Z, directSums (ThirdQuotient.family T S E) Z →
      directSums (ThirdQuotient.family T S E) (Z ⊗ TwoDTwo.family T S i) := fun
    | 0 => c1
    | 1 => directSums_tensorRight_tensor (directSums_tensorRight_tensor cT cS) cT
    | 2 => cT
    | 3 => directSums_tensorRight_tensor cT cS
    | 4 => directSums_tensorRight_tensor cS cT
    | 5 => cS
  have hmul : ∀ p q, directSums (ThirdQuotient.family T S E)
      (ThirdQuotient.family T S E p ⊗ ThirdQuotient.family T S E q) := fun p => fun
    | (i, false) => c6 i _ (self p)
    | (i, true) => directSums_tensorRight_tensor (c6 i) cE _ (self p)
  have hM := isMonoidal_directSums o hs (self (0, false)) hmul
  have hgen := h.hasMultiplicity_tensor_gen hK hT hS hE
  refine ⟨hM, directSums_of_iso (λ_ G).symm (dec (hgen (0, false))),
    isFusionGraph_directSums o horth _ fun p q => ?_⟩
  rw [(hgen p).2 _ (hF q)]
  simp [horth]

/-- **The table of the six objects.** Let objects of a Frobenius class satisfy the 2D2 rules, the
six objects made from them being orthonormal. The direct sums of the six objects form a monoidal
category, which contains the generator, and the table `rightTable` is the fusion graph of the
generator, acting on this category by tensoring on the right. -/
theorem isFusionGraph_twoDTwo (hK : K.IsFrobeniusClass k G) (h : TwoDTwo.Rules G T S) (hT : K T)
    (hS : K S) (horth : ∀ p q, finrank k (TwoDTwo.family T S p ⟶ TwoDTwo.family T S q) =
      if p = q then 1 else 0) :
    ∃ (_ : (directSums (TwoDTwo.family T S)).IsMonoidal)
      (hG : directSums (TwoDTwo.family T S) G),
      letI := MonoidalLeftAction.monoidalOppositeLeftAction
        (directSums (TwoDTwo.family T S)).FullSubcategory
        (directSums (TwoDTwo.family T S)).FullSubcategory
      TensorCat.IsFusionGraph k (directSums (TwoDTwo.family T S)).FullSubcategory
        (mop (⟨G, hG⟩ : (directSums (TwoDTwo.family T S)).FullSubcategory))
        TwoDTwo.rightTable := by
  have hF := TwoDTwo.prop_family hK hT hS
  have o := homOrthogonal horth hK.toIsSchurClass hF
  have hs := exists_eq_smul_id horth
  have self : ∀ i, directSums (TwoDTwo.family T S) (TwoDTwo.family T S i) := directSums_self
  obtain ⟨eT⟩ := h.sqT
  obtain ⟨eS⟩ := h.sqS
  obtain ⟨r⟩ := h.braid
  obtain ⟨-, -, ⟨RT⟩, ⟨RS⟩⟩ := h.tensor_middle
  obtain ⟨STT⟩ := TwoDTwo.tensor_square eT S
  obtain ⟨TSS⟩ := TwoDTwo.tensor_square eS T
  have cT : ∀ Z, directSums (TwoDTwo.family T S) Z → directSums (TwoDTwo.family T S) (Z ⊗ T) :=
    fun Z => directSums_tensorRight o hs fun
      | 0 => directSums_of_iso (λ_ T) (self 2)
      | 1 => directSums_of_iso RT (directSums_biprod o hs (self 3) (self 1))
      | 2 => directSums_of_iso eT (directSums_biprod o hs (self 0) (self 2))
      | 3 => self 1
      | 4 => directSums_of_iso STT (directSums_biprod o hs (self 5) (self 4))
      | 5 => self 4
  have cS : ∀ Z, directSums (TwoDTwo.family T S) Z → directSums (TwoDTwo.family T S) (Z ⊗ S) :=
    fun Z => directSums_tensorRight o hs fun
      | 0 => directSums_of_iso (λ_ S) (self 5)
      | 1 => directSums_of_iso RS (directSums_biprod o hs (self 4) (self 1))
      | 2 => self 3
      | 3 => directSums_of_iso TSS (directSums_biprod o hs (self 2) (self 3))
      | 4 => directSums_of_iso r.symm (self 1)
      | 5 => directSums_of_iso eS (directSums_biprod o hs (self 0) (self 5))
  have hmul : ∀ i j, directSums (TwoDTwo.family T S)
      (TwoDTwo.family T S i ⊗ TwoDTwo.family T S j) := fun i => fun
    | 0 => directSums_of_iso (ρ_ _) (self i)
    | 1 => directSums_tensorRight_tensor (directSums_tensorRight_tensor cT cS) cT _ (self i)
    | 2 => cT _ (self i)
    | 3 => directSums_tensorRight_tensor cT cS _ (self i)
    | 4 => directSums_tensorRight_tensor cS cT _ (self i)
    | 5 => cS _ (self i)
  have hM := isMonoidal_directSums o hs (self 0) hmul
  have hgen := h.hasMultiplicity_tensor_gen hK hT hS
  refine ⟨hM, directSums_of_iso (λ_ G).symm
    (directSums_of_hasMultiplicity horth hK.toIsSchurClass hF (hgen 0)),
    isFusionGraph_directSums o horth _ fun i j => ?_⟩
  rw [(hgen i).2 _ (hF j)]
  simp [horth]

end Monoidal

end Published3.Links.FusionTable
