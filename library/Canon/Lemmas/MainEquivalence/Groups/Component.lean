import Canon.Lemmas.LanglandsStatement.OrthogonalCoweight
import Canon.Lemmas.MainEquivalence.Groups.Cover
import Canon.Lemmas.MainEquivalence.Groups.LeviBase

/-!
# Components of reductive groups

Let a set of simple roots of a connected reductive group be orthogonal to the others. Then the group
is the image under an isogeny of the product of a semisimple simply connected group with these
simple roots and a reductive group with the others.

## Main results

* `MainEquivalence.exists_orthogonal_product`: the isogeny.
-/

noncomputable section

open HopfAlgebra Module RootPairing SatakeTheory.Parabolic Set TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H A B : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum A)]
  [ConnectedSpace (PrimeSpectrum B)] {X Y ι : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [AddCommGroup Y]

/-- For every set of simple roots there is a dominant coweight that vanishes on them only. -/
theorem exists_dominant_coweight {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {R : RootDatum ι X Y} (b : R.Base) (S : Set X) :
    ∃ l : X →+ ℤ, ∀ i ∈ b.support, 0 ≤ l (R.root i) ∧ (l (R.root i) = 0 ↔ R.root i ∈ S) := by
  classical
  have := Fintype.ofFinite ι
  choose y _ hy hy' using fun i : b.support ↦ b.exists_coweight_pairing_pos_and_eq_zero i.2
  refine ⟨(R.toLinearMap.flip (∑ i with R.root i.1 ∉ S, y i)).toAddMonoidHom, fun i hi ↦ ?_⟩
  have h : R.toLinearMap (R.root i) (∑ i with R.root i.1 ∉ S, y i) =
      if R.root i ∈ S then 0 else R.toLinearMap (R.root i) (y ⟨i, hi⟩) := by
    rw [map_sum]
    split_ifs with h
    · refine Finset.sum_eq_zero fun j hj ↦ hy' j i hi ?_
      rintro rfl
      exact (Finset.mem_filter.1 hj).2 h
    · refine Finset.sum_eq_single_of_mem _ (by simpa using h) fun j _ hj ↦ hy' j i hi ?_
      rintro rfl
      exact hj rfl
  refine (congrArg (fun n : ℤ ↦ 0 ≤ n ∧ (n = 0 ↔ R.root i ∈ S)) h).mpr ?_
  split_ifs with h
  · exact ⟨le_rfl, fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨(hy ⟨i, hi⟩).le, fun h0 ↦ ((hy ⟨i, hi⟩).ne' h0).elim, fun h0 ↦ (h h0).elim⟩

section Levi

variable [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {b : R.Base} [Module.Free ℤ Y]
  [Module.Finite ℤ Y]

omit [ConnectedSpace (PrimeSpectrum A)] [Module.Free ℤ X] [Module.Finite ℤ X] [R.IsReduced] in
/-- The simple roots of a pinned group whose root datum is a restriction of a Levi subdatum. -/
theorem simpleRoots_eq_of_leviDatum {T S : Set X} (hT : R.root '' b.support = T) (hS : S ⊆ T)
    {l : X →+ ℤ} (hl : ∀ i ∈ b.support, 0 ≤ l (R.root i))
    (hlS : ∀ i ∈ b.support, l (R.root i) = 0 ↔ R.root i ∈ S) {L : Submodule ℤ Y}
    (hL : ∀ i, (leviDatum R l).coroot i ∈ L) {P₁ : Pinning k A (Dual ℤ L)}
    (h : P₁.HasBasedRootDatum (sublatticeDatum L hL) (sublatticeBase L hL (leviBase l b hl))) :
    P₁.simpleRoots = restrictWeight R L '' S := by
  rw [← h.image_support]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, (hlS i.1 (Finset.mem_subtype.1 hi)).1 i.2, rfl⟩
  · rintro _ ⟨α, hα, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hT ▸ hS hα
    exact ⟨⟨i, (hlS i hi).2 hα⟩, Finset.mem_subtype.2 hi, rfl⟩

/-- **Splitting off a part of the root datum.** -/
theorem exists_isIsogeny_sublattice (h : IsReductive k H) {P : Pinning k H X}
    (hb : P.HasBasedRootDatum R b) {S : Set X} (hS : S ⊆ P.simpleRoots) {l : X →+ ℤ}
    (hl : ∀ i ∈ b.support, 0 ≤ l (R.root i))
    (hlS : ∀ i ∈ b.support, l (R.root i) = 0 ↔ R.root i ∈ S) {L : Submodule ℤ Y}
    (hL : ∀ i, (leviDatum R l).coroot i ∈ L)
    (hL' : ∀ y ∈ L, ∃ n ≠ (0 : ℤ), n • y ∈ Submodule.span ℤ (range (leviDatum R l).coroot))
    (hB : IsReductive k B) {P₂ : Pinning k B (Dual ℤ (rootKernel (leviDatum R l)))}
    (h₂ : P₂.simpleRoots = restrictWeight R (rootKernel (leviDatum R l)) '' (P.simpleRoots \ S))
    (hS₂ : ∀ α ∈ P.simpleRoots \ S, restrictWeight R L α = 0)
    (hc₂ : ∀ α ∈ P.simpleRoots \ S, ∃ y : rootKernel (leviDatum R l),
      P₂.IsCoroot (restrictWeight R _ α) (Dual.eval ℤ _ y).toAddMonoidHom ∧
        P.IsCoroot α (R.toLinearMap.flip y).toAddMonoidHom) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (P₁ : Pinning k A (Dual ℤ L))
      (Q : Pinning k (A ⊗[k] B) (Dual ℤ L × Dual ℤ (rootKernel (leviDatum R l))))
      (φ : H →ₐc[k] A ⊗[k] B), IsReductive k A ∧ ConnectedSpace (PrimeSpectrum A) ∧
        P₁.HasBasedRootDatum (sublatticeDatum L hL) (sublatticeBase L hL (leviBase l b hl)) ∧
          IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧
            IsIsogeny Q P φ (restrictWeights (leviDatum R l) L) := by
  have : (sublatticeDatum L hL).IsReduced := isReduced_sublatticeDatum L hL
  obtain ⟨A, _, _, hA, _, P₁, hP₁⟩ := (sublatticeBase L hL (leviBase l b hl)).exists_pinning k
  have key : ∀ α ∈ S, ∃ i : {i // l (R.root i) = 0}, i.1 ∈ b.support ∧ R.root i = α := fun α hα ↦ by
    obtain ⟨i, hi, rfl⟩ := hb.image_support ▸ hS hα
    exact ⟨⟨i, (hlS i hi).2 hα⟩, hi, rfl⟩
  obtain ⟨Q, φ, hQ, hφ⟩ := exists_isIsogeny_product h hA hB P P₁ P₂
    (f := restrictWeights (leviDatum R l) L) (injective_restrictWeights L hL)
    (finite_quotient_range_restrictWeights L hL hL') hS
    (simpleRoots_eq_of_leviDatum hb.image_support hS hl hlS hL hP₁) h₂
    (fun α hα ↦ LinearMap.ext fun y ↦ by
      obtain ⟨i, -, rfl⟩ := key α hα
      exact mem_rootKernel.1 y.2 i) hS₂
    (fun α hα ↦ by
      obtain ⟨i, -, rfl⟩ := key α hα
      exact ⟨_, hP₁.isCoroot i, hb.isCoroot i⟩)
    fun α hα ↦ by
      obtain ⟨y, hy, hy'⟩ := hc₂ α hα
      exact ⟨_, hy, hy'⟩
  exact ⟨A, _, _, P₁, Q, φ, hA, ‹_›, hP₁, hQ, hφ⟩

end Levi

/-- Two orthogonal sets of simple roots give orthogonal sets of roots. -/
theorem pairing_eq_zero_of_forall_support {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {R : RootDatum ι X Y} (b : R.Base) {l m : X →+ ℤ}
    (hl : ∀ i ∈ b.support, 0 ≤ l (R.root i)) (hm : ∀ i ∈ b.support, 0 ≤ m (R.root i))
    (h : ∀ i ∈ b.support, ∀ j ∈ b.support, l (R.root i) = 0 → m (R.root j) = 0 →
      R.pairing i j = 0) {i j : ι} (hi : l (R.root i) = 0) (hj : m (R.root j) = 0) :
    R.pairing i j = 0 := by
  have h₁ := (leviBase l b hl).root_mem_span_int ⟨i, hi⟩
  have h₂ := (leviBase m b hm).coroot_mem_span_int ⟨j, hj⟩
  have key (i : ι) (hi : i ∈ b.support) (hli : l (R.root i) = 0) : R.pairing i j = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker (R.root' i))).2 ?_ h₂
    rintro _ ⟨j, hj, rfl⟩
    exact h i hi j (Finset.mem_subtype.1 hj) hli j.2
  refine (Submodule.span_le (p := LinearMap.ker (R.coroot' j))).2 ?_ h₁
  rintro _ ⟨i, hi, rfl⟩
  exact key i (Finset.mem_subtype.1 hi) i.2

omit [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum B)] in
/-- **Splitting off a component of the Dynkin diagram.** Let the simple roots in `S` be orthogonal
to the other simple roots. Then there is an isogeny to the group from the product of a semisimple
simply connected group with simple roots `S` and a reductive group with the other simple roots. -/
theorem exists_orthogonal_product (h : IsReductive k H) (P : Pinning k H X) {S : Set X}
    (hS : S ⊆ P.simpleRoots)
    (horth : ∀ α ∈ S, ∀ β ∈ P.simpleRoots \ S, ∀ c, P.IsCoroot α c → c β = 0) :
    ∃ (A B : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (_ : CommRing B) (_ : HopfAlgebra k B)
      (X₁ X₂ : Type u) (_ : AddCommGroup X₁) (_ : Module.Free ℤ X₁) (_ : Module.Finite ℤ X₁)
      (_ : AddCommGroup X₂) (_ : Module.Free ℤ X₂) (_ : Module.Finite ℤ X₂) (P₁ : Pinning k A X₁)
      (P₂ : Pinning k B X₂) (Q : Pinning k (A ⊗[k] B) (X₁ × X₂)) (φ : H →ₐc[k] A ⊗[k] B)
      (f : X →+ X₁ × X₂),
      IsReductive k A ∧ ConnectedSpace (PrimeSpectrum A) ∧ IsReductive k B ∧
        ConnectedSpace (PrimeSpectrum B) ∧ IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _)
          (AddMonoidHom.inr _ _) ∧ IsIsogeny Q P φ f ∧ AddSubgroup.closure P₁.positiveCoroots = ⊤ ∧
            (∀ α ∈ S, f α = ((f α).1, 0)) ∧ P₁.simpleRoots = (fun α ↦ (f α).1) '' S ∧
              P₂.simpleRoots = (fun α ↦ (f α).2) '' (P.simpleRoots \ S) := by
  obtain ⟨ι, _, R, b, _, hb, -⟩ := exists_triangularFrame h P
  obtain ⟨l, hl⟩ := exists_dominant_coweight b S
  obtain ⟨m, hm⟩ := exists_dominant_coweight b Sᶜ
  have hsimple (i : ι) (hi : i ∈ b.support) : R.root i ∈ P.simpleRoots :=
    hb.image_support ▸ mem_image_of_mem _ hi
  have hlm {i j : ι} (hi : l (R.root i) = 0) (hj : m (R.root j) = 0) : R.pairing i j = 0 :=
    pairing_eq_zero_of_forall_support b (fun i hi ↦ (hl i hi).1) (fun i hi ↦ (hm i hi).1)
      (fun i hi j hj hli hmj ↦ R.pairing_eq_zero_iff.1 <| horth _ ((hl i hi).2.1 hli) _
        ⟨hsimple j hj, (hm j hj).2.1 hmj⟩ _ (hb.isCoroot i)) hi hj
  have hK (j) : (leviDatum R m).coroot j ∈ rootKernel (leviDatum R l) :=
    mem_rootKernel.2 fun i ↦ hlm i.2 j.2
  have hred : (sublatticeDatum _ hK).IsReduced := isReduced_sublatticeDatum _ hK
  obtain ⟨B, _, _, hB, _, P₂, hP₂⟩ :=
    (sublatticeBase _ hK (leviBase m b fun i hi ↦ (hm i hi).1)).exists_pinning k
  have h₂ := simpleRoots_eq_of_leviDatum (T := P.simpleRoots) (S := P.simpleRoots \ S)
    hb.image_support sdiff_subset (fun i hi ↦ (hm i hi).1)
    (fun i hi ↦ (hm i hi).2.trans (and_iff_right (hsimple i hi)).symm) hK hP₂
  have key : ∀ α ∈ P.simpleRoots \ S, ∃ i : {i // m (R.root i) = 0}, R.root i = α := fun α hα ↦ by
    obtain ⟨i, hi, rfl⟩ := hb.image_support ▸ hα.1
    exact ⟨⟨i, (hm i hi).2.2 hα.2⟩, rfl⟩
  obtain ⟨A, _, _, P₁, Q, φ, hA, _, hP₁, hQ, hφ⟩ := exists_isIsogeny_sublattice h hb hS
    (L := Submodule.span ℤ (range (leviDatum R l).coroot)) (fun i hi ↦ (hl i hi).1)
    (fun i hi ↦ (hl i hi).2) (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
    (fun y hy ↦ ⟨1, one_ne_zero, (one_smul ℤ y).symm ▸ hy⟩) hB h₂ (fun α hα ↦ by
      obtain ⟨j, rfl⟩ := key α hα
      refine LinearMap.ext fun y ↦ (Submodule.span_le (p := LinearMap.ker (R.root' j))).2 ?_ y.2
      rintro _ ⟨i, rfl⟩
      exact R.pairing_eq_zero_iff.1 (hlm i.2 j.2)) fun α hα ↦ by
      obtain ⟨j, rfl⟩ := key α hα
      exact ⟨⟨_, hK j⟩, hP₂.isCoroot j, hb.isCoroot j⟩
  refine ⟨A, B, _, _, _, _, _, _, _, _, _, _, _, _, P₁, P₂, Q, φ, _, hA, ‹_›, hB, ‹_›, hQ, hφ, ?_,
    ?_, simpleRoots_eq_of_leviDatum hb.image_support hS (fun i hi ↦ (hl i hi).1)
      (fun i hi ↦ (hl i hi).2) _ hP₁, h₂⟩
  · exact closure_positiveCoroots_eq_top hP₁ (span_coroot_sublatticeDatum _)
  · intro α hα
    obtain ⟨i, hi, rfl⟩ := hb.image_support ▸ hS hα
    exact Prod.ext rfl (LinearMap.ext fun y ↦ mem_rootKernel.1 y.2 ⟨i, (hl i hi).2.2 hα⟩)

end MainEquivalence

end
