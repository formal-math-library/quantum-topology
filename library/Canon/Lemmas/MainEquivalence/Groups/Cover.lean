import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.Groups.Saturation
import Canon.Lemmas.MainEquivalence.Groups.Sublattice
import Canon.Lemmas.MainEquivalence.Torus.Pinning
import Canon.Lemmas.MainEquivalence.Torus.Reductive

/-!
# Covers of reductive groups

Every connected reductive group is the image of the product of a semisimple group and a torus under
an isogeny. The semisimple group can be taken simply connected, or equal to the derived group.

## Main results

* `MainEquivalence.exists_isIsogeny_product`: isogenies from products.
* `MainEquivalence.exists_simplyConnected`: the simply connected cover.
* `MainEquivalence.exists_derived`: the derived group.
-/

noncomputable section

open HopfAlgebra Module RootPairing Set TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H A B : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum A)]
  [ConnectedSpace (PrimeSpectrum B)] {X X₁ X₂ : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁]
  [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]

/-- **Isogenies from products.** Let the simple roots of a pinned group be divided into those of two
other pinned groups, with the same coroots, by a map of finite index between the lattices of
characters. Then it comes from an isogeny from the product of the two groups. -/
theorem exists_isIsogeny_product (h : IsReductive k H) (hA : IsReductive k A) (hB : IsReductive k B)
    (P : Pinning k H X) (P₁ : Pinning k A X₁) (P₂ : Pinning k B X₂) {f : X →+ X₁ × X₂}
    (hf : Function.Injective f) (hfin : Finite ((X₁ × X₂) ⧸ f.range)) {S : Set X}
    (hS : S ⊆ P.simpleRoots) (h₁ : P₁.simpleRoots = (fun α ↦ (f α).1) '' S)
    (h₂ : P₂.simpleRoots = (fun α ↦ (f α).2) '' (P.simpleRoots \ S))
    (hS₁ : ∀ α ∈ S, (f α).2 = 0) (hS₂ : ∀ α ∈ P.simpleRoots \ S, (f α).1 = 0)
    (hc₁ : ∀ α ∈ S, ∃ c, P₁.IsCoroot (f α).1 c ∧
      P.IsCoroot α (c.comp ((AddMonoidHom.fst _ _).comp f)))
    (hc₂ : ∀ α ∈ P.simpleRoots \ S, ∃ c, P₂.IsCoroot (f α).2 c ∧
      P.IsCoroot α (c.comp ((AddMonoidHom.snd _ _).comp f))) :
    ∃ (Q : Pinning k (A ⊗[k] B) (X₁ × X₂)) (φ : H →ₐc[k] A ⊗[k] B),
      IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧ IsIsogeny Q P φ f := by
  obtain ⟨hAB, _⟩ := isReductive_tensorProduct hA hB
  obtain ⟨Q, hQ⟩ := exists_isProduct hA hB P₁ P₂ (j₁ := AddMonoidHom.inl X₁ X₂)
    (j₂ := AddMonoidHom.inr X₁ X₂) (by simpa using Function.bijective_id)
  have : Algebra.Smooth k A := hA.1
  have : Algebra.Smooth k B := hB.1
  have : Algebra.Smooth k (A ⊗[k] B) := hAB.1
  have hα₁ : ∀ α ∈ S, f α = AddMonoidHom.inl X₁ X₂ (f α).1 := fun α hα ↦ Prod.ext rfl (hS₁ α hα)
  have hα₂ : ∀ α ∈ P.simpleRoots \ S, f α = AddMonoidHom.inr X₁ X₂ (f α).2 := fun α hα ↦
    Prod.ext (hS₂ α hα) rfl
  obtain ⟨φ, hφ⟩ := exists_isIsogeny (P₁ := Q) (P₂ := P) hAB h hf hfin (by
    rw [hQ.simpleRoots_eq, h₁, h₂, image_image, image_image, ← image_congr hα₁,
      ← image_congr hα₂, ← image_union, union_sdiff_cancel hS]) fun α hα c hc ↦ by
    by_cases hαS : α ∈ S
    · obtain ⟨c₁, hc₁, hc₂⟩ := hc₁ α hαS
      rw [hα₁ α hαS] at hc
      obtain rfl := hc.unique Q.toBorelTorus
        (hQ.isCoroot_left hc₁ (c' := c₁.comp (AddMonoidHom.fst _ _)) (by ext; simp) (by ext; simp))
      exact hc₂
    · obtain ⟨c₁, hc₁, hc₂⟩ := hc₂ α ⟨hα, hαS⟩
      rw [hα₂ α ⟨hα, hαS⟩] at hc
      obtain rfl := hc.unique Q.toBorelTorus
        (hQ.isCoroot_right hc₁ (c' := c₁.comp (AddMonoidHom.snd _ _)) (by ext; simp) (by ext; simp))
      exact hc₂
  exact ⟨Q, φ, hQ, hφ⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The coroots of a based root datum are sums of positive coroots and their opposites. -/
theorem flip_mem_closure_positiveCoroots {ι Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
    {b : R.Base} {P : Pinning k H X} (hb : P.HasBasedRootDatum R b) {y : Y}
    (hy : y ∈ Submodule.span ℤ (range R.coroot)) :
    (R.toLinearMap.flip y).toAddMonoidHom ∈ AddSubgroup.closure P.positiveCoroots := by
  rw [← b.span_int_coroot_support] at hy
  refine (Submodule.span_le (p := AddSubgroup.toIntSubmodule ((AddSubgroup.closure
    P.positiveCoroots).comap (LinearMap.toAddMonoidHom'.comp
      R.toLinearMap.flip.toAddMonoidHom)))).2 ?_ hy
  rintro _ ⟨i, hi, rfl⟩
  exact AddSubgroup.subset_closure ⟨_, P.simpleRoots_subset (hb.image_support ▸
    mem_image_of_mem _ hi), hb.isCoroot i⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- If the coroots generate the lattice of coweights, then the positive coroots generate the
cocharacters of the torus. -/
theorem closure_positiveCoroots_eq_top {ι Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
    {b : R.Base} {P : Pinning k H X} (hb : P.HasBasedRootDatum R b)
    (h : Submodule.span ℤ (range R.coroot) = ⊤) : AddSubgroup.closure P.positiveCoroots = ⊤ := by
  refine eq_top_iff.2 fun c _ ↦ ?_
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right R.toLinearMap).2 c.toIntLinearMap
  obtain rfl : (R.toLinearMap.flip y).toAddMonoidHom = c := congrArg LinearMap.toAddMonoidHom hy
  exact flip_mem_closure_positiveCoroots hb (h.ge Submodule.mem_top)

/-- The coroots generate the lattice of their sums. -/
theorem span_coroot_sublatticeDatum {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] {R : RootDatum ι X Y}
    (h : ∀ i, R.coroot i ∈ Submodule.span ℤ (range R.coroot)) :
    Submodule.span ℤ (range (sublatticeDatum _ h).coroot) = ⊤ := by
  rw [← Submodule.span_span_coe_preimage]
  congr 1
  exact Set.ext fun y ↦ exists_congr fun i ↦ Subtype.ext_iff

/-- **Covers by products with tori.** Let a lattice of coweights contain the coroots of a connected
reductive group, and let the coroots have finite index in it. There is an isogeny to the group from
the product of a torus with the group whose coweights are that lattice. -/
theorem exists_isIsogeny_torus (h : IsReductive k H) {P : Pinning k H X} {ι Y : Type u} [Finite ι]
    [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] {R : RootDatum ι X Y} [R.IsReduced]
    {b : R.Base} (hb : P.HasBasedRootDatum R b) {L : Submodule ℤ Y} (hL : ∀ i, R.coroot i ∈ L)
    (hL' : ∀ y ∈ L, ∃ n ≠ (0 : ℤ), n • y ∈ Submodule.span ℤ (range R.coroot)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (Z : Type u) (_ : AddCommGroup Z)
      (_ : Module.Free ℤ Z) (_ : Module.Finite ℤ Z) (P₁ : Pinning k A (Dual ℤ L))
      (T : Pinning k (AddMonoidAlgebra k Z) Z)
      (Q : Pinning k (A ⊗[k] AddMonoidAlgebra k Z) (Dual ℤ L × Z))
      (φ : H →ₐc[k] A ⊗[k] AddMonoidAlgebra k Z) (f : X →+ Dual ℤ L × Z), IsReductive k A ∧
        ConnectedSpace (PrimeSpectrum A) ∧ Function.Injective T.torus ∧
          P₁.HasBasedRootDatum (sublatticeDatum L hL) (sublatticeBase L hL b) ∧
            IsProduct P₁ T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧
              IsIsogeny Q P φ f ∧ ∀ x, (f x).1 = restrictWeight R L x := by
  have : (sublatticeDatum L hL).IsReduced := isReduced_sublatticeDatum L hL
  obtain ⟨A, _, _, hA, _, P₁, hP₁⟩ := (sublatticeBase L hL b).exists_pinning k
  obtain ⟨T, hT, hT'⟩ := exists_torusPinning (Dual ℤ (rootKernel R)) k
  have := connectedSpace_addMonoidAlgebra k (Dual ℤ (rootKernel R))
  obtain ⟨Q, φ, hQ, hφ⟩ := exists_isIsogeny_product h hA (isReductive_addMonoidAlgebra k _) P P₁ T
    (f := restrictWeights R L) (injective_restrictWeights L hL)
    (finite_quotient_range_restrictWeights L hL hL') Subset.rfl
    (by rw [← hP₁.image_support, ← hb.image_support, image_image]; rfl)
    (by rw [← hT'.image_support, sdiff_self]; simp [torusBase])
    (fun α hα ↦ LinearMap.ext fun y ↦ by
      obtain ⟨i, -, rfl⟩ := hb.image_support ▸ hα
      exact mem_rootKernel.1 y.2 i) (fun α hα ↦ (hα.2 hα.1).elim)
    (fun α hα ↦ by
      obtain ⟨i, -, rfl⟩ := hb.image_support ▸ hα
      exact ⟨_, hP₁.isCoroot i, hb.isCoroot i⟩) fun α hα ↦ (hα.2 hα.1).elim
  exact ⟨A, _, _, _, _, _, _, P₁, T, Q, φ, _, hA, ‹_›, hT ▸ Function.injective_id, hP₁, hQ, hφ,
    fun x ↦ rfl⟩

/-- **The simply connected cover.** Every connected reductive group is the image under an isogeny of
the product of a torus with a semisimple group whose coroots generate its coweights. -/
theorem exists_simplyConnected (h : IsReductive k H) (P : Pinning k H X) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (X₁ Z : Type u) (_ : AddCommGroup X₁)
      (_ : Module.Free ℤ X₁) (_ : Module.Finite ℤ X₁) (_ : AddCommGroup Z) (_ : Module.Free ℤ Z)
      (_ : Module.Finite ℤ Z) (P₁ : Pinning k A X₁) (T : Pinning k (AddMonoidAlgebra k Z) Z)
      (Q : Pinning k (A ⊗[k] AddMonoidAlgebra k Z) (X₁ × Z))
      (φ : H →ₐc[k] A ⊗[k] AddMonoidAlgebra k Z) (f : X →+ X₁ × Z),
      IsReductive k A ∧ ConnectedSpace (PrimeSpectrum A) ∧ Function.Injective T.torus ∧
        IsProduct P₁ T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧ IsIsogeny Q P φ f ∧
          AddSubgroup.closure P₁.positiveCoroots = ⊤ := by
  obtain ⟨ι, _, R, b, _, hb, -⟩ := exists_triangularFrame h P
  obtain ⟨A, _, _, Z, _, _, _, P₁, T, Q, φ, f, hA, _, hT, hP₁, hQ, hφ, -⟩ :=
    exists_isIsogeny_torus h hb (L := Submodule.span ℤ (range R.coroot))
      (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
      (fun y hy ↦ ⟨1, one_ne_zero, (one_smul ℤ y).symm ▸ hy⟩)
  exact ⟨A, _, _, _, Z, _, _, _, _, _, _, P₁, T, Q, φ, f, hA, ‹_›, hT, hQ, hφ,
    closure_positiveCoroots_eq_top hP₁ (span_coroot_sublatticeDatum _)⟩

/-- **The derived group.** Every connected reductive group is the image under an isogeny of the
product of a torus with a semisimple group, which is a subgroup of it: all weights of its torus are
restrictions. -/
theorem exists_derived (h : IsReductive k H) (P : Pinning k H X) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (X₁ Z : Type u) (_ : AddCommGroup X₁)
      (_ : Module.Free ℤ X₁) (_ : Module.Finite ℤ X₁) (_ : AddCommGroup Z) (_ : Module.Free ℤ Z)
      (_ : Module.Finite ℤ Z) (P₁ : Pinning k A X₁) (T : Pinning k (AddMonoidAlgebra k Z) Z)
      (Q : Pinning k (A ⊗[k] AddMonoidAlgebra k Z) (X₁ × Z))
      (φ : H →ₐc[k] A ⊗[k] AddMonoidAlgebra k Z) (f : X →+ X₁ × Z),
      IsReductive k A ∧ ConnectedSpace (PrimeSpectrum A) ∧ Function.Injective T.torus ∧
        IsProduct P₁ T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧ IsIsogeny Q P φ f ∧
          (∀ x : X₁, (∀ c ∈ P₁.positiveCoroots, c x = 0) → x = 0) ∧
            Function.Surjective fun x ↦ (f x).1 := by
  obtain ⟨ι, _, R, b, _, hb, -⟩ := exists_triangularFrame h P
  have hL (i : ι) : R.coroot i ∈ saturation (Submodule.span ℤ (range R.coroot)) :=
    mem_saturation.2
      ⟨1, one_ne_zero, (one_smul ℤ (R.coroot i)).symm ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨A, _, _, Z, _, _, _, P₁, T, Q, φ, f, hA, _, hT, hP₁, hQ, hφ, hf⟩ :=
    exists_isIsogeny_torus h hb hL fun y hy ↦ mem_saturation.1 hy
  refine ⟨A, _, _, _, Z, _, _, _, _, _, _, P₁, T, Q, φ, f, hA, ‹_›, hT, hQ, hφ, fun x hx ↦ ?_,
    fun g ↦ ?_⟩
  · refine LinearMap.ext fun y ↦ ?_
    obtain ⟨n, hn, hy⟩ := mem_saturation.1 y.2
    obtain ⟨z, hz, hzy⟩ : n • y.1 ∈ (Submodule.span ℤ (range (sublatticeDatum _ hL).coroot)).map
        (saturation _).subtype := by
      rw [Submodule.map_span, ← range_comp]
      exact hy
    have hle : AddSubgroup.closure P₁.positiveCoroots ≤ (AddMonoidHom.eval x).ker :=
      (AddSubgroup.closure_le _).2 hx
    have h0 : x z = 0 := hle (flip_mem_closure_positiveCoroots hP₁ hz)
    rw [show z = n • y from Subtype.ext hzy, map_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left hn
  · obtain ⟨g', rfl⟩ := surjective_dualMap_saturation g
    obtain ⟨x, rfl⟩ := (LinearMap.IsPerfPair.bijective_left R.toLinearMap).2 g'
    exact ⟨x, hf x⟩

end MainEquivalence

end
