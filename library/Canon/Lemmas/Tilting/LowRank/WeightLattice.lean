/-
The objects with weights in a lattice that contains the roots form a fusion subcategory of the
category of a quantum group at a root of unity.
-/
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.SubcategoryModular
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.Tilting.RankOneExistence
import Canon.Lemmas.Tilting.TrivialModule

/-!
# The objects with weights in a lattice

Let `C` be the Cartan datum of a simple Lie algebra and `ζ` a complex root of unity at which
`Tilting.quantumGroupCategory C ζ` is the fusion category of the Weyl alcove
(`Tilting.quantumGroupCategory.isFusion`).  For a lattice `Λ` of weights that contains the simple
roots, the objects isomorphic to the class of a tilting module with all weights in `Λ` form a fusion
subcategory.

## Main statements

* `Tilting.mem_of_hom_ne_zero`: if an indecomposable tilting module of highest weight `x` has a
  nonzero homomorphism to a representation with all weights in `Λ`, then `x` lies in `Λ`.
* `Tilting.quantumGroupCategory.isThickMonoidal_of_forall_iff`: the objects with weights in `Λ` are
  closed under tensor products, direct sums and retracts.

## The argument

A homomorphism of representations preserves weights, and every weight of the indecomposable
tilting module of highest weight `x` differs from `x` by a sum of simple roots.  So a nonzero
morphism from the class of that module to an object with weights in `Λ` forces `x` into `Λ`.  Hence
the simple constituents of an object with weights in `Λ` have weights in `Λ`.  As the objects with
weights in `Λ` contain the direct sums of their members, they are exactly the objects whose simple
constituents have weights in `Λ`, and these are closed under retracts.
-/

open QuantumGroup CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Limits

/-- Two direct sums whose summands are isomorphic are isomorphic. -/
theorem BinaryBicone.IsBilimit.nonempty_iso {C : Type*} [Category C] [Preadditive C]
    {X Y X' Y' : C} {b : BinaryBicone X Y} (hb : b.IsBilimit) {b' : BinaryBicone X' Y'}
    (hb' : b'.IsBilimit) (e₁ : X ≅ X') (e₂ : Y ≅ Y') : Nonempty (b.pt ≅ b'.pt) :=
  ⟨{ hom := b.fst ≫ e₁.hom ≫ b'.inl + b.snd ≫ e₂.hom ≫ b'.inr
     inv := b'.fst ≫ e₁.inv ≫ b.inl + b'.snd ≫ e₂.inv ≫ b.inr
     hom_inv_id := by
       simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
         BinaryBicone.inl_fst_assoc, BinaryBicone.inl_snd_assoc, BinaryBicone.inr_fst_assoc,
         BinaryBicone.inr_snd_assoc, Iso.hom_inv_id_assoc, zero_comp, comp_zero, add_zero,
         zero_add]
       exact IsBilimit.binary_total hb
     inv_hom_id := by
       simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
         BinaryBicone.inl_fst_assoc, BinaryBicone.inl_snd_assoc, BinaryBicone.inr_fst_assoc,
         BinaryBicone.inr_snd_assoc, Iso.inv_hom_id_assoc, zero_comp, comp_zero, add_zero,
         zero_add]
       exact IsBilimit.binary_total hb' }⟩

end CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

open CategoryTheory.Limits

/-- A class of objects of a preadditive category with finite products that is closed under
isomorphisms and contains the zero objects and the direct sums of two of its members contains
the direct sums of finitely many of its members. -/
theorem prop_of_bicone_of_biprod {C : Type*} [Category C] [Preadditive C] [HasFiniteProducts C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] (h0 : ∀ X : C, IsZero X → P X)
    (h2 : ∀ {X Y : C} (b : BinaryBicone X Y), b.IsBilimit → P X → P Y → P b.pt)
    {J : Type*} [Finite J] {f : J → C} (b : Limits.Bicone f) (hb : b.IsBilimit)
    (h : ∀ j, P (f j)) : P b.pt := by
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨h⟩
    have ht : IsLimit ((Cone.postcompose (diagramIsoPair h.diag).hom).obj (Cone.mk X h.π)) :=
      (IsLimit.postcomposeHomEquiv (diagramIsoPair h.diag) _).symm h.isLimit
    exact h2 (BinaryBicone.ofLimitCone ht) (binaryBiconeIsBilimitOfLimitConeOfIsLimit ht)
      (h.prop_diag_obj _) (h.prop_diag_obj _)⟩
  have : P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := ⟨by
    rintro X ⟨p⟩
    have hX : IsTerminal X := (IsLimit.equivOfNatIsoOfIso p.diag.uniqueFromEmpty _ _
      (by exact Cone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩))).1 p.isLimit
    exact h0 X ((IsZero.iff_id_eq_zero X).2 (hX.hom_ext _ _))⟩
  have : P.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact P.prop_of_isLimit_fan hb.isLimit h

end CategoryTheory.ObjectProperty

namespace Tilting

open CategoryTheory.Limits TensorCat

section Weights

variable {I : Type v} {C : CartanDatum I} {k : Type u} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {Λ : AddSubgroup (I → ℤ)}

/-- If an indecomposable tilting module of highest weight `x` has a nonzero homomorphism to a
representation all of whose weights lie in a lattice `Λ` that contains the simple roots, then `x`
lies in `Λ`: a homomorphism preserves weights, and every weight of the module differs from `x` by a
sum of simple roots. -/
theorem mem_of_hom_ne_zero (hΛ : ∀ i, C.simpleRoot i ∈ Λ) {x : I → ℤ}
    {T M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hT : IsIndecomposableTilting C ζ x T)
    (hM : ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ → y ∈ Λ) (g : T ⟶ M) (hg : g ≠ 0) :
    x ∈ Λ := by
  by_contra hx
  refine hg (Hopf.FDRep.hom_ext (hT.1.1.ext fun μ u hu => ?_))
  by_contra hne
  have hu0 : u ≠ 0 := fun h0 => hne (by rw [h0, map_zero, map_zero])
  have h1 : μ ∈ Λ :=
    hM μ ((Submodule.ne_bot_iff _).2 ⟨g.1 u, RestrictedUq.map_weightSpace_le g.2 μ ⟨u, hu, rfl⟩,
      fun h0 => hne (h0.trans (LinearMap.zero_apply u).symm)⟩)
  have h2 : x - μ ∈ Λ := (AddSubmonoid.closure_le (S := Λ.toAddSubmonoid)).2
    (Set.range_subset_iff.2 hΛ) (hT.2.2.2 μ ((Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩))
  exact hx (by simpa using add_mem h2 h1)

/-- Every weight of an indecomposable tilting module whose highest weight lies in a lattice `Λ` that
contains the simple roots lies in `Λ`. -/
theorem mem_of_weightSpace_ne_bot (hΛ : ∀ i, C.simpleRoot i ∈ Λ) {x : I → ℤ}
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hT : IsIndecomposableTilting C ζ x T) (hx : x ∈ Λ) {y : I → ℤ}
    (hy : RestrictedUq.weightSpace T.ρ y ≠ ⊥) : y ∈ Λ := by
  have h2 : x - y ∈ Λ := (AddSubmonoid.closure_le (S := Λ.toAddSubmonoid)).2
    (Set.range_subset_iff.2 hΛ) (hT.2.2.2 y hy)
  simpa using sub_mem hx h2

end Weights

section Objects

variable {I : Type v} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] [Algebra ℚ k]
  {ζ : kˣ} {Λ : AddSubgroup (I → ℤ)} {P : ObjectProperty (quantumGroupCategory C ζ)}

/-- If the class of an indecomposable tilting module of highest weight `x` has a nonzero morphism to
an object of the category of the quantum group with weights in a lattice `Λ` that contains the
simple roots, then `x` lies in `Λ`. -/
theorem quantumGroupCategory.mem_of_functor_obj_hom_ne_zero (hΛ : ∀ i, C.simpleRoot i ∈ Λ)
    (hP : ∀ Y, P Y → ∃ Z : quantumGroupCategory C ζ,
      (∀ y, RestrictedUq.weightSpace Z.as.obj.ρ y ≠ ⊥ → y ∈ Λ) ∧ Nonempty (Y ≅ Z))
    {x : I → ℤ} (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) {Y : quantumGroupCategory C ζ} (hY : P Y)
    (f : (quantumGroupCategory.functor C ζ).obj T ⟶ Y) (hf : f ≠ 0) : x ∈ Λ := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hP Y hY
  obtain ⟨g, hg⟩ := (quantumGroupCategory.negligible C ζ).quotientFunctor_map_surjective T Z.as
    (f ≫ e.hom)
  have hg0 : g.hom ≠ 0 := by
    intro h0
    have h1 : g = 0 := ObjectProperty.hom_ext _ h0
    have : (quantumGroupCategory.functor C ζ).Additive :=
      TensorIdeal.quotientFunctor_additive _
    have h2 : f ≫ e.hom = 0 :=
      hg.symm.trans (by rw [h1]; exact (quantumGroupCategory.functor C ζ).map_zero _ _)
    exact hf (by rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h2, zero_comp])
  exact mem_of_hom_ne_zero hΛ hT hZ g.hom hg0

/-- For a Cartan datum of finite type, a direct sum of two objects of the category of the quantum
group with weights in a lattice has weights in it: the direct sum of two tilting modules is a
tilting module, and its class is the direct sum of the classes. -/
theorem quantumGroupCategory.prop_pt_of_forall_iff (hC : C.IsFiniteType)
    (hP : ∀ Y, P Y ↔ ∃ Z : quantumGroupCategory C ζ,
      (∀ y, RestrictedUq.weightSpace Z.as.obj.ρ y ≠ ⊥ → y ∈ Λ) ∧ Nonempty (Y ≅ Z))
    {X Y : quantumGroupCategory C ζ} (b : BinaryBicone X Y) (hb : b.IsBilimit) (hX : P X)
    (hY : P Y) : P b.pt := by
  obtain ⟨Z₁, h₁, ⟨e₁⟩⟩ := (hP X).1 hX
  obtain ⟨Z₂, h₂, ⟨e₂⟩⟩ := (hP Y).1 hY
  have : (quantumGroupCategory.functor C ζ).Additive := TensorIdeal.quotientFunctor_additive _
  have hw : ∀ y, RestrictedUq.weightSpace (Hopf.FDRep.prod Z₁.as.obj Z₂.as.obj).ρ y ≠ ⊥ →
      y ∈ Λ := fun y hy => by
    by_cases h0 : RestrictedUq.weightSpace Z₁.as.obj.ρ y = ⊥
    · refine h₂ y fun h0' => hy ?_
      exact (RestrictedUq.weightSpace_prodRep _ _ y).trans
        (by rw [h0, h0']; exact Submodule.prod_bot)
    · exact h₁ y h0
  have ht := quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C ζ hC
  have hM : quantumGroupCategory.tilting C ζ (Hopf.FDRep.prod Z₁.as.obj Z₂.as.obj) :=
    ht.ge _ ((isTilting_prod_iff_of_isFiniteType C ζ hC _ _).2
      ⟨ht.le _ Z₁.as.property, ht.le _ Z₂.as.property⟩)
  let b₀ : BinaryBicone Z₁.as Z₂.as :=
    { pt := ⟨Hopf.FDRep.prod Z₁.as.obj Z₂.as.obj, hM⟩
      fst := ObjectProperty.homMk (Hopf.FDRep.prodBicone Z₁.as.obj Z₂.as.obj).fst
      snd := ObjectProperty.homMk (Hopf.FDRep.prodBicone Z₁.as.obj Z₂.as.obj).snd
      inl := ObjectProperty.homMk (Hopf.FDRep.prodBicone Z₁.as.obj Z₂.as.obj).inl
      inr := ObjectProperty.homMk (Hopf.FDRep.prodBicone Z₁.as.obj Z₂.as.obj).inr
      inl_fst := by ext; exact (Hopf.FDRep.prodBicone Z₁.as.obj Z₂.as.obj).inl_fst
      inl_snd := by ext; exact (Hopf.FDRep.prodBicone Z₁.as.obj Z₂.as.obj).inl_snd
      inr_fst := by ext; exact (Hopf.FDRep.prodBicone Z₁.as.obj Z₂.as.obj).inr_fst
      inr_snd := by ext; exact (Hopf.FDRep.prodBicone Z₁.as.obj Z₂.as.obj).inr_snd }
  have hb₀ : b₀.IsBilimit := isBinaryBilimitOfTotal _ (by
    ext
    exact IsBilimit.binary_total (Hopf.FDRep.prodBiconeIsBilimit Z₁.as.obj Z₂.as.obj))
  have hb₁ : ((quantumGroupCategory.functor C ζ).mapBinaryBicone b₀).IsBilimit :=
    isBinaryBilimitOfTotal _ (by
      have h := congrArg (quantumGroupCategory.functor C ζ).map (IsBilimit.binary_total hb₀)
      rw [Functor.map_add, Functor.map_comp, Functor.map_comp] at h
      exact h.trans ((quantumGroupCategory.functor C ζ).map_id _))
  exact (hP b.pt).2 ⟨_, hw, hb.nonempty_iso hb₁ e₁ e₂⟩

/-- A zero object of the category of the quantum group has weights in every lattice: it is the class
of the zero module. -/
theorem quantumGroupCategory.prop_of_isZero_of_forall_iff
    (hP : ∀ Y, P Y ↔ ∃ Z : quantumGroupCategory C ζ,
      (∀ y, RestrictedUq.weightSpace Z.as.obj.ρ y ≠ ⊥ → y ∈ Λ) ∧ Nonempty (Y ≅ Z))
    {X : quantumGroupCategory C ζ} (hX : IsZero X) : P X := by
  have : (quantumGroupCategory.functor C ζ).Additive := TensorIdeal.quotientFunctor_additive _
  have hsub : Subsingleton
      (Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).V :=
    inferInstanceAs (Subsingleton PUnit)
  have hM : quantumGroupCategory.tilting C ζ
      (Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :=
    fun _ _ hle => hle _ (isTilting_zeroRep C ζ)
  have h0 : IsZero ((quantumGroupCategory.functor C ζ).obj
      ⟨Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ), hM⟩) := by
    have h1 : 𝟙 (⟨Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ), hM⟩ :
        (quantumGroupCategory.tilting C ζ).FullSubcategory) = 0 :=
      ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1 Hopf.FDRep.isZero_zeroRep)
    refine (IsZero.iff_id_eq_zero _).2
      (((quantumGroupCategory.functor C ζ).map_id _).symm.trans ?_)
    rw [h1]
    exact (quantumGroupCategory.functor C ζ).map_zero _ _
  have hw : ∀ y, RestrictedUq.weightSpace
      (Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).ρ y ≠ ⊥ → y ∈ Λ :=
    fun y hy => absurd (Submodule.eq_bot_of_subsingleton) hy
  exact (hP X).2 ⟨_, hw, ⟨hX.iso h0⟩⟩

/-- The objects of the category of the quantum group with weights in a lattice contain the unit
object and are closed under tensor products: the weights of a tensor product are sums of weights of
the factors, and `0` is the only weight of the trivial representation. -/
theorem quantumGroupCategory.isMonoidal_of_forall_iff (hC : C.IsFiniteType)
    (hP : ∀ Y, P Y ↔ ∃ Z : quantumGroupCategory C ζ,
      (∀ y, RestrictedUq.weightSpace Z.as.obj.ρ y ≠ ⊥ → y ∈ Λ) ∧ Nonempty (Y ≅ Z)) :
    P.IsMonoidal where
  prop_unit := (hP _).2 ⟨𝟙_ _, fun y hy => by
    rw [eq_zero_of_weightSpace_trivialRep_ne_bot C ζ hy]
    exact zero_mem _, ⟨Iso.refl _⟩⟩
  prop_tensor X Y hX hY := by
    obtain ⟨Z₁, h₁, ⟨e₁⟩⟩ := (hP X).1 hX
    obtain ⟨Z₂, h₂, ⟨e₂⟩⟩ := (hP Y).1 hY
    have ht := quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C ζ hC
    refine (hP _).2 ⟨Z₁ ⊗ Z₂, fun y hy => ?_, ⟨e₁ ⊗ᵢ e₂⟩⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := RestrictedUq.exists_add_eq_of_weightSpace_tensorRep_ne_bot
      (ht.le _ Z₁.as.property).1 (ht.le _ Z₂.as.property).1 hy
    exact add_mem (h₁ a ha) (h₂ b hb)

end Objects

variable {I : Type v} [Fintype I] {C : CartanDatum I} {ζ : ℂˣ} {Λ : AddSubgroup (I → ℤ)}
  {P : ObjectProperty (quantumGroupCategory C ζ)}

/-- **The objects with weights in a lattice form a fusion subcategory.**  Let `C` be the Cartan
datum of a simple Lie algebra and `ζ` a complex unit as in `Tilting.quantumGroupCategory.isFusion`.
For a lattice `Λ` that contains the simple roots, the objects of `Tilting.quantumGroupCategory C ζ`
isomorphic to the class of a tilting module with all weights in `Λ` contain the unit object and are
closed under tensor products, direct sums and retracts. -/
theorem quantumGroupCategory.isThickMonoidal_of_forall_iff (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber)
    (hΛ : ∀ i, C.simpleRoot i ∈ Λ)
    (hP : ∀ Y, P Y ↔ ∃ Z : quantumGroupCategory C ζ,
      (∀ y, RestrictedUq.weightSpace Z.as.obj.ρ y ≠ ⊥ → y ∈ Λ) ∧ Nonempty (Y ≅ Z)) :
    IsThickMonoidal P := by
  obtain ⟨hF, -, -, hE⟩ := quantumGroupCategory.isFusion C ζ hC h1 h2
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (quantumGroupCategory C ζ)
  have hmon : P.IsMonoidal := quantumGroupCategory.isMonoidal_of_forall_iff hC.1 hP
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hX => by
    obtain ⟨Z, h, ⟨e'⟩⟩ := (hP _).1 hX
    exact (hP _).2 ⟨Z, h, ⟨e.symm ≪≫ e'⟩⟩⟩
  -- a simple constituent of an object with weights in the lattice has weights in the lattice
  have key : ∀ Y, P Y → ∀ a : SimpleClass (quantumGroupCategory C ζ),
      (∃ f : a.out ⟶ Y, f ≠ 0) → P a.out := by
    rintro Y hY a ⟨f, hf⟩
    obtain ⟨x, -, T, hT, ⟨e⟩⟩ := hE a.out inferInstance
    have hx := quantumGroupCategory.mem_of_functor_obj_hom_ne_zero hΛ (fun Y => (hP Y).1) T hT hY
      (e.inv ≫ f) (fun h0 => hf (by rw [← e.hom_inv_id_assoc f, h0, comp_zero]))
    exact (hP _).2 ⟨_, fun _ => mem_of_weightSpace_ne_bot hΛ hT hx, ⟨e⟩⟩
  -- the objects whose simple constituents have weights in the lattice form a fusion subcategory
  let S : Set (SimpleClass (quantumGroupCategory C ζ)) := {a | P a.out}
  have hK : IsThickMonoidal (ofSimpleClasses S) := by
    refine isThickMonoidal_ofSimpleClasses ℂ S ?_ fun i j l hi hj hl => ?_
    · obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := quantumGroupCategory C ζ)
      exact P.prop_of_iso e.symm P.prop_unit
    · have hfin := IsLocallyFinite.finite_hom (k := ℂ) l.out (i.out ⊗ j.out)
      obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hl)
      exact key _ (P.prop_tensor (show P i.out from hi) (show P j.out from hj)) l ⟨f, hf⟩
  refine
    { of_retract := fun {X Y} r hY => ?_
      prop_biprod := fun b hb hX hY =>
        quantumGroupCategory.prop_pt_of_forall_iff hC.1 hP b hb hX hY }
  -- a retract is the direct sum of its simple constituents, which have weights in the lattice
  have hX : ofSimpleClasses S X := hK.of_retract r fun a ha => key Y hY a ha
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ X
  refine P.prop_of_bicone_of_biprod
    (fun Z hZ => quantumGroupCategory.prop_of_isZero_of_forall_iff hP hZ)
    (fun b hb hX hY => quantumGroupCategory.prop_pt_of_forall_iff hC.1 hP b hb hX hY)
    (⟨X, D.π, D.ι, fun j j' => ?_⟩ : Bicone fun j => (D.idx j).out) (isBilimitOfTotal _ D.total)
    fun j => hX _ ⟨D.ι j, fun h0 => SimpleClass.id_out_ne_zero (D.idx j) (by
      rw [← D.ι_π j, h0, zero_comp])⟩
  by_cases h : j = j'
  · subst h
    rw [dif_pos rfl]
    exact D.ι_π j
  · rw [dif_neg h]
    exact D.ι_π_ne j j' h

end Tilting
