import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin

/-!
# Comparing convolutions with a product

The maps that compare the convolutions of two values in both orders satisfy the hexagon: exchanging
a value with a product is exchanging it with the factors in turn.  The join of the first value with
the product of the others, in the other order, is reached from the join in the given order by two
steps, which exchange it with one factor and keep the other; over labels apart none of them changes
anything.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsProduct`: convolutions of arrows to two values.
* `SatakeTheory.OneLabelFunctor.IsProduct.assoc`: they are associative.
* `SatakeTheory.OneLabelFunctor.IsExchangedBy.hexagon`: the hexagon.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all joinFirst joinLast
  surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P)

/-- An arrow to the value of a tensor product is the convolution of two arrows. -/
def IsProduct {x : 𝒳} {V W : C} (u : x ⟶ F.toFunctor.obj V) (v : x ⟶ F.toFunctor.obj W)
    (m : x ⟶ F.toFunctor.obj (V ⊗ W)) : Prop :=
  ∃ h : x ⟶ F.pair V W, h ≫ F.fst V W = u ∧ h ≫ F.snd V W = v ∧ h ≫ F.mul V W = m

variable {F}

/-- Three values are the members of a triple. -/
theorem exists_triple (hP : HasTuples P) (U V W : C) :
    ∃ (T : 𝒳) (t₀ : T ⟶ F.toFunctor.obj U) (t₁ : T ⟶ F.toFunctor.obj V)
      (t₂ : T ⟶ F.toFunctor.obj W), P.IsStronglyCocartesian (positionMap (steps 3) (0 : Fin 3)) t₀ ∧
        P.IsStronglyCocartesian (positionMap (steps 3) (1 : Fin 3)) t₁ ∧
          P.IsStronglyCocartesian (positionMap (steps 3) (2 : Fin 3)) t₂ := by
  obtain ⟨T, t, -, ht⟩ := hP.exists_tuple (steps 3)
    (fun b : Fin 3 => F.toFunctor.obj (![U, V, W] b)) fun _ => F.obj_toFunctor _
  exact ⟨T, t (0 : Fin 3), t (1 : Fin 3), t (2 : Fin 3), ht (0 : Fin 3), ht (1 : Fin 3),
    ht (2 : Fin 3)⟩

section Product

variable {x : 𝒳} {U V W V' W' : C} {u : x ⟶ F.toFunctor.obj V} {v : x ⟶ F.toFunctor.obj W}
  {m m' : x ⟶ F.toFunctor.obj (V ⊗ W)} (hP : HasTuples P)
include hP

/-- Convolutions are unique. -/
theorem IsProduct.eq (h : F.IsProduct u v m) (h' : F.IsProduct u v m') : m = m' := by
  obtain ⟨k, hu, hv, rfl⟩ := h
  obtain ⟨k', hu', hv', rfl⟩ := h'
  rw [pair_ext hP (hu.trans hu'.symm) (hv.trans hv'.symm)]

/-- Convolutions are natural. -/
theorem IsProduct.map (h : F.IsProduct u v m) (f : V ⟶ V') (g : W ⟶ W') :
    F.IsProduct (u ≫ F.toFunctor.map f) (v ≫ F.toFunctor.map g)
      (m ≫ F.toFunctor.map (f ⊗ₘ g)) := by
  obtain ⟨k, rfl, rfl, rfl⟩ := h
  obtain ⟨h, hh, h₁, h₂⟩ := exists_map_pair (F := F) hP f g
  exact ⟨k ≫ h, by simp [h₁], by simp [h₂], by simp [F.mul_natural f g h h₁ h₂]⟩

end Product

/-- **Convolutions are associative**, for the members of a triple in any order. -/
theorem IsProduct.assoc (hP : HasTuples P) (g : Fin 3 ↪ Fin 3) {x : 𝒳} {U V W : C}
    {u : x ⟶ F.toFunctor.obj U} {v : x ⟶ F.toFunctor.obj V} {w : x ⟶ F.toFunctor.obj W}
    (hu : P.IsHomLift (positionMap (steps 3) (g 0)) u)
    (hv : P.IsHomLift (positionMap (steps 3) (g 1)) v)
    (hw : P.IsHomLift (positionMap (steps 3) (g 2)) w)
    {m : x ⟶ F.toFunctor.obj (U ⊗ V)} {n : x ⟶ F.toFunctor.obj ((U ⊗ V) ⊗ W)}
    {m' : x ⟶ F.toFunctor.obj (V ⊗ W)} {n' : x ⟶ F.toFunctor.obj (U ⊗ V ⊗ W)}
    (hm : F.IsProduct u v m) (hn : F.IsProduct m w n) (hm' : F.IsProduct v w m')
    (hn' : F.IsProduct u m' n') : n ≫ F.toFunctor.map (α_ U V W).hom = n' := by
  obtain ⟨T, t₀, t₁, t₂, ht₀, ht₁, ht₂⟩ := exists_triple (F := F) hP U V W
  obtain ⟨h, ⟨hh, hht⟩, -⟩ := hP.hasMembers (selectSteps g)
    (IsHomLift.domain_eq P (positionMap (steps 3) (g 0)) u)
    (IsHomLift.domain_eq P (positionMap (steps 3) (0 : Fin 3)) t₀)
    (E := fun b : Fin 3 => F.toFunctor.obj (![U, V, W] b))
    (fun b : Fin 3 => match b with | 0 => t₀ | 1 => t₁ | 2 => t₂)
    (fun b : Fin 3 => match b with | 0 => ht₀ | 1 => ht₁ | 2 => ht₂)
    (fun b : Fin 3 => match b with | 0 => u | 1 => v | 2 => w)
    (fun b : Fin 3 => match b with
      | 0 => isHomLift_congr hu (selectSteps_positionMap g 0).symm
      | 1 => isHomLift_congr hv (selectSteps_positionMap g 1).symm
      | 2 => isHomLift_congr hw (selectSteps_positionMap g 2).symm)
  have e₀ : h ≫ t₀ = u := hht (0 : Fin 3)
  have e₁ : h ≫ t₁ = v := hht (1 : Fin 3)
  have e₂ : h ≫ t₂ = w := hht (2 : Fin 3)
  obtain ⟨a, ha, a₀, a₁⟩ := exists_pair (F := F) hP (firstSteps 2) (u := t₀) (v := t₁)
    (isHomLift_congr ht₀.toIsHomLift (selectSteps_positionMap Fin.castSuccEmb 0).symm)
    (isHomLift_congr ht₁.toIsHomLift (selectSteps_positionMap Fin.castSuccEmb 1).symm)
  obtain ⟨b, hb, b₀, b₁⟩ := exists_pair (F := F) hP (lastSteps 2) (u := t₁) (v := t₂)
    (isHomLift_congr ht₁.toIsHomLift (selectSteps_positionMap (Fin.succEmb 2) 0).symm)
    (isHomLift_congr ht₂.toIsHomLift (selectSteps_positionMap (Fin.succEmb 2) 1).symm)
  have hUV := F.isStronglyCocartesian_mul U V
  have hVW := F.isStronglyCocartesian_mul V W
  obtain ⟨l, hl, l₀, l₁⟩ := exists_pair (F := F) hP (stepsMap joinFirst surjective_joinFirst)
    (u := a ≫ F.mul U V) (v := t₂) (isHomLift_congr (f := firstSteps 2 ≫ convolveSteps 1)
      inferInstance joinFirst_positionMap_zero.symm)
    (isHomLift_congr ht₂.toIsHomLift joinFirst_positionMap_one.symm)
  obtain ⟨r, hr, r₀, r₁⟩ := exists_pair (F := F) hP (stepsMap joinLast surjective_joinLast)
    (u := t₀) (v := b ≫ F.mul V W)
    (isHomLift_congr ht₀.toIsHomLift joinLast_positionMap_zero.symm)
    (isHomLift_congr (f := lastSteps 2 ≫ convolveSteps 1) inferInstance
      joinLast_positionMap_one.symm)
  have key := F.mul_assoc a b l r (a₁.trans b₀.symm) l₀ (l₁.trans b₁.symm) (r₀.trans a₀.symm) r₁
  have hm₀ : F.IsProduct u v (h ≫ a ≫ F.mul U V) :=
    ⟨h ≫ a, by simp [a₀, e₀], by simp [a₁, e₁], by simp⟩
  obtain rfl := hm.eq hP hm₀
  have hm₀' : F.IsProduct v w (h ≫ b ≫ F.mul V W) :=
    ⟨h ≫ b, by simp [b₀, e₁], by simp [b₁, e₂], by simp⟩
  obtain rfl := hm'.eq hP hm₀'
  have hn₀ : F.IsProduct (h ≫ a ≫ F.mul U V) w (h ≫ l ≫ F.mul (U ⊗ V) W) :=
    ⟨h ≫ l, by simp [l₀], by simp [l₁, e₂], by simp⟩
  have hn₀' : F.IsProduct u (h ≫ b ≫ F.mul V W) (h ≫ r ≫ F.mul U (V ⊗ W)) :=
    ⟨h ≫ r, by simp [r₀, e₀], by simp [r₁], by simp⟩
  rw [hn.eq hP hn₀, hn'.eq hP hn₀', ← key]
  simp

section Triple

variable (hP : HasTuples P)
include hP

/-- An arrow to a pair of values is universal when its members are. -/
theorem exists_cocartesian_pair {X : FactorisationOperad.{w}} (f : X ⟶ steps 2) {x : 𝒳} {V W : C}
    {u : x ⟶ F.toFunctor.obj V} {v : x ⟶ F.toFunctor.obj W}
    (hu : P.IsStronglyCocartesian (f ≫ positionMap (steps 2) (0 : Fin 2)) u)
    (hv : P.IsStronglyCocartesian (f ≫ positionMap (steps 2) (1 : Fin 2)) v) :
    ∃ h : x ⟶ F.pair V W, P.IsStronglyCocartesian f h ∧ h ≫ F.fst V W = u ∧ h ≫ F.snd V W = v := by
  obtain ⟨h, hh, rfl, rfl⟩ := exists_pair (F := F) hP f hu.toIsHomLift hv.toIsHomLift
  exact ⟨h, hP.isStronglyCocartesian_of_parts f (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide)
    (show (0 : Fin 2) ≠ 1 by decide) _ _ (isStronglyCocartesian_fst' V W)
    (isStronglyCocartesian_snd' V W) h hh hu hv, rfl, rfl⟩

/-- Two of the members of a triple are a pair. -/
theorem exists_pair_of_triple (g : Fin 2 ↪ Fin 3) {T : 𝒳} {V W : C} {u : T ⟶ F.toFunctor.obj V}
    {v : T ⟶ F.toFunctor.obj W} (hu : P.IsStronglyCocartesian (positionMap (steps 3) (g 0)) u)
    (hv : P.IsStronglyCocartesian (positionMap (steps 3) (g 1)) v) :
    ∃ h : T ⟶ F.pair V W, P.IsStronglyCocartesian (selectSteps g) h ∧ h ≫ F.fst V W = u ∧
      h ≫ F.snd V W = v :=
  exists_cocartesian_pair hP (selectSteps g) ((selectSteps_positionMap g 0).symm ▸ hu)
    ((selectSteps_positionMap g 1).symm ▸ hv)

/-- Two objects are the members of a couple. -/
theorem exists_couple {c d : FactorisationColour.{w}} {y z : 𝒳} (hy : P.obj y = single c)
    (hz : P.obj z = single d) : ∃ (A : 𝒳) (π₀ : A ⟶ y) (π₁ : A ⟶ z),
      P.IsStronglyCocartesian (positionMap (couple c d) (0 : Fin 2)) π₀ ∧
        P.IsStronglyCocartesian (positionMap (couple c d) (1 : Fin 2)) π₁ := by
  obtain ⟨A, π, -, hπ⟩ := hP.exists_tuple (couple c d)
    (fun b : Fin 2 => match b with | 0 => y | 1 => z)
    (fun b : Fin 2 => match b with | 0 => hy | 1 => hz)
  exact ⟨A, π (0 : Fin 2), π (1 : Fin 2), hπ (0 : Fin 2), hπ (1 : Fin 2)⟩

end Triple

/-- **The comparison is compatible with tensor products.** -/
theorem IsExchangedBy.hexagon (hP : HasTuples P) (hF : F.IsFullyFaithful) (hR : F.IsRigid)
    {M N Q : C} {c₁ : M ⊗ N ⟶ N ⊗ M} (h₁ : F.IsExchangedBy c₁) {c₂ : M ⊗ Q ⟶ Q ⊗ M}
    (h₂ : F.IsExchangedBy c₂) {c : M ⊗ (N ⊗ Q) ⟶ (N ⊗ Q) ⊗ M} (hc : F.IsExchangedBy c) :
    (α_ M N Q).hom ≫ c ≫ (α_ N Q M).hom = c₁ ▷ Q ≫ (α_ N M Q).hom ≫ N ◁ c₂ := by
  obtain ⟨T, t₀, t₁, t₂, ht₀, ht₁, ht₂⟩ := exists_triple (F := F) hP M N Q
  obtain ⟨p, hp, p₀, p₁⟩ := exists_pair_of_triple (F := F) hP Fin.castSuccEmb ht₀ ht₁
  obtain ⟨p', hp', p₀', p₁'⟩ := exists_pair_of_triple (F := F) hP (Fin.succAboveEmb 1) ht₀ ht₂
  obtain ⟨p'', hp'', p₀'', p₁''⟩ := exists_pair_of_triple (F := F) hP (Fin.succEmb 2) ht₁ ht₂
  obtain ⟨K, K', b, b', σ, hK⟩ := exists_isCommonJoin hP hR M (N ⊗ Q)
  obtain ⟨ε, hε, hbε⟩ := hK.exists_merge
  obtain ⟨J, J', a, a', ρ, hJ⟩ := exists_isCommonJoin hP hR M N
  obtain ⟨δ, hδ, haδ⟩ := hJ.exists_merge
  obtain ⟨L, L', d, d', τ, hL⟩ := exists_isCommonJoin hP hR M Q
  obtain ⟨γ, hγ, hdγ⟩ := hL.exists_merge
  have hNQ := F.isStronglyCocartesian_mul N Q
  obtain ⟨r, hr, r₀, r₁⟩ := exists_cocartesian_pair (F := F) hP
    (stepsMap joinLast surjective_joinLast) (u := t₀) (v := p'' ≫ F.mul N Q)
    (joinLast_positionMap_zero.symm ▸ ht₀)
    (isStronglyCocartesian_comp hp'' hNQ joinLast_positionMap_one)
  obtain ⟨ha, ha', hρ, haρ⟩ := id hJ
  obtain ⟨hd, hd', hτ, hdτ⟩ := id hL
  obtain ⟨hb, hb', hσ, hbσ⟩ := id hK
  have two : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  have ne : (0 : Fin 2) ≠ 1 := by decide
  -- the first two joined in both orders, the third kept
  obtain ⟨A, π₀, π₁, hπ₀, hπ₁⟩ := exists_couple (c := twoLabels) (d := oneLabel) hP
    (IsHomLift.domain_eq P (separateLabels 1) ρ) (F.obj_toFunctor Q)
  obtain ⟨φ, ⟨hφ, φ₀, φ₁⟩, -⟩ := hP.existsUnique_hom_pair (joinFirstTwo (Equiv.refl _)) two π₀ π₁
    hπ₀ hπ₁ (p ≫ a) t₂ (isHomLift_comp hp.toIsHomLift ha.toIsHomLift
      (joinFirstTwo_positionMap_zero _))
    ((joinFirstTwo_positionMap_one _).symm ▸ ht₂.toIsHomLift) ne
  obtain ⟨φ', ⟨hφ', φ₀', φ₁'⟩, -⟩ := hP.existsUnique_hom_pair (joinFirstTwo (Equiv.swap 0 1)) two
    π₀ π₁ hπ₀ hπ₁ (p ≫ a') t₂ (isHomLift_comp hp.toIsHomLift ha'.toIsHomLift
      (joinFirstTwo_positionMap_zero _))
    ((joinFirstTwo_positionMap_one _).symm ▸ ht₂.toIsHomLift) ne
  have hφc : P.IsStronglyCocartesian (joinFirstTwo (Equiv.refl _)) φ :=
    hP.isStronglyCocartesian_of_parts _ two ne π₀ π₁ hπ₀ hπ₁ φ hφ
      (φ₀ ▸ isStronglyCocartesian_comp hp ha (joinFirstTwo_positionMap_zero _))
      (φ₁ ▸ (joinFirstTwo_positionMap_one _).symm ▸ ht₂)
  obtain ⟨u, hu, hφu⟩ := exists_fac hφc (isHomLift_comp hr.toIsHomLift hb.toIsHomLift rfl)
    joinFirstTwo_attachLast.symm
  -- the outer two joined in both orders, the second kept
  obtain ⟨B, ϖ₀, ϖ₁, hϖ₀, hϖ₁⟩ := exists_couple (c := oneLabel) (d := twoLabels) hP
    (F.obj_toFunctor N) (IsHomLift.domain_eq P (separateLabels 1) τ)
  obtain ⟨ψ, ⟨hψ, ψ₀, ψ₁⟩, -⟩ := hP.existsUnique_hom_pair (joinOuterTwo (Equiv.refl _)) two ϖ₀ ϖ₁
    hϖ₀ hϖ₁ t₁ (p' ≫ d) ((joinOuterTwo_positionMap_zero _).symm ▸ ht₁.toIsHomLift)
    (isHomLift_comp hp'.toIsHomLift hd.toIsHomLift (joinOuterTwo_positionMap_one _)) ne
  obtain ⟨ψ', ⟨hψ', ψ₀', ψ₁'⟩, -⟩ := hP.existsUnique_hom_pair (joinOuterTwo (Equiv.swap 0 1)) two
    ϖ₀ ϖ₁ hϖ₀ hϖ₁ t₁ (p' ≫ d') ((joinOuterTwo_positionMap_zero _).symm ▸ ht₁.toIsHomLift)
    (isHomLift_comp hp'.toIsHomLift hd'.toIsHomLift (joinOuterTwo_positionMap_one _)) ne
  have hψc : P.IsStronglyCocartesian (joinOuterTwo (Equiv.refl _)) ψ :=
    hP.isStronglyCocartesian_of_parts _ two ne ϖ₀ ϖ₁ hϖ₀ hϖ₁ ψ hψ
      (ψ₀ ▸ (joinOuterTwo_positionMap_zero _).symm ▸ ht₁)
      (ψ₁ ▸ isStronglyCocartesian_comp hp' hd (joinOuterTwo_positionMap_one _))
  obtain ⟨v, hv, hψv⟩ := exists_fac hψc (isHomLift_comp hφ' hu rfl) joinFirstTwo_swap_attachLast
  -- apart, all these joins are equal
  have eA : φ ≫ u ≫ σ = φ' ≫ u ≫ σ := hP.comp_eq_of_parts two ne
    (isStronglyCocartesian_comp hπ₀ hρ separateFirst_positionMap_zero)
    (separateFirst_positionMap_one.symm ▸ hπ₁)
    (isHomLift_comp hu hσ.toIsHomLift attachLast_separateLabels.symm)
    (by rw [reassoc_of% φ₀, reassoc_of% φ₀', haρ]) (φ₁.trans φ₁'.symm)
  have eB : ψ ≫ v ≫ σ = ψ' ≫ v ≫ σ := hP.comp_eq_of_parts two ne
    (separateLast_positionMap_zero.symm ▸ hϖ₀)
    (isStronglyCocartesian_comp hϖ₁ hτ separateLast_positionMap_one)
    (isHomLift_comp hv hσ.toIsHomLift attachFirst_separateLabels.symm)
    (ψ₀.trans ψ₀'.symm) (by rw [reassoc_of% ψ₁, reassoc_of% ψ₁', hdτ])
  -- so the last of them is the join in the other order
  have eC : ψ' ≫ v = r ≫ b' := by
    obtain ⟨e, he, hre⟩ := exists_fac hr (isHomLift_comp hψ' hv rfl) joinOuterTwo_swap_attachFirst
    have heσ : e ≫ σ = b' ≫ σ := by
      refine eq_of_fac hr (g := joinSteps 1 (Equiv.swap 0 1) ≫ separateLabels 1) inferInstance
        inferInstance ?_
      rw [reassoc_of% hre, ← eB, reassoc_of% hψv, ← eA, reassoc_of% hφu, hbσ]
    rw [← hre, hR.eq_of_comp_eq hK.right hK.right hσ he hb'.toIsHomLift heσ]
  -- bring the labels together
  obtain ⟨κ, hκ, κ₀, κ₁⟩ := exists_pair (F := F) hP mergeFirst
    (isHomLift_comp hπ₀.toIsHomLift hδ.toIsHomLift mergeFirst_positionMap_zero)
    (mergeFirst_positionMap_one.symm ▸ hπ₁.toIsHomLift)
  obtain ⟨μ, hμ, μ₀, μ₁⟩ := exists_pair (F := F) hP mergeLast
    (mergeLast_positionMap_zero.symm ▸ hϖ₀.toIsHomLift)
    (isHomLift_comp hϖ₁.toIsHomLift hγ.toIsHomLift mergeLast_positionMap_one)
  have hmul := fun V W => F.isStronglyCocartesian_mul V W
  have hmap := fun {V W} f => F.isHomLift_map (V := V) (W := W) f
  have m₁₂ : F.IsProduct t₁ t₂ (p'' ≫ F.mul N Q) := ⟨p'', p₀'', p₁'', rfl⟩
  have e₁ : u ≫ ε = κ ≫ F.mul (M ⊗ N) Q ≫ F.toFunctor.map (α_ M N Q).hom := by
    refine eq_of_fac hφc (isHomLift_comp hu hε.toIsHomLift rfl)
      (isHomLift_comp (g := convolveSteps 1) hκ inferInstance attachLast_mergeLabels) ?_
    have := IsProduct.assoc hP (Function.Embedding.refl _) ht₀.toIsHomLift ht₁.toIsHomLift
      ht₂.toIsHomLift ⟨p, p₀, p₁, rfl⟩ (n := φ ≫ κ ≫ F.mul (M ⊗ N) Q) ⟨φ ≫ κ,
        by simp [κ₀, reassoc_of% φ₀, haδ], by simp [κ₁, φ₁], by simp⟩ m₁₂ ⟨r, r₀, r₁, rfl⟩
    simp only [Category.assoc] at this
    rw [this, reassoc_of% hφu, hbε]
  obtain ⟨s₁, -, s₁₀, s₁₁⟩ := exists_swap (F := F) hP M N
  have e₂ : ψ ≫ μ ≫ F.mul N (M ⊗ Q) = φ' ≫ κ ≫ F.mul (M ⊗ N) Q ≫
      F.toFunctor.map (c₁ ▷ Q) ≫ F.toFunctor.map (α_ N M Q).hom := by
    have m : F.IsProduct t₁ t₀ (p ≫ a' ≫ δ ≫ F.toFunctor.map c₁) :=
      ⟨p ≫ s₁, by simp [s₁₀, p₁], by simp [s₁₁, p₀],
        by simp [h₁.comp_map hR hJ hδ.toIsHomLift haδ s₁₀ s₁₁]⟩
    have n : F.IsProduct (p ≫ a' ≫ δ) t₂ (φ' ≫ κ ≫ F.mul (M ⊗ N) Q) :=
      ⟨φ' ≫ κ, by simp [κ₀, reassoc_of% φ₀'], by simp [κ₁, φ₁'], by simp⟩
    have n' := n.map hP c₁ (𝟙 Q)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, tensorHom_id, Category.assoc] at n'
    have := IsProduct.assoc hP (Equiv.swap 0 1).toEmbedding ht₁.toIsHomLift ht₀.toIsHomLift
      ht₂.toIsHomLift m n' ⟨p', p₀', p₁', rfl⟩ (n' := ψ ≫ μ ≫ F.mul N (M ⊗ Q))
      ⟨ψ ≫ μ, by simp [μ₀, ψ₀], by simp [μ₁, reassoc_of% ψ₁, hdγ], by simp⟩
    simpa using this.symm
  have e₃ : v ≫ ε ≫ F.toFunctor.map ((α_ M N Q).inv ≫ c₁ ▷ Q ≫ (α_ N M Q).hom) =
      μ ≫ F.mul N (M ⊗ Q) := by
    refine eq_of_fac hψc (isHomLift_comp (g := mergeLabels 1) hv inferInstance rfl)
      (isHomLift_comp (g := convolveSteps 1) hμ inferInstance attachFirst_mergeLabels) ?_
    rw [e₂, reassoc_of% hψv, reassoc_of% e₁]
    simp [← Functor.map_comp]
  obtain ⟨s₂, -, s₂₀, s₂₁⟩ := exists_swap (F := F) hP M Q
  obtain ⟨s, -, s₀, s₁'⟩ := exists_swap (F := F) hP M (N ⊗ Q)
  have e₄ : r ≫ s ≫ F.mul (N ⊗ Q) M ≫ F.toFunctor.map (α_ N Q M).hom =
      ψ' ≫ μ ≫ F.mul N (M ⊗ Q) ≫ F.toFunctor.map (N ◁ c₂) := by
    have m : F.IsProduct t₂ t₀ (p' ≫ d' ≫ γ ≫ F.toFunctor.map c₂) :=
      ⟨p' ≫ s₂, by simp [s₂₀, p₁'], by simp [s₂₁, p₀'],
        by simp [h₂.comp_map hR hL hγ.toIsHomLift hdγ s₂₀ s₂₁]⟩
    have n : F.IsProduct t₁ (p' ≫ d' ≫ γ) (ψ' ≫ μ ≫ F.mul N (M ⊗ Q)) :=
      ⟨ψ' ≫ μ, by simp [μ₀, ψ₀'], by simp [μ₁, reassoc_of% ψ₁'], by simp⟩
    have n' := n.map hP (𝟙 N) c₂
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, id_tensorHom,
      Category.assoc] at n'
    have := IsProduct.assoc hP ((Equiv.swap 1 2).trans (Equiv.swap 0 1)).toEmbedding
      ht₁.toIsHomLift ht₂.toIsHomLift ht₀.toIsHomLift m₁₂ (n := r ≫ s ≫ F.mul (N ⊗ Q) M)
      ⟨r ≫ s, by simp [s₀, r₁], by simp [s₁', r₀], by simp⟩ m n'
    simpa using this
  have key : c ≫ (α_ N Q M).hom =
      ((α_ M N Q).inv ≫ c₁ ▷ Q ≫ (α_ N M Q).hom) ≫ N ◁ c₂ := by
    refine hF.eq_of_comp_eq hb' hε (eq_of_fac hr
      (g := joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1) inferInstance inferInstance ?_)
    have e := hc.comp_map hR hK hε.toIsHomLift hbε s₀ s₁'
    rw [Functor.map_comp, Functor.map_comp _ _ (N ◁ c₂), reassoc_of% e, e₄, ← reassoc_of% eC,
      reassoc_of% e₃]
  rw [key]
  simp

end SatakeTheory.OneLabelFunctor
