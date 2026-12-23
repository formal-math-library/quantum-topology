import Canon.Lemmas.SatakeTheory.Existence.Exchange.Operations
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples

/-!
# Comparing the convolutions of two values in both orders

Let a monoidal functor to the objects over one label be fully faithful, and let maps between joins
of pairs of values over two labels be the maps between their restrictions to labels apart.  Then
both joins of a pair of values have one universal image with one restriction to labels apart.  Its
labels brought together give the convolutions in both orders, so that these are compared by one map.
These maps are natural and are involutions.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsFullyFaithful`, `SatakeTheory.OneLabelFunctor.IsRigid`: hypotheses.
* `SatakeTheory.OneLabelFunctor.IsExchangedBy`: the comparison of the convolutions in both orders.
* `SatakeTheory.OneLabelFunctor.exists_isExchangedBy`: it exists.
* `SatakeTheory.OneLabelFunctor.IsExchangedBy.natural`,
  `SatakeTheory.OneLabelFunctor.IsExchangedBy.comp_eq_id`: its properties.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all joinFirst joinLast
  surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P)

/-- The arrows between values over the identity are the values of one map each. -/
def IsFullyFaithful : Prop :=
  ∀ ⦃V W : C⦄ (g : F.toFunctor.obj V ⟶ F.toFunctor.obj W), P.IsHomLift (𝟙 (steps 1)) g →
    ∃! f : V ⟶ W, F.toFunctor.map f = g

/-- Maps between joins of pairs of values over two labels are the maps between their restrictions
to labels apart. -/
def IsRigid : Prop :=
  ∀ ⦃V W V' W' : C⦄ ⦃o o' : Equiv.Perm (Fin 2)⦄ ⦃J K K' : 𝒳⦄ (a : F.pair V W ⟶ J)
    (b : F.pair V' W' ⟶ K) (ρ : K ⟶ K'), P.IsStronglyCocartesian (joinSteps 1 o) a →
    P.IsStronglyCocartesian (joinSteps 1 o') b → P.IsStronglyCocartesian (separateLabels 1) ρ →
    ∀ g : J ⟶ K', P.IsHomLift (separateLabels 1) g →
      ∃! h : J ⟶ K, P.IsHomLift (𝟙 (single twoLabels)) h ∧ h ≫ ρ = g

/-- The map `c` compares the convolutions of two values in both orders: both joins of the pair have
one universal image with one restriction to labels apart, and brought together its labels give the
two convolutions, up to `c`. -/
def IsExchangedBy {V W : C} (c : V ⊗ W ⟶ W ⊗ V) : Prop :=
  ∀ s : F.pair V W ⟶ F.pair W V, s ≫ F.fst W V = F.snd V W → s ≫ F.snd W V = F.fst V W →
    ∃ (J J' : 𝒳) (a a' : F.pair V W ⟶ J) (ρ : J ⟶ J') (δ : J ⟶ F.toFunctor.obj (V ⊗ W)),
      P.IsStronglyCocartesian (joinSteps 1 (Equiv.refl _)) a ∧
      P.IsStronglyCocartesian (joinSteps 1 (Equiv.swap 0 1)) a' ∧
      P.IsStronglyCocartesian (separateLabels 1) ρ ∧ P.IsStronglyCocartesian (mergeLabels 1) δ ∧
      a ≫ ρ = a' ≫ ρ ∧ a ≫ δ = F.mul V W ∧ a' ≫ δ ≫ F.toFunctor.map c = s ≫ F.mul W V

variable {F}

section Pairs

/-- The first member of a pair, as the part at a position. -/
theorem isStronglyCocartesian_fst' (V W : C) :
    P.IsStronglyCocartesian (positionMap (steps 2) (0 : Fin 2)) (F.fst V W) := by
  have h : firstSteps.{w} 1 = positionMap (steps 2) (0 : Fin 2) := selectSteps_eq_positionMap _
  exact h ▸ F.isStronglyCocartesian_fst V W

/-- The second member of a pair, as the part at a position. -/
theorem isStronglyCocartesian_snd' (V W : C) :
    P.IsStronglyCocartesian (positionMap (steps 2) (1 : Fin 2)) (F.snd V W) := by
  have h : lastSteps.{w} 1 = positionMap (steps 2) (1 : Fin 2) := selectSteps_eq_positionMap _
  exact h ▸ F.isStronglyCocartesian_snd V W

variable (hP : HasTuples P)
include hP

/-- Arrows to two values give an arrow to their pair. -/
theorem exists_pair {X : FactorisationOperad.{w}} (f : X ⟶ steps 2) {x : 𝒳} {V W : C}
    {u : x ⟶ F.toFunctor.obj V} {v : x ⟶ F.toFunctor.obj W}
    (hu : P.IsHomLift (f ≫ positionMap (steps 2) (0 : Fin 2)) u)
    (hv : P.IsHomLift (f ≫ positionMap (steps 2) (1 : Fin 2)) v) :
    ∃ h : x ⟶ F.pair V W, P.IsHomLift f h ∧ h ≫ F.fst V W = u ∧ h ≫ F.snd V W = v :=
  (hP.existsUnique_hom_pair f (b₀ := (0 : Fin 2)) (b₁ := (1 : Fin 2))
    (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) _ _ (isStronglyCocartesian_fst' V W)
    (isStronglyCocartesian_snd' V W) u v hu hv (by decide)).exists

/-- Arrows to a pair of values are equal when their members are. -/
theorem pair_ext {x : 𝒳} {V W : C} {h h' : x ⟶ F.pair V W}
    (h₁ : h ≫ F.fst V W = h' ≫ F.fst V W) (h₂ : h ≫ F.snd V W = h' ≫ F.snd V W) : h = h' :=
  hP.hom_ext_pair (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (show (0 : Fin 2) ≠ 1 by decide)
    (isStronglyCocartesian_fst' V W) (isStronglyCocartesian_snd' V W) h₁ h₂

/-- The pair in the other order. -/
theorem exists_swap (V W : C) : ∃ s : F.pair V W ⟶ F.pair W V,
    P.IsHomLift swapSteps s ∧ s ≫ F.fst W V = F.snd V W ∧ s ≫ F.snd W V = F.fst V W := by
  have hfst := isStronglyCocartesian_fst' (F := F) V W
  have hsnd := isStronglyCocartesian_snd' (F := F) V W
  exact exists_pair hP swapSteps (isHomLift_congr hsnd.toIsHomLift (swapSteps_positionMap 0).symm)
    (isHomLift_congr hfst.toIsHomLift (swapSteps_positionMap 1).symm)

/-- Exchanging the members of a pair is a universal arrow. -/
theorem isStronglyCocartesian_swap {V W : C} {s : F.pair V W ⟶ F.pair W V}
    (h₁ : s ≫ F.fst W V = F.snd V W) (h₂ : s ≫ F.snd W V = F.fst V W) :
    P.IsStronglyCocartesian swapSteps s := by
  obtain ⟨t, ht, t₁, t₂⟩ := exists_swap (F := F) hP V W
  obtain ⟨r, hr, r₁, r₂⟩ := exists_swap (F := F) hP W V
  obtain rfl : s = t := pair_ext hP (h₁.trans t₁.symm) (h₂.trans t₂.symm)
  have : IsIso s := ⟨r, pair_ext hP (by simp [r₁, h₂]) (by simp [r₂, h₁]),
    pair_ext hP (by simp [h₁, r₂]) (by simp [h₂, r₁])⟩
  infer_instance

end Pairs

/-- Arrows from a pair of values to a join are equal when they are over labels apart. -/
theorem IsRigid.eq_of_comp_eq (hR : F.IsRigid) {V W V' W' : C} {o o' : Equiv.Perm (Fin 2)}
    {J K K' : 𝒳} {a : F.pair V W ⟶ J} {b : F.pair V' W' ⟶ K} {σ : K ⟶ K'}
    (ha : P.IsStronglyCocartesian (joinSteps 1 o) a)
    (hb : P.IsStronglyCocartesian (joinSteps 1 o') b)
    (hσ : P.IsStronglyCocartesian (separateLabels 1) σ) {x y : F.pair V W ⟶ K}
    (hx : P.IsHomLift (joinSteps 1 o) x) (hy : P.IsHomLift (joinSteps 1 o) y)
    (h : x ≫ σ = y ≫ σ) : x = y := by
  obtain ⟨f, hf, rfl⟩ := exists_fac ha hx (Category.comp_id _).symm
  obtain ⟨g, hg, rfl⟩ := exists_fac ha hy (Category.comp_id _).symm
  have : f ≫ σ = g ≫ σ := eq_of_fac ha (g := separateLabels 1) inferInstance inferInstance
    (by simpa using h)
  rw [(hR a b σ ha hb hσ (f ≫ σ) inferInstance).unique ⟨hf, rfl⟩ ⟨hg, this.symm⟩]

variable (F) in
/-- Both joins of a pair of values over two labels, with one restriction to labels apart. -/
structure IsCommonJoin {V W : C} {J J' : 𝒳} (a a' : F.pair V W ⟶ J) (ρ : J ⟶ J') : Prop where
  left : P.IsStronglyCocartesian (joinSteps 1 (Equiv.refl _)) a
  right : P.IsStronglyCocartesian (joinSteps 1 (Equiv.swap 0 1)) a'
  restrict : P.IsStronglyCocartesian (separateLabels 1) ρ
  fac : a ≫ ρ = a' ≫ ρ

namespace IsCommonJoin

variable {V W V' W' : C} {J J' K K' : 𝒳} {a a' : F.pair V W ⟶ J} {ρ : J ⟶ J'}
  {b b' : F.pair V' W' ⟶ K} {σ : K ⟶ K'}

/-- A map of pairs extends to their common joins. -/
theorem exists_map (hR : F.IsRigid) (hJ : F.IsCommonJoin a a' ρ) (hK : F.IsCommonJoin b b' σ)
    {h : F.pair V W ⟶ F.pair V' W'} (hh : P.IsHomLift (𝟙 (steps 2)) h) :
    ∃ k : J ⟶ K, P.IsHomLift (𝟙 (single twoLabels)) k ∧ a ≫ k = h ≫ b ∧ a' ≫ k = h ≫ b' := by
  obtain ⟨ha, ha', hρ, hf⟩ := hJ
  obtain ⟨hb, hb', hσ, hf'⟩ := hK
  obtain ⟨k, hk, hak⟩ := exists_fac ha (ψ := h ≫ b) (f' := joinSteps 1 (Equiv.refl _))
    inferInstance (Category.comp_id _).symm
  obtain ⟨k', hk', hak'⟩ := exists_fac ha' (ψ := h ≫ b') (f' := joinSteps 1 (Equiv.swap 0 1))
    inferInstance (Category.comp_id _).symm
  obtain ⟨m, hm, hkm⟩ := exists_fac hρ (ψ := k ≫ σ) (f' := separateLabels 1)
    inferInstance (Category.comp_id _).symm
  obtain ⟨m', hm', hkm'⟩ := exists_fac hρ (ψ := k' ≫ σ) (f' := separateLabels 1)
    inferInstance (Category.comp_id _).symm
  have e : m = m' := by
    have : P.IsStronglyCocartesian (joinSteps 1 (Equiv.refl _) ≫ separateLabels 1) (a ≫ ρ) :=
      inferInstance
    have l : (a ≫ ρ) ≫ m = h ≫ b ≫ σ := by rw [Category.assoc, hkm, reassoc_of% hak]
    have r : (a ≫ ρ) ≫ m' = h ≫ b' ≫ σ := by rw [hf, Category.assoc, hkm', reassoc_of% hak']
    exact eq_of_fac this hm hm' (by rw [l, r, hf'])
  have : k = k' := (hR a b σ ha hb hσ (k ≫ σ) inferInstance).unique ⟨hk, rfl⟩
    ⟨hk', by rw [← hkm', ← e, hkm]⟩
  exact ⟨k, hk, hak, this ▸ hak'⟩

end IsCommonJoin

variable (F) in
theorem obj_toFunctor (V : C) : P.obj (F.toFunctor.obj V) = steps 1 := by
  have := F.isHomLift_map (𝟙 V)
  exact IsHomLift.domain_eq P (𝟙 (steps 1)) (F.toFunctor.map (𝟙 V))

theorem obj_pair (V W : C) : P.obj (F.pair V W) = steps 2 := by
  have := F.isStronglyCocartesian_fst V W
  exact IsHomLift.domain_eq P (firstSteps 1) (F.fst V W)

/-- **Both joins of a pair of values have one universal image.** -/
theorem exists_isCommonJoin (hP : HasTuples P) (hR : F.IsRigid) (V W : C) :
    ∃ (J J' : 𝒳) (a a' : F.pair V W ⟶ J) (ρ : J ⟶ J'), F.IsCommonJoin a a' ρ := by
  obtain ⟨J, a, ha⟩ := hP.hasImages (joinSteps 1 (Equiv.refl _)) _ (obj_pair (F := F) V W)
  obtain ⟨K, b, hb⟩ := hP.hasImages (joinSteps 1 (Equiv.swap 0 1)) _ (obj_pair (F := F) V W)
  obtain ⟨J', ρ, hρ⟩ := hP.hasImages (separateLabels 1) J
    (IsHomLift.codomain_eq P (joinSteps 1 (Equiv.refl _)) a)
  have h : P.IsStronglyCocartesian (joinSteps 1 (Equiv.refl _) ≫ separateLabels 1) (a ≫ ρ) :=
    inferInstance
  obtain ⟨σ, hσ, hbσ⟩ := exists_fac hb h.toIsHomLift (joinSteps_separateLabels _ _)
  have hσ' : P.IsStronglyCocartesian (separateLabels 1) σ :=
    isStronglyCocartesian_of_fac hb hσ (hbσ ▸ h) (joinSteps_separateLabels _ _)
  obtain ⟨t, ⟨ht, htρ⟩, -⟩ := hR b a ρ hb ha hρ σ hσ
  obtain ⟨t', ⟨ht', htσ⟩, -⟩ := hR a b σ ha hb hσ' ρ inferInstance
  have hJ : P.obj J = single twoLabels := IsHomLift.domain_eq P (separateLabels 1) ρ
  have hK : P.obj K = single twoLabels := IsHomLift.domain_eq P (separateLabels 1) σ
  have : IsIso t := ⟨t', (hR b b σ hb hb hσ' σ hσ).unique ⟨inferInstance, by simp [htσ, htρ]⟩
    ⟨IsHomLift.id hK, Category.id_comp _⟩, (hR a a ρ ha ha hρ ρ inferInstance).unique
      ⟨inferInstance, by simp [htσ, htρ]⟩ ⟨IsHomLift.id hJ, Category.id_comp _⟩⟩
  have h' : P.IsStronglyCocartesian (joinSteps 1 (Equiv.swap 0 1) ≫ 𝟙 _) (b ≫ t) := inferInstance
  exact ⟨J, J', a, b ≫ t, ρ, ha, by rwa [Category.comp_id] at h', hρ, by simp [htρ, hbσ]⟩

section Merge

variable {V W : C} {J J' : 𝒳} {a a' : F.pair V W ⟶ J} {ρ : J ⟶ J'}

/-- Brought together, the labels of a common join give the convolution. -/
theorem IsCommonJoin.exists_merge (hJ : F.IsCommonJoin a a' ρ) :
    ∃ δ : J ⟶ F.toFunctor.obj (V ⊗ W),
      P.IsStronglyCocartesian (mergeLabels 1) δ ∧ a ≫ δ = F.mul V W := by
  have hm := F.isStronglyCocartesian_mul V W
  obtain ⟨δ, hδ, h⟩ := exists_fac hJ.left hm.toIsHomLift joinSteps_mergeLabels.symm
  exact ⟨δ, isStronglyCocartesian_of_fac hJ.left hδ (h ▸ hm) joinSteps_mergeLabels.symm, h⟩

variable {δ : J ⟶ F.toFunctor.obj (V ⊗ W)} {s : F.pair V W ⟶ F.pair W V}

/-- The comparison of the convolutions does not depend on the common join. -/
theorem IsExchangedBy.comp_map (hR : F.IsRigid) {c : V ⊗ W ⟶ W ⊗ V} (hc : F.IsExchangedBy c)
    (hJ : F.IsCommonJoin a a' ρ) (hδ : P.IsHomLift (mergeLabels 1) δ) (h : a ≫ δ = F.mul V W)
    (h₁ : s ≫ F.fst W V = F.snd V W) (h₂ : s ≫ F.snd W V = F.fst V W) :
    a' ≫ δ ≫ F.toFunctor.map c = s ≫ F.mul W V := by
  obtain ⟨K, K', b, b', σ, ε, hb, hb', hσ, hε, hf, hbε, hs⟩ := hc s h₁ h₂
  obtain ⟨k, hk, hak, hak'⟩ := hJ.exists_map hR ⟨hb, hb', hσ, hf⟩
    (IsHomLift.id (obj_pair (F := F) V W))
  rw [Category.id_comp] at hak hak'
  have : k ≫ ε = δ := eq_of_fac hJ.left (g := mergeLabels 1) inferInstance hδ
    (by rw [reassoc_of% hak, hbε, h])
  rw [← this, Category.assoc, reassoc_of% hak', hs]

/-- **The convolutions of two values in both orders are compared by one map.** -/
theorem exists_isExchangedBy (hP : HasTuples P) (hF : F.IsFullyFaithful) (hR : F.IsRigid)
    (V W : C) : ∃ c : V ⊗ W ⟶ W ⊗ V, F.IsExchangedBy c := by
  obtain ⟨J, J', a, a', ρ, hJ⟩ := exists_isCommonJoin hP hR V W
  obtain ⟨δ, hδ, h⟩ := hJ.exists_merge
  obtain ⟨s, hs, h₁, h₂⟩ := exists_swap (F := F) hP V W
  have ha' := hJ.right
  have hm := F.isStronglyCocartesian_mul W V
  have hu : P.IsStronglyCocartesian (joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1) (a' ≫ δ) :=
    inferInstance
  obtain ⟨g, hg, hag⟩ := exists_fac hu (ψ := s ≫ F.mul W V) (f' := swapSteps ≫ convolveSteps 1)
    inferInstance (by rw [Category.comp_id, joinSteps_swap_mergeLabels])
  obtain ⟨c, rfl, -⟩ := hF g hg
  refine ⟨c, fun t t₁ t₂ => ⟨J, J', a, a', ρ, δ, hJ.left, hJ.right, hJ.restrict, hδ, hJ.fac, h, ?_⟩⟩
  obtain rfl : t = s := pair_ext hP (t₁.trans h₁.symm) (t₂.trans h₂.symm)
  rw [← hag, Category.assoc]

/-- Maps are equal when their values are, after both labels are brought together. -/
theorem IsFullyFaithful.eq_of_comp_eq (hF : F.IsFullyFaithful) {o : Equiv.Perm (Fin 2)}
    (ha : P.IsStronglyCocartesian (joinSteps 1 o) a)
    (hδ : P.IsStronglyCocartesian (mergeLabels 1) δ) {U : C} {f g : V ⊗ W ⟶ U}
    (h : a ≫ δ ≫ F.toFunctor.map f = a ≫ δ ≫ F.toFunctor.map g) : f = g := by
  have hf := F.isHomLift_map f
  have hg := F.isHomLift_map g
  have : F.toFunctor.map f = F.toFunctor.map g := eq_of_fac hδ hf hg
    (eq_of_fac ha (g := mergeLabels 1 ≫ 𝟙 (steps 1)) inferInstance inferInstance h)
  exact (hF _ hf).unique rfl this.symm

end Merge

section Pair

variable (hP : HasTuples P) {V W V' W' : C}
include hP

/-- Maps of values give a map of pairs. -/
theorem exists_map_pair (f : V ⟶ V') (g : W ⟶ W') : ∃ h : F.pair V W ⟶ F.pair V' W',
    P.IsHomLift (𝟙 (steps 2)) h ∧ h ≫ F.fst V' W' = F.fst V W ≫ F.toFunctor.map f ∧
      h ≫ F.snd V' W' = F.snd V W ≫ F.toFunctor.map g := by
  have hfst := F.isStronglyCocartesian_fst V W
  have hsnd := F.isStronglyCocartesian_snd V W
  have hf := F.isHomLift_map f
  have hg := F.isHomLift_map g
  exact exists_pair hP (𝟙 (steps 2))
    (isHomLift_congr (f := firstSteps 1) inferInstance
      ((selectSteps_eq_positionMap _).trans (Category.id_comp _).symm))
    (isHomLift_congr (f := lastSteps 1) inferInstance
      ((selectSteps_eq_positionMap _).trans (Category.id_comp _).symm))

variable (hF : F.IsFullyFaithful) (hR : F.IsRigid)
include hF hR

/-- **The comparison is natural.** -/
theorem IsExchangedBy.natural {c : V ⊗ W ⟶ W ⊗ V} (hc : F.IsExchangedBy c)
    {c' : V' ⊗ W' ⟶ W' ⊗ V'} (hc' : F.IsExchangedBy c') (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ c' = c ≫ (g ⊗ₘ f) := by
  obtain ⟨J, J', a, a', ρ, hJ⟩ := exists_isCommonJoin hP hR V W
  obtain ⟨δ, hδ, haδ⟩ := hJ.exists_merge
  obtain ⟨K, K', b, b', σ, hK⟩ := exists_isCommonJoin hP hR V' W'
  obtain ⟨ε, hε, hbε⟩ := hK.exists_merge
  obtain ⟨s, hs, s₁, s₂⟩ := exists_swap (F := F) hP V W
  obtain ⟨t, ht, t₁, t₂⟩ := exists_swap (F := F) hP V' W'
  obtain ⟨h, hh, h₁, h₂⟩ := exists_map_pair (F := F) hP f g
  obtain ⟨h', hh', h₁', h₂'⟩ := exists_map_pair (F := F) hP g f
  obtain ⟨k, hk, hak, hak'⟩ := hJ.exists_map hR hK hh
  have hfg := F.isHomLift_map (f ⊗ₘ g)
  have hkε : k ≫ ε = δ ≫ F.toFunctor.map (f ⊗ₘ g) :=
    eq_of_fac hJ.left (g := mergeLabels 1) inferInstance inferInstance
      (by rw [reassoc_of% hak, hbε, reassoc_of% haδ, F.mul_natural f g h h₁ h₂])
  have hst : s ≫ h' = h ≫ t := pair_ext hP
    (by rw [Category.assoc, h₁', reassoc_of% s₁, Category.assoc, t₁, h₂])
    (by rw [Category.assoc, h₂', reassoc_of% s₂, Category.assoc, t₂, h₁])
  refine hF.eq_of_comp_eq hJ.right hδ ?_
  rw [Functor.map_comp, Functor.map_comp, ← reassoc_of% hkε, reassoc_of% hak',
    hc'.comp_map hR hK hε.toIsHomLift hbε t₁ t₂, ← reassoc_of% hst,
    F.mul_natural g f h' h₁' h₂', ← Category.assoc s,
    ← hc.comp_map hR hJ hδ.toIsHomLift haδ s₁ s₂, Category.assoc, Category.assoc]

/-- **The comparison is an involution.** -/
theorem IsExchangedBy.comp_eq_id {c : V ⊗ W ⟶ W ⊗ V} (hc : F.IsExchangedBy c)
    {d : W ⊗ V ⟶ V ⊗ W} (hd : F.IsExchangedBy d) : c ≫ d = 𝟙 (V ⊗ W) := by
  obtain ⟨J, J', a, a', ρ, hJ⟩ := exists_isCommonJoin hP hR V W
  obtain ⟨δ, hδ, haδ⟩ := hJ.exists_merge
  obtain ⟨ha, ha', hρ, hf⟩ := id hJ
  obtain ⟨s, hs, s₁, s₂⟩ := exists_swap (F := F) hP V W
  obtain ⟨r, -, r₁, r₂⟩ := exists_swap (F := F) hP W V
  have hr := isStronglyCocartesian_swap hP r₁ r₂
  have hsr : s ≫ r = 𝟙 _ := pair_ext hP (by simp [r₁, s₂]) (by simp [r₂, s₁])
  obtain ⟨L, ℓ, hℓ⟩ := hP.hasImages swapLabels J (IsHomLift.domain_eq P (separateLabels 1) ρ)
  obtain ⟨L', ℓ', hℓ'⟩ := hP.hasImages swapLabelsApart J'
    (IsHomLift.codomain_eq P (separateLabels 1) ρ)
  have hρℓ : P.IsStronglyCocartesian (separateLabels 1 ≫ swapLabelsApart) (ρ ≫ ℓ') := inferInstance
  obtain ⟨σ, hσ, hℓσ⟩ := exists_fac hℓ hρℓ.toIsHomLift swapLabels_separateLabels.symm
  have hσ' := isStronglyCocartesian_of_fac hℓ hσ (hℓσ ▸ hρℓ) swapLabels_separateLabels.symm
  have hb : P.IsStronglyCocartesian (swapSteps ≫ joinSteps 1 (Equiv.swap 0 1) ≫ swapLabels)
    (r ≫ a' ≫ ℓ) := inferInstance
  have hb' : P.IsStronglyCocartesian (swapSteps ≫ joinSteps 1 (Equiv.refl _) ≫ swapLabels)
    (r ≫ a ≫ ℓ) := inferInstance
  rw [swapSteps_joinSteps] at hb hb'
  have hL : F.IsCommonJoin (r ≫ a' ≫ ℓ) (r ≫ a ≫ ℓ) σ :=
    ⟨by rwa [Equiv.swap_swap] at hb, hb', hσ', by simp [hℓσ, reassoc_of% hf]⟩
  obtain ⟨ε, hε, hbε⟩ := hL.exists_merge
  have h₁ : ℓ ≫ ε = δ ≫ F.toFunctor.map c := by
    have h := F.isHomLift_map c
    refine eq_of_fac ha' (g := mergeLabels 1) (isHomLift_congr (f := swapLabels ≫ mergeLabels 1)
      inferInstance swapLabels_mergeLabels) inferInstance ?_
    rw [hc.comp_map hR hJ hδ.toIsHomLift haδ s₁ s₂, ← hbε]
    simp [reassoc_of% hsr]
  have h₂ := s ≫= hd.comp_map hR hL hε.toIsHomLift hbε r₁ r₂
  refine hF.eq_of_comp_eq ha hδ ?_
  simpa [reassoc_of% hsr, reassoc_of% h₁, haδ] using h₂

end Pair

end SatakeTheory.OneLabelFunctor
