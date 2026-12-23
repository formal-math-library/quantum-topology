import Canon.Other.Proofs.Lemmas.Category.Center.Averaging
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Pairing
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The averaging projector of the Drinfeld centre

In a category split by a finite family of absolutely simple objects, each with an isomorphism
with its double dual, the sum of the loops of all members, each weighted by its right trace, turns
every morphism between underlying objects of the centre into a morphism of the centre. On morphisms
of the centre it is multiplication by the sum of the products of left and right traces.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

section Linearity

variable {A B U V J : C}

/-- A loop commutes with finite sums. -/
theorem loopVia_sum {α : Type*} (ψ : U ≅ ((Uᘁ)ᘁ : C)) (t : Finset α)
    (g : α → (A ⊗ U ⟶ B ⊗ U)) :
    loopVia ψ (∑ a ∈ t, g a) = ∑ a ∈ t, loopVia ψ (g a) := by
  simp [loopVia, Preadditive.comp_sum, Preadditive.sum_comp, sum_whiskerRight]

/-- An insertion into a loop commutes with scalar multiplication. -/
theorem insertLoop_smul (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (K : A ⊗ J ⟶ B ⊗ J) (c : k)
    (M : (Jᘁ : C) ⊗ V ⟶ (Jᘁ : C) ⊗ V) :
    insertLoop ψJ K (c • M) = c • insertLoop ψJ K M := by
  simp [insertLoop, monoidalComp]

/-- An insertion into a loop commutes with finite sums. -/
theorem insertLoop_sum (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (K : A ⊗ J ⟶ B ⊗ J) {α : Type*} (t : Finset α)
    (M : α → ((Jᘁ : C) ⊗ V ⟶ (Jᘁ : C) ⊗ V)) :
    insertLoop ψJ K (∑ a ∈ t, M a) = ∑ a ∈ t, insertLoop ψJ K (M a) := by
  simp [insertLoop, monoidalComp, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_sum]

/-- Taking mates commutes with scalar multiplication. -/
theorem mateProj_smul (c : k) (p : V ⊗ U ⟶ J) : mateProj (c • p) = c • mateProj p := by
  simp [mateProj, monoidalComp]

/-- Taking mates commutes with finite sums. -/
theorem mateProj_sum {α : Type*} (t : Finset α) (p : α → (V ⊗ U ⟶ J)) :
    mateProj (∑ a ∈ t, p a) = ∑ a ∈ t, mateProj (p a) := by
  simp [mateProj, monoidalComp, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_sum,
    sum_whiskerRight]

end Linearity

namespace IsSplittingFamily

variable {ι : Type w} {s : ι → C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- Isomorphic members of a splitting family have the same index. -/
theorem eq_of_iso (h : IsSplittingFamily k s) {i j : ι} (e : s i ≅ s j) : i = j := by
  by_contra hne
  exact h.id_ne_zero i (by rw [← e.hom_inv_id, h.eq_zero i j hne e.hom, zero_comp])

/-- The duals of the members have only scalar endomorphisms. -/
theorem exists_smul_rightDual (h : IsSplittingFamily k s) (i : ι)
    (g : ((s i)ᘁ : C) ⟶ (s i)ᘁ) : ∃ c : k, g = c • 𝟙 ((s i)ᘁ : C) := by
  obtain ⟨c, hc⟩ := h.exists_smul i
    ((λ_ (s i)).inv ≫ unmateProj (V := 𝟙_ C) ((ρ_ _).hom ≫ g))
  have hu : unmateProj (V := 𝟙_ C) ((ρ_ _).hom ≫ g) = c • (λ_ (s i)).hom := by
    rw [← cancel_epi (λ_ (s i)).inv, hc]; simp
  have hm : mateProj (λ_ (s i)).hom = (ρ_ ((s i)ᘁ : C)).hom := by
    calc
      _ = 𝟙 _ ⊗≫ (((s i)ᘁ : C) ◁ η_ (s i) ((s i)ᘁ : C) ⊗≫
          ε_ (s i) ((s i)ᘁ : C) ▷ ((s i)ᘁ : C)) ⊗≫ 𝟙 _ := by
        dsimp only [mateProj]; monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  have := mateProj_unmateProj (V := 𝟙_ C) ((ρ_ ((s i)ᘁ : C)).hom ≫ g)
  rw [hu, mateProj_smul, hm] at this
  exact ⟨c, by rw [← cancel_epi (ρ_ ((s i)ᘁ : C)).hom, ← this]; simp⟩

omit [MonoidalLinear k C] in
/-- The dual of a member is not zero. -/
theorem rightDual_id_ne_zero (h : IsSplittingFamily k s) (i : ι) : 𝟙 ((s i)ᘁ : C) ≠ 0 := by
  intro h0
  refine h.id_ne_zero i ?_
  have hev : ε_ (s i) ((s i)ᘁ : C) = 0 := by
    rw [← Category.id_comp (ε_ (s i) ((s i)ᘁ : C)), ← id_whiskerRight, h0]; simp
  have := evaluation_coevaluation (s i) ((s i)ᘁ : C)
  rw [hev] at this
  rw [← cancel_epi (λ_ (s i)).hom, ← cancel_mono (ρ_ (s i)).inv]
  simpa using this.symm

/-- The dual of a member is isomorphic to a member. -/
theorem exists_rightDual_iso (h : IsSplittingFamily k s) (i : ι) :
    ∃ l, Nonempty (((s i)ᘁ : C) ≅ s l) := by
  obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id ((s i)ᘁ : C)
  obtain ⟨a, ha⟩ : ∃ a, u a ≫ v a ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact h.rightDual_id_ne_zero i (by rw [← huv, Finset.sum_eq_zero fun a _ => hall a])
  obtain ⟨c, hc⟩ := h.exists_smul_rightDual i (u a ≫ v a)
  obtain ⟨d, hd⟩ := h.exists_smul (idx a) (v a ≫ u a)
  have hc0 : c ≠ 0 := fun e => ha (by rw [hc, e, zero_smul])
  have hu : u a ≠ 0 := fun e => ha (by rw [e, zero_comp])
  have hdc : d = c := by
    have h1 : (u a ≫ v a) ≫ u a = u a ≫ (v a ≫ u a) := Category.assoc _ _ _
    rw [hc, hd] at h1
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h1
    exact (smul_left_injective k hu h1).symm
  refine ⟨idx a, ⟨⟨u a, c⁻¹ • v a, ?_, ?_⟩⟩⟩
  · rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rw [Linear.smul_comp, hd, hdc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Members with isomorphic duals have the same index. -/
theorem eq_of_rightDual_iso (h : IsSplittingFamily k s) (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) {i j : ι}
    (e : ((s i)ᘁ : C) ≅ (s j)ᘁ) : i = j :=
  h.eq_of_iso (ψ i ≪≫ (rightDualMapIso e).symm ≪≫ (ψ j).symm)

/-- Two morphisms are equal if they agree after every morphism to the dual of a member. -/
theorem eq_of_forall_comp_rightDual (h : IsSplittingFamily k s) (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C))
    [Finite ι] {X Y : C}
    (f g : X ⟶ Y) (hfg : ∀ i (u : Y ⟶ ((s i)ᘁ : C)), f ≫ u = g ≫ u) : f = g := by
  choose σ hσ using h.exists_rightDual_iso
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp fun i j hij =>
    h.eq_of_rightDual_iso ψ ((hσ i).some ≪≫ eqToIso (congrArg s hij) ≪≫ (hσ j).some.symm)
  rw [← sub_eq_zero]
  refine h.eq_zero_of_forall_comp_eq_zero _ fun l u => ?_
  obtain ⟨i, rfl⟩ := hbij.2 l
  rw [Preadditive.sub_comp, sub_eq_zero, ← cancel_mono (hσ i).some.inv]
  simpa using hfg i (u ≫ (hσ i).some.inv)

/-- There is no nonzero morphism between the duals of distinct members. -/
theorem comp_rightDual_eq_zero (h : IsSplittingFamily k s)
    (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) {i j : ι} (hij : i ≠ j)
    (f : ((s i)ᘁ : C) ⟶ (s j)ᘁ) : f = 0 := by
  obtain ⟨a, ⟨ea⟩⟩ := h.exists_rightDual_iso i
  obtain ⟨b, ⟨eb⟩⟩ := h.exists_rightDual_iso j
  have hab : a ≠ b := fun e =>
    hij (h.eq_of_rightDual_iso ψ (ea ≪≫ eqToIso (congrArg s e) ≪≫ eb.symm))
  rw [← cancel_epi ea.inv, ← cancel_mono eb.hom]
  simpa using h.eq_zero a b hab ((ea.inv ≫ f) ≫ eb.hom)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- The identity of an object is a sum over the members of the family, member by member. -/
theorem exists_decomposition (h : IsSplittingFamily k s) [Fintype ι] (X : C) :
    ∃ (m : ι → ℕ) (p : ∀ j, Fin (m j) → (X ⟶ s j)) (q : ∀ j, Fin (m j) → (s j ⟶ X)),
      ∑ j, ∑ b, p j b ≫ q j b = 𝟙 X := by
  classical
  obtain ⟨π, ι', htot, -⟩ :=
    h.exists_total X Finset.univ (fun i hi => absurd (Finset.mem_univ i) hi)
  refine ⟨fun j => Module.finrank k (s j ⟶ X), fun j b => π ⟨⟨j, Finset.mem_univ j⟩, b⟩,
    fun j b => ι' ⟨⟨j, Finset.mem_univ j⟩, b⟩, ?_⟩
  rw [← htot, Fintype.sum_sigma]
  exact (Finset.sum_coe_sort Finset.univ _).symm.trans rfl

end IsSplittingFamily

namespace DrinfeldCenter

variable {ι : Type w} [Fintype ι] (s : ι → C) (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k)
variable {X Y : DrinfeldCenter C}

/-- The weighted sum over the members of a family of the loops around `f`. -/
def average (f : X.1 ⟶ Y.1) : X.1 ⟶ Y.1 :=
  ∑ i, δ i • loopVia (ψ i) (conjBraiding f (s i))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Averaging commutes with composition by morphisms of the centre on both sides. -/
theorem average_comp {X' Y' : DrinfeldCenter C} (g : X' ⟶ X) (f : X.1 ⟶ Y.1) (h : Y ⟶ Y') :
    average s ψ δ (g.f ≫ f ≫ h.f) = g.f ≫ average s ψ δ f ≫ h.f := by
  simp [average, conjBraiding_comp, loopVia_naturality, Preadditive.comp_sum, Preadditive.sum_comp]

/-- On morphisms of the centre averaging is multiplication by the weighted sum of the traces. -/
theorem average_hom (e : ι → k) (he : ∀ i, leftQuantumTrace (ψ i).hom = e i • 𝟙 (𝟙_ C))
    (f : X ⟶ Y) : average s ψ δ f.f = (∑ i, δ i * e i) • f.f := by
  simp [average, conjBraiding_of_hom, loopVia_whiskerRight, he, Finset.sum_smul, smul_smul]

variable {s ψ δ}

/-- The weighted sum of the composites of mates of dual bases is a multiple of the identity,
the weights being read off the right traces by a functional on the endomorphisms of the unit. -/
theorem sum_mateProj_mateIncl_of_functional (h : IsSplittingFamily k s)
    (τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (hδ : ∀ i, τ (rightQuantumTrace (ψ i).inv) = δ i) (V : C)
    (m : ι → ι → ℕ)
    (p : ∀ i j, Fin (m i j) → (V ⊗ s i ⟶ s j)) (q : ∀ i j, Fin (m i j) → (s j ⟶ V ⊗ s i))
    (hpq : ∀ i, ∑ j, ∑ b, p i j b ≫ q i j b = 𝟙 (V ⊗ s i)) (j : ι) :
    ∑ i, δ i • ∑ b, mateProj (p i j b) ≫ mateIncl (ψ j) (ψ i) (q i j b) =
      δ j • 𝟙 (((s j)ᘁ : C) ⊗ V) := by
  classical
  refine h.eq_of_forall_comp_rightDual ψ _ _ fun i g => ?_
  obtain ⟨x, rfl⟩ : ∃ x, mateProj x = g := ⟨_, mateProj_unmateProj g⟩
  choose coef hcoef using fun b => h.exists_smul j (q i j b ≫ x)
  have hx : ∑ b, coef b • p i j b = x := by
    conv_rhs => rw [← Category.id_comp x, ← hpq i]
    rw [Preadditive.sum_comp, Finset.sum_eq_single j]
    · rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun b _ => by
        rw [Category.assoc, hcoef]; simp
    · intro j' _ hj'
      rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun b _ => by
        rw [Category.assoc, h.eq_zero j' j hj' (q i j' b ≫ x), comp_zero]
    · simp
  have hterm : ∀ b, δ i • (mateIncl (ψ j) (ψ i) (q i j b) ≫ mateProj x) =
      (coef b * δ j) • 𝟙 ((s i)ᘁ : C) := by
    intro b
    obtain ⟨c, hc⟩ := h.exists_smul_rightDual i
      (mateIncl (ψ j) (ψ i) (q i j b) ≫ mateProj x)
    have hcl := closed_mateIncl_mateProj (ψ j) (ψ i) x (q i j b)
    rw [hc, hcoef, Linear.comp_smul, Category.comp_id, rightQuantumTrace_smul] at hcl
    have hi : coevalVia (ψ i) ≫ ε_ (s i) ((s i)ᘁ : C) = rightQuantumTrace (ψ i).inv := by
      simp [coevalVia, rightQuantumTrace]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      id_whiskerRight, Category.id_comp, hi] at hcl
    have hcd := congrArg τ hcl
    simp only [map_smul, hδ, smul_eq_mul] at hcd
    rw [hc, smul_smul, mul_comm (δ i), hcd]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
  rw [Finset.sum_eq_single i]
  · rw [Finset.smul_sum]
    calc
      _ = ∑ b, δ j • mateProj (coef b • p i j b) := Finset.sum_congr rfl fun b _ => by
        rw [← Linear.comp_smul, hterm b, Linear.comp_smul, mateProj_smul, smul_smul,
          Category.comp_id, mul_comm]
      _ = _ := by rw [← Finset.smul_sum, ← mateProj_sum, hx, Category.id_comp]
  · intro i' _ hi'
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
    rw [h.comp_rightDual_eq_zero ψ hi' (mateIncl (ψ j) (ψ i') (q i' j b) ≫ mateProj x), comp_zero]
  · simp

/-- The slide: for a family of morphisms natural in the strand `W`, the weighted sum of the loops
taken around `V ⊗ s i` is the weighted sum of the loops, with `V` put beside it. -/
theorem sum_loopVia_tensor (h : IsSplittingFamily k s)
    (τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (hδ : ∀ i, τ (rightQuantumTrace (ψ i).inv) = δ i) {A B : C}
    (K : ∀ W : C, A ⊗ W ⟶ B ⊗ W) (hK : ∀ {W W' : C} (f : W ⟶ W'), A ◁ f ≫ K W' = K W ≫ B ◁ f)
    (V : C) :
    ∑ i, δ i • loopVia (ψ i) ((α_ A V (s i)).hom ≫ K (V ⊗ s i) ≫ (α_ B V (s i)).inv) =
      (∑ i, δ i • loopVia (ψ i) (K (s i))) ▷ V := by
  classical
  choose m p q hpq using fun i => h.exists_decomposition (V ⊗ s i)
  have hsplit : ∀ i, loopVia (ψ i) ((α_ A V (s i)).hom ≫ K (V ⊗ s i) ≫ (α_ B V (s i)).inv) =
      ∑ j, ∑ b, insertLoop (ψ j) (K (s j))
        (mateProj (p i j b) ≫ mateIncl (ψ j) (ψ i) (q i j b)) := by
    intro i
    have hK' : K (V ⊗ s i) = ∑ j, ∑ b, A ◁ p i j b ≫ K (s j) ≫ B ◁ q i j b := by
      conv_lhs => rw [← Category.comp_id (K (V ⊗ s i)),
        ← MonoidalCategory.whiskerLeft_id, ← hpq i]
      simp only [whiskerLeft_sum, Preadditive.comp_sum, MonoidalCategory.whiskerLeft_comp]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Category.assoc, ← hK, Category.assoc]
    rw [hK']
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, loopVia_sum,
      loopVia_eq_insertLoop (ψ _) (ψ i)]
  simp only [hsplit, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, ← insertLoop_id,
    ← insertLoop_smul,
    ← sum_mateProj_mateIncl_of_functional h τ hδ V m p q hpq]
  simp only [insertLoop_sum, Finset.smul_sum]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- A functional on the endomorphisms of a non-zero unit which is `1` at the identity. -/
theorem exists_functional_id (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    ∃ τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k, τ (𝟙 _) = 1 := by
  obtain ⟨τ, hτ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 _))
    (LinearMap.ker_toSpanSingleton k h1)
  exact ⟨τ, by simpa using LinearMap.congr_fun hτ 1⟩

/-- The weighted sum of the composites of mates of dual bases is a multiple of the identity,
the weights being the right traces. -/
theorem sum_mateProj_mateIncl (h : IsSplittingFamily k s)
    (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (V : C) (m : ι → ι → ℕ)
    (p : ∀ i j, Fin (m i j) → (V ⊗ s i ⟶ s j)) (q : ∀ i j, Fin (m i j) → (s j ⟶ V ⊗ s i))
    (hpq : ∀ i, ∑ j, ∑ b, p i j b ≫ q i j b = 𝟙 (V ⊗ s i)) (j : ι) :
    ∑ i, δ i • ∑ b, mateProj (p i j b) ≫ mateIncl (ψ j) (ψ i) (q i j b) =
      δ j • 𝟙 (((s j)ᘁ : C) ⊗ V) := by
  obtain ⟨τ, hτ⟩ := exists_functional_id (k := k) (C := C) h1
  exact sum_mateProj_mateIncl_of_functional h τ (fun i => by simp [hδ i, hτ]) V m p q hpq j

/-- The average of a morphism of underlying objects commutes with the half-braidings, the weights
being read off the right traces by a functional on the endomorphisms of the unit. -/
theorem conjBraiding_average_of_functional (h : IsSplittingFamily k s)
    (τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (hδ : ∀ i, τ (rightQuantumTrace (ψ i).inv) = δ i)
    (f : X.1 ⟶ Y.1) (V : C) :
    conjBraiding (average s ψ δ f) V = average s ψ δ f ▷ V := by
  have hlhs : conjBraiding (average s ψ δ f) V =
      ∑ i, δ i • conjBraiding (loopVia (ψ i) (conjBraiding f (s i))) V := by
    simp [average, conjBraiding, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  rw [hlhs]
  simp only [← loopVia_conjBraiding_tensor, average]
  exact sum_loopVia_tensor (ψ := ψ) (δ := δ) h τ hδ (conjBraiding f)
    (fun g => conjBraiding_naturality f g) V

/-- An average is unchanged by conjugation, so it is a morphism of the centre. -/
theorem conjBraiding_average (h : IsSplittingFamily k s)
    (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (f : X.1 ⟶ Y.1) (V : C) :
    conjBraiding (average s ψ δ f) V = average s ψ δ f ▷ V := by
  obtain ⟨τ, hτ⟩ := exists_functional_id (k := k) (C := C) h1
  exact conjBraiding_average_of_functional h τ (fun i => by simp [hδ i, hτ]) f V

/-- The average of a morphism of underlying objects, as a morphism of the centre. -/
def averageHom (h : IsSplittingFamily k s)
    (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (f : X.1 ⟶ Y.1) : X ⟶ Y where
  f := average s ψ δ f
  comm U := by
    rw [← conjBraiding_average h h1 hδ f U, conjBraiding]
    simp

/-- If the dimension is nonzero and every morphism of `C` has a pseudo-inverse, so does every
morphism of the centre. -/
theorem exists_pseudoInverse (h : IsSplittingFamily k s)
    (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (e : ι → k)
    (he : ∀ i, leftQuantumTrace (ψ i).hom = e i • 𝟙 (𝟙_ C)) (hD : ∑ i, δ i * e i ≠ 0)
    (hC : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f) (m : X ⟶ Y) :
    ∃ r : Y ⟶ X, m ≫ r ≫ m = m := by
  obtain ⟨g, hg⟩ := hC m.f
  refine ⟨(∑ i, δ i * e i)⁻¹ • averageHom h h1 hδ g, DrinfeldCenter.hom_ext ?_⟩
  change m.f ≫ ((∑ i, δ i * e i)⁻¹ • average s ψ δ g) ≫ m.f = m.f
  have := average_comp s ψ δ m g m
  rw [hg, average_hom s ψ δ e he m] at this
  simp only [Linear.smul_comp, Linear.comp_smul]
  rw [← this, smul_smul, inv_mul_cancel₀ hD, one_smul]

end DrinfeldCenter

end Canon
