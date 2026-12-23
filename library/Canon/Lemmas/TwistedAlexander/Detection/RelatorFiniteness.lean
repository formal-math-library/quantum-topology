/-
A slab-finite row that is a multiple of a relation at every stage is one.
-/
import Canon.Lemmas.TwistedAlexander.Detection.SlabFunctions
import Mathlib.Tactic.Group

/-!
# Multiples of one relation

Let `R` be a row over the rational group ring of `G` and let `δ` be a row of functions finite in
slabs.  On each coset of `K₀` let an element `τ` of height zero and infinite order have `1 - τ`
in the right ideal of the entries of `R`.  If at every stage the sums of `δ` over classes are a
function times `R`, then `δ` is a function finite in slabs times `R`: the function is found on
every orbit of `τ` by summing one side of the orbit, and the sum over the whole orbit vanishes.

* `TwistedAlexanderB.Detection.exists_eq_conv_of_hasStage`
-/

noncomputable section

open MonoidAlgebra

namespace TwistedAlexanderB.Detection

variable {G : Type*} [Group G]

/-- **A multiple of a relation.**  A row of functions finite in slabs whose sums over the classes
of every stage are multiples of `R` is the convolution of a function finite in slabs with `R`,
when on each coset `1 - τ` is in the right ideal of `R` for an element `τ` of height zero and
infinite order. -/
theorem exists_eq_conv_of_hasStage {φ : G → ℝ} (hshift : ∀ h, ∃ C, ∀ g, |φ (g * h) - φ g| ≤ C)
    {K₀ : Subgroup G} [K₀.Normal] [K₀.FiniteIndex] {l : Type*} [Fintype l]
    (R : l → MonoidAlgebra ℚ G) {δ : l → G → ℚ} (hδ : ∀ i, IsSlabFinite φ (δ i))
    (hcol : ∀ c : G ⧸ K₀, ∃ (τ : K₀) (θ : K₀ →* Multiplicative ℤ) (v : l → MonoidAlgebra ℚ G),
      θ τ = Multiplicative.ofAdd 1 ∧ (∀ g : G, (g : G ⧸ K₀) = c → φ (g * τ) = φ g) ∧
        ∑ i, R i * v i = 1 - single (τ : G) 1)
    (hstage : ∀ S, HasStage φ K₀ S fun K _ _ _ H _ f s hs =>
      Function.Surjective f ∧
        (∀ g h, classOf f s hs g = classOf f s hs h →
          ∀ (θ : K₀ →* Multiplicative ℤ) (hk : g⁻¹ * h ∈ K₀), θ ⟨g⁻¹ * h, hk⟩ = 1) ∧
        ∃ X : (G ⧸ K) × H → ℚ,
          (∀ r : ℝ, {x | X x ≠ 0 ∧ ∃ g, classOf f s hs g = x ∧ |φ g| ≤ r}.Finite) ∧
          ∀ i, classFun f s hs (δ i) = classConv f s hs X (R i)) :
    ∃ z : G → ℚ, IsSlabFinite φ z ∧ ∀ i, δ i = conv z (R i) := by
  classical
  choose τ θ v hθ hτ hv using hcol
  let : Fintype (G ⧸ K₀) := Subgroup.fintypeQuotientOfFiniteIndex
  -- the orbits
  have hcoset : ∀ (g : G) c (n : ℤ), ((g * (τ c : G) ^ n : G) : G ⧸ K₀) = g := fun g c n => by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (zpow_mem (τ c).2 n), mul_one]
  have hφτ : ∀ (g : G) c, (g : G ⧸ K₀) = c → ∀ n : ℤ, φ (g * (τ c : G) ^ n) = φ g := by
    intro g c hg n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [← ih, zpow_add_one, ← mul_assoc]
      exact hτ c _ ((hcoset g c _).trans hg)
    | pred n ih =>
      rw [← ih, ← hτ c _ ((hcoset g c _).trans hg), mul_assoc, ← zpow_add_one]
      simp
  have hθn : ∀ c (n : ℤ), θ c ((τ c) ^ n) = Multiplicative.ofAdd n := fun c n => by
    rw [map_zpow, hθ, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hinj : ∀ (g : G) c, Function.Injective fun n : ℤ => g * (τ c : G) ^ n := fun g c n m h => by
    have := congrArg (θ c) (Subtype.ext (mul_left_cancel h) : (τ c) ^ n = (τ c) ^ m)
    simpa [hθn] using this
  -- the functions on the orbits
  let f₀ : G ⧸ K₀ → G → ℚ := fun c => ∑ i, conv (δ i) (v c i)
  have hf₀ : ∀ c, IsSlabFinite φ (f₀ c) := fun c =>
    IsSlabFinite.sum _ fun i _ => (hδ i).conv hshift _
  let a : G → ℤ → ℚ := fun g n => f₀ g (g * (τ g : G) ^ n)
  have ha : ∀ g, (Function.support (a g)).Finite := fun g =>
    (((hf₀ g) |φ g|).preimage (hinj g g).injOn).subset fun n hn =>
      ⟨hn, by rw [hφτ g g rfl]⟩
  -- the sums of `f₀` over classes
  have hclass : ∀ (K : Subgroup G) [K.Normal] [Fintype (G ⧸ K)] [DecidableEq (G ⧸ K)] (H : Type)
      [CommGroup H] (f : K →* H) (ψ : H → ℝ) (s : G ⧸ K → G) (hs : ∀ a, (s a : G ⧸ K) = a),
      s 1 = 1 → (∀ (k : K) g, φ (k * g) = ψ (f k) + φ g) → ∀ X : (G ⧸ K) × H → ℚ,
      (∀ i, classFun f s hs (δ i) = classConv f s hs X (R i)) → ∀ c (g : G),
        classFun f s hs (f₀ c) (classOf f s hs g) =
          X (classOf f s hs g) - X (classOf f s hs (g * (τ c : G)⁻¹)) := by
    intro K _ _ _ H _ f ψ s hs h1 hφ X hX c g
    let T : MonoidAlgebra ℚ G →+ ((G ⧸ K) × H → ℚ) :=
      AddMonoidHom.mk' (classConv f s hs X) (classConv_add X)
    have e : classFun f s hs (f₀ c) = T (∑ i, R i * v c i) := by
      rw [map_sum, classFun_sum h1 hφ _ fun i _ => (hδ i).conv hshift _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [classFun_conv h1 hφ hshift (hδ i), hX]
      exact (classConv_mul X _ _).symm
    rw [e, hv, map_sub, MonoidAlgebra.one_def]
    simp only [T, AddMonoidHom.mk'_apply, Pi.sub_apply, classConv_single, inv_one, classShift_one,
      mul_one, classOf_mul]
  -- the sum over a whole orbit vanishes
  have htotal : ∀ g, ∑ᶠ n, a g n = 0 := by
    intro g
    let c : G ⧸ K₀ := g
    let S := ((hf₀ c) |φ g|).toFinset
    let T : Finset G := S ∪ S.image fun y =>
      g * (τ c : G) ^ (if h : g⁻¹ * y ∈ K₀ then (θ c ⟨_, h⟩).toAdd else 0)
    obtain ⟨K, _, _, _, H, _, f, ψ, s, hs, hK, h1, -, hφ, hsep, hf, hθK, X, hXf, hX⟩ := hstage T
    have heq : ∀ (y : G) (n : ℤ), classOf f s hs y = classOf f s hs (g * (τ c : G) ^ n) →
        ∃ hk : g⁻¹ * y ∈ K₀, (θ c ⟨_, hk⟩).toAdd = n := by
      intro y n hy
      have hk : (g * (τ c : G) ^ n)⁻¹ * y ∈ K₀ :=
        hK (QuotientGroup.eq.1 (congrArg Prod.fst hy).symm)
      have hk' : g⁻¹ * y ∈ K₀ := by
        have e : g⁻¹ * y = (τ c : G) ^ n * ((g * (τ c : G) ^ n)⁻¹ * y) := by group
        rw [e]
        exact K₀.mul_mem (zpow_mem (τ c).2 n) hk
      refine ⟨hk', ?_⟩
      rw [show (⟨_, hk'⟩ : K₀) = (τ c) ^ n * ⟨_, hk⟩ from Subtype.ext (by simp; group), map_mul,
        hθn, hθK _ _ hy.symm (θ c) hk, mul_one, toAdd_ofAdd]
    have hval : ∀ n, a g n = X (classOf f s hs (g * (τ c : G) ^ n)) -
        X (classOf f s hs (g * (τ c : G) ^ (n - 1))) := by
      intro n
      rw [zpow_sub_one, ← mul_assoc, ← hclass K H f ψ s hs h1 hφ X hX,
        classFun_classOf h1 hφ]
      intro y hy hφy hcl
      have hyS : y ∈ S :=
        (hf₀ c |φ g|).mem_toFinset.2 ⟨hy, by rw [hφy, hφτ g c rfl]⟩
      obtain ⟨hk, hn⟩ := heq y n hcl
      refine hsep y (Finset.mem_union_left _ hyS) _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨y, hyS, by rw [dif_pos hk, hn]⟩)) (congrArg Prod.fst hcl)
    have hclinj : Function.Injective fun n : ℤ => classOf f s hs (g * (τ c : G) ^ n) := by
      intro n m h
      obtain ⟨hk, hn⟩ := heq _ m h
      rw [show (⟨_, hk⟩ : K₀) = (τ c) ^ n from Subtype.ext (by simp), hθn, toAdd_ofAdd] at hn
      exact hn
    set A : ℤ → ℚ := fun n => X (classOf f s hs (g * (τ c : G) ^ n)) with hA
    have hA' : (Function.support A).Finite :=
      ((hXf |φ g|).preimage hclinj.injOn).subset fun n hn =>
        ⟨hn, _, rfl, by rw [hφτ g c rfl]⟩
    have hA'' : (Function.support fun n => A (n - 1)).Finite :=
      (hA'.preimage (sub_left_injective).injOn).subset fun n hn => hn
    have e : ∑ᶠ n, A (n - 1) = ∑ᶠ n, A n := finsum_comp_equiv (Equiv.subRight (1 : ℤ))
    simp only [hval]
    rw [finsum_sub_distrib hA' hA'', e, sub_self]
  -- the function
  let z : G → ℚ := fun g => ∑ᶠ n ∈ Set.Iic (0 : ℤ), a g n
  have hstep : ∀ (g : G) c, (g : G ⧸ K₀) = c → z g = z (g * (τ c : G)⁻¹) + f₀ c g := by
    rintro g _ rfl
    let T := (τ (g : G ⧸ K₀) : G)
    have hc' : ((g * T⁻¹ : G) : G ⧸ K₀) = g := by
      have := hcoset g (g : G ⧸ K₀) (-1)
      rwa [zpow_neg_one] at this
    have ha' : ∀ n, a (g * T⁻¹) n = a g (n - 1) := fun n => by
      simp only [a, hc']
      congr 1
      rw [zpow_sub_one]
      simp only [T, ← zpow_neg_one]
      rw [mul_assoc, ← zpow_add, ← zpow_add, add_comm]
    have e : Set.Iic (0 : ℤ) = insert 0 ((fun n : ℤ => n - 1) '' Set.Iic 0) := by
      ext n
      simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_image]
      exact ⟨fun h => (eq_or_lt_of_le h).imp id fun h => ⟨n + 1, by omega, by omega⟩,
        fun h => by rcases h with rfl | ⟨m, hm, rfl⟩ <;> omega⟩
    show ∑ᶠ n ∈ Set.Iic (0 : ℤ), a g n = ∑ᶠ n ∈ Set.Iic (0 : ℤ), a (g * T⁻¹) n + _
    conv_lhs => rw [e]
    rw [finsum_mem_insert' _ (by simp) ((ha g).inter_of_right _),
      finsum_mem_image sub_left_injective.injOn, add_comm]
    simp [ha', a]
  have hz : IsSlabFinite φ z := by
    intro r
    let S : G ⧸ K₀ → Set G := fun c => {y | f₀ c y ≠ 0 ∧ |φ y| ≤ r}
    let N : G ⧸ K₀ → Set ℤ := fun c => ⋃ y ∈ S c, (fun n : ℤ => y * (τ c : G) ^ n) ⁻¹' S c
    have hN : ∀ c, (N c).Finite := fun c =>
      (hf₀ c r).biUnion fun y _ => (hf₀ c r).preimage (hinj y c).injOn
    refine (Set.finite_iUnion fun c => Set.Finite.image2 (fun y (m : ℤ) => y * (τ c : G) ^ m)
      (hf₀ c r) ((hN c).biUnion fun n _ => Set.finite_Icc (0 : ℤ) n)).subset ?_
    rintro g ⟨hg, hr⟩
    obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_finsum_mem_ne_zero hg
    obtain ⟨j, hj, hj'⟩ : ∃ j, 0 < j ∧ a g j ≠ 0 := by
      by_contra! h
      refine hg ?_
      show ∑ᶠ n ∈ Set.Iic (0 : ℤ), a g n = 0
      rw [← finsum_mem_inter_support, Set.inter_eq_right.2 fun n hn =>
        Set.mem_Iic.2 (not_lt.1 fun hlt => Function.mem_support.1 hn (h n hlt)), finsum_mem_support]
      exact htotal g
    have hmem : ∀ n, a g n ≠ 0 → g * (τ (g : G ⧸ K₀) : G) ^ n ∈ S g := fun n hn =>
      ⟨hn, by rwa [hφτ g _ rfl]⟩
    refine Set.mem_iUnion.2 ⟨g, _, hmem i hi', -i, Set.mem_iUnion₂.2 ⟨j - i,
      Set.mem_iUnion₂.2 ⟨_, hmem i hi', ?_⟩, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, mul_assoc, ← zpow_add, add_sub_cancel]
      exact hmem j hj'
    · simp only [Set.mem_Iic] at hi
      exact Set.mem_Icc.2 ⟨by omega, by omega⟩
    · dsimp only
      rw [zpow_neg, mul_inv_cancel_right]
  refine ⟨z, hz, fun i => funext fun g₀ => sub_eq_zero.1 ?_⟩
  set ε : G → ℚ := δ i - conv z (R i) with hεdef
  have hzR := hz.conv hshift (R i)
  have hε : IsSlabFinite φ ε := by
    rw [hεdef, sub_eq_add_neg]
    exact (hδ i).add hzR.neg
  obtain ⟨K, _, _, _, H, _, f, ψ, s, hs, hK, h1, -, hφ, hsep, hf, hθK, X, hXf, hX⟩ :=
    hstage (insert g₀ (hε |φ g₀|).toFinset)
  -- at a stage the sums of the function over classes are the given ones
  have hzX : classFun f s hs z = X := by
    let w : (G ⧸ K) × H → ℚ := classFun f s hs z - X
    have hw : ∀ r : ℝ, {x | w x ≠ 0 ∧ ∃ g, classOf f s hs g = x ∧ |φ g| ≤ r}.Finite := fun r =>
      ((finite_classes (hs := hs) h1 hφ (fun b => hz.classFun (hs := hs) h1 hφ b) r).union
        (hXf r)).subset
        fun x ⟨hx, hg⟩ => by
          by_cases h : X x = 0
          · exact Or.inl ⟨fun h' => hx (by simp [w, h, h']), hg⟩
          · exact Or.inr ⟨h, hg⟩
    funext x
    obtain ⟨g, rfl⟩ := exists_classOf_eq (hs := hs) h1 hf x
    refine sub_eq_zero.1 (by_contra fun hne : w (classOf f s hs g) ≠ 0 => ?_)
    let c : G ⧸ K₀ := g
    let x : ℤ → (G ⧸ K) × H := fun n => classOf f s hs (g * (τ c : G) ^ n)
    have hx : ∀ n, w (x (n - 1)) = w (x n) := by
      intro n
      set y := g * (τ c : G) ^ n with hy
      let z' := fun y => z (y * (τ c : G)⁻¹)
      have hz' : IsSlabFinite φ z' := by
        have := hz.conv hshift (single (τ c : G) 1)
        rwa [show conv z (single (τ c : G) 1) = z' from funext fun y => by
          rw [conv_single, mul_one]] at this
      have e : classFun f s hs z (classOf f s hs y) =
          classFun f s hs (z' + f₀ c) (classOf f s hs y) := by
        refine finsum_mem_congr rfl fun y' (hy' : classOf f s hs y' = _) => hstep y' c ?_
        rw [show c = (y : G ⧸ K₀) from (hcoset g c n).symm]
        exact QuotientGroup.eq.2 (hK (QuotientGroup.eq.1 (congrArg Prod.fst hy')))
      rw [classFun_add h1 hφ hz' (hf₀ c), Pi.add_apply, hclass K H f ψ s hs h1 hφ X hX,
        classFun_translate, ← classOf_mul] at e
      simp only [w, x, zpow_sub_one, ← mul_assoc, ← hy, Pi.sub_apply, e]
      ring
    have hx0 : ∀ n, w (x n) = w (x 0) := fun n => by
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [← ih, ← hx (n + 1), add_sub_cancel_right]
      | pred n ih => rw [← ih, hx]
    refine Set.infinite_range_of_injective (f := x) (fun n m h => ?_)
      ((hw |φ g|).subset ?_)
    · have h' := congrArg Prod.fst h
      have hk : (g * (τ c : G) ^ n)⁻¹ * (g * (τ c : G) ^ m) ∈ K₀ := hK (QuotientGroup.eq.1 h')
      have h2 := hθK _ _ h (θ c) hk
      rw [show (⟨_, hk⟩ : K₀) = ((τ c) ^ n)⁻¹ * (τ c) ^ m from Subtype.ext (by simp [mul_assoc]),
        map_mul, map_inv, hθn, hθn, inv_mul_eq_one] at h2
      exact Multiplicative.ofAdd.injective h2
    · rintro _ ⟨n, rfl⟩
      exact ⟨by rw [hx0]; simpa [x] using hne, _, rfl, by rw [hφτ g c rfl]⟩
  have hcl : classFun f s hs ε = 0 := by
    have h := classFun_add (hs := hs) h1 hφ hε hzR
    rw [show ε + conv z (R i) = δ i from sub_add_cancel _ _, hX, classFun_conv h1 hφ hshift hz,
      hzX] at h
    simpa using h
  show ε g₀ = 0
  rw [← classFun_classOf (hs := hs) h1 hφ (g := g₀) (fun y hy hφy hcl => hsep y
    (Finset.mem_insert_of_mem ((hε _).mem_toFinset.2 ⟨hy, by rw [hφy]⟩)) g₀
    (Finset.mem_insert_self _ _) (congrArg Prod.fst hcl)), hcl]
  rfl

end TwistedAlexanderB.Detection
