import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Topology.Instances.ZMod

/-!
# Principal bundles over a connected base, and the double covering of the circle

* `PrincipalBundle.Hom.eq_of_apply_eq`: over a connected base, two maps of principal bundles for
  a discrete group that agree at one point are equal.
* `PrincipalBundle.translation`: for a commutative group, the action of a group element is a map
  of the bundle to itself; `PrincipalBundle.homEquivOfComm`: over a connected base these are all
  the maps of a bundle to itself, so they are in bijection with the group.
* `PrincipalBundle.circleDouble`: the doubling map `t ↦ 2t` of the circle `ℝ / ℤ`, a principal
  bundle for the group of order two, which acts by the translation by `1/2`. It has no
  continuous section, so no map from the trivial bundle
  (`PrincipalBundle.isEmpty_hom_trivial_circleDouble`).
-/

open CategoryTheory MulOpposite Set

universe u v

namespace PrincipalBundle

section Connected

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] {B : Type u}
  [TopologicalSpace B]

/-- Over a connected base, two maps of principal bundles for a discrete group that agree at one
point are equal: the set where they agree is open, closed and a union of fibres. -/
theorem Hom.eq_of_apply_eq [PreconnectedSpace B] {P Q : PrincipalBundle.{u} G B} (f f' : P ⟶ Q)
    (p₀ : P.E) (h : Hom.toFun f p₀ = Hom.toFun f' p₀) : f = f' := by
  -- the set where the two maps agree, and the two sets of fibres that it cuts out
  set S : Set P.E := {p | Hom.toFun f p = Hom.toFun f' p} with hS
  have hsat : ∀ p q, P.proj p = P.proj q → (p ∈ S ↔ q ∈ S) := by
    intro p q hpq
    obtain ⟨g, rfl⟩ := P.exists_smul_eq hpq
    simp only [hS, mem_ofPred_eq, Hom.map_smul]
    exact ⟨fun h1 => by rw [h1], fun h1 => MulAction.injective (op g) h1⟩
  -- near a point, agreement is read in the group coordinate of a trivialisation
  have hloc : ∀ p₁ : P.E, ∃ U : Set P.E, IsOpen U ∧ p₁ ∈ U ∧ IsOpen (U ∩ S) ∧ IsOpen (U ∩ Sᶜ) := by
    intro p₁
    obtain ⟨e, hb, -⟩ := Q.exists_trivialization (P.proj p₁)
    have hU : IsOpen (P.proj ⁻¹' e.baseSet) := e.open_baseSet.preimage P.continuous_proj
    have hsrc : ∀ (φ : P ⟶ Q), ∀ p ∈ P.proj ⁻¹' e.baseSet, Hom.toFun φ p ∈ e.source := fun φ p hp =>
      e.mem_source.mpr (by rw [Hom.proj_comp]; exact hp)
    have hc : ∀ φ : P ⟶ Q,
        ContinuousOn (fun p => (e (Hom.toFun φ p)).2) (P.proj ⁻¹' e.baseSet) := by
      intro φ
      have h0 : ContinuousOn e e.source := e.continuousOn_toFun
      have h1 : ContinuousOn (fun p : P.E => e (Hom.toFun φ p)) (P.proj ⁻¹' e.baseSet) :=
        h0.comp (Hom.toFun φ).continuous.continuousOn fun p hp => hsrc φ p hp
      exact continuous_snd.comp_continuousOn h1
    have hiff : ∀ p ∈ P.proj ⁻¹' e.baseSet,
        (p ∈ S ↔ (e (Hom.toFun f p)).2 = (e (Hom.toFun f' p)).2) := by
      intro p hp
      refine ⟨fun h1 => by rw [show Hom.toFun f p = Hom.toFun f' p from h1], fun h1 => ?_⟩
      refine e.injOn (hsrc f p hp) (hsrc f' p hp) (Prod.ext ?_ h1)
      change (e (Hom.toFun f p)).1 = (e (Hom.toFun f' p)).1
      rw [e.coe_fst (hsrc f p hp), e.coe_fst (hsrc f' p hp), Hom.proj_comp, Hom.proj_comp]
    have hpair : ContinuousOn (fun p => ((e (Hom.toFun f p)).2, (e (Hom.toFun f' p)).2))
        (P.proj ⁻¹' e.baseSet) := (hc f).prodMk (hc f')
    refine ⟨P.proj ⁻¹' e.baseSet, hU, hb, ?_, ?_⟩
    · have h1 : P.proj ⁻¹' e.baseSet ∩ S = P.proj ⁻¹' e.baseSet ∩
          (fun p => ((e (Hom.toFun f p)).2, (e (Hom.toFun f' p)).2)) ⁻¹' {x : G × G | x.1 = x.2} := by
        ext p
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
        exact and_congr_right fun hp => hiff p hp
      rw [h1]
      exact hpair.isOpen_inter_preimage hU (isOpen_discrete _)
    · have h1 : P.proj ⁻¹' e.baseSet ∩ Sᶜ = P.proj ⁻¹' e.baseSet ∩
          (fun p => ((e (Hom.toFun f p)).2, (e (Hom.toFun f' p)).2)) ⁻¹' {x : G × G | x.1 ≠ x.2} := by
        ext p
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_compl_iff]
        exact and_congr_right fun hp => not_congr (hiff p hp)
      rw [h1]
      exact hpair.isOpen_inter_preimage hU (isOpen_discrete _)
  have hopen : IsOpen S := isOpen_iff_forall_mem_open.2 fun p₁ hp₁ => by
    obtain ⟨U, -, hpU, hUS, -⟩ := hloc p₁
    exact ⟨U ∩ S, inter_subset_right, hUS, hpU, hp₁⟩
  have hopen' : IsOpen Sᶜ := isOpen_iff_forall_mem_open.2 fun p₁ hp₁ => by
    obtain ⟨U, -, hpU, -, hUS⟩ := hloc p₁
    exact ⟨U ∩ Sᶜ, inter_subset_right, hUS, hpU, hp₁⟩
  -- the image of the set in the base is open and closed
  have hcompl : (P.proj '' S)ᶜ = P.proj '' Sᶜ := by
    ext b
    obtain ⟨p, rfl⟩ := P.surjective_proj b
    simp only [mem_compl_iff, mem_image]
    constructor
    · intro h1
      exact ⟨p, fun hp => h1 ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨q, hq, hqp⟩ ⟨r, hr, hrp⟩
      exact hq ((hsat r q (hrp.trans hqp.symm)).1 hr)
  have hclopen : IsClopen (P.proj '' S) :=
    ⟨⟨by rw [hcompl]; exact P.isOpenMap_proj _ hopen'⟩, P.isOpenMap_proj _ hopen⟩
  have huniv : P.proj '' S = univ := by
    rcases isClopen_iff.1 hclopen with h1 | h1
    · exact absurd (h1 ▸ mem_image_of_mem P.proj (show p₀ ∈ S from h)) (notMem_empty _)
    · exact h1
  refine Hom.ext (ContinuousMap.ext fun p => ?_)
  obtain ⟨q, hq, hqp⟩ := huniv.symm ▸ mem_univ (P.proj p)
  exact (hsat q p hqp).1 hq

end Connected

section Comm

variable {G : Type v} [CommGroup G] [TopologicalSpace G] {B : Type u} [TopologicalSpace B]

/-- For a commutative group, the action of a group element is a map of the bundle to itself. -/
def translation (P : PrincipalBundle.{u} G B) (g : G) : P ⟶ P :=
  Hom.mk ⟨fun p => op g • p, continuous_const_smul (op g)⟩ (fun p => P.proj_smul (op g) p)
    (fun a p => by
      change op g • a • p = a • op g • p
      rw [smul_smul, smul_smul, mul_comm])

/-- The translation of a principal bundle by a group element `g` sends a point `p` to `op g • p`. -/
@[simp]
theorem translation_apply (P : PrincipalBundle.{u} G B) (g : G) (p : P.E) :
    Hom.toFun (translation P g) p = op g • p :=
  rfl

/-- The translations of a principal bundle by `g` and by `g⁻¹` compose to the identity. -/
theorem translation_comp_translation_inv (P : PrincipalBundle.{u} G B) (g : G) :
    translation P g ≫ translation P g⁻¹ = 𝟙 P :=
  Hom.ext (ContinuousMap.ext fun p => by
    change op g⁻¹ • op g • p = p
    rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul])

/-- Over a non-empty base, different group elements act by different maps of the bundle. -/
theorem translation_injective [Nonempty B] (P : PrincipalBundle.{u} G B) :
    Function.Injective (translation P) := by
  intro g g' h
  obtain ⟨p, -⟩ := P.surjective_proj (Classical.arbitrary B)
  have h1 : op g • p = op g' • p := congrArg (fun f => Hom.toFun f p) h
  have h2 : op (g * g'⁻¹) • p = p := by
    rw [op_mul, mul_smul, h1, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  exact mul_inv_eq_one.1 (P.eq_one_of_smul_eq h2)

/-- Over a connected base, every map of a principal bundle for a commutative discrete group to
itself is the action of a group element. -/
theorem translation_surjective [DiscreteTopology G] [PreconnectedSpace B] [Nonempty B]
    (P : PrincipalBundle.{u} G B) : Function.Surjective (translation P) := by
  intro f
  obtain ⟨p, -⟩ := P.surjective_proj (Classical.arbitrary B)
  obtain ⟨g, hg⟩ := P.exists_smul_eq (p := p) (q := Hom.toFun f p) (Hom.proj_comp f p).symm
  exact ⟨g, Hom.eq_of_apply_eq _ _ p hg⟩

variable [DiscreteTopology G] [PreconnectedSpace B] [Nonempty B]

/-- Over a connected base, the maps of a principal bundle for a commutative discrete group to
itself are the actions of the group elements: they are in bijection with the group. -/
noncomputable def homEquivOfComm (P : PrincipalBundle.{u} G B) : G ≃ (P ⟶ P) :=
  Equiv.ofBijective (translation P) ⟨translation_injective P, translation_surjective P⟩

/-- The bijection `homEquivOfComm P` sends a group element to the translation by it. -/
@[simp]
theorem homEquivOfComm_apply (P : PrincipalBundle.{u} G B) (g : G) :
    homEquivOfComm P g = translation P g :=
  rfl

/-- Over a connected base, the automorphisms of a principal bundle for a commutative discrete
group, in the groupoid of bundles, are in bijection with the group. -/
noncomputable def autEquivOfComm (P : Bun G B) : G ≃ (P ⟶ P) where
  toFun g := ⟨{ hom := translation P.of g
                inv := translation P.of g⁻¹
                hom_inv_id := translation_comp_translation_inv P.of g
                inv_hom_id := by
                  have h := translation_comp_translation_inv P.of g⁻¹
                  rwa [inv_inv] at h }⟩
  invFun α := (homEquivOfComm P.of).symm α.iso.hom
  left_inv g := (homEquivOfComm P.of).symm_apply_apply g
  right_inv α := Core.hom_ext ((homEquivOfComm P.of).apply_symm_apply α.iso.hom)

end Comm

/-! ### The double covering of the circle -/

section Circle

/-- The point `1/2` of the circle `ℝ / ℤ`. -/
noncomputable def circleHalf : UnitAddCircle :=
  ((2⁻¹ : ℝ) : UnitAddCircle)

/-- Twice the point `1/2` of the circle is `0`. -/
theorem two_nsmul_circleHalf : 2 • circleHalf = 0 := by
  have h : (2 : ℕ) • (2⁻¹ : ℝ) = 1 := by norm_num
  rw [circleHalf, ← AddCircle.coe_nsmul, h]
  exact AddCircle.coe_period 1

/-- The point `1/2` of the circle is not `0`. -/
theorem circleHalf_ne_zero : circleHalf ≠ 0 := by
  rw [circleHalf, Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  have h : (2 * n : ℤ) = 1 := by
    have : (2 * (n : ℝ)) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      rw [hn]; norm_num
    exact_mod_cast this
  omega

/-- The points of the circle `ℝ / ℤ` that the doubling map sends to `0` are `0` and `1/2`. -/
theorem two_nsmul_eq_zero_iff (x : UnitAddCircle) : 2 • x = 0 ↔ x = 0 ∨ x = circleHalf := by
  constructor
  · induction x using QuotientAddGroup.induction_on with
    | H t =>
      intro h
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨n, hn⟩ := h
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left
        rw [AddCircle.coe_eq_zero_iff]
        refine ⟨m, ?_⟩
        rw [zsmul_eq_mul, mul_one]
        push_cast at hn
        linarith
      · right
        rw [circleHalf, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        refine ⟨m, ?_⟩
        rw [zsmul_eq_mul, mul_one]
        push_cast at hn
        linarith
  · rintro (rfl | rfl)
    · exact nsmul_zero 2
    · exact two_nsmul_circleHalf

/-- The homomorphism from the group of order two to the circle `ℝ / ℤ` with value `1/2` at the
generator. -/
noncomputable def zmodTwoToCircle : ZMod 2 →+ UnitAddCircle :=
  ZMod.lift 2 ⟨zmultiplesHom UnitAddCircle circleHalf, by
    rw [zmultiplesHom_apply]
    exact_mod_cast two_nsmul_circleHalf⟩

/-- The homomorphism `zmodTwoToCircle` sends the generator `1` to the point `1/2` of the circle. -/
theorem zmodTwoToCircle_one : zmodTwoToCircle 1 = circleHalf := by
  have h := ZMod.lift_coe 2 (⟨zmultiplesHom UnitAddCircle circleHalf, by
    rw [zmultiplesHom_apply]
    exact_mod_cast two_nsmul_circleHalf⟩ : {f : ℤ →+ UnitAddCircle // f (2 : ℕ) = 0}) 1
  rw [Int.cast_one] at h
  rw [zmodTwoToCircle, h]
  exact one_zsmul circleHalf

/-- The homomorphism `zmodTwoToCircle` is injective. -/
theorem zmodTwoToCircle_injective : Function.Injective zmodTwoToCircle := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  fin_cases a
  · rfl
  · exact absurd (zmodTwoToCircle_one.symm.trans ha) circleHalf_ne_zero

/-- Twice every value of the homomorphism `zmodTwoToCircle` is `0`. -/
theorem two_nsmul_zmodTwoToCircle (a : ZMod 2) : 2 • zmodTwoToCircle a = 0 := by
  rw [← map_nsmul]
  have : 2 • a = 0 := by fin_cases a <;> rfl
  rw [this, map_zero]

/-- The action of the group of order two on the circle `ℝ / ℤ` by the translation by `1/2`, as
an action of the opposite of its multiplicative copy. -/
@[reducible]
noncomputable def circleHalfTranslationAction :
    MulAction (Multiplicative (ZMod 2))ᵐᵒᵖ UnitAddCircle where
  smul a t := t + zmodTwoToCircle (Multiplicative.toAdd a.unop)
  one_smul t := by
    change t + zmodTwoToCircle (Multiplicative.toAdd (1 : Multiplicative (ZMod 2))) = t
    rw [toAdd_one, map_zero, add_zero]
  mul_smul a b t := by
    change t + zmodTwoToCircle (Multiplicative.toAdd (b.unop * a.unop)) =
      t + zmodTwoToCircle (Multiplicative.toAdd b.unop) +
        zmodTwoToCircle (Multiplicative.toAdd a.unop)
    rw [toAdd_mul, map_add, add_assoc]

/-- The double covering of the circle `ℝ / ℤ` by itself, `t ↦ 2t`: a principal bundle for the
group of order two, whose generator acts by the translation by `1/2`. -/
noncomputable def circleDouble : PrincipalBundle.{0} (Multiplicative (ZMod 2)) UnitAddCircle :=
  letI := circleHalfTranslationAction
  haveI : ContinuousSMul (Multiplicative (ZMod 2))ᵐᵒᵖ UnitAddCircle :=
    ⟨continuous_prod_of_discrete_left.mpr fun a =>
      show Continuous fun t : UnitAddCircle => t + zmodTwoToCircle (Multiplicative.toAdd a.unop)
        from continuous_id.add continuous_const⟩
  ofIsCoveringMap (fun t : UnitAddCircle => 2 • t)
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
    (fun t => by
      induction t using QuotientAddGroup.induction_on with
      | H t =>
        refine ⟨((t / 2 : ℝ) : UnitAddCircle), ?_⟩
        change 2 • ((t / 2 : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
        congr 1
        push_cast
        ring)
    (fun a t => by
      change 2 • (t + zmodTwoToCircle (Multiplicative.toAdd a.unop)) = 2 • t
      rw [nsmul_add, two_nsmul_zmodTwoToCircle, add_zero])
    (fun x y h => by
      have h0 : 2 • (y - x) = 0 := by
        rw [nsmul_sub, sub_eq_zero]
        exact h.symm
      have hex : ∃ a : ZMod 2, zmodTwoToCircle a = y - x := by
        rcases (two_nsmul_eq_zero_iff _).1 h0 with h1 | h1
        · exact ⟨0, by rw [map_zero, h1]⟩
        · exact ⟨1, by rw [zmodTwoToCircle_one, h1]⟩
      obtain ⟨a, ha⟩ := hex
      refine ⟨op (Multiplicative.ofAdd a), ?_, fun b hb => ?_⟩
      · change x + zmodTwoToCircle a = y
        rw [ha, add_sub_cancel]
      · have hb' : x + zmodTwoToCircle (Multiplicative.toAdd b.unop) = y := hb
        have : zmodTwoToCircle (Multiplicative.toAdd b.unop) = zmodTwoToCircle a := by
          rw [ha, ← hb', add_sub_cancel_left]
        rw [← zmodTwoToCircle_injective this]
        rfl)

/-- The total space of `circleDouble` is the circle `ℝ / ℤ`. -/
theorem circleDouble_E : circleDouble.E = UnitAddCircle :=
  rfl

/-- The projection of `circleDouble` is the doubling map. -/
theorem circleDouble_proj (t : UnitAddCircle) : circleDouble.proj t = 2 • t :=
  rfl

/-- The generator of the group of order two acts on `circleDouble` by the translation by `1/2`. -/
theorem circleDouble_smul (t : UnitAddCircle) :
    (show circleDouble.E from
      op (Multiplicative.ofAdd (1 : ZMod 2)) • (show circleDouble.E from t)) = t + circleHalf :=
  congrArg (t + ·) zmodTwoToCircle_one

/-- The doubling map of the circle `ℝ / ℤ` has no continuous section. The image of a section `s`
and its translate by `1/2` would be two disjoint closed sets that cover the circle. -/
theorem not_exists_continuous_section_two_nsmul :
    ¬ ∃ s : UnitAddCircle → UnitAddCircle, Continuous s ∧ ∀ t, 2 • s t = t := by
  rintro ⟨s, hs, h⟩
  have hA : IsClosed (range s) := (isCompact_range hs).isClosed
  have hB : IsClosed (range fun t => s t + circleHalf) :=
    (isCompact_range (hs.add continuous_const)).isClosed
  have hcover : range s ∪ (range fun t => s t + circleHalf) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h0 : 2 • (x - s (2 • x)) = 0 := by rw [nsmul_sub, h, sub_self]
    rcases (two_nsmul_eq_zero_iff _).1 h0 with h1 | h1
    · exact Or.inl ⟨2 • x, (sub_eq_zero.1 h1).symm⟩
    · exact Or.inr ⟨2 • x, by
        change s (2 • x) + circleHalf = x
        rw [← h1, add_sub_cancel]⟩
  have hdisj : Disjoint (range s) (range fun t => s t + circleHalf) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    have h1 : t' = t := by
      have := congrArg (fun x => 2 • x) ht'
      simp only [nsmul_add, h, two_nsmul_circleHalf, add_zero] at this
      exact this
    subst h1
    exact circleHalf_ne_zero (add_eq_left.1 ht')
  have hcompl : range s = (range fun t => s t + circleHalf)ᶜ :=
    eq_compl_iff_isCompl.2 ⟨hdisj, codisjoint_iff.2 hcover⟩
  have hclopen : IsClopen (range s) := ⟨hA, by rw [hcompl]; exact hB.isOpen_compl⟩
  rcases isClopen_iff.1 hclopen with h1 | h1
  · exact (range_nonempty s).ne_empty h1
  · have : (s 0 + circleHalf) ∈ range s := h1 ▸ mem_univ _
    exact Set.disjoint_left.1 hdisj this ⟨0, rfl⟩

/-- There is no map of principal bundles from the trivial bundle over the circle to its double
covering: it would give a continuous section of the doubling map. -/
theorem isEmpty_hom_trivial_circleDouble :
    IsEmpty (trivial UnitAddCircle (Multiplicative (ZMod 2)) ⟶ circleDouble) := by
  refine ⟨fun f => not_exists_continuous_section_two_nsmul
    ⟨fun t => Hom.toFun f ((t, 1) : UnitAddCircle × Multiplicative (ZMod 2)),
      (Hom.toFun f).continuous.comp (continuous_id.prodMk continuous_const), fun t => ?_⟩⟩
  exact Hom.proj_comp f ((t, 1) : UnitAddCircle × Multiplicative (ZMod 2))

end Circle

end PrincipalBundle
